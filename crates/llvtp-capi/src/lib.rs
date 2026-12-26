//! The LLVTP Kernel ABI. `include/llvtp.h` is the specification; this crate
//! implements it and contains all `unsafe` code of the project.
//!
//! # Safety
//!
//! Callers must follow the header: pointers are null or valid for the stated
//! length, handles come from this library and have not been freed, and a
//! handle is not used by two threads at once.
#![allow(clippy::missing_safety_doc)]

use std::fs::File;
use std::io::{BufReader, Write};
use std::mem::offset_of;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::PathBuf;
use std::ptr;
use std::time::Duration;

use llvtp_ir::{ClosedTerm, IrError, Meta, printable_lines};
use llvtp_kernel::{
    BackendError, Backends, Capabilities, CertError, Certificate, CheckOptions, Choice, EnvError,
    Environment, LoadError, LoadOptions, Outcome, Output, Report, TermError,
};
use llvtp_source::{EmitError as SourceError, ImportErrorKind as SourceImport};
use llvtp_theory::{AuditOptions, Manifest, PermittedAxiom, agda, rocq};
use llvtp4lean::{EmitError, ImportError, ImportErrorKind, emit_term};

pub type Status = i32;

macro_rules! statuses {
    ($($name:ident = $value:literal;)*) => {
        $(pub const $name: Status = $value;)*

        /// All statuses with their names, in ascending order.
        pub const STATUSES: &[(&str, Status)] =
            &[$((concat!("LLVTP_", stringify!($name)), $value),)*];
    };
}

statuses! {
    OK = 0;
    E_ARGUMENT = 1;
    E_STATE = 2;
    E_FORMAT = 3;
    E_DIGEST = 4;
    E_VERSION = 5;
    E_LIMIT = 6;
    E_THEORY = 7;
    E_IO = 8;
    E_UNAVAILABLE = 9;
    E_LINK = 10;
    E_REJECTED = 16;
    E_REFUSED = 17;
    E_UNSUPPORTED = 18;
    E_REVOKED = 19;
    E_DISAGREEMENT = 20;
    E_INCONCLUSIVE = 21;
    E_INTERNAL = 255;
}

const FORMAT_CONTAINER: u32 = 1;
const FORMAT_LEAN4_EXPORT: u32 = 2;
const FORMAT_ROCQ_EXPORT: u32 = 3;
const FORMAT_ROCQ_SOURCE: u32 = 4;
const FORMAT_AGDA_EXPORT: u32 = 5;
const FORMAT_AGDA_SOURCE: u32 = 6;

const CHECK_NO_DEFAULT_AXIOMS: u32 = 1;
const CHECK_ALLOW_OTHER_REVISION: u32 = 2;

/// Version of this interface: `LLVTP_ABI_MAJOR` and `LLVTP_ABI_MINOR` of the
/// header. Containers have a version of their own.
const ABI_VERSION: (u32, u32) = (1, 1);

/// Option structs larger than this are taken for garbage.
const MAX_STRUCT_SIZE: usize = 4096;

pub struct Env {
    environment: Environment,
    // The 1.0 constructor allows structural imports for later audit.
    require_theory: bool,
    rocq_exporter: Option<PathBuf>,
    diagnostics: Vec<String>,
}

pub struct CheckReport {
    outcome: Status,
    report: Report,
    certificate: Option<String>,
}

#[repr(C)]
#[derive(Clone, Copy)]
pub struct Str {
    ptr: *const u8,
    len: usize,
}

impl Str {
    const EMPTY: Self = Self { ptr: ptr::null(), len: 0 };

    fn of(text: &str) -> Self {
        Self { ptr: text.as_ptr(), len: text.len() }
    }
}

#[repr(C)]
pub struct Buf {
    ptr: *mut u8,
    len: usize,
}

impl Buf {
    const EMPTY: Self = Self { ptr: ptr::null_mut(), len: 0 };

    /// `llvtp_buf_free_v1` rebuilds the box from pointer and length.
    fn of(bytes: Vec<u8>) -> Self {
        let bytes = Box::leak(bytes.into_boxed_slice());
        Self { len: bytes.len(), ptr: bytes.as_mut_ptr() }
    }
}

#[repr(C)]
#[derive(Clone, Copy)]
pub struct EnvOptions {
    struct_size: u32,
    reserved: u32,
    max_container_bytes: u64,
    max_terms: u64,
    max_memory: u64,
}

impl EnvOptions {
    /// Size of the struct in ABI 1.0.
    const FIRST_SIZE: usize = offset_of!(Self, max_memory) + size_of::<u64>();
}

#[repr(C)]
#[derive(Clone, Copy)]
pub struct TheoryOptions {
    struct_size: u32,
    reserved: u32,
    theory: Str,
    rocq_exporter: Str,
}

impl TheoryOptions {
    /// Size of the struct in ABI 1.1.
    const FIRST_SIZE: usize = offset_of!(Self, rocq_exporter) + size_of::<Str>();
}

#[repr(C)]
#[derive(Clone, Copy)]
pub struct Axiom {
    name: Str,
    digest: Str,
}

#[repr(C)]
#[derive(Clone, Copy)]
pub struct CheckOptionsV1 {
    struct_size: u32,
    flags: u32,
    backends: *const Str,
    backend_count: usize,
    toolchain: Str,
    axioms: *const Axiom,
    axiom_count: usize,
    required: *const Str,
    required_count: usize,
    timeout_ms: u64,
}

impl CheckOptionsV1 {
    /// Size of the struct in ABI 1.0.
    const FIRST_SIZE: usize = offset_of!(Self, timeout_ms) + size_of::<u64>();
}

#[repr(C)]
#[derive(Clone, Copy)]
pub struct TermOptions {
    struct_size: u32,
    flags: u32,
    timeout_ms: u64,
}

impl TermOptions {
    /// Size of the struct in ABI 1.0.
    const FIRST_SIZE: usize = offset_of!(Self, timeout_ms) + size_of::<u64>();
}

/// A failure with an optional message for the environment.
struct Failure {
    status: Status,
    message: Option<String>,
}

impl From<Status> for Failure {
    fn from(status: Status) -> Self {
        Self { status, message: None }
    }
}

impl Failure {
    fn new(status: Status, message: impl ToString) -> Self {
        Self { status, message: Some(message.to_string()) }
    }
}

/// Runs the body of an ABI function; panics must not cross the boundary.
fn guard(body: impl FnOnce() -> Result<(), Status>) -> Status {
    match catch_unwind(AssertUnwindSafe(body)) {
        Ok(Ok(())) => OK,
        Ok(Err(status)) => status,
        Err(_) => E_INTERNAL,
    }
}

/// Like [`guard`], and keeps the message in the environment.
unsafe fn guard_handle(
    env: *mut Env,
    body: impl FnOnce(&mut Env) -> Result<(), Failure>,
) -> Status {
    guard(|| {
        // SAFETY: the caller passes null or a live handle that no other
        // thread is using.
        let env = unsafe { env.as_mut() }.ok_or(E_ARGUMENT)?;
        env.diagnostics.clear();
        body(env).map_err(|failure| {
            env.diagnostics.extend(failure.message.map(|text| printable_lines(&text)));
            failure.status
        })
    })
}

unsafe fn guard_env(
    env: *mut Env,
    body: impl FnOnce(&mut Environment) -> Result<(), Failure>,
) -> Status {
    // SAFETY: the caller passes null or a live handle.
    unsafe { guard_handle(env, |env| body(&mut env.environment)) }
}

/// Initialises an out-parameter.
unsafe fn out<'a, T>(place: *mut T, initial: T) -> Result<&'a mut T, Status> {
    if place.is_null() {
        return Err(E_ARGUMENT);
    }
    // SAFETY: not null, so the caller guarantees that it is valid for writes.
    // `write` does not read or drop what was there before.
    unsafe {
        place.write(initial);
        Ok(&mut *place)
    }
}

unsafe fn slice<'a, T>(ptr: *const T, len: usize) -> Result<&'a [T], Status> {
    if len == 0 {
        return Ok(&[]);
    }
    let fits = len.checked_mul(size_of::<T>()).is_some_and(|bytes| isize::try_from(bytes).is_ok());
    if ptr.is_null() || !ptr.is_aligned() || !fits {
        return Err(E_ARGUMENT);
    }
    // SAFETY: not null, aligned and of valid size, so the caller guarantees
    // that `len` elements can be read for the duration of the call.
    Ok(unsafe { std::slice::from_raw_parts(ptr, len) })
}

unsafe fn text<'a>(string: Str) -> Result<&'a str, Status> {
    // SAFETY: as for `slice`.
    let bytes = unsafe { slice(string.ptr, string.len) }?;
    std::str::from_utf8(bytes).map_err(|_| E_ARGUMENT)
}

/// Reads a versioned option struct, or `None` for null. Its first version had
/// `first_size` bytes; what the caller's version lacks is read as zero.
///
/// `T` must be plain data for which any bytes are valid, without padding.
unsafe fn options<T: Copy>(ptr: *const T, first_size: usize) -> Result<Option<T>, Status> {
    if ptr.is_null() {
        return Ok(None);
    }
    if !ptr.is_aligned() {
        return Err(E_ARGUMENT);
    }
    // SAFETY: not null and aligned; every option struct starts with a `u32`
    // that holds its size.
    let size = unsafe { ptr.cast::<u32>().read() } as usize;
    if !(first_size..=MAX_STRUCT_SIZE).contains(&size) {
        return Err(E_ARGUMENT);
    }
    // SAFETY: the caller guarantees `size` readable bytes.
    let bytes = unsafe { std::slice::from_raw_parts(ptr.cast::<u8>(), size) };
    let known = &bytes[..size.min(size_of::<T>())];
    if bytes[known.len()..].iter().any(|&byte| byte != 0) {
        return Err(E_ARGUMENT);
    }
    let mut value = std::mem::MaybeUninit::<T>::zeroed();
    // SAFETY: `known` is not longer than `T`, and both do not overlap. Every
    // byte of the result is initialised, and any bytes are valid.
    Ok(Some(unsafe {
        ptr::copy_nonoverlapping(known.as_ptr(), value.as_mut_ptr().cast(), known.len());
        value.assume_init()
    }))
}

fn ir_status(error: &IrError) -> Status {
    match error {
        IrError::Limit { .. } => E_LIMIT,
        IrError::DigestMismatch { .. } => E_DIGEST,
        IrError::UnsupportedVersion { .. } | IrError::UnknownSection { .. } => E_VERSION,
        IrError::MissingImport { .. }
        | IrError::ImportMismatch { .. }
        | IrError::DuplicateConstant { .. }
        | IrError::MixedTheories { .. } => E_LINK,
        _ => E_FORMAT,
    }
}

fn import_status(error: &ImportError) -> Status {
    match &error.kind {
        ImportErrorKind::Io(_) => E_IO,
        ImportErrorKind::LineTooLong => E_LIMIT,
        ImportErrorKind::UnsupportedFormat { .. } => E_VERSION,
        ImportErrorKind::UnknownProducer { .. } => E_THEORY,
        ImportErrorKind::Conflict { .. } => E_LINK,
        ImportErrorKind::Ir(error) => ir_status(error),
        _ => E_FORMAT,
    }
}

fn load_status(error: &LoadError) -> Status {
    match error.cause() {
        LoadError::Io(_) => E_IO,
        LoadError::Ir(error) => ir_status(error),
        LoadError::Import(error) => import_status(error),
        LoadError::ImportSource(error) => match &error.kind {
            SourceImport::Io(_) => E_IO,
            SourceImport::Ir(error) => ir_status(error),
            SourceImport::UnsupportedFormat { .. } => E_VERSION,
            SourceImport::UnknownProducer(_) => E_THEORY,
            SourceImport::Format(_) => E_FORMAT,
        },
        LoadError::Nothing => E_FORMAT,
        LoadError::TooLarge(_) => E_LIMIT,
        _ => E_INTERNAL,
    }
}

impl From<LoadError> for Failure {
    fn from(error: LoadError) -> Self {
        Self::new(load_status(&error), error)
    }
}

impl From<EnvError> for Failure {
    fn from(error: EnvError) -> Self {
        let status = match &error {
            EnvError::NothingLoaded => E_STATE,
            EnvError::Load(error) => load_status(error),
            EnvError::Emit(EmitError::Io(_)) => E_IO,
            EnvError::Emit(EmitError::TooLarge) => E_LIMIT,
            EnvError::Emit(_) => E_THEORY,
            EnvError::Source(SourceError::Limit(_)) => E_LIMIT,
            EnvError::Source(SourceError::Unsupported(_)) => E_UNSUPPORTED,
            _ => E_INTERNAL,
        };
        Self::new(status, error)
    }
}

impl From<TermError> for Failure {
    fn from(error: TermError) -> Self {
        let status = match error {
            TermError::Environment(error) => return error.into(),
            TermError::NotAccepted => E_STATE,
            TermError::Unqualified { outcome, .. } => outcome_status(outcome),
            TermError::UnknownConstant { .. } => E_LINK,
            TermError::Axiom { .. } => E_REFUSED,
            TermError::Wrong(_) => E_REJECTED,
            TermError::Unfinished(_) => E_INCONCLUSIVE,
            _ => E_INTERNAL,
        };
        Self::new(status, error)
    }
}

fn outcome_status(outcome: Outcome) -> Status {
    match outcome {
        Outcome::Accepted => OK,
        Outcome::Rejected => E_REJECTED,
        Outcome::Refused => E_REFUSED,
        Outcome::Unsupported => E_UNSUPPORTED,
        Outcome::Revoked => E_REVOKED,
        Outcome::Disagreement => E_DISAGREEMENT,
        Outcome::Inconclusive => E_INCONCLUSIVE,
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn llvtp_abi_version_v1(major: *mut u32, minor: *mut u32) -> Status {
    guard(|| {
        // SAFETY: the caller passes null or valid out-parameters.
        let (major, minor) = unsafe { (out(major, 0)?, out(minor, 0)?) };
        (*major, *minor) = ABI_VERSION;
        Ok(())
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn llvtp_status_string_v1(status: Status, result: *mut Str) -> Status {
    guard(|| {
        // SAFETY: the caller passes null or a valid out-parameter.
        let result = unsafe { out(result, Str::EMPTY) }?;
        let known = STATUSES.iter().find(|(_, value)| *value == status);
        *result = Str::of(known.ok_or(E_ARGUMENT)?.0);
        Ok(())
    })
}

fn backend_caps(theory: &str, backend: &str) -> Result<u64, Status> {
    let known = llvtp_kernel::checkers(theory);
    if known.is_empty() {
        return Err(E_THEORY);
    }
    if !known.contains(&backend) {
        return Err(E_UNAVAILABLE);
    }
    let Capabilities { reports_count, enforces_axioms, explains_rejection } =
        llvtp_kernel::capabilities(backend).ok_or(E_UNAVAILABLE)?;
    Ok(u64::from(reports_count)
        | u64::from(enforces_axioms) << 1
        | u64::from(explains_rejection) << 2)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn llvtp_backend_caps_v1(backend: Str, result: *mut u64) -> Status {
    // SAFETY: as for the theory-specific function, with a static theory name.
    unsafe { llvtp_theory_backend_caps_v1(Str::of("lean4"), backend, result) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn llvtp_theory_backend_caps_v1(
    theory: Str,
    backend: Str,
    result: *mut u64,
) -> Status {
    guard(|| {
        // SAFETY: the caller passes null or valid pointers.
        let (result, theory, backend) = unsafe { (out(result, 0)?, text(theory)?, text(backend)?) };
        *result = backend_caps(theory, backend)?;
        Ok(())
    })
}

fn create(
    profile: Option<(Manifest, Option<PathBuf>)>,
    opts: Option<EnvOptions>,
) -> Result<*mut Env, Status> {
    let mut load = LoadOptions::default();
    let limits = &mut load.limits;
    if let Some(opts) = opts {
        if opts.reserved != 0 {
            return Err(E_ARGUMENT);
        }
        if opts.max_container_bytes != 0 {
            limits.container_bytes = opts.max_container_bytes;
        }
        if opts.max_terms != 0 {
            limits.exprs = opts.max_terms.try_into().map_err(|_| E_ARGUMENT)?;
        }
        if opts.max_memory != 0 {
            limits.memory = opts.max_memory;
        }
    }
    let require_theory = profile.is_some();
    let (manifest, rocq_exporter) = profile.unwrap_or_else(|| (Manifest::lean4(), None));
    let environment = Environment::new(manifest, load);
    Ok(Box::into_raw(Box::new(Env {
        environment,
        require_theory,
        rocq_exporter,
        diagnostics: Vec::new(),
    })))
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn llvtp_env_create_v1(
    opts: *const EnvOptions,
    result: *mut *mut Env,
) -> Status {
    guard(|| {
        // SAFETY: the caller passes null or valid pointers.
        let (result, opts) =
            unsafe { (out(result, ptr::null_mut())?, options(opts, EnvOptions::FIRST_SIZE)?) };
        *result = create(None, opts)?;
        Ok(())
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn llvtp_env_create_for_theory_v1(
    profile: *const TheoryOptions,
    opts: *const EnvOptions,
    result: *mut *mut Env,
) -> Status {
    guard(|| {
        // SAFETY: the caller passes null or valid pointers.
        let (result, profile, opts) = unsafe {
            (
                out(result, ptr::null_mut())?,
                options(profile, TheoryOptions::FIRST_SIZE)?,
                options(opts, EnvOptions::FIRST_SIZE)?,
            )
        };
        let profile = profile.ok_or(E_ARGUMENT)?;
        if profile.reserved != 0 {
            return Err(E_ARGUMENT);
        }
        // SAFETY: the strings are borrowed for the duration of this call.
        let (theory, exporter) = unsafe { (text(profile.theory)?, text(profile.rocq_exporter)?) };
        let manifest = Manifest::builtin(theory).ok_or(E_THEORY)?;
        let exporter = match exporter {
            "" => None,
            dir if theory == rocq::THEORY && !dir.contains('\0') => {
                Some(std::path::absolute(dir).map_err(|_| E_IO)?)
            }
            _ => return Err(E_ARGUMENT),
        };
        *result = create(Some((manifest, exporter)), opts)?;
        Ok(())
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn llvtp_env_free_v1(env: *mut Env) -> Status {
    guard(|| {
        if !env.is_null() {
            // SAFETY: the handle came from an environment constructor and is given
            // up by the caller.
            drop(unsafe { Box::from_raw(env) });
        }
        Ok(())
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn llvtp_env_import_v1(
    env: *mut Env,
    format: u32,
    data: *const u8,
    len: usize,
) -> Status {
    let import = |env: &mut Env| {
        // SAFETY: the caller passes null or `len` readable bytes.
        let data = unsafe { slice(data, len) }?;
        import_from(env, format, data)
    };
    // SAFETY: the caller passes null or a live handle.
    unsafe { guard_handle(env, import) }
}

fn import_from(env: &mut Env, format: u32, input: impl std::io::BufRead) -> Result<(), Failure> {
    let environment = &mut env.environment;
    match (format, environment.manifest().theory.as_str()) {
        (FORMAT_CONTAINER, _) if env.require_theory => {
            environment.load_containers_for_theory(input)?
        }
        (FORMAT_CONTAINER, _) => environment.load_containers(input)?,
        (FORMAT_LEAN4_EXPORT, "lean4") => environment.load_lean_export(input)?,
        (FORMAT_ROCQ_EXPORT, rocq::THEORY) | (FORMAT_AGDA_EXPORT, agda::THEORY) => {
            environment.load_prover_export(input)?;
        }
        _ => return Err(unknown_format(format)),
    }
    Ok(())
}

fn unknown_format(format: u32) -> Failure {
    Failure::new(E_ARGUMENT, format!("format {format} is not valid for this operation and theory"))
}

fn io_failure(path: &str) -> impl Fn(std::io::Error) -> Failure {
    move |error| Failure::new(E_IO, format!("{path}: {error}"))
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn llvtp_env_import_file_v1(env: *mut Env, format: u32, path: Str) -> Status {
    let import = |env: &mut Env| {
        // SAFETY: the caller passes a valid string.
        let path = unsafe { text(path) }?;
        let file = File::open(path).map_err(io_failure(path))?;
        import_from(env, format, BufReader::with_capacity(1 << 20, file))
    };
    // SAFETY: the caller passes null or a live handle.
    unsafe { guard_handle(env, import) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn llvtp_env_diag_count_v1(env: *const Env, result: *mut usize) -> Status {
    guard(|| {
        // SAFETY: the caller passes null or valid pointers.
        let (result, env) = unsafe { (out(result, 0)?, env.as_ref().ok_or(E_ARGUMENT)?) };
        *result = env.diagnostics.len();
        Ok(())
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn llvtp_env_diag_get_v1(
    env: *const Env,
    index: usize,
    result: *mut Str,
) -> Status {
    guard(|| {
        // SAFETY: the caller passes null or valid pointers.
        let (result, env) = unsafe { (out(result, Str::EMPTY)?, env.as_ref().ok_or(E_ARGUMENT)?) };
        *result = Str::of(env.diagnostics.get(index).ok_or(E_ARGUMENT)?);
        Ok(())
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn llvtp_export_v1(env: *mut Env, format: u32, result: *mut Buf) -> Status {
    // SAFETY: the caller passes null or a valid out-parameter.
    let result = match unsafe { out(result, Buf::EMPTY) } {
        Ok(result) => result,
        Err(status) => return status,
    };
    let export = |environment: &mut Environment| {
        let mut bytes = Vec::new();
        export_to(environment, format, &mut bytes)?;
        *result = Buf::of(bytes);
        Ok(())
    };
    // SAFETY: the caller passes null or a live handle.
    unsafe { guard_env(env, export) }
}

fn export_to(environment: &Environment, format: u32, out: &mut impl Write) -> Result<(), Failure> {
    match (format, environment.manifest().theory.as_str()) {
        (FORMAT_CONTAINER, _) => environment.write_containers(out)?,
        (FORMAT_LEAN4_EXPORT, "lean4") => environment.write_lean_export(out)?,
        (FORMAT_ROCQ_SOURCE, rocq::THEORY) | (FORMAT_AGDA_SOURCE, agda::THEORY) => {
            environment.write_prover_source(out)?;
        }
        _ => return Err(unknown_format(format)),
    }
    Ok(())
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn llvtp_export_file_v1(env: *mut Env, format: u32, path: Str) -> Status {
    let export = |environment: &mut Environment| {
        // SAFETY: the caller passes a valid string.
        let path = unsafe { text(path) }?;
        let mut file = Output::create(path).map_err(io_failure(path))?;
        export_to(environment, format, &mut file)?;
        file.finish().map_err(io_failure(path))
    };
    // SAFETY: the caller passes null or a live handle.
    unsafe { guard_env(env, export) }
}

unsafe fn check_options(
    environment: &Environment,
    opts: &CheckOptionsV1,
) -> Result<CheckOptions, Failure> {
    // SAFETY: the caller passes valid pointers with their lengths.
    let (axioms, required) = unsafe {
        (slice(opts.axioms, opts.axiom_count)?, slice(opts.required, opts.required_count)?)
    };
    let mut permitted = Vec::new();
    for axiom in axioms {
        // SAFETY: as above.
        let (name, digest) = unsafe { (text(axiom.name)?, text(axiom.digest)?) };
        let digest = match digest {
            "" => None,
            digest => Some(digest.parse().map_err(|error| Failure::new(E_ARGUMENT, error))?),
        };
        permitted.push(PermittedAxiom { name: name.to_owned(), digest });
    }
    if opts.flags & CHECK_NO_DEFAULT_AXIOMS == 0 {
        permitted.extend(environment.manifest().permitted_by_default());
    }
    let required = (required.iter())
        // SAFETY: as above.
        .map(|&name| unsafe { text(name) }.map(str::to_owned))
        .collect::<Result<_, Status>>()?;
    let mut options = CheckOptions {
        audit: AuditOptions { axioms: Some(permitted), required },
        allow_other_revision: opts.flags & CHECK_ALLOW_OTHER_REVISION != 0,
        ..CheckOptions::default()
    };
    if opts.timeout_ms != 0 {
        options.timeout = Duration::from_millis(opts.timeout_ms);
    }
    Ok(options)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn llvtp_check_v1(
    env: *mut Env,
    opts: *const CheckOptionsV1,
    result: *mut *mut CheckReport,
) -> Status {
    // SAFETY: the caller passes null or a valid out-parameter.
    let result = match unsafe { out(result, ptr::null_mut()) } {
        Ok(result) => result,
        Err(status) => return status,
    };
    let mut outcome = OK;
    let check = |env: &mut Env| {
        let environment = &env.environment;
        // SAFETY: the caller passes null or a valid struct.
        let opts = unsafe { options(opts, CheckOptionsV1::FIRST_SIZE) }?;
        let opts = opts.unwrap_or(CheckOptionsV1 {
            struct_size: 0,
            flags: 0,
            backends: ptr::null(),
            backend_count: 0,
            toolchain: Str::EMPTY,
            axioms: ptr::null(),
            axiom_count: 0,
            required: ptr::null(),
            required_count: 0,
            timeout_ms: 0,
        });
        if opts.flags & !(CHECK_NO_DEFAULT_AXIOMS | CHECK_ALLOW_OTHER_REVISION) != 0 {
            return Err(Failure::new(E_ARGUMENT, "unknown flags"));
        }
        // SAFETY: the caller passes valid pointers with their lengths.
        let (names, spec) =
            unsafe { (slice(opts.backends, opts.backend_count)?, text(opts.toolchain)?) };
        // SAFETY: as above.
        let options = unsafe { check_options(environment, &opts) }?;

        let available = llvtp_kernel::checkers(&environment.manifest().theory);
        let default = [Str::of(available.first().ok_or(E_THEORY)?)];
        let names = if names.is_empty() { &default[..] } else { names };
        // SAFETY: as above.
        let names = names.iter().map(|&name| unsafe { text(name) });
        let names = names.collect::<Result<Vec<_>, _>>()?;
        if let Some(other) = names.iter().find(|name| !available.contains(name)) {
            return Err(Failure::new(E_UNAVAILABLE, BackendError::Unknown((*other).to_owned())));
        }
        let backends = |meta: &Meta| -> Result<Backends<'_>, Failure> {
            let toolchain = Choice::new(Some(spec).filter(|spec| !spec.is_empty()), meta);
            llvtp_kernel::backends_with_exporter(names, toolchain, env.rocq_exporter.as_deref())
                .map_err(|error| Failure::new(E_UNAVAILABLE, error))
        };
        let report = environment.check_with(backends, &options)?;
        outcome = outcome_status(report.outcome);
        let certificate = report.certificate.as_ref().map(ToString::to_string);
        *result = Box::into_raw(Box::new(CheckReport { outcome, report, certificate }));
        Ok(())
    };
    // SAFETY: the caller passes null or a live handle.
    match unsafe { guard_handle(env, check) } {
        OK => outcome,
        status => status,
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn llvtp_certificate_validate_v1(env: *mut Env, certificate: Str) -> Status {
    let validate = |environment: &mut Environment| {
        // SAFETY: the caller passes a valid string for the duration of this call.
        let input = unsafe { text(certificate) }?;
        let certificate: Certificate =
            input.parse().map_err(|error| Failure::new(E_FORMAT, error))?;
        environment.validate(&certificate)?.map_err(|error| {
            let status = match &error {
                CertError::Malformed { .. } | CertError::NoCheckers => E_FORMAT,
                CertError::Mismatch { .. } => E_STATE,
                CertError::Revoked { .. } => E_REVOKED,
                CertError::UnknownChecker { .. } | CertError::NotEnough { .. } => E_UNSUPPORTED,
                CertError::Audit(_) => E_REFUSED,
                _ => E_INTERNAL,
            };
            Failure::new(status, error)
        })
    };
    // SAFETY: the caller passes null or a live handle.
    unsafe { guard_env(env, validate) }
}

/// What all questions about terms have in common.
struct Question<'a> {
    report: &'a Report,
    timeout: Duration,
    terms: Vec<ClosedTerm>,
}

/// Reads the arguments of a question. `terms` are its terms with what to call
/// them in messages.
unsafe fn question<'a>(
    environment: &Environment,
    report: *const CheckReport,
    opts: *const TermOptions,
    format: u32,
    terms: &[(&str, Str)],
) -> Result<Question<'a>, Failure> {
    // SAFETY: the caller passes null or a live handle, which is not changed.
    let report = unsafe { report.as_ref() }.ok_or(E_ARGUMENT)?;
    if environment.manifest().theory != "lean4" {
        return Err(Failure::new(E_UNSUPPORTED, "questions about terms require lean4"));
    }
    // SAFETY: the caller passes null or a valid struct.
    let opts = unsafe { options(opts, TermOptions::FIRST_SIZE) }?;
    let mut timeout = CheckOptions::default().timeout;
    if let Some(opts) = opts {
        if opts.flags != 0 {
            return Err(Failure::new(E_ARGUMENT, "unknown flags"));
        }
        if opts.timeout_ms != 0 {
            timeout = Duration::from_millis(opts.timeout_ms);
        }
    }
    match format {
        FORMAT_LEAN4_EXPORT => {}
        FORMAT_CONTAINER => {
            return Err(Failure::new(E_ARGUMENT, "containers do not hold single terms"));
        }
        _ => return Err(unknown_format(format)),
    }
    let mut read = Vec::with_capacity(terms.len());
    for &(name, term) in terms {
        // SAFETY: the caller passes valid pointers with their lengths.
        let bytes = unsafe { slice(term.ptr, term.len) }?;
        read.push(
            environment
                .read_term(bytes)
                .map_err(|error| Failure::new(import_status(&error), format!("{name}: {error}")))?,
        );
    }
    Ok(Question { report: &report.report, timeout, terms: read })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn llvtp_check_type_v1(
    env: *mut Env,
    report: *const CheckReport,
    opts: *const TermOptions,
    format: u32,
    term: Str,
    result: *mut Buf,
) -> Status {
    // SAFETY: the caller passes null or a valid out-parameter.
    let result = match unsafe { out(result, Buf::EMPTY) } {
        Ok(result) => result,
        Err(status) => return status,
    };
    let check = |environment: &mut Environment| {
        let terms = [("term", term)];
        // SAFETY: the caller passes null or valid pointers.
        let asked = unsafe { question(environment, report, opts, format, &terms) }?;
        let ty = environment.check_type(asked.report, &asked.terms[0], asked.timeout)?;
        let mut bytes = Vec::new();
        emit_term(&ty, &mut bytes).map_err(EnvError::Emit)?;
        *result = Buf::of(bytes);
        Ok(())
    };
    // SAFETY: the caller passes null or a live handle.
    unsafe { guard_env(env, check) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn llvtp_check_proof_v1(
    env: *mut Env,
    report: *const CheckReport,
    opts: *const TermOptions,
    format: u32,
    statement: Str,
    proof: Str,
) -> Status {
    let check = |environment: &mut Environment| {
        let terms = [("statement", statement), ("proof", proof)];
        // SAFETY: the caller passes null or valid pointers.
        let asked = unsafe { question(environment, report, opts, format, &terms) }?;
        let [statement, proof] = &asked.terms[..] else { return Err(E_INTERNAL.into()) };
        Ok(environment.check_proof(asked.report, statement, proof, asked.timeout)?)
    };
    // SAFETY: the caller passes null or a live handle.
    unsafe { guard_env(env, check) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn llvtp_check_defeq_v1(
    env: *mut Env,
    report: *const CheckReport,
    opts: *const TermOptions,
    format: u32,
    left: Str,
    right: Str,
) -> Status {
    let check = |environment: &mut Environment| {
        let terms = [("left term", left), ("right term", right)];
        // SAFETY: the caller passes null or valid pointers.
        let asked = unsafe { question(environment, report, opts, format, &terms) }?;
        let [left, right] = &asked.terms[..] else { return Err(E_INTERNAL.into()) };
        Ok(environment.check_defeq(asked.report, left, right, asked.timeout)?)
    };
    // SAFETY: the caller passes null or a live handle.
    unsafe { guard_env(env, check) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn llvtp_report_outcome_v1(
    report: *const CheckReport,
    result: *mut Status,
) -> Status {
    guard(|| {
        // SAFETY: the caller passes null or valid pointers. An unread result
        // must not look like acceptance.
        let (result, report) =
            unsafe { (out(result, E_INTERNAL)?, report.as_ref().ok_or(E_ARGUMENT)?) };
        *result = report.outcome;
        Ok(())
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn llvtp_report_module_v1(
    report: *const CheckReport,
    result: *mut [u8; 32],
) -> Status {
    guard(|| {
        // SAFETY: the caller passes null or valid pointers.
        let (result, report) =
            unsafe { (out(result, [0; 32])?, report.as_ref().ok_or(E_ARGUMENT)?) };
        *result = report.report.module.0;
        Ok(())
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn llvtp_report_diag_count_v1(
    report: *const CheckReport,
    result: *mut usize,
) -> Status {
    guard(|| {
        // SAFETY: the caller passes null or valid pointers.
        let (result, report) = unsafe { (out(result, 0)?, report.as_ref().ok_or(E_ARGUMENT)?) };
        *result = report.report.diagnostics.len();
        Ok(())
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn llvtp_report_diag_get_v1(
    report: *const CheckReport,
    index: usize,
    result: *mut Str,
) -> Status {
    guard(|| {
        // SAFETY: the caller passes null or valid pointers.
        let (result, report) =
            unsafe { (out(result, Str::EMPTY)?, report.as_ref().ok_or(E_ARGUMENT)?) };
        *result = Str::of(report.report.diagnostics.get(index).ok_or(E_ARGUMENT)?);
        Ok(())
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn llvtp_report_certificate_v1(
    report: *const CheckReport,
    result: *mut Str,
) -> Status {
    guard(|| {
        // SAFETY: the caller passes null or valid pointers.
        let (result, report) =
            unsafe { (out(result, Str::EMPTY)?, report.as_ref().ok_or(E_ARGUMENT)?) };
        *result = Str::of(report.certificate.as_deref().ok_or(E_STATE)?);
        Ok(())
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn llvtp_report_free_v1(report: *mut CheckReport) -> Status {
    guard(|| {
        if !report.is_null() {
            // SAFETY: the handle came from `llvtp_check_v1` and is given up by
            // the caller.
            drop(unsafe { Box::from_raw(report) });
        }
        Ok(())
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn llvtp_buf_free_v1(buf: *mut Buf) -> Status {
    guard(|| {
        // SAFETY: the caller passes null or a valid buffer.
        let Some(buf) = (unsafe { buf.as_mut() }) else { return Ok(()) };
        let Buf { ptr, len } = std::mem::replace(buf, Buf::EMPTY);
        if !ptr.is_null() {
            // SAFETY: a non-null buffer was leaked from a box of this length
            // by `llvtp_export_v1`.
            drop(unsafe { Box::from_raw(ptr::slice_from_raw_parts_mut(ptr, len)) });
        }
        Ok(())
    })
}
