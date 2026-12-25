(* Writes what Rocq's kernel has of one compiled file, as docs/rocq-profile.md says.

   Whatever that document does not cover is an error here. In particular nothing is
   left out silently: a check that accepted the rest would mean less than it says. *)

open Names
open Constr
open Declarations

let refuse fmt = Printf.ksprintf (fun text -> CErrors.user_err Pp.(str text)) fmt

(* A name is a list of parts, outermost first. *)

let part id =
  let text = Id.to_string id in
  let plain = function
    | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' | '\'' -> true
    | _ -> false
  in
  if not (String.for_all plain text) then refuse "the name %S is not ASCII" text;
  text

let library_parts path = List.rev_map part (DirPath.repr path)

let global_parts kind user canonical =
  if not (KerName.equal user canonical) then refuse "%s is an alias" (KerName.to_string user);
  match KerName.modpath user with
  | ModPath.MPfile library -> library_parts library @ [ part (KerName.label user) ]
  | _ -> refuse "the %s %s is in a module" kind (KerName.to_string user)

let constant_parts c = global_parts "constant" (Constant.user c) (Constant.canonical c)
let inductive_parts mind = global_parts "inductive type" (MutInd.user mind) (MutInd.canonical mind)

let show = String.concat "."

let rec last = function
  | [] -> assert false
  | [ part ] -> ([], part)
  | part :: rest -> let before, part' = last rest in (part :: before, part')

(* Universes other than Set have a global name, which begins with the name of the
   declaration that introduced them. *)
let level_parts level =
  match Univ.Level.name level with
  | None -> refuse "the universe %s is not global" (Univ.Level.to_string level)
  | Some global ->
    let path =
      try Nametab.path_of_universe global with Not_found -> refuse "a universe has no name"
    in
    library_parts (Libnames.dirpath_of_path path)

type global = Constant of Constant.t | Inductive of MutInd.t

type state = {
  env : Environ.env;
  opaque_access : Global.indirect_accessor;
  out : Buffer.t;
  ids : (string * string, int) Hashtbl.t;  (* by kind of identifier and content *)
  counts : (string, int) Hashtbl.t;
  universes : (string list, Univ.Level.t list) Hashtbl.t;  (* of what was written *)
  recursive : (string list, unit) Hashtbl.t;  (* constants with a `fix`, also indirectly *)
  mutable pending : global list;  (* what is being written, to notice cycles *)
  mutable declarations : int;
}

let line state text = Buffer.add_string state.out text; Buffer.add_char state.out '\n'

(* Equal nodes are written only once. *)
let node state kind content =
  match Hashtbl.find_opt state.ids (kind, content) with
  | Some id -> id
  | None ->
    let id = Hashtbl.find state.counts kind in
    Hashtbl.replace state.counts kind (id + 1);
    Hashtbl.add state.ids (kind, content) id;
    line state (Printf.sprintf {|{"%s":%d,%s}|} kind id content);
    id

let name state parts =
  List.fold_left
    (fun pre part -> node state "in" (Printf.sprintf {|"str":{"pre":%d,"str":"%s"}|} pre part))
    0 parts

let level state level =
  if Univ.Level.is_set level then 0
  else node state "il" (Printf.sprintf {|"param":%d|} (name state (level_parts level)))

let ints ids = "[" ^ String.concat "," (List.map string_of_int ids) ^ "]"

(* The universe of all types in the given universe. *)
let sort state = function
  | Sorts.Prop -> 0
  | Sorts.Set -> node state "il" {|"succ":0|}
  | Sorts.Type universe ->
    (* Rocq's order depends on how it numbered the universes. *)
    let parts =
      List.sort compare
        (List.map
           (fun (l, n) -> ((if Univ.Level.is_set l then [] else level_parts l), n, l))
           (Univ.Universe.repr universe))
    in
    let rec raise id n =
      if n = 0 then id else raise (node state "il" (Printf.sprintf {|"succ":%d|} id)) (n - 1)
    in
    let maximum =
      match List.map (fun (_, n, l) -> raise (level state l) n) parts with
      | [] -> refuse "a universe is empty"
      | first :: rest ->
        List.fold_left
          (fun left right -> node state "il" (Printf.sprintf {|"max":[%d,%d]|} left right))
          first rest
    in
    node state "il" (Printf.sprintf {|"succ":%d|} maximum)
  | Sorts.SProp -> refuse "SProp is not supported"
  | Sorts.GSort _ | Sorts.VSort _ -> refuse "sort variables are not supported"

let relevant = function
  | Sorts.Relevant -> ()
  | Sorts.Irrelevant | Sorts.RelevanceVar _ -> refuse "SProp is not supported"

let no_instance instance =
  if not (UVars.Instance.is_empty instance) then
    refuse "universe polymorphism is not supported"

let single index = if index <> 0 then refuse "mutual inductive types are not supported"

let constructor_parts state mind index =
  let body = Environ.lookup_mind mind state.env in
  let library, _ = last (inductive_parts mind) in
  library @ [ part body.mind_packets.(0).mind_consnames.(index - 1) ]

(* All universes of a term in the order in which they occur, those of the constants
   in it included. *)
let rec levels state found term =
  let add found level =
    if Univ.Level.is_set level || List.exists (Univ.Level.equal level) found then found
    else level :: found
  in
  let of_global found parts =
    (* What is being declared itself is not there yet. *)
    List.fold_left add found (Option.default [] (Hashtbl.find_opt state.universes parts))
  in
  match kind term with
  | Sort (Sorts.Type universe) ->
    let sorted =
      List.sort compare
        (List.filter_map
           (fun (l, _) -> if Univ.Level.is_set l then None else Some (level_parts l, l))
           (Univ.Universe.repr universe))
    in
    List.fold_left (fun found (_, l) -> add found l) found sorted
  | Const (c, _) -> of_global found (constant_parts c)
  | Ind ((mind, _), _) | Construct (((mind, _), _), _) -> of_global found (inductive_parts mind)
  | Case ({ ci_ind = mind, _; _ }, _, _, _, _, _, _) ->
    Constr.fold (levels state) (of_global found (inductive_parts mind)) term
  | _ -> Constr.fold (levels state) found term

(* Whether a term has a `fix` or uses a constant that does. *)
let rec is_recursive state found term =
  found
  || (match kind term with
      | Fix _ -> true
      | Const (c, _) -> Hashtbl.mem state.recursive (constant_parts c)
      | _ -> false)
  || Constr.fold (is_recursive state) false term

let own_levels state parts terms =
  let found = List.rev (List.fold_left (levels state) [] terms) in
  let owner level = fst (last (level_parts level)) in
  (* Those of a section or of the command `Universe` belong to no declaration. *)
  List.iter
    (fun level ->
      let owner = owner level in
      if owner <> parts && not (Hashtbl.mem state.universes owner) then
        refuse "%s: the universe %s is not from a declaration" (show parts)
          (show (level_parts level)))
    found;
  (List.filter (fun level -> owner level = parts) found, found)

let rec term state t =
  let node content = node state "ie" content in
  match kind t with
  | Rel index -> node (Printf.sprintf {|"bvar":%d|} (index - 1))
  | Sort s -> let s = sort state s in node (Printf.sprintf {|"sort":%d|} s)
  | Prod (binder, ty, body) -> binding state "pi" binder ty body
  | Lambda (binder, ty, body) -> binding state "lam" binder ty body
  | App (head, arguments) -> apply state (term state head) arguments
  | Const (c, instance) ->
    no_instance instance;
    require state (Constant c);
    let parts = constant_parts c in
    reference state parts (Hashtbl.find state.universes parts)
  | Ind (ind, instance) -> no_instance instance; inductive state ind
  | Construct (((mind, index), number), instance) ->
    no_instance instance;
    single index;
    require state (Inductive mind);
    let universes = Hashtbl.find state.universes (inductive_parts mind) in
    reference state (constructor_parts state mind number) universes
  | Case (info, instance, params, ((names, result), relevance), invert, value, branches) ->
    no_instance instance;
    relevant relevance;
    (match invert with
     | NoInvert -> ()
     | CaseInvert _ -> refuse "SProp is not supported");
    if info.ci_cstr_ndecls <> info.ci_cstr_nargs then
      refuse "constructors with local definitions are not supported";
    let ty = inductive state info.ci_ind in
    let ty = apply state ty params in
    let scope (names, body) =
      Array.iter (fun binder -> relevant binder.Context.binder_relevance) names;
      let body = term state body in
      Printf.sprintf {|{"binders":%d,"body":%d}|} (Array.length names) body
    in
    let result = scope (names, result) in
    let value = term state value in
    let branches = String.concat "," (List.map scope (Array.to_list branches)) in
    node
      (Printf.sprintf {|"match":{"type":%d,"return":%s,"value":%d,"branches":[%s]}|} ty result
         value branches)
  | Cast _ -> refuse "casts are not supported"
  | LetIn _ -> refuse "local definitions are not supported"
  | Fix (([| argument |], 0), ([| binder |], [| ty |], [| body |])) ->
    relevant binder.Context.binder_relevance;
    (* Rocq 9.3.0 can accept wrong ones of these, see docs/rocq-profile.md. *)
    if List.exists (is_recursive state false) [ ty; body ] then
      refuse "a fixpoint that uses another one is not supported";
    let ty = term state ty in
    let body = term state body in
    node
      (Printf.sprintf {|"fix":{"type":%d,"body":{"binders":1,"body":%d},"struct":%d}|} ty body
         argument)
  | Fix _ -> refuse "mutual fixpoints are not supported"
  | CoFix _ -> refuse "cofixpoints are not supported"
  | Proj _ -> refuse "primitive projections are not supported"
  | Int _ | Float _ | String _ | Array _ -> refuse "primitive values are not supported"
  | Var _ -> refuse "section variables are not supported"
  | Meta _ | Evar _ -> refuse "the term is not complete"

and binding state kind binder ty body =
  relevant binder.Context.binder_relevance;
  let name =
    match binder.Context.binder_name with
    | Anonymous -> 0
    | Name id -> name state [ part id ]
  in
  let ty = term state ty in
  let body = term state body in
  node state "ie" (Printf.sprintf {|"%s":{"name":%d,"type":%d,"body":%d}|} kind name ty body)

and apply state head arguments =
  Array.fold_left
    (fun head argument ->
      let argument = term state argument in
      node state "ie" (Printf.sprintf {|"app":{"fn":%d,"arg":%d}|} head argument))
    head arguments

(* Kernel terms have no universes at such a reference, because they are global.
   Those of the declaration are written, which says the same. *)
and reference state parts universes =
  let name = name state parts in
  let universes = List.map (level state) universes in
  node state "ie" (Printf.sprintf {|"const":{"name":%d,"us":%s}|} name (ints universes))

and inductive state (mind, index) =
  single index;
  require state (Inductive mind);
  let parts = inductive_parts mind in
  reference state parts (Hashtbl.find state.universes parts)

(* Writes a declaration unless it is there already. *)
and require state global =
  let parts =
    match global with
    | Constant c -> constant_parts c
    | Inductive mind -> inductive_parts mind
  in
  if not (Hashtbl.mem state.universes parts) then begin
    if List.mem global state.pending then refuse "%s depends on itself" (show parts);
    state.pending <- global :: state.pending;
    (match global with
     | Constant c -> constant state parts (Environ.lookup_constant c state.env)
     | Inductive mind -> block state parts mind (Environ.lookup_mind mind state.env));
    state.pending <- List.tl state.pending;
    state.declarations <- state.declarations + 1
  end

and common parts flags hyps instance universes =
  let ok =
    flags.check_guarded && flags.check_positive && flags.check_universes
    && flags.check_eliminations && (not flags.impredicative_set) && not flags.allow_uip
  in
  if not ok then refuse "%s was made without the usual checks" (show parts);
  if hyps <> [] || not (UVars.Instance.is_empty instance) then
    refuse "%s depends on a section" (show parts);
  match universes with
  | Monomorphic -> ()
  | Polymorphic _ -> refuse "%s is universe polymorphic" (show parts)

(* What it mentions comes first, so that its universes are known. *)
and require_all state term =
  let rec go () term =
    (match kind term with
     | Const (c, _) -> require state (Constant c)
     | Ind ((mind, _), _) | Construct (((mind, _), _), _) | Case ({ ci_ind = mind, _; _ }, _, _, _, _, _, _)
       when not (List.mem (Inductive mind) state.pending) -> require state (Inductive mind)
     | _ -> ());
    Constr.fold go () term
  in
  go () term

and constant state parts body =
  common parts body.const_typing_flags body.const_hyps body.const_univ_hyps body.const_universes;
  relevant body.const_relevance;
  let is_opaque =
    match body.const_body with
    | Def _ -> false
    | OpaqueDef _ -> true
    | Undef _ -> refuse "%s is an axiom" (show parts)
    | Primitive _ -> refuse "%s is a primitive" (show parts)
    | Symbol _ -> refuse "%s is a symbol" (show parts)
  in
  let value =
    match Global.body_of_constant_body state.opaque_access body with
    | Some (value, (Opaqueproof.PrivateMonomorphic ()), _) -> value
    | _ -> refuse "the value of %s cannot be read" (show parts)
  in
  require_all state body.const_type;
  require_all state value;
  let own, found = own_levels state parts [ body.const_type; value ] in
  let original = value in
  let ty = term state body.const_type in
  let value = term state value in
  let constraints = constraints state found in
  let universes = List.map (fun level -> name state (level_parts level)) own in
  let name = name state parts in
  line state
    (Printf.sprintf
       {|{"def":{"name":%d,"universes":%s,"constraints":[%s],"type":%d,"value":%d,"opaque":%b}}|}
       name (ints universes) (String.concat "," constraints) ty value is_opaque);
  if List.exists (is_recursive state false) [ body.const_type; original ] then
    Hashtbl.add state.recursive parts ();
  Hashtbl.add state.universes parts own

(* How the universes and Set are related, whether or not the declaration needs all of
   it. This does not depend on the constraints from which Rocq knows it. *)
and constraints state found =
  let graph = Environ.universes state.env in
  let holds left relation right = UGraph.check_constraint graph (left, relation, right) in
  let found = Univ.Level.set :: found in
  List.concat_map
    (fun left ->
      List.filter_map
        (fun right ->
          let write relation =
            let left = level state left in
            let right = level state right in
            Some (Printf.sprintf {|[%d,"%s",%d]|} left relation right)
          in
          if Univ.Level.equal left right then None
          else if holds left Univ.UnivConstraint.Lt right then write "<"
          else if holds left Univ.UnivConstraint.Le right then write "<="
          else None)
        found)
    found

and block state parts mind body =
  common parts body.mind_typing_flags body.mind_hyps body.mind_univ_hyps body.mind_universes;
  let refuse_if condition what =
    if condition then refuse "%s: %s are not supported" (show parts) what
  in
  refuse_if (Array.length body.mind_packets <> 1) "mutual inductive types";
  let packet = body.mind_packets.(0) in
  let is_let = function Context.Rel.Declaration.LocalDef _ -> true | _ -> false in
  refuse_if (body.mind_finite <> Finite) "coinductive types and records";
  refuse_if (packet.mind_record <> NotRecord) "records";
  refuse_if (body.mind_variance <> None) "cumulative types";
  refuse_if (body.mind_private <> None) "private types";
  refuse_if (body.mind_nparams <> body.mind_nparams_rec) "parameters that change";
  refuse_if
    (List.exists is_let body.mind_params_ctxt
     || packet.mind_nrealargs <> packet.mind_nrealdecls
     || packet.mind_consnrealargs <> packet.mind_consnrealdecls)
    "local definitions";
  relevant packet.mind_relevance;
  let itself = Inductive mind in
  let rec mentions found term =
    found
    || (match kind term with Ind ((other, _), _) -> MutInd.CanOrd.equal mind other | _ -> false)
    || Constr.fold mentions false term
  in
  (* Plain data, for which there is nothing to believe about how it may be used. *)
  let is_plain types =
    body.mind_nparams = 0 && packet.mind_nrealargs = 0
    && (match kind packet.mind_user_arity with Sort Sorts.Set -> true | _ -> false)
    && List.for_all isInd types
  in
  Array.iteri
    (fun index (context, _) ->
      let fields = CList.firstn packet.mind_consnrealdecls.(index) context in
      let types = List.map Context.Rel.Declaration.get_type fields in
      refuse_if
        (List.exists (mentions false) types && not (is_plain types))
        "recursive types other than plain data")
    packet.mind_nf_lc;
  (* The kernel has variables for template universes. Their names are those of the
     default instance, which is what a use has that does not determine another. *)
  let template, constraints =
    match body.mind_template with
    | None -> (UVars.Instance.empty, 0)
    | Some { template_defaults; template_context; _ } ->
      let universes = UVars.UContext.constraints (UVars.AbstractContext.repr template_context) in
      (template_defaults, Univ.UnivConstraints.cardinal (snd universes))
  in
  refuse_if (constraints > 0) "universe constraints of inductive types";
  let named = Vars.subst_instance_constr template in
  let arity = named packet.mind_user_arity in
  let constructors = List.map named (Array.to_list packet.mind_user_lc) in
  let types = arity :: constructors in
  assert (List.mem itself state.pending);
  List.iter (require_all state) types;
  let own, _ = own_levels state parts types in
  (* With this, uses of the type have no constraints with its own universes. It has no
     place in the export, so it must not differ. *)
  let template = Array.to_list (snd (UVars.Instance.to_array template)) in
  let is_template level = List.exists (Univ.Level.equal level) template in
  refuse_if
    (not (List.for_all is_template own && List.length own = List.length template))
    "universes that are not template polymorphic";
  Hashtbl.add state.universes parts own;
  let ty = term state arity in
  let constructors =
    List.mapi
      (fun index ty ->
        let ty = term state ty in
        let name = name state (constructor_parts state mind (index + 1)) in
        Printf.sprintf {|{"name":%d,"type":%d,"fields":%d}|} name ty
          packet.mind_consnrealargs.(index))
      constructors
  in
  let universes = List.map (fun level -> name state (level_parts level)) own in
  let name = name state parts in
  line state
    (Printf.sprintf
       {|{"inductive":{"name":%d,"universes":%s,"type":%d,"params":%d,"indices":%d,"constructors":[%s]}}|}
       name (ints universes) ty body.mind_nparams packet.mind_nrealargs
       (String.concat "," constructors))

(* Rocq makes these for each inductive type. No proof here can use them, because SProp
   is not supported, but they would make every file with such a type an error. *)
let is_scheme_for_sprop constant =
  let of_type (_, schemes) =
    CString.Map.exists
      (fun kind scheme ->
        String.starts_with ~prefix:"sind" kind
        && Environ.QGlobRef.equal (Global.env ()) scheme (GlobRef.ConstRef constant))
      schemes
  in
  let rec has_sprop found term =
    found || (match kind term with Sort Sorts.SProp -> true | _ -> false)
    || Constr.fold has_sprop false term
  in
  List.exists of_type (GlobRef.Map_env.bindings (DeclareScheme.all_schemes ()))
  && has_sprop false (Global.lookup_constant constant).const_type

let export library file ~opaque_access =
  let path = Libnames.dirpath_of_string library in
  if not (Library.library_is_loaded path) then refuse "the library %s is not loaded" library;
  let env = Global.env () in
  if Environ.rewrite_rules_allowed env then refuse "rewrite rules are not supported";
  let state =
    { env; opaque_access; out = Buffer.create 65536; ids = Hashtbl.create 1000; counts = Hashtbl.create 3;
      universes = Hashtbl.create 100; recursive = Hashtbl.create 100; pending = [];
      declarations = 0 }
  in
  (* Number 0 is the empty name and the universe of Prop. *)
  List.iter (fun (kind, first) -> Hashtbl.add state.counts kind first)
    [ ("in", 1); ("il", 1); ("ie", 0) ];
  line state
    (Printf.sprintf
       {|{"meta":{"format":{"name":"rocq-export","version":"0.1"},"rocq":{"version":"%s","vo":%ld}}}|}
       Coq_config.version Coq_config.vo_version);
  let modpath = ModPath.MPfile path in
  let fields =
    match Mod_declarations.mod_type (Global.lookup_module modpath) with
    | NoFunctor fields -> fields
    | MoreFunctor _ -> refuse "functors are not supported"
  in
  List.iter
    (fun (label, field) ->
      match field with
      | SFBconst _ ->
        let constant = Constant.make2 modpath label in
        if is_scheme_for_sprop constant then
          Feedback.msg_notice
            Pp.(str (Constant.to_string constant ^ " is left out, because it is about SProp"))
        else require state (Constant constant)
      | SFBmind _ -> require state (Inductive (MutInd.make2 modpath label))
      | SFBrules _ -> refuse "rewrite rules are not supported"
      | SFBmodule _ | SFBmodtype _ -> refuse "modules in a file are not supported")
    fields;
  line state (Printf.sprintf {|{"end":{"declarations":%d}}|} state.declarations);
  (* Only now, so that there is no file if anything was refused. *)
  Out_channel.with_open_bin file (fun out -> Buffer.output_buffer out state.out)
