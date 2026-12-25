/-
Substitution: a model of `crates/llvtp-lean4-checker/src/substitute.rs` and proofs
that `open` and `close` do what the rules of the theory need.

Terms are trees here. In the checker equal terms are stored once, and each walk
remembers what it did with a term, which changes the time but not the result.
-/
namespace Verification

/-- Terms. Leaves are what has no variables in it: sorts, constants, literals.
`Pi`, `Lam` and projections differ from the rest only in their `kind`. -/
inductive Term where
  | bound (index : Nat)
  | free (id : Nat)
  | leaf (id : Nat)
  | app (function argument : Term)
  | binder (kind : Nat) (type body : Term)
  | let_ (type value body : Term)
  | proj (kind : Nat) (value : Term)
  deriving DecidableEq, Repr, Inhabited

namespace Term

/-- One more than the largest loose variable, as `Facts` computes it. -/
def loose : Term → Nat
  | bound index => index + 1
  | free _ | leaf _ => 0
  | app f a => Max.max (loose f) (loose a)
  | binder _ t b => Max.max (loose t) (loose b - 1)
  | let_ t v b => Max.max (Max.max (loose t) (loose v)) (loose b - 1)
  | proj _ v => loose v

/-- `open_under`: replaces the variables of the outermost open binders. The last
value is for the innermost binder. -/
def openUnder (values : List Term) (depth : Nat) (term : Term) : Term :=
  if loose term ≤ depth then term
  else match term with
    | bound index =>
      let fromInside := index - depth
      if h : fromInside + 1 ≤ values.length then values[values.length - (fromInside + 1)]
      else bound (index - values.length)
    | free id => free id
    | leaf id => leaf id
    | app f a => app (openUnder values depth f) (openUnder values depth a)
    | binder k t b => binder k (openUnder values depth t) (openUnder values (depth + 1) b)
    | let_ t v b =>
      let_ (openUnder values depth t) (openUnder values depth v) (openUnder values (depth + 1) b)
    | proj k v => proj k (openUnder values depth v)

def hasFree : Term → Bool
  | free _ => true
  | bound _ | leaf _ => false
  | app f a => hasFree f || hasFree a
  | binder _ t b => hasFree t || hasFree b
  | let_ t v b => hasFree t || hasFree v || hasFree b
  | proj _ v => hasFree v

/-- The last position of an element. -/
def lastIndexOf (id : Nat) : List Nat → Option Nat
  | [] => none
  | a :: rest =>
    match lastIndexOf id rest with
    | some at_ => some (at_ + 1)
    | none => if a = id then some 0 else none

/-- `close_under`: the inverse, which binds free variables. -/
def closeUnder (variables : List Nat) (depth : Nat) (term : Term) : Term :=
  if hasFree term = false then term
  else match term with
    | free id =>
      match lastIndexOf id variables with
      | some at_ => bound (depth + (variables.length - 1 - at_))
      | none => free id
    | bound index => bound index
    | leaf id => leaf id
    | app f a => app (closeUnder variables depth f) (closeUnder variables depth a)
    | binder k t b => binder k (closeUnder variables depth t) (closeUnder variables (depth + 1) b)
    | let_ t v b =>
      let_ (closeUnder variables depth t) (closeUnder variables depth v)
        (closeUnder variables (depth + 1) b)
    | proj k v => proj k (closeUnder variables depth v)

/-! ## The specification

Substitution of one term for the variable of one binder, as in the rule for
applying a function: `(fun x => body) value` is `body` with `value` for variable 0. -/

/-- Replaces variable `depth` by a term without loose variables and lowers those
above, whose binder is one step nearer now. -/
def instantiate (value : Term) (depth : Nat) : Term → Term
  | bound index =>
    if index < depth then bound index
    else if index = depth then value
    else bound (index - 1)
  | free id => free id
  | leaf id => leaf id
  | app f a => app (instantiate value depth f) (instantiate value depth a)
  | binder k t b => binder k (instantiate value depth t) (instantiate value (depth + 1) b)
  | let_ t v b =>
    let_ (instantiate value depth t) (instantiate value depth v) (instantiate value (depth + 1) b)
  | proj k v => proj k (instantiate value depth v)

/-- Replaces free variables. -/
def replaceFree (by_ : Nat → Option Term) : Term → Term
  | free id => (by_ id).getD (free id)
  | bound index => bound index
  | leaf id => leaf id
  | app f a => app (replaceFree by_ f) (replaceFree by_ a)
  | binder k t b => binder k (replaceFree by_ t) (replaceFree by_ b)
  | let_ t v b => let_ (replaceFree by_ t) (replaceFree by_ v) (replaceFree by_ b)
  | proj k v => proj k (replaceFree by_ v)

/-! ## Opening -/

/-- A term without variables of outer binders is not changed. -/
theorem instantiate_of_loose_le {value depth term} (h : loose term ≤ depth) :
    instantiate value depth term = term := by
  induction term generalizing depth <;> simp only [loose] at h <;> simp only [instantiate]
  case bound => rw [ite_eq_left (by omega)]
  case app f a hf ha => rw [hf (by omega), ha (by omega)]
  case binder t b ht hb => rw [ht (by omega), hb (by omega)]
  case let_ t v b ht hv hb => rw [ht (by omega), hv (by omega), hb (by omega)]
  case proj v hv => rw [hv h]

/-! The early exit does not change the result, so opening goes through terms like
the specification does. -/

theorem openUnder_of_loose_le {values depth term} (h : loose term ≤ depth) :
    openUnder values depth term = term := by
  rw [openUnder.eq_def]; simp [h]

theorem openUnder_app (values depth f a) :
    openUnder values depth (app f a) = app (openUnder values depth f) (openUnder values depth a) := by
  by_cases h : loose (app f a) ≤ depth
  · rw [openUnder_of_loose_le h]
    simp only [loose] at h
    rw [openUnder_of_loose_le (by omega), openUnder_of_loose_le (by omega)]
  · rw [openUnder.eq_def]; simp [h]

theorem openUnder_binder (values depth k t b) :
    openUnder values depth (binder k t b) =
      binder k (openUnder values depth t) (openUnder values (depth + 1) b) := by
  by_cases h : loose (binder k t b) ≤ depth
  · rw [openUnder_of_loose_le h]
    simp only [loose] at h
    rw [openUnder_of_loose_le (by omega), openUnder_of_loose_le (by omega)]
  · rw [openUnder.eq_def]; simp [h]

theorem openUnder_let (values depth t v b) :
    openUnder values depth (let_ t v b) =
      let_ (openUnder values depth t) (openUnder values depth v)
        (openUnder values (depth + 1) b) := by
  by_cases h : loose (let_ t v b) ≤ depth
  · rw [openUnder_of_loose_le h]
    simp only [loose] at h
    rw [openUnder_of_loose_le (by omega), openUnder_of_loose_le (by omega),
      openUnder_of_loose_le (by omega)]
  · rw [openUnder.eq_def]; simp [h]

theorem openUnder_proj (values depth k v) :
    openUnder values depth (proj k v) = proj k (openUnder values depth v) := by
  by_cases h : loose (proj k v) ≤ depth
  · rw [openUnder_of_loose_le h]
    simp only [loose] at h
    rw [openUnder_of_loose_le h]
  · rw [openUnder.eq_def]; simp [h]

theorem openUnder_bound (values : List Term) (depth index : Nat) :
    openUnder values depth (bound index) =
      if index < depth then bound index
      else if h : index - depth + 1 ≤ values.length then
        values[values.length - (index - depth + 1)]
      else bound (index - values.length) := by
  rw [openUnder.eq_def]
  by_cases h : index < depth
  · simp [loose, h, Nat.succ_le_of_lt h]
  · have : ¬index + 1 ≤ depth := by omega
    simp [loose, h, this]

/-- Opening several binders at once is the same as opening one after the other,
beginning with the innermost, which has the last value. -/
theorem openUnder_concat (values : List Term) (value : Term) (depth : Nat) (term : Term)
    (closed : loose value = 0) :
    openUnder (values ++ [value]) depth term =
      openUnder values depth (instantiate value depth term) := by
  induction term generalizing depth with
  | free | leaf => rw [instantiate, openUnder_of_loose_le, openUnder_of_loose_le] <;> simp [loose]
  | app f a hf ha => rw [instantiate, openUnder_app, openUnder_app, hf, ha]
  | binder k t b ht hb => rw [instantiate, openUnder_binder, openUnder_binder, ht, hb]
  | let_ t v b ht hv hb => rw [instantiate, openUnder_let, openUnder_let, ht, hv, hb]
  | proj k v hv => rw [instantiate, openUnder_proj, openUnder_proj, hv]
  | bound index =>
    rw [instantiate]
    by_cases below : index < depth
    · rw [ite_eq_left below, openUnder_of_loose_le, openUnder_of_loose_le] <;> simp [loose] <;> omega
    · rw [ite_eq_right below]
      by_cases here : index = depth
      · rw [ite_eq_left here, openUnder_of_loose_le (term := value) (by omega), openUnder_bound]
        simp [here]
      · rw [ite_eq_right here, openUnder_bound, openUnder_bound]
        simp only [List.length_append, List.length_singleton]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        split <;> split <;> try omega
        · rw [List.getElem_append_left (by omega)]
          congr 1; omega
        · congr 1; omega

/-- Opening one binder is what the rules of the theory call substitution. -/
theorem openUnder_singleton (value : Term) (depth term) (closed : loose value = 0) :
    openUnder [value] depth term = instantiate value depth term := by
  have nil (depth term) : openUnder [] depth term = term := by
    induction term generalizing depth with
    | free | leaf => exact openUnder_of_loose_le (by simp [loose])
    | app f a hf ha => rw [openUnder_app, hf, ha]
    | binder k t b ht hb => rw [openUnder_binder, ht, hb]
    | let_ t v b ht hv hb => rw [openUnder_let, ht, hv, hb]
    | proj k v hv => rw [openUnder_proj, hv]
    | bound index => rw [openUnder_bound]; simp
  rw [← List.nil_append [value], openUnder_concat _ _ _ _ closed, nil]

/-- What opening leaves loose. -/
theorem loose_openUnder {values : List Term} {depth term} (all : ∀ x ∈ values, loose x = 0)
    (h : loose term ≤ depth + values.length) : loose (openUnder values depth term) ≤ depth := by
  induction term generalizing depth with
  | free | leaf => rw [openUnder_of_loose_le] <;> simp [loose]
  | app f a hf ha =>
    simp only [loose] at h
    have := hf (depth := depth) (by omega)
    have := ha (depth := depth) (by omega)
    rw [openUnder_app, loose]; omega
  | binder k t b ht hb =>
    simp only [loose] at h
    have := ht (depth := depth) (by omega)
    have := hb (depth := depth + 1) (by omega)
    rw [openUnder_binder, loose]; omega
  | let_ t v b ht hv hb =>
    simp only [loose] at h
    have := ht (depth := depth) (by omega)
    have := hv (depth := depth) (by omega)
    have := hb (depth := depth + 1) (by omega)
    rw [openUnder_let, loose]; omega
  | proj k v hv => rw [openUnder_proj, loose]; exact hv h
  | bound index =>
    simp only [loose] at h
    rw [openUnder_bound]
    split
    · simp only [loose]; omega
    · split
      · rw [all _ (List.getElem_mem _)]; omega
      · omega

/-! ## Closing -/

theorem closeUnder_of_not_hasFree {variables depth term} (h : hasFree term = false) :
    closeUnder variables depth term = term := by
  rw [closeUnder.eq_def]; simp [h]

theorem closeUnder_app (variables depth f a) :
    closeUnder variables depth (app f a) =
      app (closeUnder variables depth f) (closeUnder variables depth a) := by
  by_cases h : hasFree (app f a) = false
  · rw [closeUnder_of_not_hasFree h]
    simp only [hasFree, Bool.or_eq_false_iff] at h
    rw [closeUnder_of_not_hasFree h.1, closeUnder_of_not_hasFree h.2]
  · rw [closeUnder.eq_def]; simp [h]

theorem closeUnder_binder (variables depth k t b) :
    closeUnder variables depth (binder k t b) =
      binder k (closeUnder variables depth t) (closeUnder variables (depth + 1) b) := by
  by_cases h : hasFree (binder k t b) = false
  · rw [closeUnder_of_not_hasFree h]
    simp only [hasFree, Bool.or_eq_false_iff] at h
    rw [closeUnder_of_not_hasFree h.1, closeUnder_of_not_hasFree h.2]
  · rw [closeUnder.eq_def]; simp [h]

theorem closeUnder_let (variables depth t v b) :
    closeUnder variables depth (let_ t v b) =
      let_ (closeUnder variables depth t) (closeUnder variables depth v)
        (closeUnder variables (depth + 1) b) := by
  by_cases h : hasFree (let_ t v b) = false
  · rw [closeUnder_of_not_hasFree h]
    simp only [hasFree, Bool.or_eq_false_iff] at h
    rw [closeUnder_of_not_hasFree h.1.1, closeUnder_of_not_hasFree h.1.2,
      closeUnder_of_not_hasFree h.2]
  · rw [closeUnder.eq_def]; simp [h]

theorem closeUnder_proj (variables depth k v) :
    closeUnder variables depth (proj k v) = proj k (closeUnder variables depth v) := by
  by_cases h : hasFree (proj k v) = false
  · rw [closeUnder_of_not_hasFree h]
    simp only [hasFree] at h
    rw [closeUnder_of_not_hasFree h]
  · rw [closeUnder.eq_def]; simp [h]

theorem closeUnder_free (variables depth id) :
    closeUnder variables depth (free id) =
      match lastIndexOf id variables with
      | some at_ => bound (depth + (variables.length - 1 - at_))
      | none => free id := by
  rw [closeUnder.eq_def]; simp [hasFree]

theorem lastIndexOf_lt {id : Nat} {variables at_} (h : lastIndexOf id variables = some at_) :
    ∃ lt : at_ < variables.length, variables[at_] = id := by
  induction variables generalizing at_ with
  | nil => simp [lastIndexOf] at h
  | cons a rest ih =>
    rw [lastIndexOf] at h
    split at h
    · rename_i found
      obtain ⟨lt, same⟩ := ih found
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨by simp; omega, by simpa using same⟩
    · split at h <;> simp_all
      subst h; simp

/-- Closing over variables and then opening with values puts the values in place of
the variables. This is how the checker goes from a declaration's context back to a
type or a function, and on to a use of it. -/
theorem openUnder_closeUnder {values : List Term} {variables : List Nat} {depth term}
    (same : values.length = variables.length) (h : loose term ≤ depth) :
    openUnder values depth (closeUnder variables depth term) =
      replaceFree (fun id => (lastIndexOf id variables).bind (values[·]?)) term := by
  induction term generalizing depth with
  | bound index =>
    rw [closeUnder_of_not_hasFree rfl, openUnder_of_loose_le h, replaceFree]
  | leaf => rw [closeUnder_of_not_hasFree rfl, openUnder_of_loose_le (by simp [loose]), replaceFree]
  | app f a hf ha =>
    simp only [loose] at h
    rw [closeUnder_app, openUnder_app, hf (by omega), ha (by omega), replaceFree]
  | binder k t b ht hb =>
    simp only [loose] at h
    rw [closeUnder_binder, openUnder_binder, ht (by omega), hb (by omega), replaceFree]
  | let_ t v b ht hv hb =>
    simp only [loose] at h
    rw [closeUnder_let, openUnder_let, ht (by omega), hv (by omega), hb (by omega), replaceFree]
  | proj k v hv => rw [closeUnder_proj, openUnder_proj, hv h, replaceFree]
  | free id =>
    rw [closeUnder_free, replaceFree]
    split
    · rename_i at_ found
      obtain ⟨lt, _⟩ := lastIndexOf_lt found
      rw [openUnder_bound, found, Option.bind_some, ite_eq_right (by omega), dite_eq_left (by omega), List.getElem?_eq_getElem (by omega),
        Option.getD_some]
      congr 1; omega
    · rename_i none
      rw [none, openUnder_of_loose_le (by simp [loose])]; rfl

/-- In particular, opening with the same variables gives the term back. -/
theorem openUnder_closeUnder_self {variables : List Nat} {depth term} (h : loose term ≤ depth) :
    openUnder (variables.map free) depth (closeUnder variables depth term) = term := by
  rw [openUnder_closeUnder (by simp) h]
  clear h
  induction term <;> simp_all [replaceFree]
  rename_i id
  cases found : lastIndexOf id variables with
  | none => rfl
  | some at_ =>
    obtain ⟨lt, same⟩ := lastIndexOf_lt found
    simp [List.getElem?_eq_getElem lt, same]

def freeIn (id : Nat) : Term → Bool
  | free other => id = other
  | bound _ | leaf _ => false
  | app f a => freeIn id f || freeIn id a
  | binder _ t b => freeIn id t || freeIn id b
  | let_ t v b => freeIn id t || freeIn id v || freeIn id b
  | proj _ v => freeIn id v

theorem lastIndexOf_getElem {variables : List Nat} (distinct : variables.Nodup) {at_}
    (lt : at_ < variables.length) : lastIndexOf variables[at_] variables = some at_ := by
  induction variables generalizing at_ with
  | nil => simp at lt
  | cons a rest ih =>
    rw [List.nodup_cons] at distinct
    cases at_ with
    | succ at_ =>
      simp only [List.length_cons] at lt
      simp [lastIndexOf, ih distinct.2 (at_ := at_) (by omega)]
    | zero =>
      have : lastIndexOf a rest = none := by
        cases found : lastIndexOf a rest with
        | none => rfl
        | some at_ =>
          obtain ⟨lt, same⟩ := lastIndexOf_lt found
          exact absurd (same ▸ List.getElem_mem lt) distinct.1
      simp [lastIndexOf, this]

theorem lastIndexOf_eq_none {id : Nat} {variables} (h : id ∉ variables) :
    lastIndexOf id variables = none := by
  cases found : lastIndexOf id variables with
  | none => rfl
  | some at_ =>
    obtain ⟨lt, same⟩ := lastIndexOf_lt found
    exact absurd (same ▸ List.getElem_mem lt) h

/-- Opening with new variables and closing over them gives the term back. -/
theorem closeUnder_openUnder {variables : List Nat} {depth term} (distinct : variables.Nodup)
    (new : ∀ id ∈ variables, freeIn id term = false)
    (h : loose term ≤ depth + variables.length) :
    closeUnder variables depth (openUnder (variables.map free) depth term) = term := by
  induction term generalizing depth with
  | leaf => rw [openUnder_of_loose_le (by simp [loose]), closeUnder_of_not_hasFree rfl]
  | free id =>
    rw [openUnder_of_loose_le (by simp [loose]), closeUnder_free, lastIndexOf_eq_none]
    intro mem
    simpa [freeIn] using new id mem
  | app f a hf ha =>
    simp only [loose] at h
    simp only [freeIn, Bool.or_eq_false_iff] at new
    rw [openUnder_app, closeUnder_app, hf (fun id m => (new id m).1) (by omega),
      ha (fun id m => (new id m).2) (by omega)]
  | binder k t b ht hb =>
    simp only [loose] at h
    simp only [freeIn, Bool.or_eq_false_iff] at new
    rw [openUnder_binder, closeUnder_binder, ht (fun id m => (new id m).1) (by omega),
      hb (fun id m => (new id m).2) (by omega)]
  | let_ t v b ht hv hb =>
    simp only [loose] at h
    simp only [freeIn, Bool.or_eq_false_iff] at new
    rw [openUnder_let, closeUnder_let, ht (fun id m => (new id m).1.1) (by omega),
      hv (fun id m => (new id m).1.2) (by omega), hb (fun id m => (new id m).2) (by omega)]
  | proj k v hv => rw [openUnder_proj, closeUnder_proj, hv new h]
  | bound index =>
    simp only [loose] at h
    rw [openUnder_bound]
    simp only [List.length_map, List.getElem_map]
    split
    · rw [closeUnder_of_not_hasFree rfl]
    · rw [dite_eq_left (by omega), closeUnder_free, lastIndexOf_getElem distinct (by omega)]
      simp only [bound.injEq]
      omega

end Term
end Verification
