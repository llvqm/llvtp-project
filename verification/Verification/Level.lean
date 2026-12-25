/-
Universe levels: a model of `crates/llvtp-lean4-checker/src/level.rs` and proofs
that its answers are right.

The functions here do the same steps as the Rust functions of the same names.
What the model leaves out is said in docs/verification.md.
-/
namespace Verification

/-- Parameters are numbers here, as in the checker. -/
inductive Level where
  | zero
  | succ (below : Level)
  | max (left right : Level)
  | imax (left right : Level)
  | param (name : Nat)
  deriving DecidableEq, Repr, Inhabited

namespace Level

/-- What a level means: a number, once its parameters have values. This is the
specification that everything below is compared with. -/
def eval (v : Nat → Nat) : Level → Nat
  | zero => 0
  | succ l => eval v l + 1
  | max l r => Max.max (eval v l) (eval v r)
  | imax l r => if eval v r = 0 then 0 else Max.max (eval v l) (eval v r)
  | param n => v n

/-! ## The model -/

/-- Splits off all outer successors and counts them. -/
def offset : Level → Level × Nat
  | succ l => ((offset l).1, (offset l).2 + 1)
  | l => (l, 0)

/-- `succ_times` -/
def succTimes (l : Level) : Nat → Level
  | 0 => l
  | n + 1 => succ (succTimes l n)

def numeral (l : Level) : Option Nat :=
  if (offset l).1 = zero then some (offset l).2 else none

def contains : Level → Level → Bool
  | max l r, part => l = part || r = part
  | _, _ => false

/-- `max` -/
def mkMax (l r : Level) : Level :=
  match numeral l, numeral r with
  | some a, some b => if a ≥ b then l else r
  | _, _ =>
    if l = r || l = zero || contains r l then r
    else if r = zero || contains l r then l
    else if (offset l).1 = (offset r).1 then
      if (offset l).2 > (offset r).2 then l else r
    else max l r

/-- `is_never_zero` -/
def isNeverZero : Level → Bool
  | zero | param _ => false
  | succ _ => true
  | max l r => isNeverZero l || isNeverZero r
  | imax _ r => isNeverZero r

/-- `is_always_zero` -/
def isAlwaysZero : Level → Bool
  | zero => true
  | param _ | succ _ => false
  | max l r => isAlwaysZero l && isAlwaysZero r
  | imax _ r => isAlwaysZero r

/-- `imax` -/
def mkIMax (l r : Level) : Level :=
  if isNeverZero r then mkMax l r
  else if r = zero || numeral l = some 0 || numeral l = some 1 || l = r then r
  else imax l r

/-- `level_with`: replaces parameters. -/
def levelWith (by_ : Nat → Option Level) : Level → Level
  | zero => zero
  | param n => (by_ n).getD (param n)
  | succ l => succ (levelWith by_ l)
  | max l r =>
    let l' := levelWith by_ l
    let r' := levelWith by_ r
    if l' = l ∧ r' = r then max l r else mkMax l' r'
  | imax l r =>
    let l' := levelWith by_ l
    let r' := levelWith by_ r
    if l' = l ∧ r' = r then imax l r else mkIMax l' r'

def rank : Level → Nat
  | zero => 0
  | succ _ => 1
  | max .. => 2
  | imax .. => 3
  | param _ => 4

theorem sizeOf_offset (l : Level) : sizeOf (offset l).1 ≤ sizeOf l := by
  induction l <;> simp_all [offset] <;> omega

/-- `is_before`: the order in which `normal` puts the arguments of `max`. -/
def isBefore (l r : Level) : Bool :=
  if (offset l).1 = (offset r).1 then decide ((offset l).2 < (offset r).2)
  else
    match _hl : (offset l).1, (offset r).1 with
    | param a, param b => decide (a < b)
    | max a b, max c d => if a = c then isBefore b d else isBefore a c
    | imax a b, imax c d => if a = c then isBefore b d else isBefore a c
    | a, b => decide (rank a < rank b)
termination_by sizeOf l
decreasing_by all_goals (have := sizeOf_offset l; simp_all; omega)

/-- `max_arguments` -/
def maxArguments : Level → List Level
  | max l r => maxArguments l ++ maxArguments r
  | l => [l]

theorem sizeOf_maxArguments {l p : Level} (h : p ∈ maxArguments l) : sizeOf p ≤ sizeOf l := by
  induction l <;> simp_all [maxArguments]
  rcases h with h | h <;> simp_all <;> omega

/-- The comparison that `normal` sorts by. -/
def isBeforeOrSame (l r : Level) : Bool := l = r || isBefore l r

/-- Drops all numerals, or all but the last, which come first. -/
def dropNumerals (arguments : List Level) : List Level :=
  let numerals := arguments.takeWhile fun l => (numeral l).isSome
  let others := arguments.dropWhile fun l => (numeral l).isSome
  match numerals.getLast? with
  | none => arguments
  | some largest =>
    if others.any fun l => (offset l).2 ≥ (offset largest).2 then others else largest :: others

/-- Of neighbours with the same base, keeps the last. -/
def keepLargest : List Level → List Level
  | a :: b :: rest =>
    if (offset a).1 = (offset b).1 then keepLargest (b :: rest) else a :: keepLargest (b :: rest)
  | short => short

/-- Builds the result from the last argument to the first. -/
def combine (count : Nat) : List Level → Option Level
  | [] => none
  | l :: rest =>
    match combine count rest with
    | none => some (succTimes l count)
    | some result => some (mkMax (succTimes l count) result)

def normal (l : Level) : Level :=
  match _h : (offset l).1 with
  | zero | param _ | succ _ => l
  | imax a b => succTimes (mkIMax (normal a) (normal b)) (offset l).2
  | max a b =>
    let parts := maxArguments a ++ maxArguments b
    let arguments := parts.attach.flatMap fun ⟨part, _⟩ => maxArguments (normal part)
    let kept := keepLargest (dropNumerals (arguments.mergeSort isBeforeOrSame))
    (combine (offset l).2 kept).getD l
termination_by sizeOf l
decreasing_by
  all_goals have size := sizeOf_offset l; simp [_h] at size
  · omega
  · omega
  · rename_i mem
    rcases List.mem_append.1 mem with mem | mem <;> have := sizeOf_maxArguments mem <;> omega

/-- `same_level` -/
def same (l r : Level) : Bool := l = r || normal l = normal r

/-- `left && right`, where `right` is asked only if needed. -/
def both (left right : Option Bool) : Option Bool :=
  left.bind fun yes => if yes then right else some false

/-- `left || right`, where `right` is asked only if needed. -/
def either (left right : Option Bool) : Option Bool :=
  left.bind fun yes => if yes then some true else right

/-- The end of `is_at_least`, where only successors are left to compare. -/
def basesAtLeast (again : Level → Level → Option Bool) (l r : Level × Nat) : Option Bool :=
  if l.1 = r.1 || r.1 = zero then some (l.2 ≥ r.2)
  else if l.2 = r.2 && l.2 > 0 then again l.1 r.1
  else some false

/-- The body of `is_at_least` for normal forms. `again` is the recursive call. -/
def normalAtLeast (again : Level → Level → Option Bool) (l r : Level) : Option Bool :=
  if l = r || r = zero then some true
  else match r with
    | max a b => both (again l a) (again l b)
    | r =>
      let others := match l, r with
        | l, imax a b => both (again l a) (again l b)
        | imax _ b, r => again b r
        | l, r => basesAtLeast again (offset l) (offset r)
      match l with
      | max a b => either (again a r) (either (again b r) others)
      | _ => others

/-- `is_at_least`. The checker gives up after some number of steps, and so does
the model: `none` means that there is no answer. -/
def isAtLeast : Nat → Level → Level → Option Bool
  | 0, _, _ => none
  | fuel + 1, l, r => normalAtLeast (isAtLeast fuel) (normal l) (normal r)

/-! ## Building levels -/

theorem eval_offset (v l) : eval v l = eval v (offset l).1 + (offset l).2 := by
  induction l <;> simp_all [offset, eval] <;> omega

theorem offset_base (l : Level) : (offset (offset l).1) = ((offset l).1, 0) := by
  induction l <;> simp_all [offset]

theorem eval_succTimes (v l n) : eval v (succTimes l n) = eval v l + n := by
  induction n <;> simp_all [succTimes, eval] <;> omega

theorem eval_numeral {l n} (h : numeral l = some n) (v) : eval v l = n := by
  unfold numeral at h
  split at h <;> simp_all [eval_offset v l, eval]

theorem eval_contains {l part} (h : contains l part = true) (v) : eval v part ≤ eval v l := by
  unfold contains at h
  split at h <;> simp_all [eval]
  rcases h with h | h <;> subst h <;> omega

theorem eval_mkMax (v l r) : eval v (mkMax l r) = Max.max (eval v l) (eval v r) := by
  unfold mkMax
  split
  · rename_i a b ha hb
    have := eval_numeral ha v
    have := eval_numeral hb v
    split <;> simp_all <;> omega
  · split
    · rename_i h
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with (h | h) | h
      · simp [h]
      · simp [h, eval]
      · have := eval_contains h v
        omega
    · split
      · rename_i h
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h
        rcases h with h | h
        · simp [h, eval]
        · have := eval_contains h v
          omega
      · split
        · rename_i h
          have hl := eval_offset v l
          have hr := eval_offset v r
          rw [h] at hl
          split <;> omega
        · rfl

theorem isNeverZero_sound {l} (h : isNeverZero l = true) (v) : 0 < eval v l := by
  induction l with
  | zero | param => simp [isNeverZero] at h
  | succ => simp [eval]
  | max l r hl hr =>
    simp only [isNeverZero, Bool.or_eq_true] at h
    rcases h with h | h
    · have := hl h; simp [eval]; omega
    · have := hr h; simp [eval]; omega
  | imax l r _ hr =>
    have := hr h
    simp only [eval]
    split <;> simp <;> omega

theorem isAlwaysZero_sound {l} (h : isAlwaysZero l = true) (v) : eval v l = 0 := by
  induction l <;> simp_all [isAlwaysZero, eval]

theorem eval_mkIMax (v l r) :
    eval v (mkIMax l r) = if eval v r = 0 then 0 else Max.max (eval v l) (eval v r) := by
  unfold mkIMax
  split
  · rename_i h
    have := isNeverZero_sound h v
    rw [eval_mkMax, ite_eq_right (by omega)]
  · split
    · rename_i h
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with ((h | h) | h) | h
      · simp [h, eval]
      · simp [eval_numeral h v]
      · simp only [eval_numeral h v]; split <;> omega
      · subst h; simp
    · rfl

/-- Replacing parameters by levels is the same as giving them the values of
those levels. -/
theorem eval_levelWith (v by_ l) :
    eval v (levelWith by_ l) = eval (fun n => eval v ((by_ n).getD (param n))) l := by
  induction l with
  | zero | param => simp [levelWith, eval]
  | succ l h => simp [levelWith, eval, h]
  | max l r hl hr =>
    simp only [levelWith, eval, ← hl, ← hr]
    split
    · rename_i h; rw [h.1, h.2, eval]
    · exact eval_mkMax ..
  | imax l r hl hr =>
    simp only [levelWith, eval, ← hl, ← hr]
    split
    · rename_i h; rw [h.1, h.2, eval]
    · exact eval_mkIMax ..

/-! ## The order of arguments

`normal` relies on its sorted list in two places, so the order has to be total and
transitive. It is, because it is the lexicographic order of the following lists. -/

/-- The level read from the outside to the inside, with `count` successors. -/
def key (count : Nat) : Level → List Nat
  | zero => [0, count]
  | succ l => key (count + 1) l
  | max l r => 2 :: (key 0 l ++ key 0 r ++ [count])
  | imax l r => 3 :: (key 0 l ++ key 0 r ++ [count])
  | param n => [4, n, count]

theorem key_offset (l : Level) (n) : key n l = key (n + (offset l).2) (offset l).1 := by
  induction l generalizing n <;> simp_all [key, offset]
  congr 1; omega

/-- A key ends with the number of successors. -/
def keyStart : Level → List Nat
  | zero | succ _ => [0]
  | max l r => 2 :: (key 0 l ++ key 0 r)
  | imax l r => 3 :: (key 0 l ++ key 0 r)
  | param n => [4, n]

theorem key_eq (l : Level) : key 0 l = keyStart (offset l).1 ++ [(offset l).2] := by
  rw [key_offset]
  have := offset_base l
  generalize (offset l).1 = base at *
  cases base <;> simp_all [key, keyStart, offset]

theorem succTimes_offset (l : Level) : succTimes (offset l).1 (offset l).2 = l := by
  induction l <;> simp_all [offset, succTimes]

theorem append_lt_append {l s t : List Nat} : l ++ s < l ++ t ↔ s < t := by
  induction l <;> simp_all

/-- The order compares keys. The tails make the induction work: they say that no
key is the beginning of another one. -/
theorem key_lt_iff (l r : Level) (different : l ≠ r) (s t : List Nat) :
    key 0 l ++ s < key 0 r ++ t ↔ isBefore l r = true := by
  have size := sizeOf_offset l
  have baseL := offset_base l
  have baseR := offset_base r
  have sameL := succTimes_offset l
  have sameR := succTimes_offset r
  rw [key_eq l, key_eq r, isBefore]
  generalize offset l = x at *
  generalize offset r = y at *
  obtain ⟨a, countL⟩ := x
  obtain ⟨b, countR⟩ := y
  simp only at *
  split
  · subst b
    have : countL ≠ countR := fun h => different (by rw [← sameL, ← sameR, h])
    simp only [List.append_assoc, append_lt_append, List.singleton_append,
      List.cons_lt_cons_iff, decide_eq_true_eq]
    omega
  · rename_i different
    split
    · simp only [keyStart, List.cons_append, List.cons_lt_cons_iff, decide_eq_true_eq]
      simp_all
    · rename_i a₁ a₂ b₁ b₂
      simp only [keyStart, List.append_assoc, List.cons_append, List.cons_lt_cons_iff]
      simp only [Nat.lt_irrefl, false_or, true_and] at *
      split
      · subst b₁
        rw [append_lt_append]
        exact key_lt_iff a₂ b₂ (by simp_all) _ _
      · exact key_lt_iff a₁ b₁ (by assumption) _ _
    · rename_i a₁ a₂ b₁ b₂
      simp only [keyStart, List.append_assoc, List.cons_append, List.cons_lt_cons_iff]
      simp only [Nat.lt_irrefl, false_or, true_and] at *
      split
      · subst b₁
        rw [append_lt_append]
        exact key_lt_iff a₂ b₂ (by simp_all) _ _
      · exact key_lt_iff a₁ b₁ (by assumption) _ _
    · cases a <;> cases b <;>
        first
        | (simp_all [keyStart, rank, offset, List.cons_lt_cons_iff]; done)
        | (rename_i maxima _; exact (maxima _ _ _ _ rfl rfl).elim)
        | (rename_i _ imaxima; exact (imaxima _ _ _ _ rfl rfl).elim)
termination_by sizeOf l
decreasing_by
  all_goals
    simp only [Level.max.sizeOf_spec, Level.imax.sizeOf_spec] at size
    omega

theorem not_isBefore_self (l : Level) : isBefore l l = false := by
  rw [isBefore]; simp

theorem isBeforeOrSame_iff {l r : Level} : isBeforeOrSame l r = true ↔ key 0 l ≤ key 0 r := by
  have apart {l r : Level} (h : l ≠ r) : key 0 l < key 0 r ↔ isBefore l r = true := by
    simpa using key_lt_iff l r h [] []
  by_cases h : l = r
  · simp [isBeforeOrSame, h]
  · have keys : key 0 l ≠ key 0 r := by
      intro same
      have yes := (key_lt_iff l r h [0] [1]).1 (by rw [same, append_lt_append]; decide)
      have no := (key_lt_iff l r h [1] [0]).2 yes
      rw [same, append_lt_append] at no
      exact absurd no (by decide)
    simp only [isBeforeOrSame, h, decide_false, Bool.false_or, ← apart h]
    constructor
    · exact List.le_of_lt
    · intro le
      rcases List.le_iff_lt_or_eq.1 le with lt | eq
      · exact lt
      · exact absurd eq keys

theorem sorted (arguments : List Level) :
    (arguments.mergeSort isBeforeOrSame).Pairwise fun l r => isBeforeOrSame l r = true := by
  apply List.pairwise_mergeSort
  · intro a b c ab bc
    rw [isBeforeOrSame_iff] at *
    exact List.le_trans ab bc
  · intro a b
    rw [Bool.or_eq_true, isBeforeOrSame_iff, isBeforeOrSame_iff]
    exact List.le_total ..

/-- What `normal` needs to know about the order. -/
theorem count_le {l r : Level} (h : isBeforeOrSame l r = true) (same : (offset l).1 = (offset r).1) :
    (offset l).2 ≤ (offset r).2 := by
  rw [isBeforeOrSame, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · rw [h]; exact Nat.le_refl _
  · rw [isBefore, ite_eq_left same, decide_eq_true_eq] at h
    omega

/-! ## Normal forms -/

/-- The largest value in a list. -/
def largest (v : Nat → Nat) (l : List Level) : Nat := l.foldr (fun l m => Max.max (eval v l) m) 0

@[simp] theorem largest_nil (v) : largest v [] = 0 := rfl

@[simp] theorem largest_cons (v l t) : largest v (l :: t) = Max.max (eval v l) (largest v t) := rfl

@[simp] theorem largest_append (v s t) :
    largest v (s ++ t) = Max.max (largest v s) (largest v t) := by
  induction s <;> simp_all <;> omega

theorem largest_perm {s t : List Level} (h : s.Perm t) (v) : largest v s = largest v t := by
  induction h <;> simp_all <;> omega

theorem largest_maxArguments (v l) : largest v (maxArguments l) = eval v l := by
  induction l <;> simp_all [maxArguments, eval]

theorem maxArguments_ne_nil (l) : maxArguments l ≠ [] := by
  induction l <;> simp_all [maxArguments]

theorem largest_flatMap (v) (level : α → Level) (f : α → List Level) (l : List α)
    (h : ∀ x ∈ l, largest v (f x) = eval v (level x)) :
    largest v (l.flatMap f) = largest v (l.map level) := by
  induction l <;> simp_all

theorem largest_keepLargest (v) (l : List Level)
    (order : l.Pairwise fun l r => isBeforeOrSame l r = true) :
    largest v (keepLargest l) = largest v l := by
  fun_induction keepLargest l with
  | case1 a b rest same h =>
    have ab := count_le (List.rel_of_pairwise_cons order (by simp)) same
    have a' := eval_offset v a
    have b' := eval_offset v b
    rw [h order.tail]
    simp only [largest_cons, same] at *
    omega
  | case2 a b rest _ h => rw [largest_cons, h order.tail]; rfl
  | case3 => rfl

theorem keepLargest_ne_nil {l : List Level} (h : l ≠ []) : keepLargest l ≠ [] := by
  fun_induction keepLargest l <;> simp_all

theorem eval_combine {count l result} (h : combine count l = some result) (v) :
    eval v result = largest v l + count := by
  induction l generalizing result with
  | nil => simp [combine] at h
  | cons a rest ih =>
    simp only [combine] at h
    split at h
    · rename_i none
      cases rest with
      | nil => cases h; simp [eval_succTimes]
      | cons => simp only [combine] at none; split at none <;> simp at none
    · rename_i r some
      simp only [Option.some.injEq] at h
      rw [← h, eval_mkMax, eval_succTimes, ih some, largest_cons]
      omega

theorem combine_isSome {count} {l : List Level} (h : l ≠ []) : (combine count l).isSome := by
  cases l
  · simp at h
  · simp only [combine]; split <;> rfl

theorem largest_takeWhile_dropWhile (v p) (l : List Level) :
    largest v l = Max.max (largest v (l.takeWhile p)) (largest v (l.dropWhile p)) := by
  rw [← largest_append, List.takeWhile_append_dropWhile]

theorem eval_le_largest {v l} {list : List Level} (h : l ∈ list) : eval v l ≤ largest v list := by
  induction list <;> simp_all
  rcases h with h | h <;> simp_all <;> omega

theorem base_of_numeral {l : Level} (h : (numeral l).isSome = true) : (offset l).1 = zero := by
  unfold numeral at h
  split at h <;> simp_all

theorem largest_numerals (v) {l : List Level} {last}
    (order : l.Pairwise fun l r => isBeforeOrSame l r = true)
    (all : ∀ x ∈ l, (numeral x).isSome = true) (h : l.getLast? = some last) :
    largest v l = eval v last := by
  induction l with
  | nil => simp at h
  | cons a rest ih =>
    cases rest with
    | nil => simp_all
    | cons b rest =>
      rw [List.getLast?_cons_cons] at h
      rw [largest_cons, ih order.tail (fun x mem => all x (List.mem_cons_of_mem _ mem)) h]
      have mem : last ∈ b :: rest := List.mem_of_getLast? h
      have baseA := base_of_numeral (all a (by simp))
      have baseLast := base_of_numeral (all last (List.mem_cons_of_mem _ mem))
      have := count_le (List.rel_of_pairwise_cons order mem) (by rw [baseA, baseLast])
      have a' := eval_offset v a
      have b' := eval_offset v last
      simp only [baseA, baseLast, eval] at a' b'
      omega

theorem largest_dropNumerals (v) (l : List Level)
    (order : l.Pairwise fun l r => isBeforeOrSame l r = true) :
    largest v (dropNumerals l) = largest v l := by
  unfold dropNumerals
  dsimp only
  split
  · rfl
  · rename_i last found
    -- The last numeral is the largest one.
    have all : ∀ x ∈ l.takeWhile fun l => (numeral l).isSome, (numeral x).isSome = true :=
      fun x mem => List.all_eq_true.1 List.all_takeWhile x mem
    have numerals : largest v (l.takeWhile fun l => (numeral l).isSome) = eval v last :=
      largest_numerals v (order.sublist (List.takeWhile_sublist _)) all found
    rw [largest_takeWhile_dropWhile v (fun l => (numeral l).isSome) l, numerals]
    split
    · rename_i covered
      rw [List.any_eq_true] at covered
      obtain ⟨other, mem, le⟩ := covered
      have := eval_le_largest (v := v) mem
      have := eval_offset v other
      have := eval_offset v last
      rw [base_of_numeral (all last (List.mem_of_getLast? found))] at this
      simp only [decide_eq_true_eq, eval] at *
      omega
    · rfl

theorem order_dropNumerals {l : List Level}
    (order : l.Pairwise fun l r => isBeforeOrSame l r = true) :
    (dropNumerals l).Pairwise fun l r => isBeforeOrSame l r = true := by
  have others := order.sublist (List.dropWhile_sublist fun l => (numeral l).isSome)
  unfold dropNumerals
  dsimp only
  split
  · exact order
  · rename_i last found
    split
    · exact others
    · rw [← List.takeWhile_append_dropWhile (p := fun l => (numeral l).isSome) (l := l),
        List.pairwise_append] at order
      exact List.pairwise_cons.2 ⟨order.2.2 _ (List.mem_of_getLast? found), others⟩

theorem dropNumerals_ne_nil {l : List Level} (h : l ≠ []) : dropNumerals l ≠ [] := by
  unfold dropNumerals
  dsimp only
  split
  · exact h
  · split
    · rename_i covered
      intro empty
      simp [empty] at covered
    · simp

/-- Normal forms have the same value. -/
theorem eval_normal (v l) : eval v (normal l) = eval v l := by
  fun_induction normal l with
  | case1 => rfl
  | case2 => rfl
  | case3 => rfl
  | case4 l a b h ha hb => rw [eval_succTimes, eval_mkIMax, ha, hb, eval_offset v l, h, eval]
  | case5 l a b h parts arguments kept ih =>
    have partsNe : parts ≠ [] := by simp [parts, maxArguments_ne_nil]
    have argumentsNe : arguments ≠ [] := by
      obtain ⟨part, mem⟩ := List.exists_mem_of_ne_nil _ partsNe
      obtain ⟨argument, mem'⟩ := List.exists_mem_of_ne_nil _ (maxArguments_ne_nil (normal part))
      exact List.ne_nil_of_mem
        (List.mem_flatMap.2 ⟨⟨part, mem⟩, List.mem_attach _ _, mem'⟩)
    have sortedNe : arguments.mergeSort isBeforeOrSame ≠ [] := by
      intro empty
      have := (List.mergeSort_perm arguments isBeforeOrSame).length_eq
      rw [empty] at this
      exact argumentsNe (List.length_eq_zero_iff.1 this.symm)
    have keptNe : kept ≠ [] := keepLargest_ne_nil (dropNumerals_ne_nil sortedNe)
    have value : largest v kept = Max.max (eval v a) (eval v b) := by
      have same : largest v arguments = largest v parts := by
        rw [largest_flatMap v Subtype.val, List.attach_map_subtype_val]
        intro ⟨part, mem⟩ _
        rw [largest_maxArguments, ih part mem]
      have order := sorted arguments
      rw [largest_keepLargest v _ (order_dropNumerals order), largest_dropNumerals v _ order,
        largest_perm (List.mergeSort_perm ..), same, largest_append, largest_maxArguments,
        largest_maxArguments]
    obtain ⟨result, some⟩ :=
      Option.isSome_iff_exists.1 (combine_isSome (count := (offset l).2) keptNe)
    rw [some, Option.getD_some, eval_combine some, value, eval_offset v l, h, eval]

/-! ## The answers -/

/-- If two levels are called the same, they have the same value. -/
theorem same_sound {l r} (h : same l r = true) (v) : eval v l = eval v r := by
  rw [same, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  rcases h with h | h
  · rw [h]
  · rw [← eval_normal v l, h, eval_normal]

theorem both_true {a b} (h : both a b = some true) : a = some true ∧ b = some true := by
  cases a with
  | none => simp [both] at h
  | some a => cases a <;> simp_all [both]

theorem either_true {a b} (h : either a b = some true) : a = some true ∨ b = some true := by
  cases a with
  | none => simp [either] at h
  | some a => cases a <;> simp_all [either]

theorem basesAtLeast_sound {again l r v}
    (ih : ∀ {l r}, again l r = some true → eval v r ≤ eval v l)
    (h : basesAtLeast again (offset l) (offset r) = some true) : eval v r ≤ eval v l := by
  have hl := eval_offset v l
  have hr := eval_offset v r
  unfold basesAtLeast at h
  split at h
  · rename_i base
    simp only [Bool.or_eq_true, decide_eq_true_eq, Option.some.injEq] at base h
    rcases base with base | base
    · rw [base] at hl; omega
    · rw [base, eval] at hr; omega
  · split at h
    · rename_i count
      simp only [Bool.and_eq_true, decide_eq_true_eq] at count
      have := ih h
      omega
    · simp at h

theorem normalAtLeast_sound {again l r v}
    (ih : ∀ {l r}, again l r = some true → eval v r ≤ eval v l)
    (h : normalAtLeast again l r = some true) : eval v r ≤ eval v l := by
  unfold normalAtLeast at h
  split at h
  · rename_i same
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at same
    rcases same with same | same <;> simp [same, eval]
  · split at h
    · have ⟨ha, hb⟩ := both_true h
      have := ih ha
      have := ih hb
      simp only [eval]
      omega
    · rename_i r _
      dsimp only at h
      have others : ∀ {l r}, (match l, r with
          | l, imax a b => both (again l a) (again l b)
          | imax _ b, r => again b r
          | l, r => basesAtLeast again (offset l) (offset r)) = some true →
          eval v r ≤ eval v l := by
        intro l r h
        split at h
        · have ⟨ha, hb⟩ := both_true h
          have := ih ha
          have := ih hb
          simp only [eval]
          split <;> omega
        · have := ih h
          simp only [eval]
          split <;> omega
        · exact basesAtLeast_sound ih h
      split at h
      · rcases either_true h with h | h
        · have := ih h
          simp only [eval]
          omega
        · rcases either_true h with h | h
          · have := ih h
            simp only [eval]
            omega
          · exact others h
      · exact others h

/-- If one level is called at least as large as another, it is. -/
theorem isAtLeast_sound {fuel l r} (h : isAtLeast fuel l r = some true) (v) :
    eval v r ≤ eval v l := by
  induction fuel generalizing l r with
  | zero => simp [isAtLeast] at h
  | succ fuel ih =>
    rw [← eval_normal v l, ← eval_normal v r]
    exact normalAtLeast_sound ih h

end Level
end Verification
