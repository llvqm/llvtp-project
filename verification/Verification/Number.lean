/-
Big natural numbers: a model of `crates/llvtp-lean4-checker/src/nat.rs` and proofs
that it computes what `Nat` in Lean means.

A number is a list of limbs, the lowest first. `B` is the base, 2 ^ 64 in the
checker. Limbs are natural numbers below `B` here, and where the checker computes
with 64 or 128 bits, the model takes remainders and quotients by `B`.
-/
namespace Verification.Number

variable {B : Nat}

/-- What a list of limbs means. -/
def value (B : Nat) : List Nat → Nat
  | [] => 0
  | x :: rest => x + B * value B rest

/-- Every limb fits. -/
def Fits (B : Nat) (l : List Nat) : Prop := ∀ x ∈ l, x < B

@[simp] theorem value_nil : value B [] = 0 := rfl
@[simp] theorem value_cons (x l) : value B (x :: l) = x + B * value B l := rfl
@[simp] theorem fits_nil : Fits B [] := by simp [Fits]
@[simp] theorem fits_cons {x l} : Fits B (x :: l) ↔ x < B ∧ Fits B l := by simp [Fits]
@[simp] theorem fits_append {l r} : Fits B (l ++ r) ↔ Fits B l ∧ Fits B r := by
  simp only [Fits, List.mem_append]
  exact ⟨fun h => ⟨fun x m => h x (.inl m), fun x m => h x (.inr m)⟩,
    fun h x m => m.elim (h.1 x) (h.2 x)⟩

theorem value_append (l r : List Nat) :
    value B (l ++ r) = value B l + B ^ l.length * value B r := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.cons_append, value_cons, ih, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_add, Nat.mul_comm (B ^ l.length) B, Nat.mul_assoc]; omega

theorem value_lt {l : List Nat} (h : Fits B l) : value B l < B ^ l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [fits_cons] at h
    have := Nat.mul_le_mul_left B (ih h.2)
    simp only [value_cons, List.length_cons, Nat.pow_succ, Nat.mul_succ] at *
    rw [Nat.mul_comm (B ^ l.length) B]
    omega

@[simp] theorem value_replicate_zero (n) : value B (List.replicate n 0) = 0 := by
  induction n <;> simp_all [List.replicate_succ]

/-! ## Leading zeros and comparison -/

/-- `Nat::normal`: drops leading zeros, which are at the end. -/
def normal : List Nat → List Nat
  | [] => []
  | x :: rest =>
    match normal rest with
    | [] => if x = 0 then [] else [x]
    | rest => x :: rest

theorem value_normal (l : List Nat) : value B (normal l) = value B l := by
  fun_induction normal l <;> simp_all
  rename_i ih
  rw [← ih, Nat.mul_zero]

theorem fits_normal {l : List Nat} (h : Fits B l) : Fits B (normal l) := by
  fun_induction normal l <;> simp_all

/-- No leading zeros. -/
def Normal (l : List Nat) : Prop := l.getLast? ≠ some 0

theorem normal_normal (l : List Nat) : Normal (normal l) := by
  unfold Normal
  fun_induction normal l with
  | case1 => simp
  | case2 => simp
  | case3 => simp_all
  | case4 x rest h ih =>
    cases r : normal rest with
    | nil => exact absurd r h
    | cons y t => rw [r] at ih; simpa [List.getLast?_cons_cons] using ih

theorem Normal.tail {x l} (h : Normal (x :: l)) : Normal l := by
  cases l
  · simp [Normal]
  · simpa [Normal, List.getLast?_cons_cons] using h

theorem value_pos {l : List Nat} (hB : 0 < B) (n : Normal l) (h : l ≠ []) : 0 < value B l := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    cases l with
    | nil => simp [Normal] at n; simp; omega
    | cons y t =>
      have := ih n.tail (by simp)
      have := Nat.mul_pos hB this
      rw [value_cons]; omega

/-- Equal numbers are equal lists, so the checker may compare the lists. -/
theorem eq_of_value_eq {l r : List Nat} (hB : 0 < B) (fl : Fits B l) (fr : Fits B r)
    (nl : Normal l) (nr : Normal r) (h : value B l = value B r) : l = r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons y t => have := value_pos hB nr (by simp); simp at h this; omega
  | cons x l ih =>
    cases r with
    | nil => have := value_pos hB nl (by simp); simp at h this; omega
    | cons y t =>
      rw [fits_cons] at fl fr
      simp only [value_cons] at h
      have mods := congrArg (· % B) h
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt fl.1, Nat.mod_eq_of_lt fr.1] at mods
      subst mods
      have rest := Nat.eq_of_mul_eq_mul_left hB (Nat.add_left_cancel h)
      rw [ih fl.2 fr.2 nl.tail nr.tail rest]

/-- Compares limbs from the highest to the lowest. -/
def compareLimbs : List Nat → List Nat → Ordering
  | x :: l, y :: r => (compareLimbs l r).then (compare x y)
  | _, _ => .eq

/-- `Ord::cmp` -/
def cmp (l r : List Nat) : Ordering :=
  (compare l.length r.length).then (compareLimbs l r)

theorem compareLimbs_eq {l r : List Nat} (fl : Fits B l) (fr : Fits B r)
    (same : l.length = r.length) : compareLimbs l r = compare (value B l) (value B r) := by
  induction l generalizing r with
  | nil => cases r <;> simp_all [compareLimbs]
  | cons x l ih =>
    cases r with
    | nil => simp at same
    | cons y r =>
      rw [fits_cons] at fl fr
      simp only [compareLimbs, value_cons, ih fl.2 fr.2 (by simpa using same)]
      rcases Nat.lt_trichotomy (value B l) (value B r) with h | h | h
      · have := Nat.mul_le_mul_left B h
        rw [Nat.mul_succ] at this
        have all : compare (x + B * value B l) (y + B * value B r) = .lt :=
          Nat.compare_eq_lt.2 (by omega)
        rw [Nat.compare_eq_lt.2 h, all]; rfl
      · rw [h, Nat.compare_eq_eq.2 rfl, Ordering.eq_then]
        generalize B * value B r = high
        rcases Nat.lt_trichotomy x y with h | h | h
        · rw [Nat.compare_eq_lt.2 h, Nat.compare_eq_lt.2 (Nat.add_lt_add_right h high)]
        · rw [h, Nat.compare_eq_eq.2 rfl, Nat.compare_eq_eq.2 rfl]
        · rw [Nat.compare_eq_gt.2 h, Nat.compare_eq_gt.2 (Nat.add_lt_add_right h high)]
      · have := Nat.mul_le_mul_left B h
        rw [Nat.mul_succ] at this
        have all : compare (x + B * value B l) (y + B * value B r) = .gt :=
          Nat.compare_eq_gt.2 (by omega)
        rw [Nat.compare_eq_gt.2 h, all]; rfl

theorem pow_le_value {l : List Nat} (n : Normal l) (h : l ≠ []) :
    B ^ (l.length - 1) ≤ value B l := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    cases l with
    | nil => simp [Normal] at n; simp; omega
    | cons y t =>
      have := Nat.mul_le_mul_left B (ih n.tail (by simp))
      simp only [List.length_cons, Nat.add_sub_cancel, value_cons, Nat.pow_succ] at *
      rw [Nat.mul_comm (B ^ t.length) B]; omega

/-- Comparing numbers without leading zeros compares their values. -/
theorem cmp_eq {l r : List Nat} (hB : 0 < B) (fl : Fits B l) (fr : Fits B r)
    (nl : Normal l) (nr : Normal r) : cmp l r = compare (value B l) (value B r) := by
  have shorter {l r : List Nat} (fl : Fits B l) (nr : Normal r) (h : l.length < r.length) :
      value B l < value B r := by
    have low := value_lt fl
    have high := pow_le_value (B := B) nr (by intro e; simp [e] at h)
    have := Nat.pow_le_pow_right hB (show l.length ≤ r.length - 1 by omega)
    omega
  unfold cmp
  rcases Nat.lt_trichotomy l.length r.length with h | h | h
  · rw [Nat.compare_eq_lt.2 h, Nat.compare_eq_lt.2 (shorter fl nr h)]; rfl
  · rw [Nat.compare_eq_eq.2 h, compareLimbs_eq fl fr h]; rfl
  · rw [Nat.compare_eq_gt.2 h, Nat.compare_eq_gt.2 (shorter fr nl h)]; rfl

/-! ## Addition and subtraction -/

/-- `add_to`: adds a shorter number to a longer one. The last part of the result
says whether there is a carry beyond the end. -/
def addTo (B : Nat) : List Nat → List Nat → Bool → List Nat × Bool
  | [], _, carry => ([], carry)
  | x :: long, short, carry =>
    if short = [] ∧ carry = false then (x :: long, false)
    else
      let sum := x + short.headD 0
      let withCarry := sum % B + carry.toNat
      let rest := addTo B long short.tail (B ≤ sum || B ≤ withCarry)
      (withCarry % B :: rest.1, rest.2)

theorem headD_tail (l : List Nat) : value B l = l.headD 0 + B * value B l.tail := by
  cases l <;> simp

theorem headD_lt {l : List Nat} (hB : 0 < B) (h : Fits B l) : l.headD 0 < B := by
  cases l <;> simp_all

theorem fits_tail {l : List Nat} (h : Fits B l) : Fits B l.tail := by
  cases l <;> simp_all

/-- One step of an addition. -/
theorem carry_step {x y c} (hx : x < B) (hy : y < B) (hc : c ≤ 1) :
    ((x + y) % B + c) % B + B * (decide (B ≤ x + y) || decide (B ≤ (x + y) % B + c)).toNat
      = x + y + c := by
  by_cases h : B ≤ x + y
  · have low : (x + y) % B = x + y - B := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    rw [low, Nat.mod_eq_of_lt (by omega)]
    simp [h]; omega
  · have low : (x + y) % B = x + y := Nat.mod_eq_of_lt (by omega)
    rw [low]
    by_cases h' : B ≤ x + y + c
    · rw [Nat.mod_eq_sub_mod h', Nat.mod_eq_of_lt (by omega)]
      simp [h, h']
    · rw [Nat.mod_eq_of_lt (by omega)]
      simp [h, h']

theorem addTo_spec (hB : 0 < B) {long short : List Nat} {carry : Bool} (fl : Fits B long)
    (fs : Fits B short) (h : short.length ≤ long.length) :
    value B (addTo B long short carry).1 + B ^ long.length * (addTo B long short carry).2.toNat
        = value B long + value B short + carry.toNat
      ∧ Fits B (addTo B long short carry).1
      ∧ (addTo B long short carry).1.length = long.length := by
  induction long generalizing short carry with
  | nil => simp_all [addTo]
  | cons x long ih =>
    rw [fits_cons] at fl
    unfold addTo
    split
    · rename_i done
      simp [done.1, done.2, fl]
    · dsimp only
      have step := carry_step fl.1 (headD_lt hB fs) (Bool.toNat_le carry)
      have ⟨sum, fits, length⟩ := ih (short := short.tail)
        (carry := decide (B ≤ x + short.headD 0) ||
          decide (B ≤ (x + short.headD 0) % B + carry.toNat))
        fl.2 (fits_tail fs) (by simp at *; omega)
      refine ⟨?_, fits_cons.2 ⟨Nat.mod_lt _ hB, fits⟩, by rw [List.length_cons, length, List.length_cons]⟩
      have sum := congrArg (B * ·) sum
      simp only [Nat.mul_add] at sum
      rw [headD_tail short]
      simp only [value_cons, List.length_cons, Nat.pow_succ]
      rw [Nat.mul_comm (B ^ long.length) B, Nat.mul_assoc]
      omega

/-- Adds the shorter of two numbers to the longer one. -/
def addShorter (B : Nat) (long short : List Nat) : List Nat :=
  let sum := addTo B long short false
  if sum.2 then sum.1 ++ [1] else sum.1

/-- `Nat::add` -/
def add (B : Nat) (l r : List Nat) : List Nat :=
  if l.length < r.length then addShorter B r l else addShorter B l r

theorem value_addShorter (hB : 0 < B) {long short : List Nat} (fl : Fits B long)
    (fs : Fits B short) (h : short.length ≤ long.length) :
    value B (addShorter B long short) = value B long + value B short := by
  have ⟨sum, _, length⟩ := addTo_spec (carry := false) hB fl fs h
  unfold addShorter
  dsimp only
  split
  · rename_i carry
    rw [value_append, length]
    simp [carry] at *
    omega
  · rename_i carry
    simp [carry] at *
    omega

theorem value_add (hB : 0 < B) {l r : List Nat} (fl : Fits B l) (fr : Fits B r) :
    value B (add B l r) = value B l + value B r := by
  unfold add
  split
  · rw [value_addShorter hB fr fl (by omega), Nat.add_comm]
  · rw [value_addShorter hB fl fr (by omega)]

/-- `subtract_from`: subtracts a number that is not larger. The last part of the
result says whether there is a borrow beyond the end. -/
def subtractFrom (B : Nat) : List Nat → List Nat → Bool → List Nat × Bool
  | [], _, borrow => ([], borrow)
  | x :: long, short, borrow =>
    if short = [] ∧ borrow = false then (x :: long, false)
    else
      let y := short.headD 0
      let rest := (x + B - y) % B
      let first := decide (x < y)
      let second := decide (rest < borrow.toNat)
      let above := subtractFrom B long short.tail (first || second)
      ((rest + B - borrow.toNat) % B :: above.1, above.2)

theorem borrow_step (_hB : 1 < B) {x y c} (hx : x < B) (hy : y < B) (hc : c ≤ 1) :
    ((x + B - y) % B + B - c) % B + y + c =
      x + B * (decide (x < y) || decide ((x + B - y) % B < c)).toNat := by
  by_cases h : x < y
  · have low : (x + B - y) % B = x + B - y := Nat.mod_eq_of_lt (by omega)
    rw [low, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    simp [h]; omega
  · have low : (x + B - y) % B = x - y := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [low]
    by_cases h' : x - y < c
    · rw [Nat.mod_eq_of_lt (by omega)]
      simp [h, h']; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      simp [h, h']; omega

theorem subtractFrom_spec (hB : 1 < B) {long short : List Nat} {borrow : Bool}
    (fl : Fits B long) (fs : Fits B short) (h : short.length ≤ long.length) :
    value B (subtractFrom B long short borrow).1 + value B short + borrow.toNat
        = value B long + B ^ long.length * (subtractFrom B long short borrow).2.toNat
      ∧ Fits B (subtractFrom B long short borrow).1
      ∧ (subtractFrom B long short borrow).1.length = long.length := by
  induction long generalizing short borrow with
  | nil => simp_all [subtractFrom]
  | cons x long ih =>
    rw [fits_cons] at fl
    unfold subtractFrom
    split
    · rename_i done
      simp [done.1, done.2, fl]
    · dsimp only
      have step := borrow_step hB fl.1 (headD_lt (by omega) fs) (Bool.toNat_le borrow)
      have ⟨sum, fits, length⟩ := ih (short := short.tail)
        (borrow := decide (x < short.headD 0) ||
          decide ((x + B - short.headD 0) % B < borrow.toNat))
        fl.2 (fits_tail fs) (by simp at *; omega)
      refine ⟨?_, fits_cons.2 ⟨Nat.mod_lt _ (by omega), fits⟩,
        by rw [List.length_cons, length, List.length_cons]⟩
      have sum := congrArg (B * ·) sum
      simp only [Nat.mul_add] at sum
      rw [headD_tail short]
      simp only [value_cons, List.length_cons, Nat.pow_succ]
      rw [Nat.mul_comm (B ^ long.length) B, Nat.mul_assoc]
      omega

/-- If the subtrahend is not larger, there is no borrow and the result is exact. -/
theorem value_subtractFrom (hB : 1 < B) {long short : List Nat} (fl : Fits B long)
    (fs : Fits B short) (h : short.length ≤ long.length) (le : value B short ≤ value B long) :
    value B (subtractFrom B long short false).1 = value B long - value B short := by
  have ⟨sum, fits, length⟩ := subtractFrom_spec (borrow := false) hB fl fs h
  have := value_lt fits
  rw [length] at this
  cases borrow : (subtractFrom B long short false).2 <;> simp [borrow] at sum <;> omega

/-- `Nat::sub` -/
def sub (B : Nat) (l r : List Nat) : List Nat :=
  if cmp l r = .gt then normal (subtractFrom B l r false).1 else []

theorem value_sub (hB : 1 < B) {l r : List Nat} (fl : Fits B l) (fr : Fits B r)
    (nl : Normal l) (nr : Normal r) : value B (sub B l r) = value B l - value B r := by
  unfold sub
  have order := cmp_eq (by omega) fl fr nl nr
  split
  · rename_i gt
    rw [gt] at order
    have lt := Nat.compare_eq_gt.1 order.symm
    have length : r.length ≤ l.length := by
      unfold cmp at gt
      rcases Nat.lt_trichotomy l.length r.length with h | h | h
      · rw [Nat.compare_eq_lt.2 h] at gt; simp [Ordering.then] at gt
      · omega
      · omega
    rw [value_normal, value_subtractFrom hB fl fr length (by omega)]
  · rename_i le
    rw [order] at le
    have : ¬value B r < value B l := fun h => le (Nat.compare_eq_gt.2 h)
    simp; omega

/-! ## Multiplication -/

/-- One row of the multiplication by hand: adds `factor * long` to `out`. The
limb after those of `long` is overwritten by the last carry. -/
def addRow (B factor : Nat) : List Nat → List Nat → Nat → List Nat
  | x :: long, y :: out, carry =>
    let sum := factor * x + y + carry
    sum % B :: addRow B factor long out (sum / B)
  | [], _ :: out, carry => carry :: out
  | _, [], _ => []

/-- The rows for all limbs of `short`, each one limb further than the one before. -/
def addRows (B : Nat) (long : List Nat) : List Nat → List Nat → List Nat
  | [], out => out
  | factor :: short, out =>
    match addRow B factor long out 0 with
    | [] => []
    | x :: out => x :: addRows B long short out

theorem carry_lt {f x y c} (hf : f < B) (hx : x < B) (hy : y < B) (hc : c < B) :
    (f * x + y + c) / B < B := by
  apply Nat.div_lt_of_lt_mul
  obtain ⟨b, rfl⟩ : ∃ b, B = b + 1 := ⟨B - 1, by omega⟩
  have := Nat.mul_le_mul (Nat.le_of_lt_succ hf) (Nat.le_of_lt_succ hx)
  rw [Nat.mul_succ, Nat.succ_mul]
  omega

theorem addRow_spec {f : Nat} (hf : f < B) {long done : List Nat} (tail : List Nat) {c : Nat}
    (hc : c < B) (fl : Fits B long) (fd : Fits B done) (h : done.length = long.length) :
    ∃ row, addRow B f long (done ++ 0 :: tail) c = row ++ tail
      ∧ row.length = long.length + 1 ∧ Fits B row
      ∧ value B row = value B done + f * value B long + c := by
  induction long generalizing done c with
  | nil =>
    cases done with
    | nil => exact ⟨[c], by simp [addRow], by simp, by simpa using hc, by simp⟩
    | cons => simp at h
  | cons x long ih =>
    cases done with
    | nil => simp at h
    | cons y done =>
      rw [fits_cons] at fl fd
      have ⟨row, equal, length, fits, sum⟩ :=
        ih (done := done) (carry_lt hf fl.1 fd.1 hc) fl.2 fd.2 (by simpa using h)
      have hB : 0 < B := by omega
      refine ⟨(f * x + y + c) % B :: row, by simp [addRow, equal], by simp [length],
        fits_cons.2 ⟨Nat.mod_lt _ hB, fits⟩, ?_⟩
      have split := Nat.mod_add_div (f * x + y + c) B
      simp only [value_cons, sum]
      grind

theorem addRows_spec (hB : 0 < B) {long short done : List Nat} (fl : Fits B long)
    (fs : Fits B short) (fd : Fits B done) (h : done.length = long.length) :
    value B (addRows B long short (done ++ List.replicate short.length 0))
        = value B done + value B long * value B short
      ∧ (addRows B long short (done ++ List.replicate short.length 0)).length
        = long.length + short.length
      ∧ Fits B (addRows B long short (done ++ List.replicate short.length 0)) := by
  induction short generalizing done with
  | nil => simp [addRows, h, fd]
  | cons factor short ih =>
    rw [fits_cons] at fs
    have ⟨row, equal, length, fits, sum⟩ :=
      addRow_spec fs.1 (List.replicate short.length 0) hB fl fd h
    cases row with
    | nil => simp at length
    | cons x row =>
      rw [fits_cons] at fits
      have ⟨value, size, fit⟩ := ih fs.2 fits.2 (by simpa using length)
      simp only [List.length_cons, List.replicate_succ, addRows, equal, List.cons_append]
      refine ⟨?_, by rw [size]; omega, fits_cons.2 ⟨fits.1, fit⟩⟩
      simp only [value_cons, value] at sum ⊢
      grind

/-- Adds a number `at` limbs further up. -/
def addAt (B at_ : Nat) (out number : List Nat) : List Nat :=
  out.take at_ ++ (addTo B (out.drop at_) number false).1

theorem addTo_exact (hB : 0 < B) {long short : List Nat} (fl : Fits B long) (fs : Fits B short)
    (h : short.length ≤ long.length) (fits : value B long + value B short < B ^ long.length) :
    value B (addTo B long short false).1 = value B long + value B short := by
  have ⟨sum, _, _⟩ := addTo_spec (carry := false) hB fl fs h
  cases carry : (addTo B long short false).2 <;> simp [carry] at sum <;> omega

theorem fits_take {l : List Nat} (n) (h : Fits B l) : Fits B (l.take n) :=
  fun x m => h x (List.mem_of_mem_take m)

theorem fits_drop {l : List Nat} (n) (h : Fits B l) : Fits B (l.drop n) :=
  fun x m => h x (List.mem_of_mem_drop m)

theorem value_split {l : List Nat} {n} (h : n ≤ l.length) :
    value B l = value B (l.take n) + B ^ n * value B (l.drop n) := by
  conv => lhs; rw [← List.take_append_drop n l]
  rw [value_append, List.length_take, Nat.min_eq_left h]

theorem pow_split {n m} (h : n ≤ m) : B ^ m = B ^ n * B ^ (m - n) := by
  rw [← Nat.pow_add]; congr 1; omega

/-- If a sum fits, so do its upper limbs. -/
theorem upper_lt {n m low high : Nat} (h : n ≤ m) (lt : low + B ^ n * high < B ^ m) :
    high < B ^ (m - n) := by
  rw [pow_split h] at lt
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) lt)

theorem addAt_spec (hB : 0 < B) {n : Nat} {out number : List Nat} (fo : Fits B out)
    (fn : Fits B number) (h : n + number.length ≤ out.length)
    (fits : value B out + B ^ n * value B number < B ^ out.length) :
    value B (addAt B n out number) = value B out + B ^ n * value B number
      ∧ (addAt B n out number).length = out.length
      ∧ Fits B (addAt B n out number) := by
  have le : n ≤ out.length := by omega
  have length : number.length ≤ (out.drop n).length := by rw [List.length_drop]; omega
  have ⟨_, fit, size⟩ := addTo_spec (carry := false) hB (fits_drop n fo) fn length
  have split := value_split (B := B) le
  have exact := addTo_exact hB (fits_drop n fo) fn length (by
    rw [List.length_drop]
    rw [split, Nat.add_assoc, ← Nat.mul_add] at fits
    exact upper_lt le fits)
  unfold addAt
  refine ⟨?_, ?_, fits_append.2 ⟨fits_take n fo, fit⟩⟩
  · rw [value_append, exact, List.length_take, Nat.min_eq_left le, split]
    grind
  · rw [List.length_append, size, List.length_take, List.length_drop]; omega

/-- Adds the products of pieces of `long`, each of `size` limbs, one after the other. -/
def addPieces (B : Nat) (times : List Nat → List Nat) (size : Nat) :
    Nat → List Nat → List Nat → List Nat
  | 0, _, out => out
  | count + 1, long, out =>
    let sum := (addTo B out (times (long.take size)) false).1
    sum.take size ++ addPieces B times size count (long.drop size) (sum.drop size)

theorem addPieces_spec (hB : 0 < B) {times : List Nat → List Nat} {size factor : Nat}
    (correct : ∀ l, Fits B l → l.length ≤ size → value B (times l) = value B l * factor
      ∧ (times l).length ≤ l.length + size + 1 ∧ Fits B (times l))
    {count : Nat} {long out : List Nat} (fl : Fits B long) (fo : Fits B out)
    (enough : long.length ≤ count * size) (exact : (count - 1) * size ≤ long.length)
    (room : count = 0 ∨ long.length + size + 1 ≤ out.length)
    (fits : value B out + value B long * factor < B ^ out.length) :
    value B (addPieces B times size count long out) = value B out + value B long * factor
      ∧ (addPieces B times size count long out).length = out.length
      ∧ Fits B (addPieces B times size count long out) := by
  induction count generalizing long out with
  | zero =>
    have : long = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [addPieces, this, fo]
  | succ count ih =>
    have room : long.length + size + 1 ≤ out.length := room.resolve_left (by omega)
    have pieces : value B long
        = value B (long.take size) + B ^ size * value B (long.drop size) := by
      by_cases h : size ≤ long.length
      · exact value_split h
      · rw [List.take_of_length_le (by omega), List.drop_eq_nil_of_le (by omega)]; simp
    have piece := List.length_take (i := size) (l := long)
    have ⟨product, length, fit⟩ := correct _ (fits_take size fl) (by omega)
    have short : (times (long.take size)).length ≤ out.length := by omega
    have ⟨_, fs, size'⟩ := addTo_spec (carry := false) hB fo fit short
    have total : value B out + value B long * factor
        = value B out + value B (long.take size) * factor
          + B ^ size * (value B (long.drop size) * factor) := by rw [pieces]; grind
    have sum := addTo_exact hB fo fit short (by rw [product]; omega)
    rw [product] at sum
    have le : size ≤ (addTo B out (times (long.take size)) false).1.length := by omega
    have halves := value_split (B := B) le
    have all : value B out + value B long * factor
        = value B ((addTo B out (times (long.take size)) false).1.take size) + B ^ size
          * (value B ((addTo B out (times (long.take size)) false).1.drop size)
            + value B (long.drop size) * factor) := by rw [total, ← sum, halves]; grind
    simp only [Nat.succ_mul, Nat.add_sub_cancel] at enough exact
    have ⟨rest, restLength, restFits⟩ := ih (long := long.drop size)
      (out := (addTo B out (times (long.take size)) false).1.drop size)
      (fits_drop _ fl) (fits_drop _ fs)
      (by rw [List.length_drop]; omega)
      (by
        rw [List.length_drop]
        cases count with
        | zero => simp
        | succ count => simp only [Nat.succ_mul, Nat.add_sub_cancel] at *; omega)
      (by
        rw [List.length_drop, List.length_drop, size']
        cases count with
        | zero => exact .inl rfl
        | succ count => simp only [Nat.succ_mul] at exact; omega)
      (by
        rw [List.length_drop, size']
        rw [all] at fits
        exact upper_lt (by omega) fits)
    simp only [addPieces]
    refine ⟨?_, ?_, fits_append.2 ⟨fits_take _ fs, restFits⟩⟩
    · rw [value_append, rest, List.length_take, Nat.min_eq_left le, all]
    · rw [List.length_append, restLength, List.length_take, List.length_drop]; omega

/-- The product by hand, for a short number with few limbs. -/
def byHand (B : Nat) (long short : List Nat) : List Nat :=
  addRows B long short (List.replicate (long.length + short.length) 0)

/-- What is true of every product: it may have one limb more than necessary. -/
def Product (B : Nat) (l r out : List Nat) : Prop :=
  value B out = value B l * value B r ∧ l.length + r.length ≤ out.length
    ∧ out.length ≤ l.length + r.length + 1 ∧ Fits B out

theorem byHand_spec (hB : 0 < B) {long short : List Nat} (fl : Fits B long) (fs : Fits B short) :
    Product B long short (byHand B long short) := by
  have zeros (n) : Fits B (List.replicate n 0) := fun x m => by
    rw [List.eq_of_mem_replicate m]; exact hB
  have ⟨value, length, fits⟩ :=
    addRows_spec hB (done := List.replicate long.length 0) fl fs (zeros _) (by simp)
  rw [List.replicate_append_replicate] at value length fits
  unfold byHand Product
  refine ⟨by rw [value]; simp, by omega, by omega, fits⟩

/-- The sum of the two halves of a number, with one limb more. -/
def halves (B : Nat) (x y : List Nat) : List Nat := (addTo B (x ++ [0]) y false).1

theorem halves_spec (hB : 1 < B) {x y : List Nat} (fx : Fits B x) (fy : Fits B y)
    (h : y.length ≤ x.length) : value B (halves B x y) = value B x + value B y
      ∧ (halves B x y).length = x.length + 1 ∧ Fits B (halves B x y) := by
  have fits : Fits B (x ++ [0]) := by simp [fx]; omega
  have same : value B (x ++ [0]) = value B x := by simp [value_append]
  have ⟨_, fit, length⟩ := addTo_spec (carry := false) (short := y) (by omega) fits fy (by simp; omega)
  have exact := addTo_exact (by omega) fits fy (by simp; omega) (by
    have low := value_lt fx
    have high := value_lt fy
    have := Nat.pow_le_pow_right (show 0 < B by omega) h
    have := Nat.mul_le_mul_left (B ^ x.length) hB
    rw [same, List.length_append, List.length_singleton, Nat.pow_succ]
    omega)
  exact ⟨by rw [halves, exact, same], by simpa [halves] using length, fit⟩

/-- Numbers with fewer limbs are multiplied by hand. -/
def karatsuba : Nat := 40

/-- `multiply`: the product, which may have leading zeros. The first argument
bounds the depth of the recursion. The sum of the lengths, which becomes smaller
at every step, is always enough. -/
def multiply (B : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, l, r => byHand B l r
  | depth + 1, l, r =>
    let (long, short) := if l.length < r.length then (r, l) else (l, r)
    if short.length < karatsuba then byHand B long short
    else
      let zeros := List.replicate (long.length + short.length + 1) 0
      if 2 * short.length ≤ long.length then
        addPieces B (fun piece => multiply B depth piece short) short.length
          ((long.length + short.length - 1) / short.length) long zeros
      else
        let half := (long.length + 1) / 2
        let (a, b) := (long.take half, long.drop half)
        let (c, d) := (short.take half, short.drop half)
        let lower := multiply B depth a c
        let upper := multiply B depth b d
        let middle := multiply B depth (halves B a b) (halves B c d)
        let middle := (subtractFrom B middle lower false).1
        let middle := normal (subtractFrom B middle upper false).1
        addAt B (2 * half) (addAt B half (addAt B 0 zeros lower) middle) (normal upper)

theorem length_le {l : List Nat} {m} (hB : 0 < B) (n : Normal l) (h : value B l < B ^ m) :
    l.length ≤ m := by
  by_cases empty : l = []
  · simp [empty]
  · have low := pow_le_value (B := B) n empty
    have : ¬m ≤ l.length - 1 := fun le => by
      have := Nat.pow_le_pow_right hB le
      omega
    omega

theorem multiply_spec (hB : 1 < B) {depth : Nat} {l r : List Nat} (fl : Fits B l)
    (fr : Fits B r) : value B (multiply B depth l r) = value B l * value B r
      ∧ l.length + r.length ≤ (multiply B depth l r).length
      ∧ (multiply B depth l r).length ≤ l.length + r.length + 1
      ∧ Fits B (multiply B depth l r) := by
  have pos : 0 < B := by omega
  induction depth generalizing l r with
  | zero => exact byHand_spec pos fl fr
  | succ depth ih =>
    -- Enough to look at a longer and a shorter number.
    suffices main : ∀ long short, Fits B long → Fits B short → short.length ≤ long.length →
        ∀ out, out = (if short.length < karatsuba then byHand B long short
          else
            let zeros := List.replicate (long.length + short.length + 1) 0
            if 2 * short.length ≤ long.length then
              addPieces B (fun piece => multiply B depth piece short) short.length
                ((long.length + short.length - 1) / short.length) long zeros
            else
              let half := (long.length + 1) / 2
              let (a, b) := (long.take half, long.drop half)
              let (c, d) := (short.take half, short.drop half)
              let lower := multiply B depth a c
              let upper := multiply B depth b d
              let middle := multiply B depth (halves B a b) (halves B c d)
              let middle := (subtractFrom B middle lower false).1
              let middle := normal (subtractFrom B middle upper false).1
              addAt B (2 * half) (addAt B half (addAt B 0 zeros lower) middle) (normal upper)) →
        Product B long short out by
      by_cases h : l.length < r.length
      · have := main r l fr fl (by omega) (multiply B (depth + 1) l r) (by simp only [multiply, ite_eq_left h])
        unfold Product at this
        rw [Nat.mul_comm, Nat.add_comm l.length]; exact this
      · exact main l r fl fr (by omega) _ (by simp only [multiply, ite_eq_right h])
    clear fl fr l r
    intro long short fl fs le out equal
    subst equal
    split
    · exact byHand_spec pos fl fs
    · rename_i enough
      have enough : 40 ≤ short.length := by simp only [karatsuba] at enough; omega
      have total := Nat.mul_lt_mul_of_lt_of_lt (value_lt fl) (value_lt fs)
      rw [← Nat.pow_add] at total
      have more : B ^ (long.length + short.length) ≤ B ^ (long.length + short.length + 1) :=
        Nat.pow_le_pow_right pos (by omega)
      have fz (n) : Fits B (List.replicate n 0) := fun x m => by
        rw [List.eq_of_mem_replicate m]; exact pos
      dsimp only
      split
      · have divide := Nat.div_add_mod (long.length + short.length - 1) short.length
        have rest := Nat.mod_lt (long.length + short.length - 1) (show 0 < short.length by omega)
        generalize (long.length + short.length - 1) / short.length = count at *
        rw [Nat.mul_comm] at divide
        have ⟨value, length, fits⟩ := addPieces_spec (factor := value B short)
          (times := fun piece => multiply B depth piece short) (count := count) pos
          (fun l f _ => ⟨(ih f fs).1, (ih f fs).2.2.1, (ih f fs).2.2.2⟩) fl
          (fz (long.length + short.length + 1)) (by omega)
          (by rw [Nat.sub_mul]; omega) (.inr (by simp)) (by simp; omega)
        rw [List.length_replicate] at length
        exact ⟨by rw [value]; simp, by omega, by omega, fits⟩
      · rename_i near
        generalize half_ : (long.length + 1) / 2 = half
        have hl : half ≤ long.length := by omega
        have hs : half ≤ short.length := by omega
        have la := List.length_take (i := half) (l := long)
        have lb := List.length_drop (i := half) (l := long)
        have lc := List.length_take (i := half) (l := short)
        have ld := List.length_drop (i := half) (l := short)
        rw [Nat.min_eq_left hl] at la
        rw [Nat.min_eq_left hs] at lc
        have va := value_split (B := B) hl
        have vc := value_split (B := B) hs
        have fa := fits_take half fl
        have fb := fits_drop half fl
        have fc := fits_take half fs
        have fd := fits_drop half fs
        generalize long.take half = a at *
        generalize long.drop half = b at *
        generalize short.take half = c at *
        generalize short.drop half = d at *
        have ⟨lowerValue, lowerLeast, lowerMost, lowerFits⟩ := ih fa fc
        have ⟨upperValue, upperLeast, upperMost, upperFits⟩ := ih fb fd
        have ⟨x, xl, xf⟩ := halves_spec hB fa fb (by omega)
        have ⟨y, yl, yf⟩ := halves_spec hB fc fd (by omega)
        have ⟨middleValue, middleLeast, middleMost, middleFits⟩ := ih xf yf
        generalize multiply B depth a c = lower at *
        generalize multiply B depth b d = upper at *
        generalize multiply B depth (halves B a b) (halves B c d) = middle at *
        rw [x, y] at middleValue
        -- The middle product without the lower and the upper one.
        have ⟨_, fits₁, length₁⟩ :=
          subtractFrom_spec (borrow := false) hB middleFits lowerFits (by omega)
        have value₁ := value_subtractFrom hB middleFits lowerFits (by omega)
          (by rw [middleValue, lowerValue]; grind)
        generalize (subtractFrom B middle lower false).1 = middle₁ at *
        have ⟨_, fits₂, length₂⟩ :=
          subtractFrom_spec (borrow := false) hB fits₁ upperFits (by omega)
        have value₂ := value_subtractFrom hB fits₁ upperFits (by omega)
          (by rw [value₁, middleValue, lowerValue, upperValue]
              have : (value B a + value B b) * (value B c + value B d) = value B a * value B c
                + value B b * value B d + (value B a * value B d + value B b * value B c) := by
                grind
              omega)
        generalize (subtractFrom B middle₁ upper false).1 = middle₂ at *
        have cross : value B middle₂ = value B a * value B d + value B b * value B c := by
          rw [value₂, value₁, middleValue, lowerValue, upperValue]
          have : (value B a + value B b) * (value B c + value B d) = value B a * value B c
            + value B b * value B d + (value B a * value B d + value B b * value B c) := by grind
          omega
        rw [← value_normal] at cross upperValue
        have fm := fits_normal fits₂
        have fu := fits_normal upperFits
        have nm := normal_normal middle₂
        have nu := normal_normal upper
        generalize normal middle₂ = m at *
        generalize normal upper = u at *
        generalize size : long.length + short.length + 1 = n at *
        have product : value B long * value B short
            = value B lower + B ^ half * value B m + B ^ (2 * half) * value B u := by
          rw [va, vc, lowerValue, cross, upperValue, Nat.two_mul, Nat.pow_add]; grind
        have small : value B lower + B ^ half * value B m + B ^ (2 * half) * value B u < B ^ n := by
          omega
        have mLength := length_le pos nm (upper_lt (B := B) (n := half) (m := n)
          (low := value B lower) (by omega) (by omega))
        have uLength := length_le pos nu (upper_lt (B := B) (n := 2 * half) (m := n)
          (low := value B lower + B ^ half * value B m) (by omega) small)
        have ⟨v₁, l₁, f₁⟩ := addAt_spec (n := 0) (out := List.replicate n 0) pos (fz n) lowerFits
          (by simp; omega) (by simp; omega)
        have ⟨v₂, l₂, f₂⟩ := addAt_spec (n := half) pos f₁ fm (by simp at l₁; omega)
          (by rw [v₁, l₁]; simp; omega)
        have ⟨v₃, l₃, f₃⟩ := addAt_spec (n := 2 * half) pos f₂ fu (by simp at l₁; omega)
          (by rw [v₂, l₂, v₁, l₁]; simp; omega)
        simp only [List.length_replicate] at l₁
        refine ⟨?_, by omega, by omega, f₃⟩
        rw [v₃, v₂, v₁, product]; simp

/-- `Nat::mul` -/
def mul (B : Nat) (l r : List Nat) : List Nat :=
  normal (multiply B (l.length + r.length) l r)

theorem value_mul (hB : 1 < B) {l r : List Nat} (fl : Fits B l) (fr : Fits B r) :
    value B (mul B l r) = value B l * value B r := by
  rw [mul, value_normal, (multiply_spec hB fl fr).1]

/-! ## Shifts

Here a limb has `w` bits. Bits are put together with `|||` as in the checker. -/

/-- `Nat::shl` for less than one limb. -/
def shlBits (w bits : Nat) : List Nat → Nat → List Nat
  | [], carry => [carry]
  | x :: l, carry =>
    (2 ^ bits * x % 2 ^ w ||| carry) ::
      shlBits w bits l (if bits = 0 then 0 else x / 2 ^ (w - bits))

/-- `Nat::shl` -/
def shl (w : Nat) (l : List Nat) (bits : Nat) : List Nat :=
  if l = [] then [] else normal (List.replicate (bits / w) 0 ++ shlBits w (bits % w) l 0)

theorem shlBits_spec {w bits : Nat} (h : bits < w) {l : List Nat} {carry : Nat}
    (hc : carry < 2 ^ bits) (fl : Fits (2 ^ w) l) :
    value (2 ^ w) (shlBits w bits l carry) = 2 ^ bits * value (2 ^ w) l + carry
      ∧ (shlBits w bits l carry).length = l.length + 1
      ∧ Fits (2 ^ w) (shlBits w bits l carry) := by
  have wide : 2 ^ w = 2 ^ bits * 2 ^ (w - bits) := by rw [← Nat.pow_add]; congr 1; omega
  have small : 2 ^ bits ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) (by omega)
  induction l generalizing carry with
  | nil => simp [shlBits]; omega
  | cons x l ih =>
    rw [fits_cons] at fl
    have next : (if bits = 0 then 0 else x / 2 ^ (w - bits)) = x / 2 ^ (w - bits) := by
      split
      · rename_i zero
        rw [zero, Nat.sub_zero, Nat.div_eq_of_lt fl.1]
      · rfl
    have low : 2 ^ bits * x % 2 ^ w = 2 ^ bits * (x % 2 ^ (w - bits)) := by
      rw [wide, Nat.mul_mod_mul_left]
    have limb : 2 ^ bits * x % 2 ^ w ||| carry = 2 ^ bits * (x % 2 ^ (w - bits)) + carry := by
      rw [low, Nat.two_pow_add_eq_or_of_lt hc]
    have least := Nat.mod_lt x (Nat.two_pow_pos (w - bits))
    have bound : 2 ^ bits * (x % 2 ^ (w - bits)) + carry < 2 ^ w := by
      have := Nat.mul_le_mul_left (2 ^ bits) (Nat.succ_le_of_lt least)
      rw [Nat.mul_succ] at this
      omega
    have ⟨sum, length, fits⟩ := ih (carry := x / 2 ^ (w - bits))
      (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← wide]; exact fl.1)) fl.2
    simp only [shlBits, next, limb]
    refine ⟨?_, by simp [length], fits_cons.2 ⟨bound, fits⟩⟩
    have split := Nat.mod_add_div x (2 ^ (w - bits))
    simp only [value_cons, sum]
    generalize 2 ^ w = B at *
    generalize 2 ^ (w - bits) = C at *
    generalize 2 ^ bits = P at *
    subst wide
    grind

theorem value_shl {w : Nat} (hw : 0 < w) {l : List Nat} (fl : Fits (2 ^ w) l) (bits : Nat) :
    value (2 ^ w) (shl w l bits) = value (2 ^ w) l * 2 ^ bits := by
  unfold shl
  split
  · simp_all
  · have ⟨sum, _, _⟩ := shlBits_spec (Nat.mod_lt bits hw) (Nat.two_pow_pos _) fl
    rw [value_normal, value_append, value_replicate_zero, sum, List.length_replicate,
      Nat.zero_add, Nat.add_zero, ← Nat.mul_assoc, ← Nat.pow_mul, ← Nat.pow_add,
      Nat.div_add_mod, Nat.mul_comm]

/-- `Nat::shr` for less than one limb. -/
def shrBits (w bits : Nat) : List Nat → List Nat
  | [] => []
  | x :: l =>
    (x / 2 ^ bits ||| if bits = 0 then 0 else 2 ^ (w - bits) * l.headD 0 % 2 ^ w) ::
      shrBits w bits l

/-- `Nat::shr` -/
def shr (w : Nat) (l : List Nat) (bits : Nat) : List Nat :=
  normal (shrBits w (bits % w) (l.drop (bits / w)))

theorem shrBits_spec {w bits : Nat} (h : bits < w) {l : List Nat} (fl : Fits (2 ^ w) l) :
    value (2 ^ w) (shrBits w bits l) = value (2 ^ w) l / 2 ^ bits
      ∧ Fits (2 ^ w) (shrBits w bits l) := by
  have wide : 2 ^ w = 2 ^ (w - bits) * 2 ^ bits := by rw [← Nat.pow_add]; congr 1; omega
  induction l with
  | nil => simp [shrBits]
  | cons x l ih =>
    rw [fits_cons] at fl
    have ⟨sum, fits⟩ := ih fl.2
    have pos := Nat.two_pow_pos bits
    have least := Nat.mod_lt (l.headD 0) pos
    have down : x / 2 ^ bits < 2 ^ (w - bits) :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← wide]; exact fl.1)
    have above : (if bits = 0 then 0 else 2 ^ (w - bits) * l.headD 0 % 2 ^ w)
        = 2 ^ (w - bits) * (l.headD 0 % 2 ^ bits) := by
      rw [wide, Nat.mul_mod_mul_left]
      split
      · rename_i zero
        rw [zero, Nat.pow_zero, Nat.mod_one, Nat.mul_zero]
      · rfl
    have limb : (x / 2 ^ bits ||| if bits = 0 then 0 else 2 ^ (w - bits) * l.headD 0 % 2 ^ w)
        = 2 ^ (w - bits) * (l.headD 0 % 2 ^ bits) + x / 2 ^ bits := by
      rw [above, Nat.or_comm, Nat.two_pow_add_eq_or_of_lt down]
    have bound : 2 ^ (w - bits) * (l.headD 0 % 2 ^ bits) + x / 2 ^ bits < 2 ^ w := by
      have := Nat.mul_le_mul_left (2 ^ (w - bits)) (Nat.succ_le_of_lt least)
      rw [Nat.mul_succ, ← wide] at this
      omega
    simp only [shrBits, limb]
    refine ⟨?_, fits_cons.2 ⟨bound, fits⟩⟩
    simp only [value_cons, sum]
    -- The lowest bits of the rest are those of its first limb.
    have low : value (2 ^ w) l % 2 ^ bits = l.headD 0 % 2 ^ bits := by
      rw [headD_tail l, wide, Nat.mul_assoc, Nat.mul_left_comm, Nat.add_mul_mod_self_left]
    have split := Nat.div_add_mod (value (2 ^ w) l) (2 ^ bits)
    rw [low] at split
    generalize value (2 ^ w) l / 2 ^ bits = high at *
    generalize l.headD 0 % 2 ^ bits = first at *
    rw [← split, wide]
    have : x + 2 ^ (w - bits) * 2 ^ bits * (2 ^ bits * high + first)
        = x + 2 ^ bits * (2 ^ (w - bits) * (2 ^ bits * high + first)) := by grind
    rw [this, Nat.add_mul_div_left _ _ pos]
    grind

theorem value_shr {w : Nat} (hw : 0 < w) {l : List Nat} (fl : Fits (2 ^ w) l) (bits : Nat) :
    value (2 ^ w) (shr w l bits) = value (2 ^ w) l / 2 ^ bits := by
  have drop : value (2 ^ w) (l.drop (bits / w)) = value (2 ^ w) l / 2 ^ (w * (bits / w)) := by
    by_cases h : bits / w ≤ l.length
    · have split := value_split (B := 2 ^ w) h
      have low := value_lt (fits_take (bits / w) fl)
      rw [List.length_take, Nat.min_eq_left h] at low
      rw [split, Nat.pow_mul, Nat.add_mul_div_left _ _ (by exact Nat.lt_of_le_of_lt (Nat.zero_le _) low),
        Nat.div_eq_of_lt low, Nat.zero_add]
    · have small := value_lt fl
      have := Nat.pow_le_pow_right (Nat.two_pow_pos w) (show l.length ≤ bits / w by omega)
      rw [List.drop_eq_nil_of_le (by omega), Nat.pow_mul, Nat.div_eq_of_lt (by omega), value_nil]
  rw [shr, value_normal, (shrBits_spec (Nat.mod_lt bits hw) (fits_drop _ fl)).1, drop,
    Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.div_add_mod]

/-! ## Bitwise operations -/

/-- `Nat::bitwise`: one limb after the other, where a number that is shorter
continues with zeros. -/
def limbwise (operation : Nat → Nat → Nat) : List Nat → List Nat → List Nat
  | [], [] => []
  | x :: l, [] => operation x 0 :: limbwise operation l []
  | [], y :: r => operation 0 y :: limbwise operation [] r
  | x :: l, y :: r => operation x y :: limbwise operation l r

/-- An operation that computes every bit of the result from the same bits of the
operands gives the same if it is applied to the limbs. -/
theorem value_limbwise {w : Nat} {operation : Nat → Nat → Nat} {bit : Bool → Bool → Bool}
    (zero : bit false false = false)
    (correct : ∀ x y i, (operation x y).testBit i = bit (x.testBit i) (y.testBit i))
    {l r : List Nat} (fl : Fits (2 ^ w) l) (fr : Fits (2 ^ w) r) :
    value (2 ^ w) (limbwise operation l r)
      = operation (value (2 ^ w) l) (value (2 ^ w) r) := by
  have limb {x y : Nat} (hx : x < 2 ^ w) (hy : y < 2 ^ w) (a b : Nat) :
      operation x y + 2 ^ w * operation a b = operation (x + 2 ^ w * a) (y + 2 ^ w * b) := by
    have small : operation x y < 2 ^ w := Nat.lt_pow_two_of_testBit _ fun i hi => by
      have pow := Nat.pow_le_pow_right (show 0 < 2 by omega) hi
      rw [correct, Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega), zero]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [correct, Nat.add_comm, Nat.add_comm x, Nat.add_comm y,
      Nat.testBit_two_pow_mul_add _ small, Nat.testBit_two_pow_mul_add _ hx,
      Nat.testBit_two_pow_mul_add _ hy]
    split <;> rw [correct]
  have none : operation 0 0 = 0 := Nat.eq_of_testBit_eq fun i => by simp [correct, zero]
  fun_induction limbwise operation l r with
  | case1 => simp [none]
  | case2 x l ih =>
    rw [fits_cons] at fl
    simpa [ih fl.2 fr] using limb fl.1 (Nat.two_pow_pos w) (value (2 ^ w) l) 0
  | case3 y r ih =>
    rw [fits_cons] at fr
    simpa [ih fl fr.2] using limb (Nat.two_pow_pos w) fr.1 0 (value (2 ^ w) r)
  | case4 x l y r ih =>
    rw [fits_cons] at fl fr
    simpa [ih fl.2 fr.2] using limb fl.1 fr.1 (value (2 ^ w) l) (value (2 ^ w) r)

theorem fits_limbwise {w : Nat} {operation : Nat → Nat → Nat} {bit : Bool → Bool → Bool}
    (zero : bit false false = false)
    (correct : ∀ x y i, (operation x y).testBit i = bit (x.testBit i) (y.testBit i))
    {l r : List Nat} (fl : Fits (2 ^ w) l) (fr : Fits (2 ^ w) r) :
    Fits (2 ^ w) (limbwise operation l r) := by
  have small {x y : Nat} (hx : x < 2 ^ w) (hy : y < 2 ^ w) : operation x y < 2 ^ w :=
    Nat.lt_pow_two_of_testBit _ fun i hi => by
      have pow := Nat.pow_le_pow_right (show 0 < 2 by omega) hi
      rw [correct, Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega), zero]
  fun_induction limbwise operation l r with
  | case1 => simp
  | case2 x l ih =>
    rw [fits_cons] at fl ⊢
    exact ⟨small fl.1 (Nat.two_pow_pos w), ih fl.2 fr⟩
  | case3 y r ih =>
    rw [fits_cons] at fr ⊢
    exact ⟨small (Nat.two_pow_pos w) fr.1, ih fl fr.2⟩
  | case4 x l y r ih =>
    rw [fits_cons] at fl fr ⊢
    exact ⟨small fl.1 fr.1, ih fl.2 fr.2⟩

theorem value_and {w : Nat} {l r : List Nat} (fl : Fits (2 ^ w) l) (fr : Fits (2 ^ w) r) :
    value (2 ^ w) (normal (limbwise (· &&& ·) l r)) = value (2 ^ w) l &&& value (2 ^ w) r := by
  rw [value_normal]; exact value_limbwise (bit := and) rfl (by simp) fl fr

theorem value_or {w : Nat} {l r : List Nat} (fl : Fits (2 ^ w) l) (fr : Fits (2 ^ w) r) :
    value (2 ^ w) (normal (limbwise (· ||| ·) l r)) = value (2 ^ w) l ||| value (2 ^ w) r := by
  rw [value_normal]; exact value_limbwise (bit := or) rfl (by simp) fl fr

theorem value_xor {w : Nat} {l r : List Nat} (fl : Fits (2 ^ w) l) (fr : Fits (2 ^ w) r) :
    value (2 ^ w) (normal (limbwise (· ^^^ ·) l r)) = value (2 ^ w) l ^^^ value (2 ^ w) r := by
  rw [value_normal]; exact value_limbwise (bit := xor) rfl (by simp) fl fr

/-! ## Division -/

/-- `Nat::divide_by_limb`: the quotient, before leading zeros are dropped, and
the remainder. -/
def divideByLimb (B divisor : Nat) : List Nat → List Nat × Nat
  | [] => ([], 0)
  | x :: l =>
    let upper := divideByLimb B divisor l
    let value := upper.2 * B + x
    (value / divisor % B :: upper.1, value % divisor)

theorem divideByLimb_spec {d : Nat} (hd : 0 < d) {l : List Nat} (fl : Fits B l) :
    value B l = value B (divideByLimb B d l).1 * d + (divideByLimb B d l).2
      ∧ (divideByLimb B d l).2 < d ∧ Fits B (divideByLimb B d l).1 := by
  induction l with
  | nil => simp [divideByLimb, hd]
  | cons x l ih =>
    rw [fits_cons] at fl
    have ⟨sum, less, fits⟩ := ih fl.2
    simp only [divideByLimb]
    generalize divideByLimb B d l = upper at *
    have digit : (upper.2 * B + x) / d < B := by
      apply Nat.div_lt_of_lt_mul
      have := Nat.mul_le_mul_right B (Nat.succ_le_of_lt less)
      rw [Nat.succ_mul] at this
      omega
    refine ⟨?_, Nat.mod_lt _ hd, fits_cons.2 ⟨Nat.mod_lt _ (by omega), fits⟩⟩
    have split := Nat.mod_add_div (upper.2 * B + x) d
    rw [Nat.mod_eq_of_lt digit, value_cons, value_cons, sum]
    grind

/-- The loop that corrects a digit of the quotient: it is too large if it is
already so for the first two limbs of the divisor. -/
def correctDigit (B top next limb : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | digit + 1, left =>
    if left < B ∧ (digit + 1) * next > left * B + limb then
      correctDigit B top next limb digit (left + top)
    else digit + 1

/-- The estimate from the three leading limbs of the rest and the two leading
ones of the divisor. -/
def estimate (B top next r₂ r₁ r₀ : Nat) : Nat :=
  if r₂ = top then correctDigit B top next r₀ (B - 1) (r₁ + top)
  else correctDigit B top next r₀ ((r₂ * B + r₁) / top) ((r₂ * B + r₁) % top)

/-- Subtracts `digit * divisor`. The last part of the result says whether that
was too much. -/
def subtractRow (B digit : Nat) : List Nat → List Nat → Nat → List Nat × Bool
  | factor :: divisor, x :: rest, borrow =>
    let product := digit * factor + borrow
    let above := subtractRow B digit divisor rest
      (product / B + (decide (x < product % B)).toNat)
    ((x + B - product % B) % B :: above.1, above.2)
  | [], x :: rest, borrow => ((x + B - borrow) % B :: rest, decide (x < borrow))
  | _, [], _ => ([], false)

/-- One digit of the quotient, and what is left. `part` has one limb more than
the divisor. -/
def divideStep (B : Nat) (divisor part : List Nat) : Nat × List Nat :=
  let size := divisor.length
  let digit := estimate B divisor[size - 1]! divisor[size - 2]!
    part[size]! part[size - 1]! part[size - 2]!
  let rest := subtractRow B digit divisor part 0
  if rest.2 then
    let sum := addTo B (rest.1.take size) divisor false
    (digit - 1, sum.1 ++ [(rest.1[size]! + sum.2.toNat) % B])
  else (digit, rest.1)

/-- The loop over the digits, from the highest to the lowest. -/
def divideLimbs (B : Nat) (divisor : List Nat) : Nat → List Nat → List Nat × List Nat
  | 0, rest => ([], rest)
  | _ + 1, [] => ([], [])
  | count + 1, x :: rest =>
    let upper := divideLimbs B divisor count rest
    let all := x :: upper.2
    let step := divideStep B divisor (all.take (divisor.length + 1))
    (step.1 :: upper.1, step.2 ++ all.drop (divisor.length + 1))

/-- The correction never makes a digit smaller than it should be, and in the end
it is too large by at most one. Here `low` is what the limbs after the leading
ones mean, and `P` is their weight. -/
theorem correctDigit_spec {top next r₁₂ r₀ P low dlow : Nat} (positive : 0 < top)
    (hnext : next < B) (hlow : low < P) (hd : dlow < P) {digit left : Nat} (small : digit < B)
    (known : digit * top + left = r₁₂) (enough : (r₁₂ * B + r₀) * P + low
      < (digit + 1) * ((top * B + next) * P + dlow)) :
    let q := correctDigit B top next r₀ digit left
    q ≤ digit ∧ (r₁₂ * B + r₀) * P + low < (q + 1) * ((top * B + next) * P + dlow)
      ∧ q * ((top * B + next) * P + dlow)
        ≤ (r₁₂ * B + r₀) * P + low + ((top * B + next) * P + dlow) := by
  induction digit generalizing left with
  | zero => exact ⟨Nat.le_refl _, enough, by simp [correctDigit]⟩
  | succ digit ih =>
    have leading : r₁₂ * B = (digit + 1) * top * B + left * B := by rw [← known]; grind
    have product : (digit + 1) * (top * B + next)
        = (digit + 1) * top * B + (digit + 1) * next := by grind
    have whole : (digit + 1) * ((top * B + next) * P + dlow)
        = (digit + 1) * (top * B + next) * P + (digit + 1) * dlow := by grind
    simp only [correctDigit]
    split
    · rename_i wrong
      have better := ih (left := left + top) (by omega) (by rw [← known]; grind) (by
        -- `digit + 1` is too large already for the leading limbs.
        have : r₁₂ * B + r₀ + 1 ≤ (digit + 1) * (top * B + next) := by omega
        have := Nat.mul_le_mul_right P this
        rw [Nat.succ_mul (r₁₂ * B + r₀)] at this
        omega)
      exact ⟨by have := better.1; omega, better.2⟩
    · rename_i right
      refine ⟨Nat.le_refl _, enough, ?_⟩
      have weight : (digit + 1) * dlow ≤ B * P := Nat.mul_le_mul (by omega) (by omega)
      have wide : B * P ≤ (top * B + next) * P := by
        apply Nat.mul_le_mul_right
        have := Nat.mul_le_mul_right B positive
        omega
      by_cases h : left < B
      · have fine : (digit + 1) * next ≤ left * B + r₀ := by omega
        have : (digit + 1) * (top * B + next) ≤ r₁₂ * B + r₀ := by omega
        have := Nat.mul_le_mul_right P this
        omega
      · -- Then the digit is small enough whatever the next limb is.
        have divisor : (top * B + next) * P + dlow ≤ (top + 1) * (B * P) := by
          have := Nat.mul_le_mul_right P (Nat.succ_le_of_lt hnext)
          rw [Nat.succ_mul] at this
          have : (top * B + next) * P = top * (B * P) + next * P := by grind
          rw [Nat.succ_mul]
          omega
        have := Nat.mul_le_mul_left (digit + 1) divisor
        have : (digit + 1) * (top + 1) ≤ r₁₂ := by rw [← known, Nat.mul_succ]; omega
        have := Nat.mul_le_mul_right (B * P) this
        have : (digit + 1) * ((top + 1) * (B * P)) = (digit + 1) * (top + 1) * (B * P) := by grind
        have : (r₁₂ * B + r₀) * P = r₁₂ * (B * P) + r₀ * P := by grind
        omega

theorem estimate_spec {top next r₂ r₁ r₀ P low dlow : Nat} (positive : 0 < top)
    (hnext : next < B) (hlow : low < P) (hd : dlow < P) (hr₁ : r₁ < B) (hr₀ : r₀ < B)
    (less : ((r₂ * B + r₁) * B + r₀) * P + low < B * ((top * B + next) * P + dlow)) :
    let q := estimate B top next r₂ r₁ r₀
    q < B ∧ ((r₂ * B + r₁) * B + r₀) * P + low < (q + 1) * ((top * B + next) * P + dlow)
      ∧ q * ((top * B + next) * P + dlow)
        ≤ ((r₂ * B + r₁) * B + r₀) * P + low + ((top * B + next) * P + dlow) := by
  have hB : 0 < B := by omega
  dsimp only [estimate]
  split
  · rename_i equal
    have found := correctDigit_spec (r₁₂ := r₂ * B + r₁) (r₀ := r₀) positive hnext hlow hd
      (digit := B - 1) (left := r₁ + top) (by omega)
      (by
        rw [equal, Nat.sub_mul, Nat.mul_comm top B]
        have := Nat.mul_le_mul_right top hB
        omega)
      (by rw [Nat.sub_add_cancel hB]; exact less)
    exact ⟨by have := found.1; omega, found.2⟩
  · have split := Nat.div_add_mod (r₂ * B + r₁) top
    have least := Nat.mod_lt (r₂ * B + r₁) positive
    have quotient : (r₂ * B + r₁) / top < B := by
      have : r₂ < top + 1 := by
        have : (top * B + next) * P + dlow < (top + 1) * (B * P) := by
          have := Nat.mul_le_mul_right P (Nat.succ_le_of_lt hnext)
          rw [Nat.succ_mul] at this
          have : (top * B + next) * P = top * (B * P) + next * P := by grind
          rw [Nat.succ_mul]
          omega
        have := Nat.mul_lt_mul_of_pos_left this hB
        have : ((r₂ * B + r₁) * B + r₀) * P = r₂ * (B * (B * P)) + (r₁ * B + r₀) * P := by grind
        have : B * ((top + 1) * (B * P)) = (top + 1) * (B * (B * P)) := by grind
        exact Nat.lt_of_mul_lt_mul_right (a := B * (B * P)) (by omega)
      apply Nat.div_lt_of_lt_mul
      have := Nat.mul_le_mul_right B (show r₂ + 1 ≤ top by omega)
      rw [Nat.succ_mul] at this
      omega
    have found := correctDigit_spec (r₁₂ := r₂ * B + r₁) (r₀ := r₀) positive hnext hlow hd
      (digit := (r₂ * B + r₁) / top) (left := (r₂ * B + r₁) % top) quotient
      (by rw [Nat.mul_comm]; exact split)
      (by
        have : r₂ * B + r₁ + 1 ≤ ((r₂ * B + r₁) / top + 1) * top := by
          rw [Nat.succ_mul, Nat.mul_comm _ top]; omega
        have := Nat.mul_le_mul_right (B * P) this
        have more : ((r₂ * B + r₁) / top + 1) * ((top * B + next) * P + dlow)
          = ((r₂ * B + r₁) / top + 1) * top * (B * P)
            + ((r₂ * B + r₁) / top + 1) * (next * P + dlow) := by grind
        have : ((r₂ * B + r₁) * B + r₀) * P = (r₂ * B + r₁) * (B * P) + r₀ * P := by grind
        have := Nat.mul_le_mul_right P (Nat.succ_le_of_lt hr₀)
        rw [Nat.succ_mul] at *
        omega)
    exact ⟨by have := found.1; omega, found.2⟩

theorem subtractRow_spec (hB : 0 < B) {digit : Nat} (hq : digit < B) {divisor part : List Nat}
    {borrow : Nat} (hb : borrow < B) (fd : Fits B divisor) (fp : Fits B part)
    (h : part.length = divisor.length + 1) :
    value B (subtractRow B digit divisor part borrow).1 + digit * value B divisor + borrow
        = value B part
          + B ^ part.length * (subtractRow B digit divisor part borrow).2.toNat
      ∧ Fits B (subtractRow B digit divisor part borrow).1
      ∧ (subtractRow B digit divisor part borrow).1.length = part.length := by
  -- One limb: `low` is subtracted from `x`.
  have limb {x low : Nat} (hx : x < B) (hl : low < B) :
      (x + B - low) % B + low = x + B * (decide (x < low)).toNat := by
    by_cases under : x < low
    · rw [Nat.mod_eq_of_lt (by omega)]; simp [under]; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; simp [under]; omega
  induction divisor generalizing part borrow with
  | nil =>
    match part, h with
    | [x], _ =>
      rw [fits_cons] at fp
      have := limb fp.1 hb
      simp [subtractRow, Nat.mod_lt _ hB, this]
  | cons factor divisor ih =>
    cases part with
    | nil => simp at h
    | cons x part =>
      rw [fits_cons] at fd fp
      have product := Nat.mod_add_div (digit * factor + borrow) B
      have least := Nat.mod_lt (digit * factor + borrow) hB
      have step := limb fp.1 least
      have most : digit * factor + borrow ≤ (B - 1) * B := by
        have := Nat.mul_le_mul (show digit ≤ B - 1 by omega) (show factor ≤ B - 1 by omega)
        have : (B - 1) * B = (B - 1) * (B - 1) + (B - 1) := by
          rw [← Nat.mul_succ]; congr 1; omega
        omega
      -- The next borrow is a limb, too: if the upper half of the product is as
      -- large as possible, then the lower half is zero.
      have next : (digit * factor + borrow) / B
          + (decide (x < (digit * factor + borrow) % B)).toNat < B := by
        have upper : (digit * factor + borrow) / B ≤ B - 1 := by
          have := Nat.div_le_div_right (c := B) most
          rwa [Nat.mul_div_cancel _ hB] at this
        by_cases top : (digit * factor + borrow) / B = B - 1
        · rw [top, Nat.mul_comm B] at product
          have : (digit * factor + borrow) % B = 0 := by omega
          simp [this, top]; omega
        · have := Bool.toNat_le (decide (x < (digit * factor + borrow) % B))
          omega
      have ⟨sum, fits, length⟩ := ih (part := part) next fd.2 fp.2 (by simpa using h)
      simp only [subtractRow]
      generalize (decide (x < (digit * factor + borrow) % B)).toNat = under at *
      refine ⟨?_, fits_cons.2 ⟨Nat.mod_lt _ hB, fits⟩, by rw [List.length_cons, length]; simp⟩
      simp only [value_cons, List.length_cons, Nat.pow_succ]
      generalize subtractRow B digit divisor part _ = above at *
      generalize (digit * factor + borrow) / B = high at *
      generalize (digit * factor + borrow) % B = low at *
      generalize (x + B - low) % B = result at *
      have sum := congrArg (B * ·) sum
      grind

/-- The last limb, the one before it, and what comes before these. -/
theorem value_top_two {l : List Nat} {n} (h : l.length = n + 2) :
    value B l = (l[n + 1]! * B + l[n]!) * B ^ n + value B (l.take n) := by
  have split := value_split (B := B) (show n ≤ l.length by omega)
  have rest : l.drop n = [l[n]!, l[n + 1]!] := by
    apply List.ext_getElem (by simp; omega)
    intro i hi _
    have : i = 0 ∨ i = 1 := by simp at hi; omega
    rcases this with rfl | rfl <;> simp [getElem!_pos, h]
  rw [split, rest]
  simp only [value_cons, value_nil]
  grind

theorem value_top_three {l : List Nat} {n} (h : l.length = n + 3) :
    value B l = ((l[n + 2]! * B + l[n + 1]!) * B + l[n]!) * B ^ n + value B (l.take n) := by
  have split := value_split (B := B) (show n ≤ l.length by omega)
  have rest : l.drop n = [l[n]!, l[n + 1]!, l[n + 2]!] := by
    apply List.ext_getElem (by simp; omega)
    intro i hi _
    have : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
    rcases this with rfl | rfl | rfl <;> simp [getElem!_pos, h]
  rw [split, rest]
  simp only [value_cons, value_nil]
  grind

theorem fits_get {l : List Nat} (hB : 0 < B) (h : Fits B l) (i : Nat) : l[i]! < B := by
  by_cases hi : i < l.length
  · rw [getElem!_pos l i hi]; exact h _ (List.getElem_mem hi)
  · rw [getElem!_neg l i hi]; exact hB

/-- A step finds the digit and what is left, if the digit is a single limb. -/
theorem divideStep_spec (hB : 1 < B) {divisor part : List Nat} (size : 2 ≤ divisor.length)
    (positive : 0 < divisor[divisor.length - 1]!) (fd : Fits B divisor) (fp : Fits B part)
    (h : part.length = divisor.length + 1) (less : value B part < B * value B divisor) :
    (divideStep B divisor part).1 * value B divisor + value B (divideStep B divisor part).2
        = value B part
      ∧ value B (divideStep B divisor part).2 < value B divisor
      ∧ (divideStep B divisor part).1 < B
      ∧ Fits B (divideStep B divisor part).2
      ∧ (divideStep B divisor part).2.length = part.length := by
  have pos : 0 < B := by omega
  obtain ⟨n, hn⟩ : ∃ n, divisor.length = n + 2 := ⟨divisor.length - 2, by omega⟩
  have hp : part.length = n + 3 := by omega
  have dv := value_top_two (B := B) hn
  have pv := value_top_three (B := B) hp
  have dl := value_lt (fits_take n fd)
  have pl := value_lt (fits_take n fp)
  rw [List.length_take, Nat.min_eq_left (by omega)] at dl pl
  have ⟨digit, large, notTooLarge⟩ := estimate_spec (P := B ^ n)
    (top := divisor[n + 1]!) (next := divisor[n]!)
    (r₂ := part[n + 2]!) (r₁ := part[n + 1]!) (r₀ := part[n]!)
    (by rw [hn] at positive; simpa using positive) (fits_get pos fd _) pl dl
    (fits_get pos fp _) (fits_get pos fp _) (by rw [← pv, ← dv]; exact less)
  rw [← pv, ← dv] at large notTooLarge
  unfold divideStep
  simp only [hn, show n + 2 - 1 = n + 1 by omega, Nat.add_sub_cancel]
  generalize estimate B divisor[n + 1]! divisor[n]! part[n + 2]! part[n + 1]! part[n]! = q at *
  have ⟨sum, fits, length⟩ := subtractRow_spec pos digit pos fd fp h
  have low := value_lt fits
  rw [length] at low
  generalize subtractRow B q divisor part 0 = rest at *
  cases under : rest.2 with
  | false =>
    simp [under] at sum ⊢
    refine ⟨by omega, ?_, digit, fits, length⟩
    rw [Nat.succ_mul] at large
    omega
  | true =>
    simp only [under, ↓reduceIte, Bool.toNat_true, Nat.mul_one, Nat.add_zero] at sum ⊢
    have one : 0 < q := by
      cases q with
      | zero => simp at sum; omega
      | succ => omega
    have less : (q - 1) * value B divisor + value B divisor = q * value B divisor := by
      rw [← Nat.succ_mul]; congr 1; omega
    -- Adding the divisor again gives what is left, and a carry that is dropped.
    have takes : (rest.1.take (n + 2)).length = divisor.length := by
      rw [List.length_take]; omega
    have ⟨back, backFits, backLength⟩ := addTo_spec (carry := false) pos
      (fits_take (n + 2) fits) fd (by omega)
    have split := value_split (B := B) (show n + 2 ≤ rest.1.length by omega)
    have last : rest.1.drop (n + 2) = [rest.1[n + 2]!] := by
      apply List.ext_getElem (by simp; omega)
      intro i hi _
      have : i = 0 := by simp at hi; omega
      subst this
      simp [getElem!_pos, length, hp]
    rw [last] at split
    rw [takes, hn] at back
    have top := fits_get pos fits (n + 2)
    simp only [value_cons, value_nil, Nat.mul_zero, Nat.add_zero] at split
    generalize addTo B (rest.1.take (n + 2)) divisor false = again at *
    generalize rest.1[n + 2]! = t at *
    have small := value_lt backFits
    rw [backLength, takes, hn] at small
    have power : B ^ part.length = B ^ (n + 2) * B := by rw [hp, Nat.pow_succ]
    have carry := Bool.toNat_le again.2
    simp at back
    have total : value B again.1 + B ^ (n + 2) * (t + again.2.toNat)
        = value B part + B ^ (n + 2) * B - (q - 1) * value B divisor := by
      rw [Nat.mul_add]; omega
    have overflow : B ≤ t + again.2.toNat := by
      apply Nat.le_of_lt_succ
      apply Nat.lt_of_mul_lt_mul_left (a := B ^ (n + 2))
      rw [Nat.mul_succ]
      omega
    have wrapped : (t + again.2.toNat) % B = 0 := by
      have : t + again.2.toNat = B := by omega
      rw [this, Nat.mod_self]
    rw [wrapped]
    have result : value B (again.1 ++ [0]) = value B again.1 := by simp [value_append]
    have : t + again.2.toNat = B := by omega
    rw [this] at total
    rw [result]
    refine ⟨by omega, ?_, by omega, by simp [backFits, pos], by simp; omega⟩
    rw [Nat.succ_mul] at large
    omega

/-- The loop finds `count` digits, if what lies above them is less than the
divisor. -/
theorem divideLimbs_spec (hB : 1 < B) {divisor : List Nat} (size : 2 ≤ divisor.length)
    (positive : 0 < divisor[divisor.length - 1]!) (fd : Fits B divisor) {count : Nat}
    {rest : List Nat} (fr : Fits B rest) (h : rest.length = count + divisor.length)
    (less : value B (rest.drop count) < value B divisor) :
    value B (divideLimbs B divisor count rest).1 * value B divisor
          + value B (divideLimbs B divisor count rest).2 = value B rest
      ∧ value B (divideLimbs B divisor count rest).2 < value B divisor
      ∧ Fits B (divideLimbs B divisor count rest).1
      ∧ Fits B (divideLimbs B divisor count rest).2
      ∧ (divideLimbs B divisor count rest).2.length = rest.length := by
  have pos : 0 < B := by omega
  induction count generalizing rest with
  | zero => simpa [divideLimbs, fr] using less
  | succ count ih =>
    cases rest with
    | nil => simp at h; omega
    | cons x rest =>
      rw [fits_cons] at fr
      have ⟨sum, left, fq, fl, length⟩ := ih fr.2 (by simp at h; omega) (by simpa using less)
      simp only [divideLimbs]
      generalize divideLimbs B divisor count rest = upper at *
      have all : Fits B (x :: upper.2) := fits_cons.2 ⟨fr.1, fl⟩
      have bound : value B (x :: upper.2) < B * value B divisor := by
        have := Nat.mul_le_mul_left B left
        rw [Nat.mul_succ] at this
        rw [value_cons]
        omega
      have long : divisor.length + 1 ≤ (x :: upper.2).length := by simp at h ⊢; omega
      have split := value_split (B := B) long
      have full : ((x :: upper.2).take (divisor.length + 1)).length = divisor.length + 1 := by
        rw [List.length_take]; omega
      -- Nothing is left above the part that the step looks at.
      have above : value B ((x :: upper.2).drop (divisor.length + 1)) = 0 := by
        apply Classical.byContradiction
        intro some
        have := Nat.mul_le_mul_left (B ^ (divisor.length + 1)) (Nat.pos_of_ne_zero some)
        have := Nat.mul_le_mul_left B (Nat.le_of_lt (value_lt fd))
        rw [Nat.pow_succ, Nat.mul_comm (B ^ divisor.length)] at *
        omega
      rw [above, Nat.mul_zero, Nat.add_zero] at split
      have ⟨sum', left', digit, fits', length'⟩ := divideStep_spec hB size positive fd
        (fits_take (divisor.length + 1) all) full (by rw [← split]; exact bound)
      rw [← split] at sum'
      have fa := fits_drop (divisor.length + 1) all
      have la := List.length_drop (i := divisor.length + 1) (l := x :: upper.2)
      generalize (x :: upper.2).drop (divisor.length + 1) = high at *
      generalize divideStep B divisor ((x :: upper.2).take (divisor.length + 1)) = step at *
      have low : value B (step.2 ++ high) = value B step.2 := by
        rw [value_append, above, Nat.mul_zero, Nat.add_zero]
      refine ⟨?_, by rw [low]; exact left', fits_cons.2 ⟨digit, fq⟩, fits_append.2 ⟨fits', fa⟩, ?_⟩
      · rw [low, value_cons, value_cons, ← sum]
        rw [value_cons] at sum'
        grind
      · simp only [List.length_append, List.length_cons] at *; omega

/-- `Nat::div_rem`: quotient and remainder of numbers with limbs of `w` bits. -/
def divRem (w : Nat) (l r : List Nat) : List Nat × List Nat :=
  if r = [] ∨ cmp l r = .lt then ([], l)
  else if r.length = 1 then
    let found := divideByLimb (2 ^ w) r[0]! l
    (normal found.1, normal [found.2])
  else
    -- Afterwards the highest bit of the divisor is set.
    let shift := w - 1 - r[r.length - 1]!.log2
    let divisor := shl w r shift
    let rest := shl w l shift
    let rest := rest ++ List.replicate (l.length + 1 - rest.length) 0
    let found := divideLimbs (2 ^ w) divisor (rest.length - divisor.length) rest
    (normal found.1, shr w (normal found.2) shift)

theorem fits_shl {w bits : Nat} (hw : 0 < w) {l : List Nat} (fl : Fits (2 ^ w) l) :
    Fits (2 ^ w) (shl w l bits) := by
  unfold shl
  split
  · simp
  · refine fits_normal (fits_append.2 ⟨fun x m => ?_,
      (shlBits_spec (Nat.mod_lt bits hw) (Nat.two_pow_pos _) fl).2.2⟩)
    rw [List.eq_of_mem_replicate m]; exact Nat.two_pow_pos w

theorem fits_shr {w bits : Nat} (hw : 0 < w) {l : List Nat} (fl : Fits (2 ^ w) l) :
    Fits (2 ^ w) (shr w l bits) :=
  fits_normal (shrBits_spec (Nat.mod_lt bits hw) (fits_drop _ fl)).2

theorem normal_shl {w bits : Nat} {l : List Nat} : Normal (shl w l bits) := by
  unfold shl
  split
  · simp [Normal]
  · exact normal_normal _

theorem last_pos {l : List Nat} (n : Normal l) (h : 0 < l.length) : 0 < l[l.length - 1]! := by
  apply Nat.pos_of_ne_zero
  intro zero
  apply n
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  rw [getElem!_pos l _ (by omega)] at zero
  rw [zero]

theorem shorter {l r : List Nat} (hB : 0 < B) (fl : Fits B l) (nr : Normal r)
    (le : value B r ≤ value B l) : r.length ≤ l.length :=
  length_le hB nr (Nat.lt_of_le_of_lt le (value_lt fl))

/-- The divisor after the shift: as long as before and at least `2 ^ shift`
times the weight of its highest limb. -/
theorem shifted_divisor {w : Nat} (hw : 0 < w) {r : List Nat} (fr : Fits (2 ^ w) r)
    (nr : Normal r) (n : Nat) (h : r.length = n + 1) :
    let shift := w - 1 - r[n]!.log2
    shift < w ∧ (shl w r shift).length = r.length
      ∧ 2 ^ shift * (2 ^ w) ^ n ≤ value (2 ^ w) r * 2 ^ shift := by
  have pos := Nat.two_pow_pos w
  have topPos : 0 < r[n]! := by
    have := last_pos nr (by omega)
    rwa [h, Nat.add_sub_cancel] at this
  have topLess := fits_get pos fr n
  have split := value_split (B := 2 ^ w) (show n ≤ r.length by omega)
  have last : r.drop n = [r[n]!] := by
    apply List.ext_getElem (by simp; omega)
    intro i hi _
    have : i = 0 := by simp at hi; omega
    subst this
    simp [getElem!_pos, h]
  have low := value_lt (fits_take n fr)
  rw [List.length_take, Nat.min_eq_left (by omega)] at low
  rw [last] at split
  simp only [value_cons, value_nil, Nat.mul_zero, Nat.add_zero] at split
  generalize r[n]! = top at *
  have log : top.log2 < w := (Nat.log2_lt (by omega)).2 topLess
  have high : top < 2 ^ (top.log2 + 1) := Nat.lt_log2_self
  dsimp only
  generalize shift_ : w - 1 - top.log2 = shift
  have powers : 2 ^ (top.log2 + 1) * 2 ^ shift = 2 ^ w := by rw [← Nat.pow_add]; congr 1; omega
  have least : (2 ^ w) ^ n ≤ value (2 ^ w) r := by
    have := Nat.mul_le_mul_left ((2 ^ w) ^ n) topPos
    omega
  have most : value (2 ^ w) r * 2 ^ shift < (2 ^ w) ^ (n + 1) := by
    have : value (2 ^ w) r < (2 ^ w) ^ n * 2 ^ (top.log2 + 1) := by
      have := Nat.mul_le_mul_left ((2 ^ w) ^ n) high
      rw [Nat.mul_succ] at this
      omega
    have := Nat.mul_lt_mul_of_pos_right this (Nat.two_pow_pos shift)
    rwa [Nat.mul_assoc, powers, ← Nat.pow_succ] at this
  have scaled := Nat.mul_le_mul_right (2 ^ shift) least
  refine ⟨by omega, ?_, by rw [Nat.mul_comm]; exact scaled⟩
  have upper := length_le pos (normal_shl (w := w) (bits := shift) (l := r))
    (by rw [value_shl hw fr]; exact most)
  have lower : ¬(shl w r shift).length ≤ n := fun short => by
    have less := value_lt (fits_shl (bits := shift) hw fr)
    rw [value_shl hw fr] at less
    have := Nat.pow_le_pow_right pos short
    have := Nat.le_mul_of_pos_right ((2 ^ w) ^ n) (Nat.two_pow_pos shift)
    omega
  omega

theorem divRem_spec {w : Nat} (hw : 0 < w) {l r : List Nat} (fl : Fits (2 ^ w) l)
    (fr : Fits (2 ^ w) r) (nl : Normal l) (nr : Normal r) :
    value (2 ^ w) (divRem w l r).1 = value (2 ^ w) l / value (2 ^ w) r
      ∧ value (2 ^ w) (divRem w l r).2 = value (2 ^ w) l % value (2 ^ w) r
      ∧ Fits (2 ^ w) (divRem w l r).1 ∧ Fits (2 ^ w) (divRem w l r).2
      ∧ Normal (divRem w l r).1 ∧ Normal (divRem w l r).2 := by
  have pos := Nat.two_pow_pos w
  have wide : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have order := cmp_eq pos fl fr nl nr
  have none : Normal [] := by simp [Normal]
  unfold divRem
  split
  · rename_i small
    rcases small with empty | less
    · simp [empty, fl, nl, none]
    · rw [less] at order
      have less := Nat.compare_eq_lt.1 order.symm
      simp [Nat.div_eq_of_lt less, Nat.mod_eq_of_lt less, fl, nl, none]
  · rename_i large
    have some : r ≠ [] := fun h => large (.inl h)
    have some := List.length_pos_iff.2 some
    have le : value (2 ^ w) r ≤ value (2 ^ w) l := by
      apply Nat.le_of_not_lt
      intro less
      exact large (.inr (by rw [order]; exact Nat.compare_eq_lt.2 less))
    have length := shorter pos fl nr le
    split
    · rename_i single
      obtain ⟨d, rfl⟩ : ∃ d, r = [d] := by
        match r, single with
        | [d], _ => exact ⟨d, rfl⟩
      have positive := last_pos nr (by simp)
      simp at positive
      have ⟨sum, less, fits⟩ := divideByLimb_spec positive fl
      rw [show ([d] : List Nat)[0]! = d from rfl]
      generalize divideByLimb (2 ^ w) d l = found at *
      have rest : Fits (2 ^ w) [found.2] := by
        simp at fr ⊢; omega
      refine ⟨?_, ?_, fits_normal fits, fits_normal rest, normal_normal _, normal_normal _⟩
      · rw [value_normal, sum]
        simp only [value_cons, value_nil, Nat.mul_zero, Nat.add_zero]
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ positive, Nat.div_eq_of_lt less]; omega
      · rw [value_normal, sum]
        simp only [value_cons, value_nil, Nat.mul_zero, Nat.add_zero]
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt less]
    · rename_i several
      obtain ⟨n, hn⟩ : ∃ n, r.length = n + 1 := ⟨r.length - 1, by omega⟩
      have ⟨small, same, weight⟩ := shifted_divisor hw fr nr n hn
      dsimp only
      rw [show r.length - 1 = n by omega]
      generalize w - 1 - r[n]!.log2 = shift at *
      have dv := value_shl hw fr shift
      have df := fits_shl (bits := shift) hw fr
      have dn := normal_shl (w := w) (bits := shift) (l := r)
      have rv := value_shl hw fl shift
      have rf := fits_shl (bits := shift) hw fl
      have rn := normal_shl (w := w) (bits := shift) (l := l)
      generalize shl w r shift = divisor at *
      generalize shl w l shift = rest at *
      have limit : value (2 ^ w) l * 2 ^ shift < (2 ^ w) ^ l.length * 2 ^ shift :=
        Nat.mul_lt_mul_of_pos_right (value_lt fl) (Nat.two_pow_pos _)
      have fitting : rest.length ≤ l.length + 1 := length_le pos rn (by
        rw [rv, Nat.pow_succ]
        have := Nat.mul_le_mul_left ((2 ^ w) ^ l.length)
          (Nat.pow_le_pow_right (show 0 < 2 by omega) (Nat.le_of_lt small))
        omega)
      have padded : (rest ++ List.replicate (l.length + 1 - rest.length) 0).length
          = l.length + 1 := by simp; omega
      have pv : value (2 ^ w) (rest ++ List.replicate (l.length + 1 - rest.length) 0)
          = value (2 ^ w) l * 2 ^ shift := by simp [value_append, rv]
      have pf : Fits (2 ^ w) (rest ++ List.replicate (l.length + 1 - rest.length) 0) :=
        fits_append.2 ⟨rf, fun x m => by rw [List.eq_of_mem_replicate m]; exact pos⟩
      generalize rest ++ List.replicate (l.length + 1 - rest.length) 0 = dividend at *
      have above : value (2 ^ w) (dividend.drop (dividend.length - divisor.length))
          < value (2 ^ w) divisor := by
        have split := value_split (B := 2 ^ w) (Nat.sub_le dividend.length divisor.length)
        apply Nat.lt_of_mul_lt_mul_left (a := (2 ^ w) ^ (dividend.length - divisor.length))
        have total : (2 ^ w) ^ (dividend.length - divisor.length) * (2 ^ shift * (2 ^ w) ^ n)
            = (2 ^ w) ^ l.length * 2 ^ shift := by
          rw [Nat.mul_left_comm, ← Nat.pow_add, Nat.mul_comm]
          congr 2; omega
        have := Nat.mul_le_mul_left ((2 ^ w) ^ (dividend.length - divisor.length)) weight
        rw [dv]
        omega
      have ⟨sum, less, fq, fs, _⟩ := divideLimbs_spec wide (by omega)
        (last_pos dn (by omega)) df pf (by omega) above
      generalize divideLimbs (2 ^ w) divisor (dividend.length - divisor.length) dividend = found
        at *
      have positive : 0 < value (2 ^ w) divisor := by omega
      have quotient : value (2 ^ w) found.1 = value (2 ^ w) dividend / value (2 ^ w) divisor := by
        rw [← sum, Nat.add_comm, Nat.add_mul_div_right _ _ positive, Nat.div_eq_of_lt less]; omega
      have remainder : value (2 ^ w) found.2 = value (2 ^ w) dividend % value (2 ^ w) divisor := by
        rw [← sum, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt less]
      refine ⟨?_, ?_, fits_normal fq, fits_shr hw (fits_normal fs), normal_normal _,
        normal_normal _⟩
      · rw [value_normal, quotient, pv, dv, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _)]
      · rw [value_shr hw (fits_normal fs), value_normal, remainder, pv, dv, Nat.mul_mod_mul_right,
          Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

/-! ## Greatest common divisor and powers -/

/-- `Nat::gcd`. The first argument bounds the number of divisions; there is no
answer if that is not enough. -/
def gcd (w : Nat) : Nat → List Nat → List Nat → Option (List Nat)
  | 0, _, _ => none
  | steps + 1, l, r => if r = [] then some l else gcd w steps r (divRem w l r).2

theorem gcd_spec {w : Nat} (hw : 0 < w) {steps : Nat} {l r : List Nat} (fl : Fits (2 ^ w) l)
    (fr : Fits (2 ^ w) r) (nl : Normal l) (nr : Normal r) (enough : value (2 ^ w) r < steps) :
    ∃ g, gcd w steps l r = some g ∧ Fits (2 ^ w) g ∧ Normal g
      ∧ value (2 ^ w) g = Nat.gcd (value (2 ^ w) l) (value (2 ^ w) r) := by
  induction steps generalizing l r with
  | zero => omega
  | succ steps ih =>
    unfold gcd
    split
    · rename_i empty
      exact ⟨l, rfl, fl, nl, by simp [empty]⟩
    · rename_i some
      have positive := value_pos (Nat.two_pow_pos w) nr some
      have ⟨_, rest, _, ff, _, fn⟩ := divRem_spec hw fl fr nl nr
      have less := Nat.mod_lt (value (2 ^ w) l) positive
      have ⟨g, found, gf, gn, equal⟩ := ih fr ff nr fn (by rw [rest]; omega)
      refine ⟨g, found, gf, gn, ?_⟩
      rw [equal, rest, Nat.gcd_comm _ (_ % _), ← Nat.gcd_rec, Nat.gcd_comm]

/-- `Nat::pow`: `result * square ^ exponent`, one bit of the exponent after the other. -/
def pow (B : Nat) (exponent : Nat) (result square : List Nat) : List Nat :=
  let result := if exponent % 2 = 1 then mul B result square else result
  if exponent / 2 = 0 then result else pow B (exponent / 2) result (mul B square square)
termination_by exponent

theorem fits_mul (hB : 1 < B) {l r : List Nat} (fl : Fits B l) (fr : Fits B r) :
    Fits B (mul B l r) := fits_normal (multiply_spec hB fl fr).2.2.2

theorem value_pow (hB : 1 < B) {exponent : Nat} {result square : List Nat}
    (fr : Fits B result) (fs : Fits B square) :
    value B (pow B exponent result square) = value B result * value B square ^ exponent := by
  fun_induction pow B exponent result square with
  | case1 exponent result square next last =>
    have : exponent = 0 ∨ exponent = 1 := by omega
    rcases this with rfl | rfl
    · simp [next]
    · simp [next, value_mul hB fr fs]
  | case2 exponent result square next more ih =>
    have fits : Fits B next := by
      simp only [next]; split
      · exact fits_mul hB fr fs
      · exact fr
    have same : value B next = value B result * value B square ^ (exponent % 2) := by
      simp only [next]; split
      · rename_i odd
        rw [value_mul hB fr fs, odd, Nat.pow_one]
      · have : exponent % 2 = 0 := by omega
        rw [this, Nat.pow_zero, Nat.mul_one]
    rw [ih fits (fits_mul hB fs fs), same, value_mul hB fs fs, ← Nat.pow_two, ← Nat.pow_mul,
      Nat.mul_assoc, ← Nat.pow_add, Nat.mod_add_div]

/-! ## Decimal digits -/

/-- Multiplies in place and adds a limb. -/
def scale (B factor : Nat) : List Nat → Nat → List Nat
  | [], carry => if carry = 0 then [] else [carry]
  | x :: l, carry =>
    let value := x * factor + carry
    value % B :: scale B factor l (value / B)

theorem scale_spec {factor : Nat} (hf : factor < B) {l : List Nat} (fl : Fits B l)
    {carry : Nat} (hc : carry < B) :
    value B (scale B factor l carry) = value B l * factor + carry
      ∧ Fits B (scale B factor l carry) := by
  induction l generalizing carry with
  | nil => unfold scale; split <;> simp_all
  | cons x l ih =>
    rw [fits_cons] at fl
    have next := carry_lt fl.1 hf hc (show 0 < B by omega)
    rw [Nat.add_zero] at next
    have ⟨sum, fits⟩ := ih fl.2 next
    refine ⟨?_, fits_cons.2 ⟨Nat.mod_lt _ (by omega), fits⟩⟩
    have split := Nat.mod_add_div (x * factor + carry) B
    simp only [scale, value_cons, sum]
    grind

/-- What decimal digits mean, the highest first. -/
def ofDigits (digits : List Nat) : Nat := digits.foldl (fun value digit => value * 10 + digit) 0

theorem foldl_digits (digits : List Nat) (start : Nat) :
    digits.foldl (fun value digit => value * 10 + digit) start
      = start * 10 ^ digits.length + ofDigits digits := by
  unfold ofDigits
  induction digits generalizing start with
  | nil => simp
  | cons digit digits ih =>
    simp only [List.foldl_cons, List.length_cons, Nat.pow_succ]
    rw [ih, ih (0 * 10 + digit)]
    grind

theorem ofDigits_append (l r : List Nat) :
    ofDigits (l ++ r) = ofDigits l * 10 ^ r.length + ofDigits r := by
  rw [ofDigits, List.foldl_append, foldl_digits]; rfl

theorem ofDigits_lt {digits : List Nat} (h : ∀ digit ∈ digits, digit < 10) :
    ofDigits digits < 10 ^ digits.length := by
  induction digits with
  | nil => simp [ofDigits]
  | cons digit digits ih =>
    have rest := ih fun d m => h d (List.mem_cons_of_mem _ m)
    have first := Nat.mul_le_mul_right (10 ^ digits.length) (h digit List.mem_cons_self)
    rw [ofDigits, List.foldl_cons, foldl_digits, List.length_cons, Nat.pow_succ, Nat.zero_mul,
      Nat.zero_add]
    rw [Nat.succ_mul] at first
    omega

/-- Digits that are read at once. -/
def chunkDigits : Nat := 19

/-- Continues with `count` chunks of digits. -/
def readChunks (B : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, limbs => limbs
  | count + 1, digits, limbs =>
    readChunks B count (digits.drop chunkDigits)
      (scale B (10 ^ chunkDigits) limbs (ofDigits (digits.take chunkDigits)))

/-- `Nat::from_decimal`. The first chunk is the one that may be shorter. -/
def fromDecimal (B : Nat) (digits : List Nat) : List Nat :=
  let first := digits.length % chunkDigits
  normal (readChunks B (digits.length / chunkDigits) (digits.drop first)
    (scale B (10 ^ chunkDigits) [] (ofDigits (digits.take first))))

theorem fromDecimal_spec (hB : 10 ^ chunkDigits < B) {digits : List Nat}
    (h : ∀ digit ∈ digits, digit < 10) : value B (fromDecimal B digits) = ofDigits digits
      ∧ Fits B (fromDecimal B digits) := by
  have chunk {digits : List Nat} (h : ∀ digit ∈ digits, digit < 10) {n} (hn : n ≤ chunkDigits) :
      ofDigits (digits.take n) < B := by
    have less := ofDigits_lt fun d m => h d (List.mem_of_mem_take (i := n) m)
    have := Nat.pow_le_pow_right (show 0 < 10 by omega)
      (Nat.le_trans (List.length_take_le n digits) hn)
    omega
  have loop {count : Nat} {digits limbs : List Nat} (h : ∀ digit ∈ digits, digit < 10)
      (length : digits.length = chunkDigits * count) (fits : Fits B limbs) :
      value B (readChunks B count digits limbs)
          = value B limbs * 10 ^ digits.length + ofDigits digits
        ∧ Fits B (readChunks B count digits limbs) := by
    induction count generalizing digits limbs with
    | zero =>
      have : digits = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [readChunks, this, ofDigits, fits]
    | succ count ih =>
      rw [Nat.mul_succ] at length
      have ⟨sum, fits⟩ := scale_spec hB fits (chunk h (Nat.le_refl _))
      have ld := List.length_drop (i := chunkDigits) (l := digits)
      have lt := List.length_take (i := chunkDigits) (l := digits)
      have ⟨rest, all⟩ := ih (digits := digits.drop chunkDigits)
        (fun d m => h d (List.mem_of_mem_drop m)) (by omega) fits
      refine ⟨?_, by rw [readChunks]; exact all⟩
      rw [readChunks, rest, sum]
      have whole := ofDigits_append (digits.take chunkDigits) (digits.drop chunkDigits)
      rw [List.take_append_drop] at whole
      have power : 10 ^ digits.length = 10 ^ chunkDigits * 10 ^ (digits.drop chunkDigits).length := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [whole, power]
      grind
  have split := Nat.div_add_mod digits.length chunkDigits
  have least := Nat.mod_lt digits.length (show 0 < chunkDigits by decide)
  have ⟨sum, fits⟩ := scale_spec (l := []) hB (by simp) (chunk h (Nat.le_of_lt least))
  have ld := List.length_drop (i := digits.length % chunkDigits) (l := digits)
  have ⟨rest, all⟩ := loop (count := digits.length / chunkDigits)
    (fun d m => h d (List.mem_of_mem_drop (i := digits.length % chunkDigits) m)) (by omega) fits
  refine ⟨?_, fits_normal all⟩
  rw [fromDecimal, value_normal, rest, sum]
  have whole := ofDigits_append (digits.take (digits.length % chunkDigits))
    (digits.drop (digits.length % chunkDigits))
  rw [List.take_append_drop] at whole
  rw [whole]; simp

/-! ## Summary

The checker represents a number by the only list of limbs that has no leading
zeros. Every operation keeps to that, and computes what Lean's operation does. -/

/-- The representation of numbers in the checker. -/
structure Valid (l : List Nat) : Prop where
  fits : Fits (2 ^ 64) l
  normal : Normal l

/-- The number that is represented. -/
abbrev number (l : List Nat) : Nat := value (2 ^ 64) l

theorem normal_of_le {l : List Nat} (fl : Fits B l)
    (h : B ^ (l.length - 1) ≤ value B l) : Normal l := by
  intro zero
  rw [List.getLast?_eq_getElem?] at zero
  obtain ⟨some, last⟩ := List.getElem?_eq_some_iff.1 zero
  have split := value_split (B := B) (show l.length - 1 ≤ l.length by omega)
  have rest : l.drop (l.length - 1) = [0] := by
    apply List.ext_getElem (by simp; omega)
    intro i hi _
    have : i = 0 := by simp at hi; omega
    subst this
    simpa using last
  have less := value_lt (fits_take (l.length - 1) fl)
  rw [List.length_take, Nat.min_eq_left (by omega)] at less
  rw [rest] at split
  simp at split
  omega

theorem Valid.addShorter {long short : List Nat} (vl : Valid long) (vs : Valid short)
    (h : short.length ≤ long.length) : Valid (addShorter (2 ^ 64) long short) := by
  have pos : 0 < 2 ^ 64 := by decide
  have sum := value_addShorter pos vl.fits vs.fits h
  have ⟨_, fits, length⟩ := addTo_spec (carry := false) pos vl.fits vs.fits h
  unfold Number.addShorter at sum ⊢
  dsimp only at sum ⊢
  split
  · exact ⟨by simp [fits], by simp [Normal]⟩
  · rename_i carry
    refine ⟨fits, ?_⟩
    by_cases empty : long = []
    · subst empty; simp [addTo, Normal]
    · rw [ite_eq_right carry] at sum
      apply normal_of_le fits
      rw [sum, length]
      exact Nat.le_trans (pow_le_value vl.normal empty) (Nat.le_add_right _ _)

theorem Valid.add {l r : List Nat} (vl : Valid l) (vr : Valid r) :
    Valid (add (2 ^ 64) l r) ∧ number (add (2 ^ 64) l r) = number l + number r := by
  refine ⟨?_, value_add (by decide) vl.fits vr.fits⟩
  unfold Number.add
  split
  · exact vr.addShorter vl (by omega)
  · exact vl.addShorter vr (by omega)

theorem Valid.sub {l r : List Nat} (vl : Valid l) (vr : Valid r) :
    Valid (sub (2 ^ 64) l r) ∧ number (sub (2 ^ 64) l r) = number l - number r := by
  refine ⟨?_, value_sub (by decide) vl.fits vr.fits vl.normal vr.normal⟩
  unfold Number.sub
  split
  · rename_i gt
    have length : r.length ≤ l.length := by
      apply shorter (by decide) vl.fits vr.normal
      rw [cmp_eq (by decide) vl.fits vr.fits vl.normal vr.normal] at gt
      exact Nat.le_of_lt (Nat.compare_eq_gt.1 gt)
    exact ⟨fits_normal (subtractFrom_spec (by decide) vl.fits vr.fits length).2.1, normal_normal _⟩
  · exact ⟨by simp, by simp [Normal]⟩

theorem Valid.cmp {l r : List Nat} (vl : Valid l) (vr : Valid r) :
    cmp l r = compare (number l) (number r) :=
  cmp_eq (by decide) vl.fits vr.fits vl.normal vr.normal

theorem Valid.eq {l r : List Nat} (vl : Valid l) (vr : Valid r) : l = r ↔ number l = number r :=
  ⟨fun h => by rw [h], eq_of_value_eq (by decide) vl.fits vr.fits vl.normal vr.normal⟩

theorem Valid.mul {l r : List Nat} (vl : Valid l) (vr : Valid r) :
    Valid (mul (2 ^ 64) l r) ∧ number (mul (2 ^ 64) l r) = number l * number r :=
  ⟨⟨fits_mul (by decide) vl.fits vr.fits, normal_normal _⟩, value_mul (by decide) vl.fits vr.fits⟩

theorem Valid.divRem {l r : List Nat} (vl : Valid l) (vr : Valid r) :
    Valid (divRem 64 l r).1 ∧ Valid (divRem 64 l r).2
      ∧ number (divRem 64 l r).1 = number l / number r
      ∧ number (divRem 64 l r).2 = number l % number r := by
  have ⟨q, m, fq, fm, nq, nm⟩ := divRem_spec (by decide) vl.fits vr.fits vl.normal vr.normal
  exact ⟨⟨fq, nq⟩, ⟨fm, nm⟩, q, m⟩

theorem Valid.gcd {l r : List Nat} (vl : Valid l) (vr : Valid r) {steps : Nat}
    (enough : number r < steps) :
    ∃ g, gcd 64 steps l r = some g ∧ Valid g ∧ number g = Nat.gcd (number l) (number r) := by
  have ⟨g, found, fits, normal, equal⟩ :=
    gcd_spec (by decide) vl.fits vr.fits vl.normal vr.normal enough
  exact ⟨g, found, ⟨fits, normal⟩, equal⟩

theorem Valid.powLoop {exponent : Nat} {result square : List Nat} (vr : Valid result)
    (vs : Valid square) : Valid (pow (2 ^ 64) exponent result square) := by
  fun_induction Number.pow (2 ^ 64) exponent result square with
  | case1 exponent result square next last =>
    simp only [next]; split
    · exact (vr.mul vs).1
    · exact vr
  | case2 exponent result square next more ih =>
    refine ih ?_ (vs.mul vs).1
    simp only [next]; split
    · exact (vr.mul vs).1
    · exact vr

theorem Valid.pow {l : List Nat} (vl : Valid l) (exponent : Nat) :
    Valid (pow (2 ^ 64) exponent [1] l)
      ∧ number (pow (2 ^ 64) exponent [1] l) = number l ^ exponent := by
  refine ⟨powLoop ⟨by simp, by simp [Normal]⟩ vl, ?_⟩
  have := value_pow (by decide) (exponent := exponent) (result := [1]) (by simp) vl.fits
  simpa using this

theorem Valid.and {l r : List Nat} (vl : Valid l) (vr : Valid r) :
    Valid (Number.normal (limbwise (· &&& ·) l r))
      ∧ number (Number.normal (limbwise (· &&& ·) l r)) = number l &&& number r :=
  ⟨⟨fits_normal (fits_limbwise (bit := Bool.and) rfl (by simp) vl.fits vr.fits), normal_normal _⟩,
    value_and vl.fits vr.fits⟩

theorem Valid.or {l r : List Nat} (vl : Valid l) (vr : Valid r) :
    Valid (Number.normal (limbwise (· ||| ·) l r))
      ∧ number (Number.normal (limbwise (· ||| ·) l r)) = number l ||| number r :=
  ⟨⟨fits_normal (fits_limbwise (bit := Bool.or) rfl (by simp) vl.fits vr.fits), normal_normal _⟩,
    value_or vl.fits vr.fits⟩

theorem Valid.xor {l r : List Nat} (vl : Valid l) (vr : Valid r) :
    Valid (Number.normal (limbwise (· ^^^ ·) l r))
      ∧ number (Number.normal (limbwise (· ^^^ ·) l r)) = number l ^^^ number r :=
  ⟨⟨fits_normal (fits_limbwise (bit := Bool.xor) rfl (by simp) vl.fits vr.fits), normal_normal _⟩,
    value_xor vl.fits vr.fits⟩

theorem Valid.shl {l : List Nat} (vl : Valid l) (bits : Nat) :
    Valid (shl 64 l bits) ∧ number (shl 64 l bits) = number l <<< bits := by
  rw [Nat.shiftLeft_eq]
  exact ⟨⟨fits_shl (by decide) vl.fits, normal_shl⟩, value_shl (by decide) vl.fits bits⟩

theorem Valid.shr {l : List Nat} (vl : Valid l) (bits : Nat) :
    Valid (shr 64 l bits) ∧ number (shr 64 l bits) = number l >>> bits := by
  rw [Nat.shiftRight_eq_div_pow]
  exact ⟨⟨fits_shr (by decide) vl.fits, normal_normal _⟩, value_shr (by decide) vl.fits bits⟩

theorem valid_fromDecimal {digits : List Nat} (h : ∀ digit ∈ digits, digit < 10) :
    Valid (fromDecimal (2 ^ 64) digits) ∧ number (fromDecimal (2 ^ 64) digits) = ofDigits digits :=
  have ⟨sum, fits⟩ := fromDecimal_spec (by decide) h
  ⟨⟨fits, normal_normal _⟩, sum⟩

end Verification.Number
