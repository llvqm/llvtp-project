/-
Small examples for the rules of the type checker. `scripts/gen_fixtures.sh`
compiles this file and exports what is written here, with the recursors.

Almost all proofs are `rfl`, so that the kernel has to compute.
-/
namespace Rules
universe u v w

/-! Inductive types -/

inductive Color where | red | green | blue

inductive Tree (α : Type u) where
  | leaf : Tree α
  | node (left : Tree α) (value : α) (right : Tree α) : Tree α

inductive Vec (α : Type u) : Nat → Type u where
  | nil : Vec α 0
  | cons {n : Nat} (head : α) (tail : Vec α n) : Vec α (n + 1)

mutual
inductive Even : Nat → Prop where
  | zero : Even 0
  | succ {n : Nat} (h : Odd n) : Even (n + 1)
inductive Odd : Nat → Prop where
  | succ {n : Nat} (h : Even n) : Odd (n + 1)
end

mutual
inductive Ty where
  | base : Ty
  | pack (fields : Tele) : Ty
inductive Tele where
  | nil : Tele
  | cons (head : Ty) (tail : Tele) : Tele
end

/-- Nested in two types, one inside the other. -/
inductive Rose (α : Type u) where
  | node (value : α) (children : List (Rose α × Nat)) (other : Option (Rose α)) : Rose α

/-- Nested with an index and under a function. -/
inductive Wide : Type where
  | leaf : Wide
  | many (children : Nat → Option Wide) (row : (n : Nat) → Vec Wide n) : Wide

inductive W (α : Type u) (β : α → Type v) : Type (max u v) where
  | sup (a : α) (f : β a → W α β) : W α β

inductive Empty' : Type
inductive Falsum : Prop
inductive Truth : Prop where | intro
inductive Same {α : Sort u} (a : α) : α → Prop where | refl : Same a a
inductive Both (p q : Prop) : Prop where | intro (left : p) (right : q) : Both p q
inductive Some' {α : Sort u} (p : α → Prop) : Prop where | intro (w : α) (h : p w) : Some' p
set_option inductive.autoPromoteIndices false in
/-- Eliminates into all types, because `n` is determined by the index. -/
inductive Determined : Nat → Prop where | intro (n : Nat) (h : n = n) : Determined n
inductive Squash' (α : Sort u) : Prop where | mk (a : α) : Squash' α
/-- In `Prop` or not, depending on `u`. -/
inductive Lift' (α : Sort u) : Sort (max 1 u) where | up (down : α) : Lift' α

structure Point (α : Type u) where
  x : α
  y : α := x
structure Point3 (α : Type u) extends Point α where
  z : α
structure Sigma' {α : Type u} (β : α → Type v) : Type (max u v) where
  fst : α
  snd : β fst
structure One : Type
class Zero' (α : outParam (Type u)) (β : Type v) where
  zero : α
  other : β

/-! Recursors -/

def Tree.size {α : Type u} : Tree α → Nat
  | .leaf => 0
  | .node l _ r => l.size + 1 + r.size
theorem size_eq : (Tree.node (.node .leaf 1 .leaf) 2 .leaf).size = 2 := rfl
theorem size_open (l r : Tree Nat) (n : Nat) :
    (Tree.node l n r).size = l.size + 1 + r.size := rfl

def Vec.sum : {n : Nat} → Vec Nat n → Nat
  | _, .nil => 0
  | _, .cons h t => h + t.sum
theorem sum_eq : (Vec.cons 3 (.cons 4 .nil)).sum = 7 := rfl

theorem mutual_eq (m : Ty → Type) (n : Tele → Type) (b : m .base)
    (p : ∀ t, n t → m (.pack t)) (e : n .nil) (c : ∀ h t, m h → n t → n (.cons h t)) :
    @Ty.rec m n b p e c (.pack (.cons .base .nil)) = p _ (c _ _ b e) := rfl

theorem even_or {n : Nat} (h : Even n) : n = n :=
  @Even.rec (fun n _ => n = n) (fun n _ => n = n) rfl (fun _ _ => rfl) (fun _ _ => rfl) n h

noncomputable def Rose.count (t : Rose Nat) : Nat :=
  @Rose.rec Nat (fun _ => Nat) (fun _ => Nat) (fun _ => Nat) (fun _ => Nat)
    (fun v _ _ a b => v + a + b) 0 (fun _ _ a b => a + b) 0 (fun _ a => a) (fun _ _ a => a) t
theorem rose_eq : (Rose.node 1 [(.node 2 [] none, 5)] (some (.node 3 [] none))).count = 6 := rfl

noncomputable def W.depth {α : Type u} {β : α → Type v} (x : (a : α) → (β a → Nat) → Nat)
    (t : W α β) : Nat := W.rec (fun a _ ih => x a ih) t
theorem w_eq {α : Type} {β : α → Type} (x : (a : α) → (β a → Nat) → Nat) (a : α)
    (f : β a → W α β) : (W.sup a f).depth x = x a fun b => (f b).depth x := rfl

theorem falsum {p : Prop} (h : Falsum) : p := Falsum.rec (fun _ => p) h
noncomputable def determined {n : Nat} (h : Determined n) : Nat := Determined.rec (fun n _ => n) h
theorem squash {α : Sort u} {p : Prop} (f : α → p) (h : Squash' α) : p :=
  Squash'.rec (motive := fun _ => p) f h
theorem choose {α : Sort u} {p : α → Prop} (h : Some' p) : ∃ a, p a :=
  Some'.rec (motive := fun _ => ∃ a, p a) (fun w h => ⟨w, h⟩) h

/-! Conversion -/

theorem beta (f : Nat → Nat) : (fun x => f (f x)) 1 = f (f 1) := rfl
theorem zeta : (let x := 2; let y := x + 1; y * x) = 6 := rfl
theorem eta (f : Nat → Nat → Nat) : (fun x y => f x y) = f := rfl
theorem struct_eta (p : Point Nat) : Point.mk p.x p.y = p := rfl
theorem struct_eta_nested (p : Point3 Nat) : Point3.mk (.mk p.x p.y) p.z = p := rfl
theorem struct_eta_dependent {β : Nat → Type} (p : Sigma' β) : Sigma'.mk p.1 p.2 = p := rfl
theorem unit_eta (a b : One) : a = b := rfl
theorem irrelevance {p : Prop} (f : p → Nat) (a b : p) : f a = f b := rfl
theorem k {α : Type} (a : α) (h : Same a a) (x : Nat) :
    Same.rec (motive := fun _ _ => Nat) x h = x := rfl
theorem not_k {α : Type} (a b : α) (h : Same a b) (x : Nat) :
    Same.rec (motive := fun _ _ => Nat) x h = x := by cases h; rfl
theorem projection (a b : Nat) : (Point.mk a b).y = b := rfl
theorem and_projection {p q : Prop} (h : p ∧ q) : q := h.2
theorem rec_eta (p : Point Nat) (f : Nat → Nat → Nat) :
    Point.rec (motive := fun _ => Nat) f p = f p.x p.y := rfl

theorem quotient {α : Type u} (r : α → α → Prop) (f : α → Nat) (h : ∀ a b, r a b → f a = f b)
    (a : α) : (fun q : Quot r => Quot.lift f h q) (Quot.mk r a) = f a := rfl
theorem quotient_ind {α : Type u} (r : α → α → Prop) (q : Quot r) : ∃ a, Quot.mk r a = q :=
  Quot.ind (β := fun q => ∃ a, Quot.mk r a = q) (fun a => ⟨a, rfl⟩) q

/-! Universes -/

def level_max {α : Type (max u v)} (a : α) : α := a
theorem level_comm {α : Type (max u v)} (a : α) : level_max.{u, v} a = level_max.{v, u} a := rfl
def level_imax (α : Sort u) (β : Sort v) : Sort (imax u v) := α → β
def level_prop (α : Sort u) (p : Prop) : Prop := level_imax α p
theorem lifted {α : Sort u} (a : α) : (Lift'.up a) = Lift'.up a := rfl

/-! Literals -/

def big : Nat := 340282366920938463463374607431768211507
theorem add : big + big = 680564733841876926926749214863536423014 := rfl
theorem mul : (18446744073709551615 * 18446744073709551615 : Nat)
    = 340282366920938463426481119284349108225 := rfl
theorem div : big / 18446744073709551557 = 18446744073709551675 := rfl
theorem mod : big % 18446744073709551557 = 3532 := rfl
theorem sub : 5 - 7 = 0 ∧ big - 1 = 340282366920938463463374607431768211506 := ⟨rfl, rfl⟩
theorem pow : 2 ^ 70 = 1180591620717411303424 := rfl
theorem gcd : Nat.gcd big 340282366920938463463374607431768211456 = 1 := rfl
theorem bits : Nat.land 12 10 = 8 ∧ Nat.lor 12 10 = 14 ∧ Nat.xor 12 10 = 6 := ⟨rfl, rfl, rfl⟩
theorem shifts : Nat.shiftLeft 3 65 = 110680464442257309696 ∧ Nat.shiftRight big 100 = 268435456 :=
  ⟨rfl, rfl⟩
theorem compare : Nat.ble 3 big = true ∧ Nat.beq big 3 = false := ⟨rfl, rfl⟩
theorem division_by_zero : 7 / 0 = 0 ∧ 7 % 0 = 7 := ⟨rfl, rfl⟩
theorem succ (n : Nat) : n + 3 = Nat.succ (n + 2) := rfl
theorem succ_literal : Nat.succ 4 = 5 := rfl
theorem zero_literal : Nat.zero = 0 := rfl
theorem literal_rec : Nat.rec (motive := fun _ => Nat) 0 (fun _ n => n + 2) 5 = 10 := rfl
theorem string : "aé𝄞" = String.ofList ['a', 'é', '𝄞'] := rfl
theorem decided : 91 % 7 = 0 ∧ ¬ (92 % 7 = 0) := by decide

end Rules
