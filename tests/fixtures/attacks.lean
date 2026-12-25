import Lean

/-!
Wrong proofs, each of which breaks a rule of the type checker. Many of them prove
`False`. `scripts/gen_fixtures.sh` exports them, and every checker must reject each.

Lean itself does not let one write them. So `lie% e` stands for `e` while Lean believes
that it has whatever type is needed, and `attack` removes these marks and adds the
theorem without a check.
-/
open Lean Elab Meta
set_option linter.unusedVariables false

axiom lie.{u} (α : Sort u) (e : Unit) : α

elab "lie% " e:term:max : term <= type => do
  let e ← Term.elabTerm e none
  Term.synthesizeSyntheticMVarsNoPostponing
  return mkApp2 (.const ``lie [← getLevel type]) type (← instantiateMVars e)

/-- A part of a value, whatever that value is. -/
elab "proj% " type:ident index:num e:term:max : term => do
  return .proj type.getId index.getNat (← Term.elabTerm e none)

/-- A variable by its number, which need not exist. -/
elab "bvar% " index:num : term => return .bvar index.getNat

/-- Without the marks. -/
partial def truth (e : Expr) : Expr :=
  e.replace fun e => if e.isAppOfArity ``lie 2 then some (truth e.appArg!) else none

syntax head := declId bracketedBinder* " : " term " := " term

def add (head : TSyntax ``head) (make : ConstantVal → Expr → Declaration) :
    Command.CommandElabM Unit := do
  let `(head| $id:declId $params* : $type := $value) := head | throwUnsupportedSyntax
  Command.runTermElabM fun _ => do
    let { declName := name, levelNames := levels, .. } ←
      Term.expandDeclId (← getCurrNamespace) (← Term.getLevelNames) id {}
    Term.withLevelNames levels <| Term.elabBinders params fun params => do
      let type ← Term.elabType type
      Term.synthesizeSyntheticMVarsNoPostponing
      let value ← Term.elabTermEnsuringType value type
      Term.synthesizeSyntheticMVarsNoPostponing
      let type := truth (← instantiateMVars (← mkForallFVars params type))
      let value := truth (← instantiateMVars (← mkLambdaFVars params value))
      if type.hasMVar || value.hasMVar then throwError "unknown parts: {type} := {value}"
      withOptions (debug.skipKernelTC.set · true) do
        addDecl (make { name, levelParams := levels.reverse, type } value)

elab "attack " head:head : command =>
  add head fun head value => .thmDecl { head with value }

/-- For data. -/
elab "attackdef " head:head : command =>
  add head fun head value => .defnDecl { head with value, hints := .abbrev, safety := .safe }

theorem no01 (h : (0 : Nat) = 1) : False :=
  Eq.rec (motive := fun n _ => Nat.rec (motive := fun _ => Prop) True (fun _ _ => False) n)
    True.intro h

theorem noTF (h : true = false) : False :=
  Eq.rec (motive := fun b _ => Bool.rec (motive := fun _ => Prop) False True b) True.intro h

namespace Attack

/-! Terms with a wrong type. -/

attack value : False := lie% True.intro
attack argument : False := no01 (lie% True.intro)
attack binder : False := (fun h : False => h) (lie% True.intro)
attack letValue : False := let h : False := lie% True.intro; h
-- The wrong part has no influence on the result.
attack unusedArgument : True := (fun _ : Nat => True.intro) (lie% True.intro)
attack unusedLet : True := let _n : Nat := lie% True.intro; True.intro
attack unusedLetType : True := let _n : (lie% Nat.zero : Type) := lie% Nat.zero; True.intro
attack unusedDomain : True := (fun _ : (lie% Nat.zero : Type) => True.intro) (lie% Nat.zero)
attack unusedInType : (fun _ : Nat => True) (lie% True.intro) := True.intro
attack notFunction : False := lie% ((lie% Nat.zero : Nat → False) Nat.zero)
attack resultOfFunction : Nat → False := lie% (fun _ : Nat => True.intro)
attack domainOfFunction : Bool → True := lie% (fun _ : Nat => True.intro)
attack otherSide (p q : Prop) (h : p ∧ q) : q := lie% h.1
attack typeIsValue : lie% Nat.zero := lie% Nat.zero
attack notProposition : lie% Nat := lie% Nat.zero
attack looseVariable : ∀ p : Prop, p → p := fun p _ => lie% (bvar% 7)
attack looseVariableInType : lie% (bvar% 0) := lie% True.intro

/-! Terms that are not the same by definition. -/

attack truthValues : False := noTF (lie% (Eq.refl true))
attack propositions : True = False := lie% (Eq.refl True)
attack hypotheses (p q : Prop) (h : p) (f : q → False) : False := f (lie% h)
attack variables (a b : Nat) : a = b := lie% (Eq.refl a)
attack functions (f g : Nat → Nat) : f = g := lie% (Eq.refl f)
attack etaOfOther (f g : Nat → Nat) : (fun x => f x) = g := lie% (Eq.refl f)
attack etaTwice (f : Nat → Nat) : (fun x => f (f x)) = f := lie% (Eq.refl f)
attack etaOfVariable (f : Nat → Nat → Nat) : (fun x => f x x) = f 0 := lie% (Eq.refl (f 0))
attack extensionality : (fun n : Nat => 0 + n) = fun n => n := lie% (Eq.refl fun n : Nat => n)
attack symmetry (p q : Prop) : (p ∧ q) = (q ∧ p) := lie% (Eq.refl (p ∧ q))
attack letMatters : (let n : Nat := 0; n) = 1 := lie% (Eq.refl (1 : Nat))
attack domains : (Nat → Nat) = (Bool → Nat) := lie% (Eq.refl (Nat → Nat))
attack domainsOfLambda : (fun _ : Nat => 0) = lie% (fun _ : Bool => 0) :=
  lie% (Eq.refl fun _ : Nat => 0)

-- Two proofs are equal, but two numbers are not.
def allEqual.{u} (_ : Nat) : Prop := ∀ (α : Sort u) (a b : α), a = b
theorem proofsAreEqual : allEqual.{0} 0 := fun _ a _ => Eq.refl a
attack valuesAreEqual : allEqual.{1} 0 := lie% proofsAreEqual
attack numbersAreEqual : False := no01 (valuesAreEqual Nat 0 1)

/-! Constants without a known value. -/

opaque secret : Nat := 5
axiom unknown : Nat
attack opaqueValue : secret = 5 := lie% (Eq.refl secret)
attack axiomValue : unknown = 5 := lie% (Eq.refl unknown)

/-! Only proofs are irrelevant. -/

inductive Color | red | green | blue
structure Boxed where
  content : Nat
inductive Single : Nat → Type | mk : Single 0
inductive Chain | mk (value : Nat) (next : Chain)

attack irrelevantData (a b : Color) : a = b := lie% (Eq.refl a)
attack irrelevantBoxes (a b : Boxed) : a = b := lie% (Eq.refl a)
attack irrelevantContent : Boxed.mk 0 = Boxed.mk 1 := lie% (Eq.refl (Boxed.mk 0))
attack proofsOfOthers (p q : Prop) (a : p) (b : q) : HEq a b := lie% (HEq.refl a)

/-! Not every type is a structure. -/

attack unitWithIndex (a b : Single 0) : a = b := lie% (Eq.refl a)
attack structureWithIndex (a : Single 0) : a = Single.mk := lie% (Eq.refl a)
attack recursiveStructure (c : Chain) :
    c = Chain.mk (lie% (proj% Attack.Chain 0 c)) (lie% (proj% Attack.Chain 1 c)) :=
  lie% (Eq.refl c)
attack exchangedParts (b : Boxed × Boxed) : b = (b.2, b.1) := lie% (Eq.refl b)

/-! Projections. -/

theorem some0 : ∃ n : Nat, n = n := ⟨0, rfl⟩
theorem some1 : ∃ n : Nat, n = n := ⟨1, rfl⟩
-- The two proofs are the same by proof irrelevance, and so would be 0 and 1.
attack partOfProof : False :=
  no01 (lie% (@congrArg (∃ n : Nat, n = n) Nat some0 some1
    (fun h => lie% (proj% Exists 0 h)) (Eq.refl some0)))
attack dependentPart (p : Nat → Prop) (h : ∃ n, p n) : p 0 := lie% (proj% Exists 1 h)
attack partOfUnion (p q : Prop) (h : p ∨ q) : p := lie% (proj% Or 0 h)
attack partOfNumber (n : Nat) : 0 = n := lie% (Eq.refl (lie% (proj% Nat 0 n) : Nat))
attack partTooFar (a : Nat × Nat) : (lie% (proj% Prod 2 a) : Nat) = a.1 := lie% (Eq.refl a.1)
attack partOfOther (p q : Prop) (h : p ∧ q) : p := lie% (proj% Prod 0 h)
attack partOfFunction (p q : Prop) (h : p → q) : p := lie% (proj% And 0 h)
attack wrongPart : (Prod.mk 0 1).1 = 1 := lie% (Eq.refl (1 : Nat))
attack statementOfPart (p : Nat → Prop) (a b : { n // p n }) : p a.1 := lie% b.2

/-! Recursors. -/

attack wrongCase : @Bool.rec (fun _ => Nat) 0 1 true = 0 := lie% (Eq.refl (0 : Nat))
attack unknownCase (b : Bool) : @Bool.rec (fun _ => Nat) 0 0 b = 0 := lie% (Eq.refl (0 : Nat))
attack recursion : @Nat.rec (fun _ => Nat) 0 (fun n _ => n) 7 = 7 := lie% (Eq.refl (7 : Nat))
attack recursionOnLarge : @Nat.rec (fun _ => Nat) 0 (fun n _ => n) 18446744073709551616 = 0 :=
  lie% (Eq.refl (0 : Nat))
-- `Eq.rec` ignores its proof only if both sides are the same.
attack cast (h : true = false) : @Eq.rec Bool true (fun _ _ => Nat) 5 false h = 5 :=
  lie% (Eq.refl (5 : Nat))
attack castOfData (s : Single 0) : @Single.rec (fun _ _ => Nat) 5 0 s = 5 :=
  lie% (Eq.refl (5 : Nat))
attack accessible (r : Nat → Nat → Prop) (h : Acc r 0) :
    @Acc.rec Nat r (fun _ _ => Nat) (fun _ _ _ => 5) 0 h = 5 := lie% (Eq.refl (5 : Nat))
attack elimination : False :=
  no01 (lie% (@congrArg (True ∨ True) Nat (Or.inl True.intro) (Or.inr True.intro)
    (fun h => lie% (@Or.rec True True (fun _ => lie% Nat) (fun _ => lie% (0 : Nat))
      (fun _ => lie% (1 : Nat)) h))
    (Eq.refl (Or.inl True.intro))))

/-! Quotients. -/

def all (_ _ : Bool) : Prop := True
attack quotient : False :=
  noTF (@congrArg (Quot all) Bool (Quot.mk all true) (Quot.mk all false)
    (Quot.lift (fun b => b) (lie% fun (_ _ : Bool) (_ : True) => True.intro))
    (Quot.sound True.intro))
attack members : Quot.mk all true = Quot.mk all false := lie% (Eq.refl (Quot.mk all true))
attack liftOfOther (f : Bool → Nat) (h : ∀ a b, all a b → f a = f b) :
    Quot.lift f h (Quot.mk all true) = f false := lie% (Eq.refl (f true))
attack liftOfUnknown (q : Quot all) : Quot.lift (fun _ => 0) (fun _ _ _ => rfl) q = 0 :=
  lie% (Eq.refl (0 : Nat))

/-! Literals. -/

attack zeroIsOne : False := no01 (lie% (Eq.refl (0 : Nat)))
attack successor : Nat.succ 4 = 6 := lie% (Eq.refl (6 : Nat))
attack wordSize : 18446744073709551616 = 0 := lie% (Eq.refl (0 : Nat))
attack sum : Nat.add 18446744073709551615 1 = 0 := lie% (Eq.refl (0 : Nat))
attack product : Nat.mul 4294967296 4294967296 = 0 := lie% (Eq.refl (0 : Nat))
attack difference : Nat.sub 0 1 = 18446744073709551615 :=
  lie% (Eq.refl (18446744073709551615 : Nat))
attack quotientByZero : Nat.div 5 0 = 5 := lie% (Eq.refl (5 : Nat))
attack remainderByZero : Nat.mod 5 0 = 0 := lie% (Eq.refl (0 : Nat))
attack zeroToZero : Nat.pow 0 0 = 0 := lie% (Eq.refl (0 : Nat))
attack commonDivisor : Nat.gcd 0 6 = 0 := lie% (Eq.refl (0 : Nat))
attack logarithm : Nat.log2 1024 = 9 := lie% (Eq.refl (9 : Nat))
attack conjunction : Nat.land 6 3 = 7 := lie% (Eq.refl (7 : Nat))
attack disjunction : Nat.lor 6 3 = 5 := lie% (Eq.refl (5 : Nat))
attack parity : Nat.xor 6 3 = 7 := lie% (Eq.refl (7 : Nat))
attack shiftLeft : Nat.shiftLeft 1 64 = 0 := lie% (Eq.refl (0 : Nat))
attack shiftRight : Nat.shiftRight 1 64 = 1 := lie% (Eq.refl (1 : Nat))
attack order : Nat.ble 5 4 = true := lie% (Eq.refl true)
attack equality : Nat.beq 18446744073709551616 0 = true := lie% (Eq.refl true)
attack decision : False :=
  no01 (@of_decide_eq_true ((0 : Nat) = 1) (instDecidableEqNat 0 1) (lie% (Eq.refl true)))
attack sumWithUnknown : Nat.add unknown 1 = 1 := lie% (Eq.refl (1 : Nat))
attack unknownSummand (n : Nat) : Nat.add 1 n = Nat.succ n := lie% (Eq.refl (Nat.succ n))
attackdef textAsNumber : Nat := lie% "text"
attackdef numberAsText : String := lie% (5 : Nat)
attack texts : "a" = "b" := lie% (Eq.refl "a")
attack emptyText : "" = "\x00" := lie% (Eq.refl "")
attack accents : "é" = "e\u0301" := lie% (Eq.refl "é")
attack characters : "ab" = String.ofList ['b', 'a'] := lie% (Eq.refl "ab")

/-! Universes. -/

attackdef typeInType : Type := lie% Type
attackdef propositions' : Prop := lie% Prop
attackdef cumulative : Type 1 := lie% Nat
attackdef propositionAsType : Type := lie% True
attackdef maximum.{u, v} (α : Sort u) (β : Sort v) : Sort (max u v) := lie% (α → β)
attackdef impredicative (f : Type → Type) : Type := lie% ((α : Type) → f α)
attack universes.{u, v} : Sort u = lie% (Sort v) := lie% (Eq.refl (Sort u))
attack levels.{u, v} : @PUnit.{u} = lie% PUnit.{v} := lie% (Eq.refl PUnit.{u})

/-! Inductive types that may not exist. Lean makes them if they are `unsafe`. The
script that exports them says that they are not. -/

unsafe inductive Negative | mk (f : Negative → False)
attack noNegative (b : Negative) : False :=
  @Negative.rec (fun _ => False) (fun f => f (Negative.mk f)) b
attack negative : False := noNegative (Negative.mk noNegative)

def Not' (α : Type) := α → False
unsafe inductive Hidden | mk (f : Not' Hidden)
attack noHidden (b : Hidden) : False := @Hidden.rec (fun _ => False) (fun f => f (Hidden.mk f)) b
attack hidden : False := noHidden (Hidden.mk noHidden)

structure Consumer (α : Type) : Type where
  consume : α → False
unsafe inductive Nested | mk (f : Consumer Nested)
attack noNested (b : Nested) : False :=
  @Nested.rec (fun _ => False) (fun _ => False) (fun f _ => f.consume (Nested.mk f))
    (fun consume => consume (Nested.mk ⟨consume⟩)) b
attack nested : False := noNested (Nested.mk ⟨noNested⟩)

unsafe inductive Double | mk (f : (Double → Prop) → Prop)
attackdef double : Type := Double
unsafe inductive InQuotient | mk (q : Quot fun (_ _ : InQuotient) => True)
attackdef inQuotient : Type := InQuotient
unsafe inductive InIndex : Type → Type 1 | mk (α : Type) (x : InIndex α → Nat) : InIndex α
attackdef inIndex : Type 1 := InIndex Nat

/-! Declarations for `attacks.rs`, which changes them. -/

inductive Two | a | b
-- This would be right if `Two` were a proposition.
attack twoTwos : False :=
  no01 (@congrArg Two Nat Two.a Two.b (fun t => @Two.rec (fun _ => Nat) 0 1 t)
    (lie% (Eq.refl Two.a)))
attack twoCases : @Two.rec (fun _ => Nat) 0 1 Two.a = 1 := lie% (Eq.refl (1 : Nat))
axiom twoWithoutCases.{u} (motive : Two → Sort u) (t : Two) : motive t
mutual
inductive Here | mk | next (there : There)
inductive There | a | b | next (here : Here)
end
noncomputable def part (t : There) : Nat :=
  @There.rec (fun _ => Nat) (fun _ => Nat) 0 (fun _ _ => 0) 0 1 (fun _ _ => 0) t
-- This would be right if `There` were a proposition.
attack partsAreEqual : part There.a = part There.b := lie% (Eq.refl (part There.a))
attack oneProof : False := no01 partsAreEqual
mutual
inductive Left (α : Type) : Type | mk (a : α)
inductive Right (α : Type) : Type | mk (a : α)
end
axiom TypeOfRight (α : Prop) : Type
inductive Same.{u} {α : Sort u} : α → α → Prop | refl (a b : α) : Same a b
axiom Anything : Type 1
inductive Indexed : Type 1 → Type 1 | mk : Indexed Anything
inductive Large : Type 1 | mk (α : Type)
inductive Tree | leaf | node (left right : Tree)
def identity.{u} (α : Sort u) (a : α) : α := a
theorem useOfIdentity : True := identity True True.intro

-- `Acc.rec` finds a number in a proof. This would be right if the wrong case of
-- `Or.rec` were used, which gives a proof about 1 instead of 0.
def never (_ _ : Nat) : Prop := False
def number (h : Acc never 0) : Nat := @Acc.rec Nat never (fun _ _ => Nat) (fun n _ _ => n) 0 h
theorem numberIsZero (h : Acc never 0) : number h = 0 :=
  Eq.trans
    (@congrArg (Acc never 0) Nat h (Acc.intro 0 fun _ h => False.elim h) number (Eq.refl h))
    (Eq.refl (0 : Nat))
attack numberIsOne :
    number (@Or.rec (Acc never 1) (Acc never 0) (fun _ => Acc never 0)
      (fun _ => Acc.intro 0 fun _ h => False.elim h) (fun h => h)
      (Or.inl (Acc.intro 1 fun _ h => False.elim h))) = 1 := lie% (Eq.refl (1 : Nat))
attack exchangedNumbers : False := no01 (Eq.trans (Eq.symm (numberIsZero _)) numberIsOne)

-- If `Code` had no universe parameter, although its type mentions one, `smallV` would be
-- the type of all sets in a universe that is too small for it.
inductive Code.{level} : Sort (level + 1) | mk (α : Sort level)
def code.{level} (α : Sort level) : Code.{level} := Code.mk α
def decode.{level} (c : Code.{level}) : Sort level := @Code.rec (fun _ => Sort level) (fun α => α) c
inductive V : Type 1 | mk (α : Type) (f : α → V)
def Member (a b : V) : Prop := @V.rec (fun _ => Prop) (fun _ f _ => ∃ x, f x = a) b
theorem accessible' (b : V) : Acc Member b :=
  @V.rec (fun b => Acc Member b)
    (fun α f ih => Acc.intro (V.mk α f) fun a (h : ∃ x, f x = a) =>
      @Exists.rec α (fun x => f x = a) (fun _ => Acc Member a)
        (fun x h => @Eq.rec V (f x) (fun a _ => Acc Member a) (ih x) a h) h) b
theorem noMember (a : V) (h : Acc Member a) : Member a a → False :=
  @Acc.rec V Member (fun a _ => Member a a → False) (fun a _ ih h => ih a h h) a h
attackdef smallV : Type := decode.{1} (lie% (code.{2} V))
attackdef allSets : V := V.mk smallV fun x : smallV => (lie% x : V)
attack setOfAllSets : False :=
  noMember allSets (accessible' allSets)
    (lie% (@Exists.intro smallV (fun x : smallV => (lie% x : V) = allSets) (lie% allSets)
      (lie% (Eq.refl allSets))))

axiom liftWithoutProof.{u, v} {α : Sort u} {r : α → α → Prop} {β : Sort v} (f : α → β)
  (_ : ∀ _ : α, True) : Quot r → β
axiom equalWithoutProof.{u} {α : Sort u} (a b : α) : a = b
theorem liftComputes :
    @Quot.lift Nat (fun _ _ => False) Nat (fun n => n) (fun _ _ h => False.elim h)
      (Quot.mk _ 5) = 5 :=
  Eq.refl (5 : Nat)
theorem liftWithoutArgument :
    (fun q => @Quot.lift Nat (fun _ _ => False) Nat (fun n => n) (fun _ _ h => False.elim h) q)
      = @Quot.lift Nat (fun _ _ => False) Nat (fun n => n) (fun _ _ h => False.elim h) :=
  Eq.refl _
inductive Base | mk
inductive Above : Base → Type | mk : Above Base.mk
inductive Param.{u} (α : Sort u) : Sort (max 1 u) | mk (a : α)
inductive Rose | mk (children : List Rose)
axiom someNumber : Nat
structure Sized (α : Type) (size : Nat) : Type where
  content : α
inductive Shifted (α : Type) | last | next (rest : Shifted α)
theorem useOfUnit : True := (fun _ : PUnit.{1} => True.intro) PUnit.unit.{1}
inductive Local | mk (size : Nat) (content : Sized Local someNumber)
def Index : Type := Nat
inductive OverIndex : Index → Type
-- This would be right if `outParam` had another meaning and checkers relied on the usual one.
inductive Noted | mk (h : outParam False)
attack noted : False := @Noted.rec (fun _ => False) (fun h => h) (Noted.mk (lie% PUnit.unit.{0}))
theorem first : True := True.intro
theorem second : True := True.intro
axiom absurd' : False

end Attack
