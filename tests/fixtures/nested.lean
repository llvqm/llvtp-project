/-! Types that are nested in others, for the property `isReflexive`. Lean sets it if a
constructor, also one of the types it is nested in, has an argument that is written as a
function and mentions the type. -/

namespace Nested

structure Fun (α : Type) : Type where
  apply : Nat → α

structure Labelled (α : Type) : Type where
  value : α
  label : Nat → Nat

/-- Reflexive only because of `Fun.mk`. -/
inductive ByFun | leaf | node (children : Fun ByFun)

/-- Reflexive only because of what `List.cons` gets as an argument. -/
inductive ByArgument | node (children : List (Nat → ByArgument))

/-- Reflexive only two types further down. -/
inductive Deep | node (children : List (Fun (Option Deep)))

/-- Not reflexive, since no function mentions the type. -/
inductive ByList | node (label : Nat → Nat) (children : List (Labelled ByList))

def Sequence (α : Type) : Type := Nat → α
def First (α _β : Type) : Type := α

/-- Not reflexive, since the function is not written as one. -/
inductive Hidden | leaf | node (children : Sequence Hidden) (more : List Hidden)

/-- Reflexive, although the mentioned type disappears by reduction. -/
inductive Vanishing | node (label : Nat → First Nat Vanishing) (more : List Vanishing)

-- Two types, of which only the second has the function. Both are reflexive.
mutual
inductive Left | leaf | node (children : List Right)
inductive Right | node (child : Left) (children : Fun Left)
end

/-- A proposition, whose recursor only makes propositions. -/
inductive Holds : Prop | leaf | node (both : And Holds (Nat → Holds))

/-! A note such as `outParam` around the type of an argument hides from Lean that it is a
function, but recursors do not have these notes. -/

structure Noted (α : Type) : Type where
  apply : outParam (Nat → α)

structure Both (α β : Type) : Type where
  noted : outParam (Nat → α)
  plain : Nat → β

/-- Not reflexive, and neither are the next three. -/
inductive ByDefault | leaf | node (children : Nat → ByDefault := by exact fun _ => .leaf)
inductive ByOutParam | leaf | node (children : outParam (Nat → ByOutParam))
inductive ByNoted | leaf | node (children : Noted ByNoted)
inductive ByNotedArgument | node (children : List (semiOutParam (Nat → ByNotedArgument)))

/-- Not reflexive, since the function of `Both` that is not noted does not mention it. -/
inductive ByFirst | leaf | node (children : Both ByFirst Nat)

/-- Reflexive, because of the other one. -/
inductive BySecond | leaf | node (noted : outParam (Nat → BySecond)) (children : Both Nat BySecond)

/-- Reflexive only because of what `List.cons` gets as an argument, after a noted one. -/
inductive ByPair | node (children : Noted ByPair) (more : List (Nat → ByPair))

/-- With parameters and an index. -/
inductive Indexed (α : Type) : Nat → Type
  | leaf : Indexed α 0
  | node (n : Nat) (noted : Noted (Indexed α 0)) (more : Fun (α × Indexed α 1)) : Indexed α (n + 1)

end Nested
