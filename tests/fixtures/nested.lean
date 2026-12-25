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

end Nested
