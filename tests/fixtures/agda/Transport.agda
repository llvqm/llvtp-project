{-# OPTIONS --safe --without-K #-}

-- Transport along an equality, and that it does nothing for a proof by reflexivity.
--
-- The second has no proof without the clause of the first.
module Transport where

open import Agda.Builtin.Equality

transport : ∀ {a b} (A : Set a) (F : A → Set b) (x y : A) (e : x ≡ y) (u : F x) → F y
transport A F x .x refl u = u

transport-refl : ∀ {a b} (A : Set a) (F : A → Set b) (x : A) (u : F x) →
  transport A F x x refl u ≡ u
transport-refl A F x u = refl
