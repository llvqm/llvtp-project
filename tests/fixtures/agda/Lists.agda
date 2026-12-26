{-# OPTIONS --safe --without-K #-}
module Lists where

open import Agda.Builtin.Equality

data Option (A : Set) : Set where
  none : Option A
  some : A → Option A

data List (A : Set) : Set where
  nil : List A
  cons : A → List A → List A

first : {A : Set} → List A → Option A
first nil = none
first (cons x xs) = some x

append : {A : Set} → List A → List A → List A
append nil ys = ys
append (cons x xs) ys = cons x (append xs ys)

cons-equal : {A : Set} (x : A) (xs ys : List A) → xs ≡ ys → cons x xs ≡ cons x ys
cons-equal x xs .xs refl = refl

append-assoc : {A : Set} (xs ys zs : List A) →
  append (append xs ys) zs ≡ append xs (append ys zs)
append-assoc nil ys zs = refl
append-assoc (cons x xs) ys zs =
  cons-equal x (append (append xs ys) zs) (append xs (append ys zs)) (append-assoc xs ys zs)
