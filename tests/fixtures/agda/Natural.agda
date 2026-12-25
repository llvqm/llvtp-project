{-# OPTIONS --safe --without-K #-}

-- Addition by recursion on the first argument, and by induction that nothing changes
-- when zero is added on the other side.
module Natural where

open import Agda.Builtin.Equality

data N : Set where
  zero : N
  suc  : N → N

add : N → N → N
add zero    m = m
add (suc n) m = suc (add n m)

suc-equal : (n m : N) → n ≡ m → suc n ≡ suc m
suc-equal n .n refl = refl

add-zero : (n : N) → add n zero ≡ n
add-zero zero    = refl
add-zero (suc n) = suc-equal (add n zero) n (add-zero n)
