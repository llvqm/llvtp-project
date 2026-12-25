/-
Writes test vectors: arguments and what the verified models answer. A test in
`llvtp-lean4-checker` compares them with what the Rust code answers, which is what
connects the proofs with the code.

    lean --run Vectors.lean DIRECTORY

`scripts/verify.sh` does this. Terms are in prefix notation, and `=` comes before
the answer.
-/
import Verification.Level
import Verification.Number
import Verification.Substitute

open Verification

/-! ## Pseudorandom choices -/

abbrev Random := StateM UInt64

def mix (key : UInt64) : UInt64 :=
  let key := (key ^^^ (key >>> 32)) * 0x9e3779b97f4a7c15
  key ^^^ (key >>> 29)

def word : Random Nat := do
  modify (· + 0x9e3779b97f4a7c15)
  return (mix (← get)).toNat

def below (n : Nat) : Random Nat := return (← word) % n

def many (count : Nat) (choose : Random α) : Random (List α) :=
  (List.range count).mapM fun _ => choose

/-! ## Levels -/

namespace Verification.Level

def show_ : Level → String
  | zero => "0"
  | succ l => s!"S {show_ l}"
  | max l r => s!"M {show_ l} {show_ r}"
  | imax l r => s!"I {show_ l} {show_ r}"
  | param n => s!"p{n}"

def random : Nat → Random Level
  | 0 => do
    let n ← below 4
    return if n = 0 then zero else param (n - 1)
  | depth + 1 => do
    match ← below 8 with
    | 0 => random 0
    | 1 | 2 | 3 => return succ (← random depth)
    | 4 | 5 => return max (← random depth) (← random depth)
    | _ => return imax (← random depth) (← random depth)

/-- Often the second level is made from the first, because unrelated ones are
seldom equal or comparable. -/
def related (l : Level) : Random Level := do
  match ← below 7 with
  | 0 => return normal l
  | 1 => return succ (normal l)
  | 2 => return max (← random 1) l
  | 3 => match l with
    | max a b => return max b a
    | imax _ b => return b
    | l => return max l l
  | 4 => return succTimes zero (offset l).2
  | _ => random 3

def bit (b : Bool) : String := if b then "1" else "0"

def vectors (depth : Nat) : Random (List String) := do
  let l ← random depth
  let r ← related l
  let some least := isAtLeast 1000 l r | return ["no answer"]
  let (a, b) := (← random 2, ← random 2)
  let by_ := fun n => if n = 0 then some a else if n = 1 then some b else none
  return [
    s!"max {show_ l} {show_ r} = {show_ (mkMax l r)}",
    s!"imax {show_ l} {show_ r} = {show_ (mkIMax l r)}",
    s!"never-zero {show_ l} = {bit (isNeverZero l)}",
    s!"always-zero {show_ l} = {bit (isAlwaysZero l)}",
    s!"normal {show_ l} = {show_ (normal l)}",
    s!"same {show_ l} {show_ r} = {bit (same l r)}",
    s!"at-least {show_ l} {show_ r} = {bit least}",
    s!"with {show_ l} {show_ a} {show_ b} = {show_ (levelWith by_ l)}"]

end Verification.Level

/-! ## Terms -/

namespace Verification.Term

def show_ : Term → String
  | bound n => s!"b{n}"
  | free n => s!"f{n}"
  | leaf n => s!"c{n}"
  | app f a => s!"A {show_ f} {show_ a}"
  | binder 0 t b => s!"L {show_ t} {show_ b}"
  | binder _ t b => s!"P {show_ t} {show_ b}"
  | let_ t v b => s!"T {show_ t} {show_ v} {show_ b}"
  | proj n v => s!"J{n} {show_ v}"

/-- A term with loose variables below `loose`. -/
def random (loose : Nat) : Nat → Random Term
  | 0 => do
    match ← below 3 with
    | 0 => return free (← below 4)
    | 1 => return leaf (← below 3)
    | _ => if loose = 0 then return leaf 3 else return bound (← below loose)
  | depth + 1 => do
    match ← below 6 with
    | 0 => random loose 0
    | 1 | 2 => return app (← random loose depth) (← random loose depth)
    | 3 | 4 => return binder (← below 2) (← random loose depth) (← random (loose + 1) depth)
    | _ =>
      if (← below 2) = 0 then return proj (← below 3) (← random loose depth)
      else return let_ (← random loose depth) (← random loose depth) (← random (loose + 1) depth)

def vectors : Random (List String) := do
  let count ← below 4
  let term ← match ← below 3 with
    | 0 => do
      -- The same part under different numbers of binders.
      let part ← random (count + 1) 2
      pure <| app (binder 0 part (app part (binder 1 part part))) (let_ part part part)
    | _ => random (count + (← below 3)) 5
  let values ← many count (random 0 1)
  let variables := (List.range 4).filter fun n => n % 2 = 0 || count > 1
  let opened := openUnder values 0 term
  return [
    s!"loose {show_ term} = {loose term}",
    s!"open {values.length} {" ".intercalate (values.map show_ ++ [show_ term])} = {show_ opened}",
    s!"close {variables.length} {" ".intercalate (variables.map fun n => show_ (free n))} "
      ++ s!"{show_ opened} = {show_ (closeUnder variables 0 opened)}"]

end Verification.Term

/-! ## Numbers -/

namespace Verification.Number

abbrev B := 2 ^ 64

def hex (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

/-- The limbs, the highest first, or `0`. -/
def show_ (limbs : List Nat) : String :=
  match limbs.reverse with
  | [] => "0"
  | top :: rest =>
    let pad (s : String) := String.ofList (List.replicate (16 - s.length) '0') ++ s
    String.join (hex top :: rest.map fun limb => pad (hex limb))

/-- Limbs that make carries and wrong estimates likely. -/
def limb : Random Nat := do
  match ← below 5 with
  | 0 => return 0
  | 1 => return B - 1
  | 2 => return 2 ^ (← below 64)
  | _ => word

def random (most : Nat) : Random (List Nat) := return normal (← many (← below (most + 1)) limb)

/-- Whether a division has to add the divisor again, which is rare. -/
def addsBack (l r : List Nat) : Bool := Id.run do
  let shift := 63 - r[r.length - 1]!.log2
  let divisor := shl 64 r shift
  let rest := shl 64 l shift
  let mut rest := rest ++ List.replicate (l.length + 1 - rest.length) 0
  for step in List.range (rest.length - divisor.length) do
    let at_ := rest.length - divisor.length - 1 - step
    let part := (rest.drop at_).take (divisor.length + 1)
    let digit := estimate B divisor[divisor.length - 1]! divisor[divisor.length - 2]!
      part[divisor.length]! part[divisor.length - 1]! part[divisor.length - 2]!
    if (subtractRow B digit divisor part 0).2 then return true
    rest := rest.take at_ ++ (divideStep B divisor part).2 ++ rest.drop (at_ + divisor.length + 1)
  return false

def product (l r : List Nat) : String :=
  s!"mul {show_ l} {show_ r} = {show_ (mul B l r)}"

def quotient (l r : List Nat) : List String :=
  let (quotient, rest) := divRem 64 l r
  [s!"div {show_ l} {show_ r} = {show_ quotient}", s!"rem {show_ l} {show_ r} = {show_ rest}"]

def vectors (most : Nat) : Random (List String) := do
  let (l, r) := (← random most, ← random most)
  let bits ← below 200
  let exponent ← below 12
  let digits ← many (← below 70) (below 10)
  let decimal := if digits.isEmpty then "0" else String.join (digits.map toString)
  let order := match cmp l r with | .lt => "0" | .eq => "1" | .gt => "2"
  let line (name : String) (result : List Nat) := s!"{name} {show_ l} {show_ r} = {show_ result}"
  return quotient l r ++ quotient (mul B l r) r ++ [
    line "add" (add B l r), line "sub" (sub B l r), product l r,
    line "gcd" ((gcd 64 10000 l r).getD [0]),
    line "and" (normal (limbwise (· &&& ·) l r)), line "or" (normal (limbwise (· ||| ·) l r)),
    line "xor" (normal (limbwise (· ^^^ ·) l r)), s!"cmp {show_ l} {show_ r} = {order}",
    s!"shl {show_ l} {bits} = {show_ (shl 64 l bits)}",
    s!"shr {show_ l} {bits} = {show_ (shr 64 l bits)}",
    s!"pow {show_ l} {exponent} = {show_ (pow B exponent [1] l)}",
    s!"decimal {decimal} = {show_ (fromDecimal B digits)}"]

/-- Long enough for Karatsuba's method, for pieces, and for both at once. -/
def large : Random (List String) := do
  let sizes := [(40, 40), (41, 40), (79, 40), (80, 40), (83, 81), (130, 41), (95, 170)]
  sizes.mapM fun (left, right) => do
    return product (normal (← many left limb)) (normal (← many right limb))

/-- Divisions where the first estimate is too large in all ways that there are. -/
def special : List (List Nat × List Nat) :=
  let half := 2 ^ 63
  [([0, 0, half, half - 1], [1, 0, half]),
    ([0, B - 2, half], [B - 1, half]),
    ([3, 0, half], [1, 0, half / 4]),
    ([B - 1, B - 1, B - 1, B - 1], [B - 1, B - 1]),
    ([0, 0, 0, 1], [B - 1, B - 1])]

end Verification.Number

/-! ## Files -/

def write (path : System.FilePath) (about : String) (lines : List String) : IO Unit := do
  if lines.contains "no answer" then throw <| IO.userError "a model gave up"
  IO.FS.writeFile path <| s!"# {about}, made by verification/Vectors.lean.\n"
    ++ String.join (lines.eraseDups.map (· ++ "\n"))

def main (arguments : List String) : IO Unit := do
  let [directory] := arguments | throw <| IO.userError "usage: Vectors.lean DIRECTORY"
  let directory : System.FilePath := directory
  let run {α} (seed : UInt64) (choose : Random α) : α := (choose.run seed).1
  let levels := run 1 do return (← many 40 (Level.vectors 2)) ++ (← many 160 (Level.vectors 4))
  write (directory / "levels.txt") "Universe levels" levels.flatten
  let terms := run 2 (many 150 Term.vectors)
  write (directory / "terms.txt") "Substitution" terms.flatten
  let numbers := run 3 do return (← many 60 (Number.vectors 3)) ++ (← many 20 (Number.vectors 8))
  let special := Number.special
  unless special.any fun (l, r) => Number.addsBack l r do
    throw <| IO.userError "no division adds the divisor again"
  write (directory / "numbers.txt") "Big numbers" <|
    numbers.flatten ++ (special.map fun (l, r) => Number.quotient l r).flatten ++ run 4 Number.large
