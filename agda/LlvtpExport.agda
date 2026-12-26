-- Writes what Agda has of some definitions, as docs/agda-profile.md says.
--
-- Whatever that document does not cover is an error here. In particular nothing is
-- left out silently: a check that accepted the rest would mean less than it says.
module LlvtpExport where

open import Agda.Primitive using (Level; lzero; lsuc; _⊔_)
open import Agda.Builtin.Bool
open import Agda.Builtin.Char
open import Agda.Builtin.Equality
open import Agda.Builtin.List
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Reflection
open import Agda.Builtin.Sigma
open import Agda.Builtin.String
open import Agda.Builtin.Unit

if_then_else_ : ∀ {a} {A : Set a} → Bool → A → A → A
if true  then x else _ = x
if false then _ else y = y

_>>=_ : ∀ {a b} {A : Set a} {B : Set b} → TC A → (A → TC B) → TC B
_>>=_ = bindTC

_>>_ : ∀ {b} {B : Set b} → TC ⊤ → TC B → TC B
m >> n = bindTC m λ _ → n

_==_ : Name → Name → Bool
_==_ = primQNameEquality

------------------------------------------------------------------------
-- Text

-- A part of a line, a definition that has to come before it, or a reason why there
-- is no such line.
data Piece : Set where
  text    : String → Piece
  needs   : Name → Piece
  refused : String → Piece

-- Something to put in front of other pieces.
Out : Set
Out = List Piece → List Piece

infixr 5 _∙_
_∙_ : Out → Out → Out
(f ∙ g) rest = f (g rest)

none : Out
none rest = rest

str refuse : String → Out
str s rest = text s ∷ rest
refuse s rest = refused s ∷ rest

number : Nat → Out
number n = str (primShowNat n)

need : Name → Out
need n rest = needs n ∷ rest

separated : {A : Set} → (A → Out) → List A → Out
separated f []           = none
separated f (x ∷ [])     = f x
separated f (x ∷ y ∷ ys) = f x ∙ str "," ∙ separated f (y ∷ ys)

-- Agda's names have no spaces and no quotes, but they can have a backslash, which
-- JSON does not take as it is.
isSafe : List Char → Bool
isSafe [] = true
isSafe (c ∷ cs) with primCharEquality c '\\'
... | true  = false
... | false = isSafe cs

-- Agda names a generated helper with-<number>. Its number depends on what
-- comes before it in the file. Ordinary names like with-default are stable.
digits : List Char → Bool
digits []       = true
digits (c ∷ cs) = if primIsDigit c then digits cs else false

isWith : List Char → Bool
isWith [] = false
isWith ('.' ∷ 'w' ∷ 'i' ∷ 't' ∷ 'h' ∷ '-' ∷ c ∷ cs) =
  if digits (c ∷ cs) then true else isWith (c ∷ cs)
isWith (_ ∷ cs) = isWith cs

constant variable′ : String → Out
constant s = if isSafe (primStringToList s) then str s else refuse "a name has a backslash"
variable′ s = if isSafe (primStringToList s) then str s else str "x"

------------------------------------------------------------------------
-- Terms, as words in the order in which a stack needs them

-- One of two words, depending on whether an argument is hidden.
hiding′ : Visibility → String → String → Out
hiding′ visible   v h = str v
hiding′ hidden    v h = str h
hiding′ instance′ v h = refuse "instance arguments are not supported"

info : ArgInfo → String → String → Out
info (arg-info v (modality relevant quantity-ω)) x y = hiding′ v x y
info (arg-info v (modality irrelevant _)) x y = refuse "irrelevance is not supported"
info (arg-info v (modality _ quantity-0)) x y = refuse "erasure is not supported"

successors : Nat → Out
successors zero    = none
successors (suc n) = str "s " ∙ successors n

mutual
  term : Term → Out
  term (var x args)  = str "v " ∙ number x ∙ str " " ∙ applied args
  term (con c args)  = reference c ∙ applied args
  term (def f args)  =
    if f == quote Level then level "U " args else
    if f == quote lzero then level "z " args else
    if f == quote lsuc  then level "s " args else
    if f == quote _⊔_   then level "m " args else
    (reference f ∙ applied args)
  term (lam v (abs _ t)) = term t ∙ hiding′ v "l " "L "
  term (pi (arg i a) (abs x b)) = term a ∙ term b ∙ info i "p " "P " ∙ variable′ x ∙ str " "
  term (agda-sort s) = sort s
  term (pat-lam _ _) = refuse "functions with patterns in terms are not supported"
  term (lit _)       = refuse "literals are not supported"
  term (meta _ _)    = refuse "the term is not complete"
  term unknown       = refuse "the term is of a kind that reflection does not show"

  reference : Name → Out
  reference n = need n ∙ str "c " ∙ constant (primShowQName n) ∙ str " "

  applied : List (Arg Term) → Out
  applied []               = none
  applied (arg i x ∷ args) = term x ∙ info i "a " "A " ∙ applied args

  -- These have as many arguments as the word needs, or it means something else.
  level : String → List (Arg Term) → Out
  level "U " []                       = str "U "
  level "z " []                       = str "z "
  level "s " (arg _ l ∷ [])           = term l ∙ str "s "
  level "m " (arg _ l ∷ arg _ r ∷ []) = term l ∙ term r ∙ str "m "
  level _    _                        = refuse "a function on levels is used without arguments"

  sort : Sort → Out
  sort (set l)     = term l ∙ str "S "
  sort (lit n)     = str "z " ∙ successors n ∙ str "S "
  sort (prop _)    = refuse "Prop is not supported"
  sort (propLit _) = refuse "Prop is not supported"
  sort (inf _)     = refuse "Setω is not supported"
  sort unknown     = refuse "a sort is of a kind that reflection does not show"

mutual
  pattern′ : Pattern → Out
  pattern′ (var x)    = str "v " ∙ number x ∙ str " "
  pattern′ (dot t)    = term t ∙ str "d "
  pattern′ (con c ps) = reference c ∙ patterns ps ∙ str "k -" ∙ kinds ps ∙ str " "
  pattern′ (lit _)    = refuse "literals are not supported"
  pattern′ (proj _)   = refuse "copatterns are not supported"
  pattern′ (absurd _) = refuse "absurd patterns are not supported"

  patterns : List (Arg Pattern) → Out
  patterns []             = none
  patterns (arg _ p ∷ ps) = pattern′ p ∙ patterns ps

  kinds : List (Arg Pattern) → Out
  kinds []             = none
  kinds (arg i _ ∷ ps) = info i "v" "h" ∙ kinds ps

------------------------------------------------------------------------
-- Definitions

variable″ : Σ String (λ _ → Arg Type) → Out
variable″ (x , arg i t) =
  str "{\"name\":\"" ∙ variable′ x ∙ str "\",\"hidden\":" ∙ info i "false" "true" ∙
  str ",\"type\":\"" ∙ term t ∙ str "\"}"

clause′ : Clause → Out
clause′ (clause tel ps t) =
  str "{\"variables\":[" ∙ separated variable″ tel ∙ str "],\"patterns\":\"" ∙ patterns ps ∙
  str "\",\"kinds\":\"" ∙ kinds ps ∙ str "\",\"result\":\"" ∙ term t ∙ str "\"}"
clause′ (absurd-clause _ _) = refuse "absurd patterns are not supported"

named : Name → Type → Out
named n t = str "\"name\":\"" ∙ constant (primShowQName n) ∙ str "\",\"type\":\"" ∙ term t ∙ str "\""

constructors : List Name → TC (List (Σ Name (λ _ → Type)))
constructors []       = returnTC []
constructors (c ∷ cs) = do
  t  ← getType c
  ts ← constructors cs
  returnTC ((c , t) ∷ ts)

-- A data parameter is explicit in the type and hidden in each constructor.
-- The audit checks which variables are used and in which order.
arity : Nat → Type → Bool
arity zero    (agda-sort (lit zero)) = true
arity (suc p) (pi (arg (arg-info visible _) (agda-sort (lit zero))) (abs _ t)) = arity p t
arity _ _ = false

variables : List (Arg Term) → Bool
variables [] = true
variables (arg _ (var _ []) ∷ xs) = variables xs
variables _ = false

fieldType : Term → Bool
fieldType (var _ []) = true
fieldType (def _ xs) = variables xs
fieldType _          = false

isPlain : Nat → Term → Bool
isPlain (suc p) (pi (arg (arg-info hidden _) (agda-sort (lit zero))) (abs _ t)) = isPlain p t
isPlain zero (pi (arg _ a) (abs _ b)) =
  if fieldType a then isPlain zero b else false
isPlain zero (def _ xs) = variables xs
isPlain _    _          = false

arePlain : Nat → List (Σ Name (λ _ → Type)) → Bool
arePlain p []             = true
arePlain p ((_ , t) ∷ ts) = if isPlain p t then arePlain p ts else false

plain : Name → Nat → Type → List (Σ Name (λ _ → Type)) → Out
plain n p t cs =
  if n == quote _≡_ then none else
  if arity p t then
    (if arePlain p cs then none else refuse "a constructor takes something else than plain data")
  else refuse "data types with indices, hidden parameters or in another universe than Set are not supported"

definition : Name → Type → Definition → TC Out
definition n t (function []) = returnTC (refuse "functions without clauses are not supported")
definition n t (function cs) =
  returnTC (str "{\"function\":{" ∙ named n t ∙ str ",\"clauses\":[" ∙ separated clause′ cs ∙ str "]}}")
definition n t (data-type pars cs) = do
  ts ← constructors cs
  returnTC (plain n pars t ts ∙ str "{\"data\":{" ∙ named n t ∙ str ",\"params\":" ∙ number pars ∙ str ",\"constructors\":[" ∙
            separated (λ { (c , t) → str "{" ∙ named c t ∙ str "}" }) ts ∙ str "]}}")
definition n t (record-type _ _) = returnTC (refuse "records are not supported")
definition n t (data-cons _ _)   = returnTC (refuse "it is a constructor")
definition n t axiom             = returnTC (refuse "it is a postulate, or abstract")
definition n t prim-fun          = returnTC (refuse "it is a primitive")

-- What a line with this constant needs. A data type is written with its constructors.
owner : Name → TC Name
owner n = getDefinition n >>= λ where
  (data-cons d _) → returnTC d
  _               → returnTC n

member : Name → List Name → Bool
member n []       = false
member n (m ∷ ms) = if n == m then true else member n ms

print : List Piece → TC ⊤
print ps = debugPrint "llvtp" 0 (strErr "llvtp:" ∷ parts ps)
  where
  parts : List Piece → List ErrorPart
  parts []            = []
  parts (text s ∷ ps) = strErr s ∷ parts ps
  parts (_ ∷ ps)      = parts ps

fail : ∀ {a} {A : Set a} → Name → String → TC A
fail n why = typeError (strErr (primShowQName n) ∷ strErr ": " ∷ strErr why ∷ [])

-- Writes a definition after those that it needs, unless it is there already. The first
-- list has what is being written, and the second what was.
{-# TERMINATING #-}
visit : List Name → Name → List Name → TC (List Name)

require : List Name → Name → List Piece → List Name → TC (List Name)
require open′ n []               done = returnTC done
require open′ n (text _ ∷ ps)    done = require open′ n ps done
require open′ n (refused s ∷ ps) done = fail n s
require open′ n (needs m ∷ ps)   done = do
  m ← owner m
  -- A definition can mention itself.
  done ← if m == n then returnTC done else visit open′ m done
  require open′ n ps done

visit open′ n done =
  if member n done then returnTC done else
  if member n open′ then fail n "mutual definitions are not supported" else do
    if isWith (primStringToList (primShowQName n))
      then fail n "`with` is not supported" else returnTC tt
    t ← getType n
    d ← getDefinition n
    out ← definition n t d
    let line = out []
    done ← require (n ∷ open′) n line done
    print line
    returnTC (n ∷ done)

visitAll : List Name → List Name → TC (List Name)
visitAll []       done = returnTC done
visitAll (n ∷ ns) done = do
  n ← owner n
  done ← visit [] n done
  visitAll ns done

length : {A : Set} → List A → Nat
length []       = zero
length (_ ∷ xs) = suc (length xs)

macro
  -- Exports these definitions and all that they need. Reflection cannot tell the
  -- version of Agda.
  export : String → List Name → Term → TC ⊤
  export version names hole = withReconstructed true do
    print ((str "{\"meta\":{\"format\":{\"name\":\"agda-export\",\"version\":\"1.0\"},\"agda\":\"" ∙
            str version ∙ str "\"}}") [])
    done ← visitAll names []
    print ((str "{\"end\":{\"declarations\":" ∙ number (length done) ∙ str "}}") [])
    unify hole (con (quote tt) [])
