/-
Theorems that some releases of Lean's kernel accept and others do not. See
docs/lean4-audit.md. `scripts/gen_fixtures.sh` compiles this file and exports
them.

Every proof is `Eq.refl`, so all depends on whether the kernel finds both sides
equal. The elaborator is not asked. A theorem that the kernel of the running
release rejects is left out, and exporting it then fails.
-/
import Lean
open Lean Meta Elab

structure Partial (α : Type) where
  a : α
  w : Unit

def rel (_ _ : Unit) : Prop := False

theorem accessible : Acc rel () := Acc.intro () fun _ h => False.elim h

def byRefl (name : Name) (statement : TermElabM Expr) : Command.CommandElabM Unit :=
  Command.liftTermElabM do
    let type ← statement
    Term.synthesizeSyntheticMVarsNoPostponing
    let type ← instantiateMVars type
    let value ← forallTelescope type fun xs equation => do
      let some (α, lhs, _) := equation.eq? | throwError "not an equation"
      mkLambdaFVars xs (mkApp2 (mkConst ``Eq.refl [← getLevel α]) α lhs)
    let decl := Declaration.thmDecl { name, levelParams := [], type, value }
    match (← getEnv).toKernelEnv.addDeclCore 0 0 decl none with
    | .ok _ => addDecl decl
    | .error _ => logInfo m!"{name} is rejected"

-- Revision 3: a constructor is eta-expanded even if arguments are missing.
run_cmd byRefl `partialEta <| do
  Term.elabTerm (← `(∀ (α : Type) (t : Unit → Partial α), t = Partial.mk (t ()).a)) none

-- Revision 3: a recursor with large elimination eta-expands proofs.
run_cmd byRefl `propEta <| do
  Term.elabTerm (← `(∀ (p q : Prop) (h : p ∧ q) (n : Nat),
    @And.rec p q (fun _ => Nat) (fun _ _ => n) h = n)) none

-- Revision 1: a proof is reduced until a recursor sees its constructor.
run_cmd byRefl `accTheorem <| do
  Term.elabTerm (← `(@Acc.rec Unit rel (fun _ _ => Nat) (fun _ _ _ => 0) () accessible = 0)) none

-- All revisions: here the constructor is in plain sight.
run_cmd byRefl `accIntro <| do
  Term.elabTerm (← `(@Acc.rec Unit rel (fun _ _ => Nat) (fun _ _ _ => 0) ()
    (Acc.intro () fun _ h => False.elim h) = 0)) none
