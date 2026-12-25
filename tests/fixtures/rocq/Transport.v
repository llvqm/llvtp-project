(* Transport along an equality, and that it does nothing for a proof by reflexivity.

   The second has no proof without unfolding the first and reducing its `match`. *)

Definition transport (A : Type) (F : A -> Type) (x y : A) (e : x = y) (u : F x) : F y :=
  match e in _ = y' return F y' with eq_refl => u end.

Theorem transport_refl (A : Type) (F : A -> Type) (x : A) (u : F x) :
  transport A F x x eq_refl u = u.
Proof. reflexivity. Qed.
