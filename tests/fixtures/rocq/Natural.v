(* Addition by recursion on the first argument, and by induction that nothing changes
   when zero is added on the other side.

   Rocq makes the principles of induction itself. They are exported like all others. *)
Inductive N : Set := zero : N | suc : N -> N.

Fixpoint add (n m : N) {struct n} : N :=
  match n with
  | zero => m
  | suc n => suc (add n m)
  end.

Theorem suc_equal (n m : N) (e : n = m) : suc n = suc m.
Proof. destruct e. reflexivity. Qed.

Theorem add_zero (n : N) : add n zero = n.
Proof.
  induction n as [| n h].
  - reflexivity.
  - exact (suc_equal (add n zero) n h).
Qed.
