Inductive Option (A : Set) : Set :=
| none : Option A
| some : A -> Option A.

Inductive List (A : Set) : Set :=
| nil : List A
| cons : A -> List A -> List A.

Definition first (A : Set) (xs : List A) : Option A :=
  match xs with nil _ => none A | cons _ x _ => some A x end.

Fixpoint append (A : Set) (xs ys : List A) {struct xs} : List A :=
  match xs with
  | nil _ => ys
  | cons _ x rest => cons A x (append A rest ys)
  end.

Theorem cons_equal (A : Set) (x : A) (xs ys : List A) (e : xs = ys) :
  cons A x xs = cons A x ys.
Proof. destruct e. reflexivity. Qed.

Theorem append_assoc (A : Set) (xs ys zs : List A) :
  append A (append A xs ys) zs = append A xs (append A ys zs).
Proof.
  induction xs as [| x rest ih].
  - reflexivity.
  - exact (cons_equal A x (append A (append A rest ys) zs)
            (append A rest (append A ys zs)) ih).
Qed.
