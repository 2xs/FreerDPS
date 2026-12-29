(******************************************************************************)
(*            Generic monadic combinators that could go into monae.           *)
(******************************************************************************)

From HB Require Import structures.
From mathcomp Require Import ssreflect ssrfun ssrbool ssrnat.
From monae Require Import hierarchy.

Local Open Scope monae_scope.

Definition when {X} {M : monad} (b : bool) (m : M X) : M unit :=
  if b then m >> skip else skip.

Fixpoint retry_until {M : monad} {A : UU0} (stop : pred A) (run : M A)
    (fuel : nat) : M A :=
  if fuel is fuel'.+1 then
    run >>= fun r => if stop r then Ret r else retry_until stop run fuel'
  else run.

Lemma get_put_bind (S : UU0) {M : stateMonad S} {A : UU0} (m : M A) :
  get >>= (fun s => put s >> m) = m.
Proof. by rewrite -bindA getput bindskipf. Qed.

(** The product of two monads, componentwise. *)
Section prod_monad.
Context (N1 N2 : monad).

Let acto (A : UU0) : UU0 := (N1 A * N2 A)%type.

Let ret : idfun ~~> acto := fun A x => (Ret x, Ret x).

Let bind A B (m : acto A) (f : A -> acto B) : acto B :=
  (m.1 >>= fun x => (f x).1, m.2 >>= fun x => (f x).2).

Let left_neutral : BindLaws.left_neutral bind ret.
Proof. by move=> A B a f; rewrite /bind /= !bindretf -surjective_pairing. Qed.

Let right_neutral : BindLaws.right_neutral bind ret.
Proof. by move=> A m; rewrite /bind /= !bindmret -surjective_pairing. Qed.

Let assoc : BindLaws.associative bind.
Proof. by move=> A B C m f g; rewrite /bind /= !bindA. Qed.

Definition prod_monad : monad := HB.pack_for monad acto
  (isMonad_ret_bind.Build acto left_neutral right_neutral assoc).

End prod_monad.
