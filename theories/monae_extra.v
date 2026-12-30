(******************************************************************************)
(*            Generic monadic combinators that could go into monae.           *)
(******************************************************************************)

From HB Require Import structures.
From mathcomp Require Import ssreflect ssrfun ssrbool ssrnat eqtype ssralg ssrnum reals.
From mathcomp Require Import interval_inference.
From infotheo Require Import realType_ext.
From monae Require Import hierarchy.

Local Open Scope monae_scope.
Local Open Scope proba_monad_scope.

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

Local Open Scope ring_scope.

HB.mixin Record isMonadChoiceConverse {R : realType} (M : UU0 -> UU0)
    of MonadProb R M := {
  choice_converse : forall (A : UU0) (f : A -> A) (q : {prob R}) (t1 t2 : M A),
    f \o f = f -> q != 0%:i01 ->
    (M # f) (t1 <| q |> t2) = t1 <| q |> t2 -> (M # f) t1 = t1 }.

#[short(type=choiceConverseMonad)]
HB.structure Definition MonadChoiceConverse {R : realType} :=
  {M of isMonadChoiceConverse R M}.

Arguments choice_converse {_ _ _} _ {_ _ _}.

HB.mixin Record isMonadRetInj (M : UU0 -> UU0) of Monad M := {
  injective_return : forall (A : UU0) (x1 x2 : A),
    Ret x1 = Ret x2 :> M A -> x1 = x2 }.

#[short(type=retInjMonad)]
HB.structure Definition MonadRetInj := {M of isMonadRetInj M}.

Arguments injective_return {_ _ _ _}.

#[short(type=probConverseMonad)]
HB.structure Definition MonadProbConverse {R : realType} :=
  {M of isMonadChoiceConverse R M & isMonadRetInj M}.
