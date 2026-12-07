(******************************************************************************)
(*            Generic monadic combinators that could go into monae.           *)
(******************************************************************************)

From mathcomp Require Import ssreflect ssrbool ssrnat.
From mathcomp Require Import reals.
From infotheo Require Import realType_ext.
From monae Require Import hierarchy proba_lib.

Local Open Scope monae_scope.
Local Open Scope proba_monad_scope.
Local Open Scope reals_ext_scope.

Definition when {X} {M : monad} (b : bool) (m : M X) : M unit :=
  if b then m >> skip else skip.

Fixpoint retry_until {M : monad} {A : UU0} (stop : pred A) (run : M A)
    (fuel : nat) : M A :=
  if fuel is fuel'.+1 then
    run >>= fun r => if stop r then Ret r else retry_until stop run fuel'
  else run.

Fact bcoin_or_true {R : realType} {M : probMonad R} (p q : {prob R}) :
  Ret true <| p |> bcoin q = bcoin [s_of p, q] :> M bool.
Proof. by rewrite /bcoin choiceA choicemm. Qed.
