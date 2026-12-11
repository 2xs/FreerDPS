From mathcomp Require Import boot boolp functions ssrnum ssralg.
From mathcomp Require Import interval_inference reals.
From infotheo Require Import realType_ext.
From monae Require Import preamble hierarchy proba_lib.
From FreerDPS Require Import init monae_extra effect freer free_choice contract
  component.
From FreerDPS Require Import prob_state.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope proba_monad_scope.
Local Open Scope monae_scope.

(******************************************************************************)
(* Probabilistic contracts.                                                   *)
(*                                                                            *)
(* TODO                                                                       *)
(*                                                                            *)
(*       compliant c psem == TODO                                             *)
(*   prob_contract R Fx S == TODO                                             *)
(*     prob_of_contract c == TODO                                             *)
(*                 c !~ p == TODO                                             *)
(* prob_correct_component == TODO                                             *)
(*       flip_compliant c == TODO                                             *)
(******************************************************************************)

Definition compliant {R : realType} {Fx : effect} `{HF : @FlipEff R -< Fx}
    {S : UU0} (c : contract Fx S) (psem : S -> forall X, Fx X -> X) :=
  forall s X (cmd : Fx X), prj (F := @FlipEff R) cmd = None ->
    promise c s cmd (psem s X cmd).

Definition flip_compliant {R : realType} {Fx : effect}
    `{HF : @FlipEff R -< Fx} {S : UU0} (c : contract Fx S) :=
  forall s X (cmd : Fx X) (f : @FlipEff R X) (x : X),
    prj (F := @FlipEff R) cmd = Some f -> @flip_promise R S s X f x ->
    promise c s cmd x /\ state_update c s cmd x = s.

Record prob_contract (R : realType) (Fx : effect) `{@FlipEff R -< Fx}
    (S : UU0) := make_prob_contract {
  hoare_side :> contract Fx S ;
  psem : S -> forall X, Fx X -> X ;
  psem_compliant : compliant (R := R) hoare_side psem ;
  coin_compliant : flip_compliant (R := R) hoare_side }.

Arguments prob_contract R Fx {_} S.
Arguments make_prob_contract {R Fx _ S} [hoare_side psem] psem_compliant
  coin_compliant.
Arguments psem {R Fx _ S} p s [X] _.
Arguments psem_compliant {R Fx _ S} p s [X].
Arguments coin_compliant {R Fx _ S} p [s X cmd f x].

Section prob_of_contract.
Context {R : realType} {Fx : effect} `{HF : @FlipEff R -< Fx} {S : UU0}.
Context {N : probDrStateMonad R S}.
Variable c : prob_contract R Fx S.

Definition store_op X (cmd : Fx X) : N X :=
  get >>= fun s =>
    let t := psem c s cmd in put (state_update c s cmd t) >> Ret t.

Definition prob_of_contract : Fx ~~> N :=
  fun X cmd => match prj (F := @FlipEff R) cmd with
  | Some f => match f in FlipEff Y return N Y with
              | flipe q => bcoin q
              end
  | None => store_op cmd
  end.

Lemma prob_of_contract_flip q : prob_of_contract (inj (flipe q)) = bcoin q.
Proof. by rewrite /prob_of_contract injK_Some. Qed.

Lemma prob_of_contract_store X (cmd : Fx X) :
  prj (F := @FlipEff R) cmd = None -> prob_of_contract cmd = store_op cmd.
Proof. by rewrite /prob_of_contract=> ->. Qed.

Lemma prob_of_contract_unit (cmd : Fx unit) :
  prj (F := @FlipEff R) cmd = None ->
  prob_of_contract cmd =
  get >>= fun s => put (state_update c s cmd tt) >> Ret tt.
Proof.
move/prob_of_contract_store=> ->; rewrite /store_op; bind_ext=> s.
by case: (psem c s cmd).
Qed.

(* A non-flip command whose promise fixes its result to [f s]. *)
Lemma prob_of_contract_promise X (cmd : Fx X) (f : S -> X) :
  prj (F := @FlipEff R) cmd = None ->
  (forall s r, promise c s cmd r -> r = f s) ->
  prob_of_contract cmd =
  get >>= fun s => put (state_update c s cmd (f s)) >> Ret (f s).
Proof.
move=> flip0 promise_f; rewrite prob_of_contract_store // /store_op.
bind_ext=> s.
by have -> := promise_f s _ (psem_compliant c s cmd flip0).
Qed.

End prob_of_contract.

Section freer_to_prob.
Context {R : realType} {Fx : effect} `{HF : @FlipEff R -< Fx} {S : UU0}.
Context {M : freerMonad Fx} {N : probDrStateMonad R S}.
Variable c : prob_contract R Fx S.

Definition freer_to_prob : M ~~> N := denote N (prob_of_contract c).

Lemma freer_to_prob_retE A (a : A) : freer_to_prob (Ret a) = Ret a.
Proof. exact: denote_ret. Qed.

Lemma freer_to_prob_bindE A B (p : M A) (f : A -> M B) :
  freer_to_prob (p >>= f) = freer_to_prob p >>= fun x => freer_to_prob (f x).
Proof. exact: denote_bind. Qed.

Lemma to_prob_triggerE A (cmd : Fx A) :
  freer_to_prob (trigger A cmd) = prob_of_contract c cmd.
Proof. exact: denote_trigger. Qed.

Lemma freer_to_prob_retry_until A (stop : pred A) (run : M A) fuel :
  freer_to_prob (retry_until stop run fuel) =
  retry_until stop (freer_to_prob run) fuel.
Proof. exact: denote_retry_until. Qed.

End freer_to_prob.
Arguments freer_to_prob {R Fx _ S M N} c {U} : rename, simpl never.

Notation "c !~ p" := (freer_to_prob c p) (at level 60, no associativity).

Section prob_correct_component.
Context {R : realType} {Fin Fx : effect} `{HF : @FlipEff R -< Fx}.
Context {S : UU0} {M : freerMonad Fx} {N : probDrStateMonad R S}.

Definition prob_correct_component (compo : component (M := M) Fin Fx)
    (c : prob_contract R Fx S) (s0 : S) (ref_proto : Fin ~~> N) :=
  forall T (cmd : Fin T),
    put s0 >> (c !~ compo T cmd) = put s0 >> ref_proto T cmd.

End prob_correct_component.
