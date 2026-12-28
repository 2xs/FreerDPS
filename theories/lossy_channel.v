From mathcomp Require Import boot functions boolp classical_sets ssrnum ssralg.
From mathcomp Require Import interval_inference reals.
From infotheo Require Import realType_ext.
From monae Require Import preamble hierarchy.
From FreerDPS Require Import all_freerdps socket.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope monae_scope.
Local Open Scope contract_scope.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Local Open Scope reals_ext_scope.

Inductive NETWORK (endpoint : Type) : effect :=
| DROP : (endpoint * endpoint)%type -> NETWORK endpoint unit.

Section channel_contract.
Context {R : realType} {msg : Type} {endpoint : eqType}.

Local Abbreviation FlipEff := (@FlipEff R).
Local Abbreviation NETWORK := (NETWORK endpoint).
Local Abbreviation queues := (queues msg endpoint).

Implicit Types (qs : queues) (sd : (endpoint * endpoint)).

Definition drop_last sd qs := update_queue (fun q => take (size q).-1 q) sd qs.

Lemma drop_fill_queue sd m qs : drop_last sd (fill_queue sd m qs) = qs.
Proof.
rewrite /drop_last update_queue_comp update_queue_id //.
by rewrite compE size_rcons -cats1 take_size_cat.
Qed.

Lemma queues_inv_drop may_send sd qs :
  queues_inv may_send qs -> queues_inv may_send (drop_last sd qs).
Proof.
by move=> ?; apply: queues_inv_update=> // q; rewrite takeEmask; exact/all_mask.
Qed.

Definition network_step qs : forall X, NETWORK X -> X -> queues :=
  fun X cmd _ => match cmd with DROP sd => drop_last sd qs end.

Definition holds_packet sd qs : bool := ~~ nilp (qs sd).

Definition network_req qs : forall X, NETWORK X -> Prop :=
  fun X cmd => match cmd with DROP sd => holds_packet sd qs end.

Definition network_c : contract NETWORK queues :=
  make_contract network_step network_req no_promise.

Definition channel_c {ChanF : effect} `{[:: NETWORK; FlipEff] -<< ChanF} :
    contract ChanF queues :=
  network_c -^- flip_c.

Section channel_inv.
Variable may_send : (endpoint * endpoint)%type -> msg -> bool.

Lemma network_handler_preserves_inv X (cmd : NETWORK X) :
  preserves_invariant (queues_inv may_send) (hoare_of_contract network_c cmd).
Proof.
move=> ?+? _ [-> _]; case: cmd=> ??; exact: queues_inv_drop.
Qed.

Lemma channel_handler_preserves_inv {ChanF : effect}
    `{[:: NETWORK; FlipEff] -<< ChanF} X (cmd : ChanF X) :
  preserves_invariant (queues_inv may_send) (hoare_of_contract channel_c cmd).
Proof.
apply: shared_preserves_invariant.
- exact: network_handler_preserves_inv.
- exact: flip_handler_preserves_inv.
Qed.
End channel_inv.
End channel_contract.

Section transmit.
Context {R : realType} {endpoint : eqType} {Fx : effect}.
Context `{[:: NETWORK endpoint; @FlipEff R] -<< Fx} {M : freerMonad Fx}.
Context (p : {prob R}).

Implicit Types sd : (endpoint * endpoint).

Definition drop_packet sd : M unit := ptrigger (DROP sd).

Definition transmit sd : M unit := drop_packet sd <|| p ||> skip.

Lemma syn_drop_packet sd :
  providesOnlyF (F := NETWORK endpoint) (drop_packet sd : M unit).
Proof. by exists (frTrigger (DROP sd)). Qed.
End transmit.

(* We split because of the provideT we will go through *)
Section transmit_syntax.
Context {R : realType} {endpoint : eqType} {ChanF Fx : effect}.
Context `{Hchan : [:: NETWORK endpoint; @FlipEff R] -<< ChanF}.
Context `{HC : ChanF -< Fx} {M : freerMonad Fx} (p : {prob R}).

Lemma syn_transmit (sd : (endpoint * endpoint)%type) :
  providesOnlyF (F := ChanF) (transmit p sd : M unit).
Proof.
exists (frBind (frTrigger (inj (flipe p))) (fun lost =>
  if lost then frTrigger (inj (DROP sd)) else frRet tt)).
by congr (_ >>= _); apply: funext=> -[].
Qed.
End transmit_syntax.

#[export] Hint Extern 0 (providesOnlyF (drop_packet _)) =>
  solve [exact: syn_drop_packet] : core.
#[export] Hint Extern 0 (providesOnlyF (transmit _ _)) =>
  solve [exact: syn_transmit] : core.

Section transmit_hoare.
Context {R : realType} {msg : Type} {endpoint : eqType} {Fx : effect}.
Context `{[:: NETWORK endpoint; @FlipEff R] -<< Fx} {M : freerMonad Fx}.
Context (p : {prob R}) (sd : (endpoint * endpoint)).

Implicit Types qs : queues msg endpoint.

Lemma pre_transmit :
  [set qs : queues msg endpoint | holds_packet sd qs] `<=`
  pre (channel_c |~ (transmit p sd : M unit)).
Proof.
move=> qs queued; rewrite freer_to_hoare_bindE freer_contract_right //.
split; first by rewrite pre_to_hoare_triggerP.
move=> [] ? /post_to_hoare_triggerP [-> _]; last by rewrite pre_skip.
by rewrite freer_contract_left // pre_to_hoare_triggerP.
Qed.

Lemma post_transmit qs u qs' :
  post (channel_c |~ (transmit p sd : M unit)) qs u qs' ->
  qs' = qs \/ qs' = drop_last sd qs.
Proof.
rewrite freer_to_hoare_bindE freer_contract_right //.
case=> -[] [?] [/post_to_hoare_triggerP [-> _]];
  last by rewrite post_ret=> -[_ <-]; left.
by rewrite freer_contract_left //;  move/post_to_hoare_triggerP=> [-> _]; right.
Qed.
End transmit_hoare.
