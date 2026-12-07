From mathcomp Require Import boot functions boolp ssrnum ssralg.
From mathcomp Require Import interval_inference reals.
From infotheo Require Import realType_ext.
From monae Require Import preamble hierarchy.
From FreerDPS Require Import all_freerdps socket.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope monae_scope.
Local Open Scope contract_scope.
Local Open Scope ring_scope.
Local Open Scope reals_ext_scope.

(* [DROP s d] loses the packet in the slot (s, d). *)
Inductive NETWORK (endpoint : Type) : effect :=
| DROP : endpoint -> endpoint -> NETWORK endpoint unit.

Section channel_contract.
Context {R : realType} {msg : Type} {endpoint : eqType}.

Local Abbreviation FlipEff := (@FlipEff R).
Local Abbreviation NETWORK := (NETWORK endpoint).
Local Abbreviation queues := (queues msg endpoint).

Implicit Types (qs : queues) (s d : endpoint).

Definition flip_promise qs : forall X, FlipEff X -> X -> Prop :=
  fun X cmd => match cmd with
  | flipe q => fun b => ((q == 1%:i01) ==> b) /\ ((q == 0%:i01) ==> ~~ b)
  end.

Definition flip_c : contract FlipEff queues :=
  make_contract const_witness no_requirement flip_promise.

Definition network_step qs : forall X, NETWORK X -> X -> queues :=
  fun X cmd _ => match cmd with DROP s d => consume_queue s d qs end.

Definition holds_packet s d qs : bool := isSome (qs s d).

Definition network_req qs : forall X, NETWORK X -> Prop :=
  fun X cmd => match cmd with DROP s d => holds_packet s d qs end.

Definition network_c : contract NETWORK queues :=
  make_contract network_step network_req no_promise.

Definition channel_c {ChanF : effect} `{NETWORK ;; FlipEff -<< ChanF} :
    contract ChanF queues :=
  network_c -^- flip_c.

Section channel_inv.
Variable may_send : endpoint -> endpoint -> msg -> bool.

Lemma network_handler_preserves_inv X (cmd : NETWORK X) :
  preserves_invariant (queues_inv may_send) (hoare_of_contract network_c cmd).
Proof.
move=> ?+? _ [-> _]; case: cmd=> ???; exact: queues_inv_consume.
Qed.

Lemma flip_handler_preserves_inv X (cmd : FlipEff X) :
  preserves_invariant (queues_inv may_send) (hoare_of_contract flip_c cmd).
Proof. by move=> ????[->]. Qed.

Lemma channel_handler_preserves_inv {ChanF : effect}
    `{NETWORK ;; FlipEff -<< ChanF} X (cmd : ChanF X) :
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
Context `{NETWORK endpoint ;; @FlipEff R -<< Fx} {M : freerMonad Fx}.
Context (p : {prob R}).

Implicit Types s d : endpoint.

Definition drop_packet s d : M unit := ptrigger (DROP s d).

(* The packet in the slot (s, d) is lost with probability [p]. *)
Definition transmit s d : M unit := drop_packet s d <|| p ||> skip.

Lemma syn_flip : providesOnlyF (F := @FlipEff R) (flip p : M bool).
Proof. by exists (frTrigger (flipe p)). Qed.

Lemma syn_drop_packet s d :
  providesOnlyF (F := NETWORK endpoint) (drop_packet s d : M unit).
Proof. by exists (frTrigger (DROP s d)). Qed.
End transmit.

(* We split because of the provideT we will go through *)
Section transmit_syntax.
Context {R : realType} {endpoint : eqType} {ChanF Fx : effect}.
Context `{Hchan : NETWORK endpoint ;; @FlipEff R -<< ChanF}.
Context `{HC : ChanF -< Fx} {M : freerMonad Fx} (p : {prob R}).

Lemma syn_transmit (s d : endpoint) :
  providesOnlyF (F := ChanF) (transmit p s d : M unit).
Proof.
exists (frBind (frTrigger (inj (flipe p))) (fun lost =>
  if lost then frTrigger (inj (DROP s d)) else frRet tt)).
by congr (_ >>= _); apply: funext=> -[].
Qed.
End transmit_syntax.

#[export] Hint Extern 0 (providesOnlyF (flip _)) =>
  solve [exact: syn_flip] : core.
#[export] Hint Extern 0 (providesOnlyF (drop_packet _ _)) =>
  solve [exact: syn_drop_packet] : core.
#[export] Hint Extern 0 (providesOnlyF (transmit _ _ _)) =>
  solve [exact: syn_transmit] : core.

Section transmit_hoare.
Context {R : realType} {msg : Type} {endpoint : eqType} {Fx : effect}.
Context `{NETWORK endpoint ;; @FlipEff R -<< Fx} {M : freerMonad Fx}.
Context (p : {prob R}) (s d : endpoint).

Implicit Types qs : queues msg endpoint.

Lemma pre_transmit qs :
  holds_packet s d qs -> pre (channel_c |~ (transmit p s d : M unit)) qs.
Proof.
move=> queued; rewrite freer_to_hoare_bindE freer_contract_right //.
split; first by rewrite pre_to_hoare_triggerP.
move=> [] ? /post_to_hoare_triggerP [-> _]; last by rewrite pre_skip.
by rewrite freer_contract_left // pre_to_hoare_triggerP.
Qed.

Lemma post_transmit qs u qs' :
  post (channel_c |~ (transmit p s d : M unit)) qs u qs' ->
  qs' = qs \/ qs' = consume_queue s d qs.
Proof.
rewrite freer_to_hoare_bindE freer_contract_right //.
case=> -[] [?] [/post_to_hoare_triggerP [-> _]]; last first.
  by rewrite post_ret=> -[_ <-]; left.
rewrite freer_contract_left //.
by move/post_to_hoare_triggerP=> [-> _]; right.
Qed.
End transmit_hoare.
