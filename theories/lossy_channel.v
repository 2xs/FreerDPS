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

Inductive NETWORK (node : eqType) : effect :=
| DROP : node * node -> NETWORK node unit.

Section channel_contract.
Context {R : realType} {msg : Type} {node : eqType}.

Local Abbreviation FlipEff := (@FlipEff R).
Local Abbreviation NETWORK := (NETWORK node).
Local Abbreviation queues := (queues msg node).

Implicit Types (qs : queues) (sd : node * node).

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
Context (may_send : send_policy msg node).

Lemma network_handler_preserves_inv X (cmd : NETWORK X) :
  preserves_invariant (queues_inv may_send) (hoare_of_contract network_c cmd).
Proof.
move=> ?+? _ [-> _]; case: cmd=> ??; exact: queues_inv_drop.
Qed.
End channel_inv.
End channel_contract.

Section lossy_socket.
Context {R : realType} {msg : Type} {node : eqType} {Fx : effect}.
Context (p : {prob R}) (me : node).
Context `{[:: socket_api msg me; NETWORK node; @FlipEff R] -<* Fx}.
Context {M : freerMonad Fx}.

Definition lossy_socket : component (M := M) (socket_api msg me) Fx :=
  fun _ cmd => match cmd with
  | SEND d m => ptrigger (SEND me d m) >>
      ((ptrigger (DROP (me, d)) >> Ret false) <|| p ||> Ret true)
  | RECV s => ptrigger (RECV msg me s)
  end.

Context (may_send : send_policy msg node) (c : contract Fx (queues msg node)).
Hypothesis c_sock : forall X (cmd : socket_api msg me X),
  c |~ (ptrigger cmd : M X) =
  socket_c may_send false me |~ (ptrigger cmd : M X).
Hypothesis c_net : forall X (cmd : NETWORK node X),
  c |~ (ptrigger cmd : M X) = network_c |~ (ptrigger cmd : M X).
Hypothesis c_flip : forall X (cmd : @FlipEff R X),
  c |~ (ptrigger cmd : M X) =
  flip_c (R := R) (S := queues msg node) |~ (ptrigger cmd : M X).

Lemma lossy_socket_correct :
  correct_component lossy_socket (socket_c may_send true me) c eq.
Proof.
move=> sin _ <- T [d m|s] /= req;
  last by split=> [|t s']; rewrite c_sock ?pre_recv // => /post_recvP [-> ->].
split=> [| t s']; rewrite freer_to_hoare_bindE.
- split=> [| b s1]; first by rewrite c_sock pre_send.
  rewrite c_sock=> /post_sendP [-> /= ->].
  rewrite freer_to_hoare_bindE c_flip.
  split; first by rewrite pre_to_hoare_triggerP.
  move=> [] s2 /post_to_hoare_triggerP [-> _]; last by rewrite pre_ret.
  rewrite freer_to_hoare_bindE c_net; split; last by rewrite pre_ret.
  by rewrite pre_to_hoare_triggerP /= /const_witness /holds_packet
     fill_queue_slot /nilp size_rcons.
- case=> [b] [s1] [].
  rewrite c_sock=> /post_sendP [-> /= ->].
  rewrite freer_to_hoare_bindE c_flip.
  case=> -[] [s2] [/post_to_hoare_triggerP [-> _]];
    last by move/post_ret=> [<- <-].
  rewrite freer_to_hoare_bindE c_net.
  case=> -[] [s3] [/post_to_hoare_triggerP [-> _] /post_ret [<- <-]].
  by rewrite /= drop_fill_queue.
Qed.
End lossy_socket.

Arguments lossy_socket {R msg node Fx} p me {_ M} [A] _.
