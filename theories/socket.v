From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq boolp
  classical_sets.
From monae Require Import hierarchy.
From FreerDPS Require Import effect freer contract hoare.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope monae_scope.
Local Open Scope classical_set_scope.

(******************************************************************************)
(* Generic sockets, the node type and the message type are given by           *)
(* the protocol.                                                              *)
(*          socket_api me == the socket of node me: SEND to a destination,    *)
(*                           returning whether the message was delivered,     *)
(*                           RECV from a source                               *)
(*                 queues == one FIFO queue per directed pair (src, dst) of   *)
(*                           nodes, indexed by the pair                       *)
(*            send_policy == which message each directed pair may send        *)
(*           empty_queues == every queue is empty                             *)
(*   update_queue f sd qs == the queue sd of qs becomes f of itself           *)
(*     fill_queue sd m qs == m is appended to the queue sd of qs              *)
(*    consume_queue sd qs == the head of the queue sd of qs is removed        *)
(* socket_c may_send lossy me == the contract of socket_api me: SEND d m      *)
(*                           requires may_send (me, d) m and appends m to     *)
(*                           the queue (me, d) when delivered, which it       *)
(*                           always is unless lossy; RECV s returns the       *)
(*                           head of the queue (s, me)                        *)
(* queues_inv may_send qs == every message in qs was allowed by may_send      *)
(*      queues_inv_update == an update that keeps every message of its queue  *)
(*                           allowed keeps queues_inv                         *)
(******************************************************************************)

Section sock_s.
Context (msg : Type) (node : eqType).

Inductive socket_api (me : node) : effect :=
| SEND (d : node) (m : msg) : socket_api me bool
| RECV (s : node) : socket_api me (option msg).

Definition queues := node * node -> seq msg.

Definition send_policy := node * node -> msg -> bool.

Implicit Types (qs : queues) (s d : node) (sd : node * node).
Implicit Types (m : msg).

Definition empty_queues : queues := fun=> [::].

Definition update_queue (f : seq msg -> seq msg) sd qs : queues :=
  fun sd' => if sd' == sd then f (qs sd) else qs sd'.

Lemma update_queue_slot f sd qs : update_queue f sd qs sd = f (qs sd).
Proof. by rewrite /update_queue eqxx. Qed.

Fact update_queue_other f sd qs sd' :
  sd' != sd -> update_queue f sd qs sd' = qs sd'.
Proof. by rewrite /update_queue=> /negPf ->. Qed.

#[local] Hint Extern 0 (update_queue _ _ _ _ = _) =>
  solve [apply: update_queue_other; done] : core.

Lemma update_queue_comp f g sd qs :
  update_queue f sd (update_queue g sd qs) = update_queue (f \o g) sd qs.
Proof.
by apply: funext=> sd'; case: (sd' =P sd)=> [->|/eqP ne];
  rewrite ?update_queue_slot ?update_queue_other.
Qed.

Lemma update_queue_id f sd qs : f (qs sd) = qs sd -> update_queue f sd qs = qs.
Proof.
move=> fid; apply: funext=> sd'.
by case: (sd' =P sd)=> [->|/eqP ne]; rewrite ?update_queue_slot.
Qed.

Definition fill_queue sd m := update_queue (rcons^~ m) sd.

Definition consume_queue := update_queue behead.

Lemma fill_queue_slot sd m qs : fill_queue sd m qs sd = rcons (qs sd) m.
Proof. exact: update_queue_slot. Qed.

Lemma consume_fill_empty sd m :
  consume_queue sd (fill_queue sd m empty_queues) = empty_queues.
Proof.
by rewrite /consume_queue update_queue_comp update_queue_id.
Qed.

Lemma consume_empty_queues sd : consume_queue sd empty_queues = empty_queues.
Proof. exact: update_queue_id. Qed.

Section socket_contract.
Context (may_send : send_policy) (lossy : bool).
Context (me : node).

Definition socket_step qs : forall X, socket_api me X -> X -> queues :=
  fun X cmd => match cmd with
  | SEND d m => fun delivered =>
      if delivered then fill_queue (me, d) m qs else qs
  | RECV s => fun _ => consume_queue (s, me) qs
  end.

Definition socket_req qs : forall X, socket_api me X -> Prop :=
  fun X cmd => match cmd with
  | SEND d m => may_send (me, d) m
  | RECV _ => True
  end.

Definition socket_promise qs : forall X, socket_api me X -> X -> Prop :=
  fun X cmd => match cmd with
  | SEND _ _ => fun delivered => ~~ lossy ==> delivered
  | RECV s => fun result => result = ohead (qs (s, me))
  end.

Definition socket_c : contract (socket_api me) queues :=
  make_contract socket_step socket_req socket_promise.

End socket_contract.

Definition queues_inv (may_send : send_policy) qs :=
  forall sd, all (may_send sd) (qs sd).

Lemma queues_inv_empty may_send : queues_inv may_send empty_queues.
Proof. done. Qed.

Lemma queues_inv_update may_send f sd qs :
  (forall q, all (may_send sd) q -> all (may_send sd) (f q)) ->
  queues_inv may_send qs -> queues_inv may_send (update_queue f sd qs).
Proof.
move=> keep inv sd'; case: (sd' =P sd)=> [->|/eqP ne];
  rewrite ?update_queue_slot ?update_queue_other //.
exact:keep.
Qed.

Lemma queues_inv_consume may_send sd qs :
  queues_inv may_send qs -> queues_inv may_send (consume_queue sd qs).
Proof. by move=> *; apply: queues_inv_update=> // -[|? ?] //= /andP []. Qed.

Lemma socket_handler_preserves_inv may_send lossy me X (cmd : socket_api me X) :
  preserves_invariant (queues_inv may_send)
    (hoare_of_contract (socket_c may_send lossy me) cmd).
Proof.
move=> qs + qs' + [-> _] inv.
rewrite /gen_state_update /gen_requirement /=.
case: cmd=> [d' m' |s'] x Hsend /=; last exact: queues_inv_consume.
case: x=> //; apply: queues_inv_update=> // q.
by rewrite all_rcons Hsend.
Qed.

Section socket_hoare.
Context (may_send : send_policy) (lossy : bool).
Context (me : node).
Context {Fx : effect} `{socket_api me -< Fx} {M : freerMonad Fx}.

Local Abbreviation c := (socket_c may_send lossy me).

Lemma pre_send d m :
  pre (c |~ (ptrigger (SEND me d m) : M bool)) = [set _ | may_send (me, d) m].
Proof. by apply/seteqP; split=> qs; rewrite pre_to_hoare_triggerP. Qed.

Lemma post_sendP d m qs b qs' :
  post (c |~ (ptrigger (SEND me d m) : M bool)) qs b qs' <->
  qs' = (if b then fill_queue (me, d) m qs else qs) /\ (~~ lossy ==> b).
Proof. exact: post_to_hoare_triggerP. Qed.

(** The socket may lose the message only when it is lossy. *)
Lemma post_send_skipP d m qs u qs' :
  post (c |~ (ptrigger (SEND me d m) >> skip : M unit)) qs u qs' <->
  qs' = fill_queue (me, d) m qs \/ lossy /\ qs' = qs.
Proof.
rewrite freer_to_hoare_bindE; split=> [[b [qs1 [/post_sendP [-> lossy_b]]]]|].
  move/post_skip=> <-.
  by case: b lossy_b=> [_|]; [left | case: lossy=> // _; right].
case=> [->|[lossy_l ->]].
  exists true, (fill_queue (me, d) m qs).
  by rewrite post_sendP post_skip implybT.
by exists false, qs; rewrite post_sendP post_skip lossy_l.
Qed.

Lemma pre_recv s :
  pre (c |~ (ptrigger (RECV me s) : M (option msg))) = [set: _].
Proof. by rewrite -subTset=> qs _; exact/pre_to_hoare_triggerP. Qed.

Lemma post_recvP s qs r qs' :
  post (c |~ (ptrigger (RECV me s) : M (option msg))) qs r qs' <->
  qs' = consume_queue (s, me) qs /\ r = ohead (qs (s, me)).
Proof. exact: post_to_hoare_triggerP. Qed.

Lemma socket_run_preserves_inv A (p : M A) :
  preserves_invariant (queues_inv may_send) (c |~ p).
Proof.
apply: to_hoare_preserves_invariant=> X cmd s r s' /=.
rewrite /gen_requirement /gen_state_update /gen_promise.
case: (prj cmd)=> [s_cmd|]; last by move=> _ [->].
exact: socket_handler_preserves_inv.
Qed.
End socket_hoare.

End sock_s.

