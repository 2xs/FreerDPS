From mathcomp Require Import ssreflect ssrfun ssrbool eqtype boolp
  classical_sets.
From FreerDPS Require Import effect freer contract hoare.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope classical_set_scope.

(******************************************************************************)
(* Generic sockets, the endpoint type and the message type are given by       *)
(* the protocol.                                                              *)
(*           socket_api e == the socket of endpoint e: SEND to a destination, *)
(*                           RECV from a source                               *)
(*                 queues == one slot per directed pair (src, dst) of         *)
(*                           endpoints                                        *)
(*           empty_queues == every slot is empty                              *)
(*    fill_queue s d m qs == the slot (s, d) of qs now holds m                *)
(*   consume_queue s d qs == the slot (s, d) of qs is now empty               *)
(*    socket_c may_send e == the contract of socket_api e: SEND d m requires  *)
(*                           may_send e d m, RECV s returns the slot (s, e)   *)
(* queues_inv may_send qs == every message in qs was allowed by may_send      *)
(*    syn_send / syn_recv == SEND and RECV only use the socket (frame rule)   *)
(******************************************************************************)

Section sock_s.
Context (msg : Type) (endpoint : eqType).

Inductive socket_api (e : endpoint) : effect :=
| SEND : endpoint -> msg -> socket_api e unit
| RECV : endpoint -> socket_api e (option msg).

Definition queues := endpoint -> endpoint -> option msg.

Implicit Types (qs : queues) (s d : endpoint) (m : msg).

Definition empty_queues : queues := fun _ _ => None.

Definition fill_queue s d m qs : queues :=
  fun s' d' => if (s' == s) && (d' == d) then Some m else qs s' d'.

Definition consume_queue s d qs : queues :=
  fun s' d' => if (s' == s) && (d' == d) then None else qs s' d'.

Lemma fill_queue_slot s d m qs : fill_queue s d m qs s d = Some m.
Proof. by rewrite /fill_queue !eqxx. Qed.

Lemma consume_queue_slot s d qs : consume_queue s d qs s d = None.
Proof. by rewrite /consume_queue !eqxx. Qed.

Lemma consume_fill_queue s d m qs :
  consume_queue s d (fill_queue s d m qs) = consume_queue s d qs.
Proof.
by apply/eq2_fun=> s' d'; rewrite /consume_queue /fill_queue; case: ifP=> // ->.
Qed.

Lemma consume_empty_queues s d : consume_queue s d empty_queues = empty_queues.
Proof. by apply/eq2_fun=> s' d'; rewrite /consume_queue; case: ifP. Qed.

Section socket_contract.
Context (may_send : endpoint -> endpoint -> msg -> bool) (e : endpoint).

Definition socket_step qs : forall X, socket_api e X -> X -> queues :=
  fun X cmd _ => match cmd with
  | SEND d m => fill_queue e d m qs
  | RECV s => consume_queue s e qs
  end.

Definition socket_req qs : forall X, socket_api e X -> Prop :=
  fun X cmd => match cmd with
  | SEND d m => may_send e d m
  | RECV _ => True
  end.

Definition socket_promise qs : forall X, socket_api e X -> X -> Prop :=
  fun X cmd => match cmd with
  | SEND _ _ => fun _ => True
  | RECV s => fun result => result = qs s e
  end.

Definition socket_c : contract (socket_api e) queues :=
  make_contract socket_step socket_req socket_promise.

End socket_contract.

Definition queues_inv (may_send : endpoint -> endpoint -> msg -> bool) qs :=
  forall s d m, qs s d = Some m -> may_send s d m.

Lemma queues_inv_empty may_send : queues_inv may_send empty_queues.
Proof. by []. Qed.

Lemma queues_inv_consume may_send s d qs :
  queues_inv may_send qs -> queues_inv may_send (consume_queue s d qs).
Proof.
by move=> inv s' d' m; rewrite /consume_queue; case: ifP=> // _; exact: inv.
Qed.

Lemma socket_handler_preserves_inv may_send e X (cmd : socket_api e X) :
  preserves_invariant (queues_inv may_send)
    (hoare_of_contract (socket_c may_send e) cmd).
Proof.
move=> qs x qs' + [-> _] inv s d m /=.
rewrite /gen_requirement /gen_state_update /=.
case: cmd x=> [d' m'|s'] x /= => [sendable|_].
  rewrite /fill_queue; case: ifP=> [/andP [/eqP -> /eqP ->] [<-] // | _].
  exact: inv.
exact: queues_inv_consume.
Qed.

(* A program over a socket keeps [queues_inv may_send]. *)
Section socket_inv.
Context (may_send : endpoint -> endpoint -> msg -> bool) (e : endpoint).
Context {Fx : effect} `{socket_api e -< Fx} {M : inductiveFreerMonad Fx}.

Lemma socket_preserves_inv X (cmd : Fx X) :
  preserves_invariant (queues_inv may_send)
    (hoare_of_contract (socket_c may_send e) cmd).
Proof.
move=> s r s' /=; rewrite /gen_requirement /gen_state_update /gen_promise.
case: (prj cmd)=> [s_cmd|]; last by move=> _ [->].
exact: (socket_handler_preserves_inv (cmd := s_cmd)).
Qed.

Lemma socket_run_preserves_inv A (p : M A) :
  preserves_invariant (queues_inv may_send) (socket_c may_send e |~ p).
Proof.
by apply: to_hoare_preserves_invariant=> *; exact: socket_preserves_inv.
Qed.
End socket_inv.

Section socket_syntax.
Context {Fx : effect} (e : endpoint) `{socket_api e -< Fx}.
Context {M : freerMonad Fx}.

Fact syn_send d m :
  providesOnlyF (F := socket_api e) (ptrigger (SEND e d m) : M unit).
Proof. by exists (frTrigger (SEND e d m)). Qed.

Fact syn_recv s :
  providesOnlyF (F := socket_api e) (ptrigger (RECV e s) : M (option msg)).
Proof. by exists (frTrigger (RECV e s)). Qed.
End socket_syntax.

Section socket_hoare.
Context (may_send : endpoint -> endpoint -> msg -> bool) (e : endpoint).
Context {Fx : effect} `{socket_api e -< Fx} {M : freerMonad Fx}.

Local Abbreviation c := (socket_c may_send e).

Lemma pre_send d m :
  pre (c |~ (ptrigger (SEND e d m) : M unit)) = [set _ | may_send e d m].
Proof. by apply/seteqP; split=> qs; rewrite pre_to_hoare_triggerP. Qed.

Lemma post_sendP d m qs u qs' :
  post (c |~ (ptrigger (SEND e d m) : M unit)) qs u qs' <->
  qs' = fill_queue e d m qs.
Proof. by rewrite post_to_hoare_triggerP; split=> [[]|]. Qed.

Lemma pre_recv s :
  pre (c |~ (ptrigger (RECV e s) : M (option msg))) = [set: _].
Proof. by rewrite -subTset=> qs _; exact/pre_to_hoare_triggerP. Qed.

Lemma post_recvP s qs r qs' :
  post (c |~ (ptrigger (RECV e s) : M (option msg))) qs r qs' <->
  qs' = consume_queue s e qs /\ r = qs s e.
Proof. exact: post_to_hoare_triggerP. Qed.
End socket_hoare.

End sock_s.

#[export] Hint Extern 0 (providesOnlyF _) =>
  solve [exact: syn_send | exact: syn_recv] : core.
