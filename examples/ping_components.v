From monae Require Import hierarchy.
From mathcomp Require Import boot boolp classical_sets.
From FreerDPS Require Import all_freerdps socket ping_common.
From HB Require Import structures.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope monae_scope.
Local Open Scope contract_scope.
Local Open Scope classical_set_scope.
Close Scope nat_scope.

(******************************************************************************)
(* Interfaces :                                                               *)
(*   socket_api msg Client / socket_api msg Server := the sockets of the      *)
(*                      client and of the server (see socket.v)               *)
(*   CLIENT := interface of the client component.                             *)
(*   SERVER := interface of the server component.                             *)
(* Components :                                                               *)
(*   client := client component, CLIENT on top of socket_api msg Client       *)
(*   server := server component, SERVER on top of socket_api msg Server       *)
(*   ping_proto := the protocol layer, ping_round on top of CLIENT + SERVER   *)
(*   ping_with cl sv := ping_proto on top of hcomp cl sv                      *)
(******************************************************************************)

Inductive agent := Client | Server.
HB.instance Definition _ := gen_eqMixin agent.

Definition may_send (sd : agent * agent) (m : msg) : bool :=
  match sd, m with
  | (Client, Server), Ping | (Server, Client), Pong => true
  | _, _ => false
  end.

Abbreviation net_state := (queues msg agent).
Abbreviation chan_inv := (queues_inv may_send).

Module Export PingPongM.
Section client_program.
Context {Fx : effect} `{socket_api msg Client -< Fx} {M : freerMonad Fx}.
Definition send : M unit := ptrigger (SEND Client Server Ping) >> skip.
Definition wait : M (option msg) := ptrigger $ RECV msg Client Server.
End client_program.

Section server_program.
Context {Fx : effect} `{socket_api msg Server -< Fx} {M : freerMonad Fx}.
Definition reply : M unit := ptrigger (SEND Server Client Pong) >> skip.
Definition recv : M (option msg) := ptrigger $ RECV msg Server Client.
Definition S_p : M (option unit) := serve_of (fun=> recv) reply tt.
End server_program.
End PingPongM.

Module Export PingSyntax.
Section syntax.
Context {ProtoF : effect}.
Context {Hc : socket_api msg Client -< ProtoF}.
Context {Hs : socket_api msg Server -< ProtoF}.
Context {M : freerMonad ProtoF}.

Fact syn_s_p : providesOnlyF (F := socket_api msg Server) (M := M) S_p.
Proof.
exists
  (frBind (frTrigger (RECV msg Server Client))
    (fun incoming =>
      if incoming is Some Ping then
        frBind (frBind (frTrigger (SEND Server Client Pong)) (fun=> frRet tt))
          (fun c => frRet (Some c))
      else frRet None)).
by congr (recv >>= _); apply: boolp.funext=> -[[] |].
Qed.
End syntax.

#[export] Hint Extern 0 (providesOnlyF S_p) =>
  solve [exact: syn_s_p] : core.
End PingSyntax.

Definition client_c := socket_c may_send false Client.
Definition server_c := socket_c may_send false Server.

(** The socket may lose the message only when it is lossy. *)
Section client_hoare.
Context {Fx : effect} `{socket_api msg Client -< Fx} {M : freerMonad Fx}.

Lemma post_send lossy ns u ns' :
  post (socket_c may_send lossy Client |~ (send : M unit)) ns u ns' ->
  ns' = fill_queue (Client, Server) Ping ns \/ lossy /\ ns' = ns.
Proof.
rewrite freer_to_hoare_bindE=> -[b [ns1 [/post_sendP [-> lossy_b]]]].
move/post_skip=> <-.
by case: b lossy_b=> [_|]; [left | case: lossy=> // _; right].
Qed.
End client_hoare.

Section server_hoare.
Context {Fx : effect} `{socket_api msg Server -< Fx} {M : freerMonad Fx}.

Lemma post_reply lossy ns u ns' :
  post (socket_c may_send lossy Server |~ (reply : M unit)) ns u ns' ->
  ns' = fill_queue (Server, Client) Pong ns \/ lossy /\ ns' = ns.
Proof.
rewrite freer_to_hoare_bindE=> -[b [ns1 [/post_sendP [-> lossy_b]]]].
move/post_skip=> <-.
by case: b lossy_b=> [_|]; [left | case: lossy=> // _; right].
Qed.

Lemma s_p_respect lossy :
  pre (socket_c may_send lossy Server |~ (S_p : M _)) = [set: _].
Proof.
rewrite -subTset=> s _; rewrite freer_to_hoare_bindE.
split; first by rewrite pre_recv.
move=> [[]|] s1 _ /=; rewrite ?pre_ret // freer_to_hoare_bindE.
split; first by rewrite pre_bindmskip pre_send.
by move=> *; rewrite pre_ret.
Qed.

Lemma s_p_run lossy (s s' : net_state) (p : option unit)
  (run : post (socket_c may_send lossy Server |~ (S_p : M _)) s p s') :
  if p is Some _ then
    s' = fill_queue (Server, Client) Pong (consume_queue (Client, Server) s) \/
    lossy /\ s' = consume_queue (Client, Server) s
  else s' = consume_queue (Client, Server) s.
Proof.
move: run; rewrite freer_to_hoare_bindE.
case=> -[[]|] [s1] [/post_recvP [-> _]] /=; [|by rewrite post_ret=> -[<- <-]..].
rewrite freer_to_hoare_bindE.
by case=> -[] [s2] [/post_reply ok /post_ret [<- <-]].
Qed.

End server_hoare.

(** * Protocol Description :
      +---+  === (1) send Ping ==> +-----------+  === delvr Ping ==>  +---+
      | C |                        | net_state |                      | S | (2)
      +---+  <== (3) get Pong ===  +-----------+  <== reply Pong ===  +---+
*)

Inductive ping_round : effect :=
| one_round : ping_round outcome
| retry_round : nat -> ping_round outcome.

Definition ping_contract {ProtoF : effect}
    `{[:: socket_api msg Client; socket_api msg Server] -<< ProtoF} :
  contract ProtoF net_state :=
  client_c -^- server_c.

Inductive CLIENT : effect :=
| ASK : CLIENT unit
| AWAIT : CLIENT outcome.

Inductive SERVER : effect :=
| SERVE : SERVER (option unit).

Section c_s.
Context {Fx : effect} `{socket_api msg Client -< Fx} {M : freerMonad Fx}.

Definition await : M outcome := answer_of (fun=> wait) tt.

Definition client : component (M := M) CLIENT Fx :=
  fun _ cmd => match cmd with
  | ASK => send
  | AWAIT => await
  end.

Lemma syn_client T (cmd : CLIENT T) :
  providesOnlyF (F := socket_api msg Client) (client cmd).
Proof.
case: cmd.
  by exists (frBind (frTrigger (SEND Client Server Ping)) (fun=> frRet tt)).
exists (frBind (frTrigger (RECV msg Client Server)) (fun reply =>
  if reply is Some Pong then frRet GotPong else frRet LostPong)).
by congr (wait >>= _); apply: funext=> -[[]|].
Qed.

Lemma pre_client lossy T (cmd : CLIENT T) ns :
  pre (socket_c may_send lossy Client |~ client cmd) ns.
Proof.
case: cmd=> /=; first by rewrite pre_bindmskip pre_send.
rewrite freer_to_hoare_bindE; split; first by rewrite pre_recv.
by case=> [[]|]; rewrite pre_ret.
Qed.
Theorem client_correct lossy :
  correct_component client (no_contract CLIENT) (socket_c may_send lossy Client)
    (fun=> chan_inv).
Proof.
move=> ?? inv *; split;
  first exact: pre_client.
move=> ?? run; split=> //.
exact/socket_run_preserves_inv/inv/run/pre_client.
Qed.

End c_s.

#[export] Hint Extern 0 (providesOnlyF send) =>
  solve [exact: (syn_client ASK)] : core.
#[export] Hint Extern 0 (providesOnlyF await) =>
  solve [exact: (syn_client AWAIT)] : core.
#[export] Hint Extern 0 (providesOnlyF (@client _ _ _ _ _)) =>
  solve [exact: syn_client] : core.

Section s_s.
Context {Fx : effect} `{socket_api msg Server -< Fx} {M : freerMonad Fx}.

Definition server : component (M := M) SERVER Fx :=
  fun _ cmd => match cmd with
  | SERVE => S_p
  end.

Lemma syn_server T (cmd : SERVER T) :
  providesOnlyF (F := socket_api msg Server) (server cmd).
Proof. by case: cmd; exact: syn_s_p. Qed.

Lemma pre_server lossy T (cmd : SERVER T) ns :
  pre (socket_c may_send lossy Server |~ server cmd) ns.
Proof. by case: cmd; rewrite s_p_respect. Qed.

Theorem server_correct lossy :
  correct_component server (no_contract SERVER) (socket_c may_send lossy Server)
    (fun=> chan_inv).
Proof.
move=> ?? inv *; split;
  first exact: pre_server.
move=> ?? run; split=> //.
exact/socket_run_preserves_inv/inv/run/pre_server.
Qed.
End s_s.

#[export] Hint Extern 0 (providesOnlyF (@server _ _ _ _ _)) =>
  solve [exact: syn_server] : core.

(** The protocol layer: one round, and its retries, as a program over the
    client and server interfaces. *)
Section proto_program.
Context {Fin : effect} `{[:: CLIENT; SERVER] -<< Fin} {MI : freerMonad Fin}.

Definition round_prog : MI outcome :=
  round_of (ptrigger ASK) (fun=> ptrigger SERVE) (fun=> ptrigger AWAIT).

Definition ping_proto : component (M := MI) ping_round Fin :=
  fun _ cmd => match cmd with
  | one_round => round_prog
  | retry_round fuel => retry_until success_event round_prog fuel
  end.

Local Abbreviation cmid :=
  (no_contract CLIENT -^- no_contract SERVER : contract Fin unit).

Lemma ping_proto_ok :
  correct_component ping_proto (no_contract ping_round) cmid (fun _ _ => True).
Proof.
have pre_cmd X (cmd : Fin X) s : pre (hoare_of_contract cmid cmd) s.
  rewrite /hoare_of_contract /= /gen_requirement; case: (prj cmd)=> // c'.
  rewrite /= /gen_requirement.
  by split; [case: (prj (F := CLIENT) c') | case: (prj (F := SERVER) c')].
have pre_round s : pre (cmid |~ round_prog) s.
  rewrite /round_prog /round_of /ptrigger !freer_to_hoare_bindE.
  rewrite !to_hoare_triggerE; split; first by split=> [|x s1 _]; exact: pre_cmd.
  move=> [[]|] s2 _; rewrite ?pre_ret ?to_hoare_triggerE //; exact: pre_cmd.
move=> sin smid _ T [|fuel] _; (split; last done); first exact: pre_round.
rewrite /ping_proto.
by apply: (pre_retry_until success_event (P := fun=> True)).
Qed.
End proto_program.

(** The ping, from a client and a server: the protocol layer, on top of their
    horizontal composition. *)
Section proto_s.
Context {Fx Fout : effect} `{Fout -<? Fx} {M : freerMonad Fx}.
Context {MI : freerMonad (eplus CLIENT SERVER)}.

Definition round_with (cl : component (M := M) CLIENT Fx)
    (sv : component (M := M) SERVER Fx) : M outcome :=
  denote M (hcomp cl sv) _ (round_prog (MI := MI)).

Definition ping_with (cl : component (M := M) CLIENT Fx)
    (sv : component (M := M) SERVER Fx) :
  component (M := M) ping_round Fx :=
  fun X cmd => denote M (hcomp cl sv) X (ping_proto (MI := MI) cmd).

Theorem ping_with_correct (cl : component (M := M) CLIENT Fx)
    (sv : component (M := M) SERVER Fx) (c : contract Fout net_state) :
  correct_component cl (no_contract CLIENT) c (fun=> chan_inv) ->
  correct_component sv (no_contract SERVER) c (fun=> chan_inv) ->
  correct_component (ping_with cl sv) (no_contract ping_round) c
    (fun=> chan_inv).
Proof.
move=> cl_ok sv_ok sin ns inv T cmd req.
have := correct_component_vcomp _ _ _ _ _ _ _ (ping_proto_ok (MI := MI))
  (correct_component_hcomp _ _ _ _ _ _ cl_ok sv_ok).
case/(_ sin ns (ex_intro _ tt (conj I inv)) T cmd req)=> ping_pre ping_post.
by split=> // t ns' /ping_post [_ [_ [_ ?]]].
Qed.

End proto_s.

(** [round_prog] denoted with any client and server handlers. *)
Lemma denote_round_prog {MI : freerMonad (eplus CLIENT SERVER)} (N : monad)
    (hc : CLIENT ~~> N) (hs : SERVER ~~> N) :
  denote N (hcomp hc hs) _ (round_prog (MI := MI)) =
  round_of (hc _ ASK) (fun=> hs _ SERVE) (fun=> hc _ AWAIT).
Proof.
rewrite /round_prog /round_of /ptrigger !denote_bind !denote_trigger /=.
congr (_ >>= _).
  by congr (_ >>= _); apply: funext=> u; exact: denote_trigger.
by apply: funext=> -[[]|]; [exact: denote_trigger | exact: denote_ret].
Qed.

Lemma round_withE {Fx : effect} {M : freerMonad Fx}
    {MI : freerMonad (eplus CLIENT SERVER)}
    (cl : component (M := M) CLIENT Fx) (sv : component (M := M) SERVER Fx) :
  round_with (MI := MI) cl sv =
  round_of (cl _ ASK) (fun=> sv _ SERVE) (fun=> cl _ AWAIT).
Proof. exact: denote_round_prog. Qed.

Section proto_empty.
Context {ProtoF : effect}.
Context `{[:: socket_api msg Client; socket_api msg Server] -<< ProtoF}.
Context {M : freerMonad ProtoF} {MI : freerMonad (eplus CLIENT SERVER)}.

Definition ping_inv (ns : net_state) := ns = @empty_queues msg agent.

Local Abbreviation round := (round_with (M := M) (MI := MI) client server).

Lemma post_round n r n' :
  ping_inv n -> post (ping_contract |~ round) n r n' -> ping_inv n'.
Proof.
move=> ->; rewrite round_withE /round_of /= bindA.
rewrite freer_to_hoare_bindE freer_contract_left //.
case=> -[] [s1] [/post_send [->|[//]]].
rewrite freer_to_hoare_bindE freer_contract_right //.
case=> served [s2] [/s_p_run]; rewrite consume_fill_empty.
case: served=> [[]|]; last by move=> ->; rewrite post_ret=> -[_ <-].
case=> [->|[//]].
rewrite freer_to_hoare_bindE freer_contract_left //.
case=> reply [?] [/post_recvP [-> _]].
rewrite consume_fill_empty.
by case: reply=> [[]|]; rewrite post_ret=> -[_ <-].
Qed.

Lemma post_ping_with T n r n' (cmd : ping_round T) :
  ping_inv n ->
  post (ping_contract |~ ping_with (M := M) (MI := MI) client server cmd)
    n r n' ->
  ping_inv n'.
Proof.
case: cmd r=> [|fuel] r; first exact: post_round.
rewrite /ping_with /ping_proto denote_retry_until.
by apply: post_retry_until; exact: post_round.
Qed.

Lemma client_ping_correct :
  correct_component (client (M := M)) (no_contract CLIENT) ping_contract
    (fun=> chan_inv).
Proof.
by move=> *; rewrite freer_contract_left //; exact: client_correct.
Qed.

Lemma server_ping_correct :
  correct_component (server (M := M)) (no_contract SERVER) ping_contract
    (fun=> chan_inv).
Proof.
by move=> *; rewrite freer_contract_right //; exact: server_correct.
Qed.

Theorem ping_correct :
  correct_component (ping_with (M := M) (MI := MI) client server)
    (no_contract ping_round) ping_contract
    (fun _ ns => chan_inv ns /\ ping_inv ns).
Proof.
move=> sin ns [cinv pinv] T cmd req.
have [ping_pre ping_post] := ping_with_correct (MI := MI) client_ping_correct
  server_ping_correct cinv req.
split=> // t ns' run; have [_ cinv'] := ping_post t ns' run.
by do 2 split=>//; exact: post_ping_with pinv run.
Qed.

End proto_empty.

(** * Probability of Success *)

(** See [ping_prob_components.v] for the lossy version of these components.

A transmission succeeds with probability [1 - p]. Packet losses are
independent. For one round trip:

<<
P(Pong received) = P(Ping delivered) * P(Pong delivered)
                 = (1 - p) * (1 - p)
                 = (1 - p)^2.
>>

For at most [n] attempts, with [q = (1 - p)^2]:

<<
P(n) = 1 - (1 - q)^n.
>>
*)
