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
(*   ping_with cl sv := the protocol built from a client and a server.        *)
(*                      builds from the generic provided in ping_common.v.    *)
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
Definition send : M unit := ptrigger $ SEND Client Server Ping.
Definition wait : M (option msg) := ptrigger $ RECV msg Client Server.
End client_program.

Section server_program.
Context {Fx : effect} `{socket_api msg Server -< Fx} {M : freerMonad Fx}.
Definition reply : M unit := ptrigger $ SEND Server Client Pong.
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
        frBind (frTrigger (SEND Server Client Pong)) (fun c => frRet (Some c))
      else frRet None)).
by congr (recv >>= _); apply: boolp.funext=> -[[] |].
Qed.
End syntax.

#[export] Hint Extern 0 (providesOnlyF S_p) =>
  solve [exact: syn_s_p] : core.
End PingSyntax.

Definition client_c := socket_c may_send Client.
Definition server_c := socket_c may_send Server.

Section server_hoare.
Context {Fx : effect} `{socket_api msg Server -< Fx} {M : freerMonad Fx}.

Lemma s_p_respect : pre (server_c |~ (S_p : M _)) = [set: _].
Proof.
rewrite -subTset=> s _; rewrite freer_to_hoare_bindE.
split; first by rewrite pre_recv.
move=> [[]|] s1 _ /=; rewrite ?pre_ret // freer_to_hoare_bindE.
split; first by rewrite pre_send.
by move=> *; rewrite pre_ret.
Qed.

Lemma s_p_run (s s' : net_state) (p : option unit)
  (run : post (server_c |~ (S_p : M _)) s p s') :
  s' = if p is Some _
    then fill_queue (Server, Client) Pong (consume_queue (Client, Server) s)
    else consume_queue (Client, Server) s.
Proof.
move: run; rewrite freer_to_hoare_bindE.
case=> -[[]|] [s1] [/post_recvP [-> _]] /=; [|by rewrite post_ret=> -[<- <-]..].
rewrite freer_to_hoare_bindE; case=> -[] [s2] [/post_sendP ->].
by rewrite post_ret=> -[<- <-].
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
    `{socket_api msg Client ;; socket_api msg Server -<< ProtoF} :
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
case: cmd; first exact: syn_send.
exists (frBind (frTrigger (RECV msg Client Server)) (fun reply =>
  if reply is Some Pong then frRet GotPong else frRet LostPong)).
by congr (wait >>= _); apply: funext=> -[[]|].
Qed.

Lemma pre_client T (cmd : CLIENT T) ns : pre (client_c |~ client cmd) ns.
Proof.
case: cmd=> /=; first by rewrite pre_send.
rewrite freer_to_hoare_bindE; split; first by rewrite pre_recv.
by case=> [[]|]; rewrite pre_ret.
Qed.
Theorem client_correct :
  correct_component client (no_contract CLIENT) client_c (fun=> chan_inv).
Proof.
move=> ?? inv *; split;
  first exact: pre_client.
move=> ?? run; split=> //.
exact/socket_run_preserves_inv/inv/run/pre_client.
Qed.

End c_s.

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

Lemma pre_server T (cmd : SERVER T) ns : pre (server_c |~ server cmd) ns.
Proof. by case: cmd; rewrite s_p_respect. Qed.

Theorem server_correct :
  correct_component server (no_contract SERVER) server_c (fun=> chan_inv).
Proof.
move=> ?? inv *; split;
  first exact: pre_server.
move=> ?? run; split=> //.
exact/socket_run_preserves_inv/inv/run/pre_server.
Qed.
End s_s.

#[export] Hint Extern 0 (providesOnlyF (@server _ _ _ _ _)) =>
  solve [exact: syn_server] : core.

Section proto_s.
Context {Fx Fout : effect} `{Fout -<? Fx} {M : freerMonad Fx}.

(* here we use `round_of` because we don't have `transmit`. *)
Definition round_with (cl : component (M := M) CLIENT Fx)
    (sv : component (M := M) SERVER Fx) : M outcome :=
  round_of (cl _ ASK) (fun=> sv _ SERVE) (fun=> cl _ AWAIT).

Definition ping_with (cl : component (M := M) CLIENT Fx)
    (sv : component (M := M) SERVER Fx) :
  component (M := M) ping_round Fx :=
  fun _ cmd => match cmd with
  | one_round => round_with cl sv
  | retry_round fuel => retry_until success_event (round_with cl sv) fuel
  end.

(** One round keeps the channel invariant as soon as both components do. *)
Lemma round_with_ok (cl : component (M := M) CLIENT Fx)
    (sv : component (M := M) SERVER Fx) (c : contract Fout net_state) :
  correct_component cl (no_contract CLIENT) c (fun=> chan_inv) ->
  correct_component sv (no_contract SERVER) c (fun=> chan_inv) ->
  forall ns, chan_inv ns ->
    pre (c |~ round_with cl sv) ns /\
    forall t ns', post (c |~ round_with cl sv) ns t ns' -> chan_inv ns'.
Proof.
move=> cl_ok sv_ok ns inv.
rewrite /round_with /round_of bindA; split.
- rewrite freer_to_hoare_bindE; split;
    first by exact: (correct_pre cl_ok tt).
  move=> _ ns1 /(correct_post (sin:= tt) cl_ok inv I) [_ inv1].
  rewrite freer_to_hoare_bindE; split;
    first by exact: (correct_pre sv_ok tt).
  move=> served ns2 /(correct_post (sin := tt) sv_ok inv1 I) [_ inv2].
  case: served=> [[]|].
  + exact: (correct_pre cl_ok tt).
  + by rewrite pre_ret.
move=> result ns'; rewrite freer_to_hoare_bindE.
case=> _ [ns1] [/(correct_post (sin := tt) cl_ok inv I) [_ inv1]].
rewrite freer_to_hoare_bindE.
case=> served [ns2] [/(correct_post (sin := tt) sv_ok inv1 I) [_ inv2]].
case: served=> [[]|]; last by rewrite post_ret=> -[_ <-].
by case/(correct_post (sin := tt) cl_ok inv2 I).
Qed.

Theorem ping_with_correct (cl : component (M := M) CLIENT Fx)
    (sv : component (M := M) SERVER Fx) (c : contract Fout net_state) :
  correct_component cl (no_contract CLIENT) c (fun=> chan_inv) ->
  correct_component sv (no_contract SERVER) c (fun=> chan_inv) ->
  correct_component (ping_with cl sv) (no_contract ping_round) c
    (fun=> chan_inv).
Proof.
move=> cl_ok sv_ok ?? inv _ [|fuel] _ /=.
  have [round_pre round_post] := round_with_ok cl_ok sv_ok inv.
  by split=> // t ns' /round_post.
have run_ok := round_with_ok cl_ok sv_ok.
have run_pre ns : chan_inv ns -> pre (c |~ round_with cl sv) ns.
  by case/run_ok.
have run_post ns t ns' :
    chan_inv ns -> post (c |~ round_with cl sv) ns t ns' -> chan_inv ns'.
  by case/run_ok=> _; exact.
split; first exact: pre_retry_until run_pre run_post _ _ inv.
by move=> t ns' /(post_retry_until run_post inv).
Qed.

End proto_s.

Section proto_empty.
Context {ProtoF : effect}.
Context `{socket_api msg Client ;; socket_api msg Server -<< ProtoF}.
Context {M : freerMonad ProtoF}.

Definition ping_inv (ns : net_state) := ns = @empty_queues msg agent.

Local Abbreviation round := (round_with (M := M) client server).

Lemma post_round n r n' :
  ping_inv n -> post (ping_contract |~ round) n r n' -> ping_inv n'.
Proof.
move=> ->; rewrite /round_with /round_of /= bindA.
rewrite freer_to_hoare_bindE freer_contract_left //.
case=> -[] [s1] [/post_sendP ->].
rewrite freer_to_hoare_bindE freer_contract_right //.
case=> served [s2] [/s_p_run ->]; rewrite consume_fill_empty.
case: served=> [[]|]; last by rewrite post_ret=> -[_ <-].
rewrite freer_to_hoare_bindE freer_contract_left //.
case=> reply [?] [/post_recvP [-> _]].
rewrite consume_fill_empty.
by case: reply=> [[]|]; rewrite post_ret=> -[_ <-].
Qed.

Lemma post_ping_with T n r n' (cmd : ping_round T) :
  ping_inv n ->
  post (ping_contract |~ ping_with (M := M) client server cmd) n r n' ->
  ping_inv n'.
Proof.
by case: cmd r=> [|fuel] r; last apply: post_retry_until; exact: post_round.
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
  correct_component (ping_with (M := M) client server) (no_contract ping_round)
    ping_contract (fun _ ns => chan_inv ns /\ ping_inv ns).
Proof.
move=> sin ns [cinv pinv] T cmd req.
have [ping_pre ping_post] := ping_with_correct client_ping_correct
  server_ping_correct cinv req.
split=> // t ns' run; have [_ cinv'] := ping_post t ns' run.
by do 2 split=>//; exact: post_ping_with pinv run.
Qed.

(** A program over [ping_round], run on the ping component: one round,
    then retries if it failed. Its safety and the empty network come from
    [ping_correct] through vertical composition. *)
Context {MP : freerMonad ping_round}.

Definition round_then_retry (fuel : nat) : MP outcome :=
  ptrigger one_round >>= fun o =>
  if success_event o then Ret o else ptrigger (retry_round fuel).

Lemma round_then_retry_ok fuel ns : ping_inv ns ->
  pre (ping_contract |~
    denote M (ping_with client server) _ (round_then_retry fuel)) ns /\
  forall r ns', post (ping_contract |~
    denote M (ping_with client server) _ (round_then_retry fuel)) ns r ns' ->
  ping_inv ns'.
Proof.
move=> pinv; have inv : chan_inv ns /\ ping_inv ns.
  by rewrite pinv; split=> //; exact: queues_inv_empty.
have pre_tt : pre (no_contract ping_round |~ round_then_retry fuel) tt.
  rewrite /ptrigger freer_to_hoare_bindE to_hoare_triggerE; split=> // o [] _.
  by case: success_event; rewrite ?pre_ret ?to_hoare_triggerE.
have [pre_p post_p] := correct_component_denote ping_correct inv pre_tt.
by split=> // r ns' /post_p [_ [_ []]].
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
