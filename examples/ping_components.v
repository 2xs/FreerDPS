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

Inductive side := Client | Server.
HB.instance Definition _ := gen_eqMixin side.

Definition may_send (s d : side) (m : msg) : bool :=
  match s, d, m with
  | Client, Server, Ping | Server, Client, Pong => true
  | _, _, _ => false
  end.

Abbreviation net_state := (queues msg side).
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

Module ccm.
Section client_respectful_and_run_lemmas.
Context {Fx : effect} `{socket_api msg Client -< Fx} {M : freerMonad Fx}.

Lemma send_respect : pre (client_c |~ (send : M _)) = [set: _].
Proof. by rewrite -subTset=> ? _; exact/pre_to_hoare_triggerP. Qed.

Lemma send_run (s s' : net_state) (u : unit)
  (run : post (client_c |~ (send : M _)) s u s') :
  s' = fill_queue Client Server Ping s.
Proof. by move: run=> /post_to_hoare_triggerP [->]. Qed.

Lemma wait_respect : pre (client_c |~ (wait : M _)) = [set: _].
Proof. by rewrite -subTset=> ? _; exact/pre_to_hoare_triggerP. Qed.

Lemma wait_run (s s' : net_state) p
  (run : post (client_c |~ (wait : M _)) s p s') :
  s' = consume_queue Server Client s.
Proof. by move: run=> /post_to_hoare_triggerP [->]. Qed.

End client_respectful_and_run_lemmas.
End ccm.

Module scm.
Section server_respectful_and_run_lemmas.
Context {Fx : effect} `{socket_api msg Server -< Fx} {M : freerMonad Fx}.

Lemma reply_respect : pre (server_c |~ (reply : M _)) = [set: _].
Proof. by rewrite -subTset=> ? _; exact/pre_to_hoare_triggerP. Qed.

Lemma reply_run (s s' : net_state) u
  (run : post (server_c |~ (reply : M _)) s u s') :
  s' = fill_queue Server Client Pong s.
Proof. by move: run=> /post_to_hoare_triggerP [->]. Qed.

Lemma recv_respect : pre (server_c |~ (recv : M _)) = [set: _].
Proof. by rewrite -subTset=> ? _; exact/pre_to_hoare_triggerP. Qed.

Lemma recv_run (s s' : net_state) (p : option msg)
  (run : post (server_c |~ (recv : M _)) s p s') :
  s' = consume_queue Client Server s.
Proof. by move: run=> /post_to_hoare_triggerP [->]. Qed.

Lemma s_p_respect : pre (server_c |~ (S_p : M _)) = [set: _].
Proof.
rewrite -subTset=> s _; rewrite freer_to_hoare_bindE.
split; first by rewrite recv_respect.
move=> [[]|] s1 _ /=; rewrite ?pre_ret // freer_to_hoare_bindE.
split; first by rewrite reply_respect.
by move=> *; rewrite pre_ret.
Qed.

Lemma s_p_run (s s' : net_state) (p : option unit)
  (run : post (server_c |~ (S_p : M _)) s p s') :
  s' = if p is Some _
    then fill_queue Server Client Pong (consume_queue Client Server s)
    else consume_queue Client Server s.
Proof.
move: run; rewrite freer_to_hoare_bindE.
case=> -[[]|] [s1] [/recv_run ->] /=; [|by rewrite post_ret=> -[<- <-]..].
rewrite freer_to_hoare_bindE; case=> -[] [s2] [/reply_run ->].
by rewrite post_ret=> -[<- <-].
Qed.

End server_respectful_and_run_lemmas.
End scm.

Import ccm scm.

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
| ANSWER : CLIENT outcome.

Inductive SERVER : effect :=
| SERVE : SERVER (option unit).

Section c_s.
Context {Fx : effect} `{socket_api msg Client -< Fx} {M : freerMonad Fx}.

Definition answer : M outcome := answer_of (fun=> wait) tt.

Definition client : component (M := M) CLIENT Fx :=
  fun _ cmd => match cmd with
  | ASK => send
  | ANSWER => answer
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
case: cmd=> /=; rewrite ?send_respect // freer_to_hoare_bindE; split.
- by rewrite wait_respect.
- by case=>[[]|]; rewrite pre_ret.
Qed.
End c_s.

Section c_inv_s.
Context {Fx : effect} `{socket_api msg Client -< Fx}.
Context {M : inductiveFreerMonad Fx}.

Theorem client_correct :
  correct_component (client (M := M)) (no_contract CLIENT) client_c
    (fun=> chan_inv).
Proof.
move=> ? ns inv ? cmd _; split;
  first exact: pre_client.
move=> t ns' run; split=> //.
exact/socket_run_preserves_inv/inv/run/pre_client.
Qed.

End c_inv_s.

#[export] Hint Extern 0 (providesOnlyF answer) =>
  solve [exact: (syn_client ANSWER)] : core.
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
End s_s.

#[export] Hint Extern 0 (providesOnlyF (@server _ _ _ _ _)) =>
  solve [exact: syn_server] : core.

Section s_inv_s.
Context {Fx : effect} `{socket_api msg Server -< Fx}.
Context {M : inductiveFreerMonad Fx}.

Theorem server_correct :
  correct_component (server (M := M)) (no_contract SERVER) server_c
    (fun=> chan_inv).
Proof.
move=> ? ns inv ? cmd _; split;
  first exact: pre_server.
move=> t ns' run; split=> //.
exact/socket_run_preserves_inv/inv/run/pre_server.
Qed.
End s_inv_s.

Section proto_s.
Context {Fx Fout : effect} `{Fout -<? Fx} {M : freerMonad Fx}.

(* here we use `round_of` because we don't have `transmit`. *)
Definition round_with (cl : component (M := M) CLIENT Fx)
    (sv : component (M := M) SERVER Fx) : M outcome :=
  round_of (cl _ ASK) (fun=> sv _ SERVE) (fun=> cl _ ANSWER).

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

(** Every queue is empty. *)
Definition ping_inv (ns : net_state) := forall s d, ns s d = None.

Local Abbreviation round := (round_with (M := M) client server).

Lemma post_round n r n' :
  ping_inv n -> post (ping_contract |~ round) n r n' -> ping_inv n'.
Proof.
move=> pinv; rewrite /round_with /round_of /= bindA.
rewrite freer_to_hoare_bindE freer_contract_left //.
case=> -[] [s1] [/send_run ->].
rewrite freer_to_hoare_bindE freer_contract_right //.
case=> -[[]|] [s2] [/s_p_run /= ->];
  last by rewrite post_ret /fill_queue /consume_queue=> -[_ <-] ??;
    case: ifP=> // ->.
rewrite freer_to_hoare_bindE freer_contract_left //.
case=> o [?] [/wait_run ->].
case: o=> [[]|]; rewrite post_ret /consume_queue /fill_queue=> -[_ <-] ??.
all: by case: ifP=> // -> /=; case: ifP=> // -> /=.
Qed.

Lemma post_ping_with T n r n' (cmd : ping_round T) :
  ping_inv n ->
  post (ping_contract |~ ping_with (M := M) client server cmd) n r n' ->
  ping_inv n'.
Proof.
by case: cmd r=> [|fuel] r; last apply: post_retry_until; exact: post_round.
Qed.

End proto_empty.

Section proto_correct.
Context {ProtoF : effect}.
Context `{socket_api msg Client ;; socket_api msg Server -<< ProtoF}.
Context {M : inductiveFreerMonad ProtoF}.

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
by split=> //; split=> //; exact: post_ping_with pinv run.
Qed.

End proto_correct.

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
