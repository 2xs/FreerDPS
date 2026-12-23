From mathcomp Require Import boot functions ssrnum ssralg.
From mathcomp Require Import interval_inference.
From mathcomp Require Import reals Rstruct.
From infotheo Require Import realType_ext.
From monae Require Import preamble hierarchy proba_lib state_lib.
From FreerDPS Require Import all_freerdps socket ping_common ping_components.
From FreerDPS Require Import prob_state prob_contract.
From FreerDPS Require Import prob_monad_ping lossy_channel.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Abbreviation R := Rdefinitions.R.
Local Abbreviation FlipEff := (@FlipEff R).

Local Open Scope monae_scope.
Local Open Scope proba_monad_scope.
Local Open Scope contract_scope.
Local Open Scope ring_scope.
Local Open Scope reals_ext_scope.

(******************************************************************************)
(* The lossy ping as components, on the Hoare side (quality) and on the       *)
(* probabilistic side (quantity).                                             *)
(******************************************************************************)

Section lossy_components.
Context {Fx : effect} `{[:: NETWORK agent; FlipEff] -<< Fx} {M : freerMonad Fx}.
Context (p : {prob R}).

Definition lossy_client `{socket_api msg Client -< Fx} :
    component (M := M) CLIENT Fx :=
  fun _ cmd => match cmd with
  | ASK => send >> transmit p (Client, Server)
  | AWAIT => await
  end.

Definition lossy_server `{socket_api msg Server -< Fx} :
    component (M := M) SERVER Fx :=
  fun _ cmd => match cmd with
  | SERVE => serve_of (fun=> recv) (reply >> transmit p (Server, Client)) tt
  end.
End lossy_components.

Section lossy_protocol.
Context {Chan Apis ProtoF : effect}.
Context `{Hchan : [:: NETWORK agent; FlipEff] -<< Chan}.
Context `{Happ : [:: socket_api msg Client; socket_api msg Server] -<< Apis}.
Context `{Hproto : [:: Apis; Chan] -<< ProtoF}.
Context {M : freerMonad ProtoF} (p : {prob R}).

Definition lossy_contract : contract ProtoF net_state :=
  (client_c -^- server_c) -^- channel_c.

Local Abbreviation cl := (lossy_client (M := M) p).
Local Abbreviation sv := (lossy_server (M := M) p).

Definition lossy_ping : component (M := M) ping_round ProtoF :=
  ping_with cl sv.

Lemma lossy_run_preserves_inv A (prog : M A) :
  preserves_invariant chan_inv (lossy_contract |~ prog).
Proof.
apply: to_hoare_preserves_invariant=> X cmd.
apply: shared_preserves_invariant; last exact: channel_handler_preserves_inv.
by apply: shared_preserves_invariant; exact: socket_handler_preserves_inv.
Qed.

Lemma pre_lossy_client T (cmd : CLIENT T) ns :
  pre (lossy_contract |~ cl cmd) ns.
Proof.
case: cmd=> /=; last first.
  rewrite freer_contract_left // freer_contract_prodT freer_contract_left //.
  exact: (pre_client AWAIT).
rewrite freer_to_hoare_bindE freer_contract_left // freer_contract_prodT.
rewrite freer_contract_left //; split; first exact: (pre_client ASK).
move=> _ ns1 /post_sendP ->.
rewrite freer_contract_right // freer_contract_prodT.
by apply: pre_transmit;
  rewrite /= /holds_packet fill_queue_slot /nilp size_rcons.
Qed.

Lemma lossy_client_correct :
  correct_component cl (no_contract CLIENT) lossy_contract (fun=> chan_inv).
Proof.
move=> ?? inv *; split; first exact: pre_lossy_client.
move=> ?? run; split=> //.
exact/lossy_run_preserves_inv/inv/run/pre_lossy_client.
Qed.

Lemma pre_lossy_server T (cmd : SERVER T) ns :
  pre (lossy_contract |~ sv cmd) ns.
Proof.
case: cmd=> /=; rewrite freer_to_hoare_bindE.
rewrite freer_contract_left // freer_contract_prodT freer_contract_right //.
split; first by rewrite pre_recv.
move=> [[]|] * /=; [|by rewrite pre_ret..].
rewrite freer_to_hoare_bindE; split; last by move=> *; rewrite pre_ret.
rewrite freer_to_hoare_bindE freer_contract_left //.
rewrite freer_contract_prodT freer_contract_right //.
split; first by rewrite pre_send.
move=> _ ns2 /post_sendP ->.
rewrite freer_contract_right // freer_contract_prodT.
by apply: pre_transmit;
  rewrite /= /holds_packet fill_queue_slot /nilp size_rcons.
Qed.

Lemma lossy_server_correct :
  correct_component sv (no_contract SERVER) lossy_contract (fun=> chan_inv).
Proof.
move=> ?? inv *; split; first exact: pre_lossy_server.
move=> ?? run; split=> //.
exact/lossy_run_preserves_inv/inv/run/pre_lossy_server.
Qed.

Lemma lossy_ask_run ns u ns' :
  post (lossy_contract |~ cl ASK) ns u ns' ->
  ns' = fill_queue (Client, Server) Ping ns \/
  ns' = drop_last (Client, Server) (fill_queue (Client, Server) Ping ns).
Proof.
rewrite freer_to_hoare_bindE freer_contract_left // freer_contract_prodT.
rewrite freer_contract_left //; case=> -[] [ns1] [/post_sendP ->].
by rewrite freer_contract_right // freer_contract_prodT=> /post_transmit.
Qed.

Lemma lossy_answer_run ns r ns' :
  post (lossy_contract |~ cl AWAIT) ns r ns' ->
  ns' = consume_queue (Server, Client) ns.
Proof.
rewrite /= freer_contract_left // freer_contract_prodT.
rewrite freer_contract_left // freer_to_hoare_bindE.
case=> + [ns1] [/post_recvP [-> _]].
by case=> [[]|]; rewrite post_ret=> -[_ <-].
Qed.

Lemma lossy_serve_run ns r ns' :
  post (lossy_contract |~ sv SERVE) ns r ns' ->
  if r is Some _ then
    ns' = fill_queue (Server, Client) Pong
      (consume_queue (Client, Server) ns) \/
    ns' = drop_last (Server, Client)
      (fill_queue (Server, Client) Pong (consume_queue (Client, Server) ns))
  else ns' = consume_queue (Client, Server) ns.
Proof.
rewrite freer_to_hoare_bindE freer_contract_left // freer_contract_prodT.
rewrite freer_contract_right //; case=> + [ns1] [/post_recvP [-> _]].
case=> [[]|] /=; [|by rewrite post_ret=> -[<- <-]..].
rewrite freer_to_hoare_bindE; case=> -[] [ns2] [+ /post_ret [<- <-]].
rewrite freer_to_hoare_bindE freer_contract_left // freer_contract_prodT.
rewrite freer_contract_right //; case=> -[] [ns3] [/post_sendP ->].
by rewrite freer_contract_right // freer_contract_prodT=> /post_transmit.
Qed.

Local Abbreviation lossy_round := (round_with cl sv).

Lemma post_lossy_round_empty n r n' :
  ping_inv n -> post (lossy_contract |~ lossy_round) n r n' -> ping_inv n'.
Proof.
move=> ->; rewrite freer_to_hoare_bindE.
case=> served [ns2] []; rewrite freer_to_hoare_bindE.
case=> -[] [ns1] [] /lossy_ask_run ask /lossy_serve_run.
case: served=> [[]|] serve; last first.
  rewrite post_ret=> -[_ <-]; rewrite serve.
  by case: ask=> ->;
    rewrite !(drop_fill_queue, consume_fill_empty, consume_empty_queues).
move/lossy_answer_run=> ->.
by case: serve ask=> -> [] ->;
  rewrite !(drop_fill_queue, consume_fill_empty, consume_empty_queues).
Qed.

Lemma post_lossy_ping_empty T n r n' (cmd : ping_round T) :
  ping_inv n -> post (lossy_contract |~ lossy_ping cmd) n r n' -> ping_inv n'.
Proof.
by case: cmd r=> [|fuel] r;
  last apply: post_retry_until;
  exact: post_lossy_round_empty.
Qed.

Lemma lossy_ping_correct :
  correct_component lossy_ping (no_contract ping_round)
    lossy_contract (fun _ ns => chan_inv ns /\ ping_inv ns).
Proof.
move=> sin ns [cinv pinv] T cmd req.
have [ping_pre ping_post] := ping_with_correct lossy_client_correct
  lossy_server_correct cinv req.
split=> // t ns' run; have [_ cinv'] := ping_post t ns' run.
by split=> //; split=> //; exact: post_lossy_ping_empty pinv run.
Qed.
End lossy_protocol.

(* -- PROBABILITIES START HERE -- *)
Local Abbreviation empty_net := (@empty_queues msg _ : net_state).
Local Abbreviation ptransmit := prob_monad_ping.transmit.
Module LossySpecs.
Section specs.
Context {N : probDrStateMonad R net_state} (p : {prob R}).
Local Notation psucc := (p%:num.~%:i01).

Definition spec_client : CLIENT ~~> N :=
  fun _ cmd => match cmd in CLIENT T return N T with
  | ASK => get >>= fun ns =>
      let ns1 := fill_queue (Client, Server) Ping ns in
      put (drop_last (Client, Server) ns1) <| p |> put ns1
  | AWAIT => get >>= fun ns =>
      let answer := if ohead (ns (Server, Client)) is Some Pong then GotPong
        else LostPong in
      put (consume_queue (Server, Client) ns) >> Ret answer
  end.

Definition spec_server : SERVER ~~> N :=
  fun _ cmd => match cmd in SERVER T return N T with
  | SERVE => get >>= fun ns =>
      let ns0 := consume_queue (Client, Server) ns in
      if ohead (ns (Client, Server)) is Some Ping then
        let ns1 := fill_queue (Server, Client) Pong ns0 in
        (put (drop_last (Server, Client) ns1) <| p |> put ns1) >>
          Ret (Some tt)
      else put ns0 >> Ret None
  end.

(* One round, and its retries, built from the client and server specs. *)
Definition spec_round : N outcome :=
  round_of (spec_client ASK) (fun=> spec_server SERVE) (fun=> spec_client AWAIT).

Definition spec_ping : ping_round ~~> N :=
  fun _ cmd => match cmd in ping_round T return N T with
  | one_round => spec_round
  | retry_round fuel => retry_until success_event spec_round fuel
  end.

(* A round is observed through its success. *)
Definition ping_success : forall T, ping_round T -> pred T :=
  fun _ cmd => match cmd in ping_round T return pred T with
  | one_round | retry_round _ => success_event
  end.

(* A transmission succeeds with probability [1 - p], a round with
   [(1 - p) ^+ 2], and [fuel] retries with [p_retry] of that. *)
Definition ping_success_prob : forall T, ping_round T -> {prob R} :=
  fun _ cmd => match cmd with
  | one_round => p_exchange_once psucc
  | retry_round fuel => p_exchanges psucc fuel
  end.

End specs.
End LossySpecs.

(* -- A COMPLIANT SEMANTICS -- *)
Module PingSemantics.

(* [psem] matches on the commands, so the effects have to be concrete. *)
Definition Apis : effect :=
  eplus (socket_api msg Client) (socket_api msg Server).
Definition Chan : effect := eplus (NETWORK agent) FlipEff.
Definition Proto : effect := eplus Apis Chan.

#[export] Instance apis_strict :
  [:: socket_api msg Client; socket_api msg Server] -<< Apis := ltac:(sp_build).
#[export] Instance chan_strict : [:: NETWORK agent; FlipEff] -<< Chan := ltac:(sp_build).
#[export] Instance proto_strict : [:: Apis; Chan] -<< Proto := ltac:(sp_build).

(* The instance used by [SharedChannel]; resolution finds another one. *)
Definition flip_proto : FlipEff -< Proto :=
  @provideT _ _ _ (sp_prov chan_strict 1) (sp_prov proto_strict 1).

Definition socket_psem e (ns : net_state) X (cmd : socket_api msg e X) : X :=
  match cmd with
  | SEND _ _ => tt
  | RECV s => ohead (ns (s, e))
  end.

Definition network_psem X (cmd : NETWORK agent X) : X :=
  match cmd with DROP _ => tt end.

(* [prob_of_contract] runs the flips itself: their result here is unused. *)
Definition flip_psem X (cmd : FlipEff X) : X :=
  match cmd with flipe _ => true end.

Definition ping_psem (ns : net_state) X (cmd : Proto X) : X :=
  match cmd with
  | in_left (in_left cmd) => socket_psem ns cmd
  | in_left (in_right cmd) => socket_psem ns cmd
  | in_right (in_left cmd) => network_psem cmd
  | in_right (in_right cmd) => flip_psem cmd
  end.

Lemma ping_psem_compliant :
  compliant (HF := flip_proto) lossy_contract ping_psem.
Proof. by move=> ns X [[] []|[] []] // _ _; split. Qed.

Lemma ping_coin_compliant : flip_compliant (HF := flip_proto) lossy_contract.
Proof. by move=> ns X [[] cmd|[] cmd] f x //= [<-] /=; split. Qed.
End PingSemantics.

Module SharedChannel.
Import LossySpecs PingSemantics.

Section shared_channel.
Let Hchan : [:: NETWORK agent; FlipEff] -<< Chan := chan_strict.
Context {N : probDrStateMonad R net_state}.

Definition lossy_prob_contract :=
  make_prob_contract ping_psem_compliant ping_coin_compliant.

Local Abbreviation c := lossy_prob_contract.
Local Abbreviation h := (prob_of_contract (N := N) c).

Lemma h_send m :
  h (inj (SEND Client Server m)) =
  get >>= fun ns => put (fill_queue (Client, Server) m ns) >> Ret tt.
Proof.
rewrite prob_of_contract_unit; first exact: injK_None.
by bind_ext=> ns; rewrite /= !injK_Some.
Qed.

Lemma h_wait :
  h (inj (RECV msg Client Server)) =
  get >>= fun ns =>
    put (consume_queue (Server, Client) ns) >>
    Ret (ohead (ns (Server, Client))).
Proof.
rewrite (prob_of_contract_promise (f := fun ns => ohead (ns (Server, Client)))).
- exact: injK_None.
- by [].
- by move=> ns r /=; rewrite /gen_promise /= /gen_promise /= => -[[]].
- by bind_ext=> ns; rewrite /= !injK_Some.
Qed.

Lemma h_reply m :
  h (inj (SEND Server Client m)) =
  get >>= fun ns => put (fill_queue (Server, Client) m ns) >> Ret tt.
Proof.
rewrite prob_of_contract_unit; first exact: injK_None.
by bind_ext=> ns; rewrite /= !injK_Some injK_None.
Qed.

Lemma h_recv :
  h (inj (RECV msg Server Client)) =
  get >>= fun ns =>
    put (consume_queue (Client, Server) ns) >>
    Ret (ohead (ns (Client, Server))).
Proof.
rewrite (prob_of_contract_promise (f := fun ns => ohead (ns (Client, Server)))).
- exact: injK_None.
- by [].
- by move=> ns r /=; rewrite /gen_promise /= /gen_promise /= => -[[_]].
by bind_ext=> ns; rewrite /= !injK_Some injK_None.
Qed.

Lemma h_drop sd :
  h (inj (DROP sd)) =
  get >>= fun ns => put (drop_last sd ns) >> Ret tt.
Proof.
rewrite prob_of_contract_unit; first exact: injK_None.
by bind_ext=> ns; rewrite /= injK_None !injK_Some.
Qed.

Lemma h_flip q : h (inj (flipe q)) = bcoin q.
Proof. exact: prob_of_contract_flip. Qed.

Context (M : freerMonad Proto) (p : {prob R}).
Local Abbreviation psucc := (p%:num.~%:i01).

Lemma put_transmit ns sd :
  put ns >> (c !~ (transmit p sd : M unit)) =
  (put (drop_last sd ns) <| p |> put ns : N unit).
Proof.
rewrite freer_to_prob_bindE to_prob_triggerE h_flip choice_bindDl !bindretf /=.
rewrite freer_to_prob_retE choice_bindDr !bindmskip to_prob_triggerE h_drop.
by rewrite -bindA putgetput bindmskip putput.
Qed.

Lemma lossy_client_prob_correct T (cmd : CLIENT T) :
  (c !~ lossy_client (M := M) p cmd) = spec_client (N := N) p cmd.
Proof.
case: cmd=> /=;
  rewrite freer_to_prob_bindE to_prob_triggerE ?h_send ?h_wait bindA;
  bind_ext=> ns; rewrite bindA bindretf.
- exact: put_transmit.
- by case: (ohead (ns (Server, Client)))=> [[]|]; rewrite freer_to_prob_retE.
Qed.

Lemma lossy_server_prob_correct T (cmd : SERVER T) :
  (c !~ lossy_server (M := M) p cmd) = spec_server (N := N) p cmd.
Proof.
case: cmd=> /=; rewrite freer_to_prob_bindE to_prob_triggerE h_recv bindA.
bind_ext=> ns; rewrite bindA bindretf.
case: (ohead (ns (Client, Server)))=> [[]|];
  [| by rewrite freer_to_prob_retE ..].
rewrite 2!freer_to_prob_bindE to_prob_triggerE h_reply !bindA.
rewrite -bindA putgetput !bindA bindretf.
rewrite -bindA putput -bindA put_transmit.
by congr (_ >>= _); apply: funext=> -[]; rewrite freer_to_prob_retE.
Qed.

Local Abbreviation lossy_ping := (lossy_ping (M := M) p).

Lemma lossy_round_denote :
  (c !~ round_with (lossy_client (M := M) p) (lossy_server p)) =
  round_of (spec_client (N := N) p ASK) (fun=> spec_server p SERVE)
    (fun=> spec_client p AWAIT).
Proof.
rewrite 2!freer_to_prob_bindE lossy_client_prob_correct.
congr (_ >>= _).
- by congr (_ >>= _); apply: funext; case; exact: lossy_server_prob_correct.
- apply: funext; case; [case|].
  + exact: lossy_client_prob_correct.
  + by rewrite freer_to_prob_retE.
Qed.

Lemma lossy_ping_implements :
  prob_implements (N := N) lossy_ping c (spec_ping p).
Proof.
move=> T [|fuel] /=; first exact: lossy_round_denote.
by rewrite freer_to_prob_retry_until lossy_round_denote.
Qed.

Lemma lossy_ping_distribution :
  put empty_net >> (c !~ lossy_ping one_round) =
  put empty_net >> exchange_once (M := N) (choose := choice) psucc.
Proof.
rewrite lossy_round_denote /round_of !bindA.
rewrite -bindA putgetput /= choiceC !choice_bindDl !choice_bindDr.
rewrite -!bindA putput putgetput putput
  ?(drop_fill_queue, consume_fill_empty, consume_empty_queues, fill_queue_slot).
rewrite !bindA !bindretf !choice_bindDl !choice_bindDr.
do 2 rewrite -!bindA putput putgetput /= !putput 1?putgetput
  ?(drop_fill_queue, consume_fill_empty, consume_empty_queus, fill_queue_slot).
rewrite /= !bindA !bindretf -bindA putput
  ?(drop_fill_queue, consume_fill_empty, consume_empty_queues, fill_queue_slot).
by congr (_ <| _ |> _); exact: choiceC.
Qed.

Lemma lossy_pings_exchanges fuel :
  put empty_net >> (c !~ lossy_ping (retry_round fuel)) =
  put empty_net >> exchanges (M := N) (choose := choice) psucc fuel.
Proof.
have := lossy_ping_distribution.
rewrite freer_to_prob_retry_until !lossy_round_denote.
set round := round_of _ _ _=> one.
elim: fuel=> // fuel IH.
by rewrite -bindA one bindA !choice_bindDl !bindretf /= !choice_bindDr IH.
Qed.

Lemma denote_lossy_ping :
  put empty_net >> (c !~ lossy_ping one_round : N _) =
  put empty_net >> ping_pong (transmit := ptransmit) psucc.
Proof.
by rewrite lossy_ping_distribution ping_pong_distribution.
Qed.

Lemma denote_lossy_pings fuel :
  put empty_net >> (c !~ lossy_ping (retry_round fuel) : N _) =
  put empty_net >> ping_pongs (transmit := ptransmit) psucc fuel.
Proof.
by rewrite lossy_pings_exchanges prob_monad_ping.ping_pongs_exchanges.
Qed.

Lemma lossy_ping_success_probability :
  put empty_net >> success_of (c !~ lossy_ping one_round : N _) =
  put empty_net >> bcoin (p_exchange_once psucc).
Proof.
rewrite success_ofE -bindA denote_lossy_ping bindA -success_ofE.
by rewrite -ping_pong_successE ping_pong_success_probability.
Qed.

Lemma lossy_ping_retry_success_probability fuel :
  put empty_net >> success_of (c !~ lossy_ping (retry_round fuel) : N _) =
  put empty_net >> bcoin (p_exchanges psucc fuel).
Proof.
rewrite success_ofE -bindA denote_lossy_pings bindA -success_ofE.
by rewrite -ping_pongs_successE ping_pong_retry_success_probability.
Qed.

(** A program over [ping_round]: one round, then retries if it failed. *)
Definition round_then_retry {MP : freerMonad ping_round} (fuel : nat) :
  MP outcome :=
  ptrigger one_round >>= fun o =>
  if success_event o then Ret o else ptrigger (retry_round fuel).

(* Vertical composition: a client program over [ping_round], run on the
   lossy components. *)
Lemma round_then_retry_success_probability {MP : freerMonad ping_round} fuel :
  put empty_net >> success_of
    (c !~ denote M lossy_ping _ (round_then_retry (MP := MP) fuel) : N _) =
  put empty_net >> bcoin (p_exchanges psucc fuel.+1).
Proof.
rewrite (prob_implements_client (spec := spec_ping p));
  first exact: lossy_ping_implements.
have -> : denote N (spec_ping p) _ (round_then_retry (MP := MP) fuel) =
    spec_ping p (retry_round fuel.+1).
  rewrite /round_then_retry denote_bind /ptrigger denote_trigger /=.
  congr (_ >>= _); apply: funext=> o; rewrite compE denote_if denote_ret.
  by case: success_event; rewrite // denote_trigger.
by rewrite -lossy_ping_implements lossy_ping_retry_success_probability.
Qed.

End shared_channel.

Theorem lossy_ping_hoare_and_prob (N : probDrStateMonad R net_state)
    (M : freerMonad Proto) (p : {prob R}) :
  correct_component (lossy_ping (M := M) p) (no_contract ping_round)
    lossy_prob_contract (fun _ ns => chan_inv ns /\ ping_inv ns) /\
  prob_correct_component (N := N) (lossy_ping (M := M) p) lossy_prob_contract
    empty_net ping_success (ping_success_prob p).
Proof.
split; first exact: lossy_ping_correct.
move=> _ [|fuel]; first exact: lossy_ping_success_probability.
exact: lossy_ping_retry_success_probability.
Qed.
End SharedChannel.
