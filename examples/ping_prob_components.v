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
Context {Fx : effect} `{HN : [:: NETWORK agent; FlipEff] -<< Fx}.
Context {M : freerMonad Fx} (p : {prob R}).

(* The channel instances are given from [HN]: instance search for
   [NETWORK (Equality.sort agent)] does not see [NETWORK agent] in [HN]. *)
Local Abbreviation lsock e :=
  (@lossy_socket R msg _ Fx p e _ (sp_prov HN 0) (sp_prov HN 1) M).

(** The client and the server of [ping_components.v], each on top of its
    lossy socket. *)
Definition lossy_client `{socket_api msg Client -< Fx}
    {MC : freerMonad (socket_api msg Client)} : component (M := M) CLIENT Fx :=
  fun X cmd => denote M (lsock Client) X (client (M := MC) cmd).

Definition lossy_server `{socket_api msg Server -< Fx}
    {MS : freerMonad (socket_api msg Server)} : component (M := M) SERVER Fx :=
  fun X cmd => denote M (lsock Server) X (server (M := MS) cmd).
End lossy_components.

Section lossy_protocol.
Context {Chan Apis ProtoF : effect}.
Context `{Hchan : [:: NETWORK agent; FlipEff] -<< Chan}.
Context `{Happ : [:: socket_api msg Client; socket_api msg Server] -<< Apis}.
Context `{Hproto : [:: Apis; Chan] -<< ProtoF}.
Context {M : freerMonad ProtoF} {MI : freerMonad (eplus CLIENT SERVER)}.
Context {MC : freerMonad (socket_api msg Client)}.
Context {MS : freerMonad (socket_api msg Server)}.
Context (p : {prob R}).

Definition lossy_contract : contract ProtoF net_state :=
  (client_c -^- server_c) -^- channel_c.

Local Abbreviation HN := (_ : [:: NETWORK agent; FlipEff] -<< ProtoF).
Local Abbreviation lsock e :=
  (@lossy_socket R msg _ ProtoF p e _ (sp_prov HN 0) (sp_prov HN 1) M).
Local Abbreviation cl := (lossy_client (M := M) (MC := MC) p).
Local Abbreviation sv := (lossy_server (M := M) (MS := MS) p).

Definition lossy_ping : component (M := M) ping_round ProtoF :=
  ping_with (MI := MI) cl sv.

Lemma lossy_run_preserves_inv A (prog : M A) :
  preserves_invariant chan_inv (lossy_contract |~ prog).
Proof.
apply: to_hoare_preserves_invariant=> X cmd.
apply: shared_preserves_invariant; last exact: channel_handler_preserves_inv.
by apply: shared_preserves_invariant; exact: socket_handler_preserves_inv.
Qed.

(** [lossy_contract] reads the socket commands as the sockets that always
    deliver, and the channel commands as [channel_c]. *)
Lemma lossy_socket_client_ok :
  correct_component (lsock Client) (socket_c may_send true Client)
    lossy_contract eq.
Proof.
apply: lossy_socket_correct.
- move=> X cmd; rewrite freer_contract_left.
    apply: (providesOnlyFT (F := socket_api msg Client)).
    by exists (frTrigger cmd).
  by rewrite freer_contract_prodT freer_contract_left //;
    first [exists (frTrigger cmd) | reflexivity].
- move=> X cmd; rewrite freer_contract_right.
    apply: (providesOnlyFT (F := NETWORK agent)).
    by exists (frTrigger cmd).
  by rewrite freer_contract_prodT freer_contract_left //;
    first [exists (frTrigger cmd) | reflexivity].
- move=> X cmd; rewrite freer_contract_right.
    apply: (providesOnlyFT (F := FlipEff)).
    by exists (frTrigger cmd).
  by rewrite freer_contract_prodT freer_contract_right //;
    first [exists (frTrigger cmd) | reflexivity].
Qed.

Lemma lossy_socket_server_ok :
  correct_component (lsock Server) (socket_c may_send true Server)
    lossy_contract eq.
Proof.
apply: lossy_socket_correct.
- move=> X cmd; rewrite freer_contract_left.
    apply: (providesOnlyFT (F := socket_api msg Server)).
    by exists (frTrigger cmd).
  by rewrite freer_contract_prodT freer_contract_right //;
    first [exists (frTrigger cmd) | reflexivity].
- move=> X cmd; rewrite freer_contract_right.
    apply: (providesOnlyFT (F := NETWORK agent)).
    by exists (frTrigger cmd).
  by rewrite freer_contract_prodT freer_contract_left //;
    first [exists (frTrigger cmd) | reflexivity].
- move=> X cmd; rewrite freer_contract_right.
    apply: (providesOnlyFT (F := FlipEff)).
    by exists (frTrigger cmd).
  by rewrite freer_contract_prodT freer_contract_right //;
    first [exists (frTrigger cmd) | reflexivity].
Qed.

Lemma lossy_client_correct :
  correct_component cl (no_contract CLIENT) lossy_contract (fun=> chan_inv).
Proof.
move=> sin ns inv T cmd req.
have := correct_component_vcomp _ _ _ _ _ _ _
  (@client_correct _ (refl_Provide _) MC true)
  lossy_socket_client_ok.
case/(_ sin ns (ex_intro _ ns (conj inv erefl)) T cmd req)=> cl_pre cl_post.
by split=> // t ns' /cl_post [prom [? [? <-]]].
Qed.

Lemma lossy_server_correct :
  correct_component sv (no_contract SERVER) lossy_contract (fun=> chan_inv).
Proof.
move=> sin ns inv T cmd req.
have := correct_component_vcomp _ _ _ _ _ _ _
  (@server_correct _ (refl_Provide _) MS true)
  lossy_socket_server_ok.
case/(_ sin ns (ex_intro _ ns (conj inv erefl)) T cmd req)=> sv_pre sv_post.
by split=> // t ns' /sv_post [prom [? [? <-]]].
Qed.

(** The runs of the lossy components are runs of [client] and [server] on
    the lossy sockets. *)
Lemma lossy_ask_run ns u ns' :
  post (lossy_contract |~ cl ASK) ns u ns' ->
  ns' = fill_queue (Client, Server) Ping ns \/ ns' = ns.
Proof.
move=> run.
have [_ /(_ _ _ run) [ns1 [/(@post_send _ (refl_Provide _) MC) ok <-]]] :=
  correct_component_denote lossy_socket_client_ok (erefl : ns = ns)
    (@pre_client _ (refl_Provide _) MC true _ ASK ns).
by case: ok=> [->|[_ ->]]; [left|right].
Qed.

Lemma lossy_answer_run ns r ns' :
  post (lossy_contract |~ cl AWAIT) ns r ns' ->
  ns' = consume_queue (Server, Client) ns.
Proof.
move=> run; have [_ /(_ _ _ run) [ns1 [+ <-]]] :=
  correct_component_denote lossy_socket_client_ok (erefl : ns = ns)
    (@pre_client _ (refl_Provide _) MC true _ AWAIT ns).
rewrite /= /await /answer_of /wait freer_to_hoare_bindE /ptrigger.
rewrite to_hoare_triggerE /hoare_of_contract /= /gen_state_update /=.
case=> + [ns2] [[-> _]].
by case=> [[]|]; rewrite post_ret=> -[_ <-].
Qed.

Lemma lossy_serve_run ns r ns' :
  post (lossy_contract |~ sv SERVE) ns r ns' ->
  if r is Some _ then
    ns' = fill_queue (Server, Client) Pong
      (consume_queue (Client, Server) ns) \/
    ns' = consume_queue (Client, Server) ns
  else ns' = consume_queue (Client, Server) ns.
Proof.
move=> run.
have [_ /(_ _ _ run) [ns1 [/(@s_p_run _ (refl_Provide _) MS) ok <-]]] :=
  correct_component_denote lossy_socket_server_ok (erefl : ns = ns)
    (@pre_server _ (refl_Provide _) MS true _ SERVE ns).
by move: run ok=> _; case: r=> // ? [->|[_ ->]]; [left|right].
Qed.

Local Abbreviation lossy_round := (round_with (MI := MI) cl sv).

Lemma post_lossy_round_empty n r n' :
  ping_inv n -> post (lossy_contract |~ lossy_round) n r n' -> ping_inv n'.
Proof.
move=> ->; rewrite round_withE freer_to_hoare_bindE.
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
case: cmd r=> [|fuel] r; first exact: post_lossy_round_empty.
rewrite /lossy_ping /ping_with /ping_proto denote_retry_until.
by apply: post_retry_until; exact: post_lossy_round_empty.
Qed.

Lemma lossy_ping_correct :
  correct_component lossy_ping (no_contract ping_round)
    lossy_contract (fun _ ns => chan_inv ns /\ ping_inv ns).
Proof.
move=> sin ns [cinv pinv] T cmd req.
have [ping_pre ping_post] := ping_with_correct (MI := MI) lossy_client_correct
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
Context {N : probSemanticsMonad R net_state} (p : {prob R}).
Local Notation psucc := (p%:num.~%:i01).

(* The lossy socket [e]: SEND d m loses [m] with probability [p]. *)
Definition spec_socket e : socket_api msg e ~~> N :=
  fun _ cmd => match cmd in socket_api _ _ T return N T with
  | SEND d m => get >>= fun ns =>
      let ns1 := fill_queue (e, d) m ns in
      (put (drop_last (e, d) ns1) >> Ret false) <| p |> (put ns1 >> Ret true)
  | RECV s => get >>= fun ns =>
      put (consume_queue (s, e) ns) >> Ret (ohead (ns (s, e)))
  end.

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
Arguments spec_socket {N} p e [A].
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
  | SEND _ _ => true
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

(* Off flips, the ping's promises allow one result; on a flip, only the
   results the coin can produce. *)
Lemma ping_exact : exact_contract
  (make_prob_contract ping_psem_compliant ping_coin_compliant).
Proof.
split; last first.
  move=> ns X [[] cmd|[] cmd] f x //= [<-] [_].
  by rewrite /gen_promise /= => -[].
move=> ns X [[] [d m|s]|[] [sd]] x y //= _ _ [px _] [py _];
  move: px py; rewrite /gen_promise /= /gen_promise /=.
- by move=> [-> _] [-> _].
- by move=> [-> _] [-> _].
- by move=> [_ ->] [_ ->].
- by move=> [_ ->] [_ ->].
- by case: x; case: y.
Qed.
End PingSemantics.

Module SharedChannel.
Import LossySpecs PingSemantics.

Section shared_channel.
Let Hchan : [:: NETWORK agent; FlipEff] -<< Chan := chan_strict.
Context {N : probSemanticsMonad R net_state}.

Definition lossy_prob_contract :=
  make_prob_contract ping_psem_compliant ping_coin_compliant.

Local Abbreviation c := lossy_prob_contract.
Local Abbreviation h := (prob_of_contract (N := N) c).

Lemma h_send d m :
  h (inj (SEND Client d m)) =
  get >>= fun ns => put (fill_queue (Client, d) m ns) >> Ret true.
Proof.
rewrite prob_of_contract_store; first exact: injK_None.
by rewrite /store_op; bind_ext=> ns; rewrite /= !injK_Some.
Qed.

Lemma h_wait s :
  h (inj (RECV msg Client s)) =
  get >>= fun ns =>
    put (consume_queue (s, Client) ns) >> Ret (ohead (ns (s, Client))).
Proof.
rewrite prob_of_contract_store; first exact: injK_None.
by rewrite /store_op; bind_ext=> ns; rewrite /= !injK_Some.
Qed.

Lemma h_reply d m :
  h (inj (SEND Server d m)) =
  get >>= fun ns => put (fill_queue (Server, d) m ns) >> Ret true.
Proof.
rewrite prob_of_contract_store; first exact: injK_None.
by rewrite /store_op; bind_ext=> ns; rewrite /= !injK_Some injK_None.
Qed.

Lemma h_recv s :
  h (inj (RECV msg Server s)) =
  get >>= fun ns =>
    put (consume_queue (s, Server) ns) >> Ret (ohead (ns (s, Server))).
Proof.
rewrite prob_of_contract_store; first exact: injK_None.
by rewrite /store_op; bind_ext=> ns; rewrite /= !injK_Some injK_None.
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

Context (M : freerMonad Proto) (MI : freerMonad (eplus CLIENT SERVER)).
Context (MC : freerMonad (socket_api msg Client)).
Context (MS : freerMonad (socket_api msg Server)).
Context (p : {prob R}).
Local Abbreviation psucc := (p%:num.~%:i01).

Local Abbreviation HN := (_ : [:: NETWORK agent; FlipEff] -<< Proto).
Local Abbreviation lsock e :=
  (@lossy_socket R msg _ Proto p e _ (sp_prov HN 0) (sp_prov HN 1) M).

(* The lossy sockets implement [spec_socket]. *)
Lemma lossy_socket_prob_client :
  prob_implements (lsock Client) c (spec_socket (N := N) p Client).
Proof.
move=> T [d m|s] /=; last by rewrite to_prob_triggerE h_wait.
rewrite freer_to_prob_bindE to_prob_triggerE h_send bindA; bind_ext=> ns.
rewrite bindA bindretf /freer_choice /flip freer_to_prob_bindE.
rewrite to_prob_triggerE h_flip choice_bindDl !bindretf /= put_choice.
rewrite freer_to_prob_retE freer_to_prob_bindE to_prob_triggerE h_drop.
rewrite freer_to_prob_retE bindA -bindA putgetput bindA bindretf.
by rewrite -bindA putput.
Qed.

Lemma lossy_socket_prob_server :
  prob_implements (lsock Server) c (spec_socket (N := N) p Server).
Proof.
move=> T [d m|s] /=; last by rewrite to_prob_triggerE h_recv.
rewrite freer_to_prob_bindE to_prob_triggerE h_reply bindA; bind_ext=> ns.
rewrite bindA bindretf /freer_choice /flip freer_to_prob_bindE.
rewrite to_prob_triggerE h_flip choice_bindDl !bindretf /= put_choice.
rewrite freer_to_prob_retE freer_to_prob_bindE to_prob_triggerE h_drop.
rewrite freer_to_prob_retE bindA -bindA putgetput bindA bindretf.
by rewrite -bindA putput.
Qed.

(* The client and the server, denoted with [spec_socket], are their
   specs. *)
Lemma lossy_client_prob_correct T (cmd : CLIENT T) :
  (c !~ lossy_client (M := M) (MC := MC) p cmd) = spec_client (N := N) p cmd.
Proof.
move: T cmd; apply: (prob_implements_vcomp (spec2 := spec_socket p Client));
  last exact: lossy_socket_prob_client.
move=> T [] /=.
  rewrite /send /ptrigger denote_bind denote_trigger /= bindA; bind_ext=> ns.
  by rewrite choice_bindDl !bindA !bindretf !compE !denote_ret !bindmskip.
rewrite /await /answer_of /wait /ptrigger denote_bind denote_trigger /= bindA.
bind_ext=> ns; rewrite bindA bindretf compE.
by case: (ohead (ns (Server, Client)))=> [[]|]; rewrite denote_ret.
Qed.

Lemma lossy_server_prob_correct T (cmd : SERVER T) :
  (c !~ lossy_server (M := M) (MS := MS) p cmd) = spec_server (N := N) p cmd.
Proof.
move: T cmd; apply: (prob_implements_vcomp (spec2 := spec_socket p Server));
  last exact: lossy_socket_prob_server.
move=> T [] /=; rewrite /S_p /serve_of /recv /ptrigger denote_bind.
rewrite denote_trigger /= bindA; bind_ext=> ns; rewrite bindA bindretf compE.
case: (ohead (ns (Client, Server)))=> [[]|]; rewrite ?denote_ret //.
rewrite /reply /ptrigger !denote_bind denote_trigger /= !bindA -bindA putgetput.
rewrite !choice_bindDl !bindA !bindretf !compE !denote_ret put_choice.
by rewrite !bindretf !denote_ret -!bindA !putput.
Qed.

Local Abbreviation lossy_ping := (lossy_ping (M := M) (MI := MI) (MC := MC)
  (MS := MS) p).


Lemma lossy_round_denote :
  (c !~ round_with (MI := MI) (lossy_client (M := M) (MC := MC) p)
    (lossy_server (MS := MS) p)) =
  round_of (spec_client (N := N) p ASK) (fun=> spec_server p SERVE)
    (fun=> spec_client p AWAIT).
Proof.
rewrite round_withE 2!freer_to_prob_bindE lossy_client_prob_correct.
congr (_ >>= _).
- by congr (_ >>= _); apply: funext; case; exact: lossy_server_prob_correct.
- apply: funext; case; [case|].
  + exact: lossy_client_prob_correct.
  + by rewrite freer_to_prob_retE.
Qed.

Lemma lossy_ping_implements :
  prob_implements (N := N) lossy_ping c (spec_ping p).
Proof.
apply: (prob_implements_vcomp (spec2 := hcomp (spec_client p) (spec_server p))).
  move=> T [|fuel] /=; first exact: denote_round_prog.
  by rewrite denote_retry_until denote_round_prog.
apply: prob_implements_hcomp.
- exact: lossy_client_prob_correct.
- exact: lossy_server_prob_correct.
Qed.

Lemma lossy_ping_distribution :
  put empty_net >> (c !~ lossy_ping one_round) =
  put empty_net >> exchange_once (M := N) (choose := choice) psucc.
Proof.
rewrite lossy_round_denote /round_of !bindA.
rewrite -bindA putgetput /= choiceC !choice_bindDl !put_choice.
rewrite -!bindA putput putgetput putput
  ?(drop_fill_queue, consume_fill_empty, consume_empty_queues, fill_queue_slot).
rewrite !bindA !bindretf !choice_bindDl !put_choice.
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
rewrite !lossy_ping_implements /= => one.
elim: fuel=> // fuel IH.
by rewrite -bindA one bindA !choice_bindDl !bindretf /= !put_choice IH.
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

(* [lossy_ping] works: from the empty network, a round (or [fuel + 1]
   retries) succeeds with probability [ping_success_prob p cmd], and with
   probability 1 the channel invariant holds and the network is empty
   again. *)
Theorem lossy_ping_works (N : probSemanticsMonad R net_state)
    (M : freerMonad Proto) (MI : freerMonad (eplus CLIENT SERVER))
    (MC : freerMonad (socket_api msg Client))
    (MS : freerMonad (socket_api msg Server)) (p : {prob R}) :
  component_works (N := N) lossy_prob_contract
    (lossy_ping (M := M) (MI := MI) (MC := MC) (MS := MS) p)
    (no_contract ping_round) (fun _ ns => chan_inv ns /\ ping_inv ns)
    empty_net ping_success (ping_success_prob p).
Proof.
apply: correct_component_works; first exact: ping_exact.
  exact: lossy_ping_correct.
move=> _ [|fuel]; first exact: lossy_ping_success_probability.
exact: lossy_ping_retry_success_probability.
Qed.
End SharedChannel.
