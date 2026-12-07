From mathcomp Require Import boot functions ssrnum ssralg.
From mathcomp Require Import interval_inference.
From mathcomp Require Import reals Rstruct.
From infotheo Require Import realType_ext.
From monae Require Import preamble hierarchy proba_lib state_lib.
From FreerDPS Require Import all_freerdps socket ping_common ping_components.
From FreerDPS Require Import prob_state.
From FreerDPS Require Import prob_monad_ping.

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

Import ccm scm.

Definition flip_promise (ns : net_state) :
    forall X, FlipEff X -> X -> Prop :=
  fun X cmd => match cmd with
  | flipe q => fun b => ((q == 1%:i01) ==> b) /\ ((q == 0%:i01) ==> ~~ b)
  end.

Definition flip_c : contract FlipEff net_state :=
  make_contract const_witness no_requirement flip_promise.

(** [DROP s d] loses the packet in the slot (s, d). *)
Inductive NETWORK : effect :=
| DROP : side -> side -> NETWORK unit.

Definition network_step (ns : net_state) :
    forall X, NETWORK X -> X -> net_state :=
  fun X cmd _ => match cmd with DROP s d => consume_queue s d ns end.

(** A slot may only lose a packet it holds. *)
Definition holds_packet s d (ns : net_state) : bool := ns s d != None.

Definition network_req (ns : net_state) : forall X, NETWORK X -> Prop :=
  fun X cmd => match cmd with DROP s d => holds_packet s d ns end.

Definition network_c : contract NETWORK net_state :=
  make_contract network_step network_req no_promise.

Definition link_c {LinkF : effect} `{NETWORK ;; FlipEff -<< LinkF} :
    contract LinkF net_state :=
  network_c -^- flip_c.

Lemma network_handler_preserves_inv X (cmd : NETWORK X) :
  preserves_invariant chan_inv (hoare_of_contract network_c cmd).
Proof.
move=> ?+? _ [-> _]; case: cmd=> ???; exact: queues_inv_consume.
Qed.

Lemma flip_handler_preserves_inv X (cmd : FlipEff X) :
  preserves_invariant chan_inv (hoare_of_contract flip_c cmd).
Proof. by move=> ????[->]. Qed.

Lemma link_handler_preserves_inv {LinkF : effect}
    `{NETWORK ;; FlipEff -<< LinkF} X (cmd : LinkF X) :
  preserves_invariant chan_inv (hoare_of_contract link_c cmd).
Proof.
apply: shared_preserves_invariant.
- exact: network_handler_preserves_inv.
- exact: flip_handler_preserves_inv.
Qed.

Section transmit.
Context {Fx : effect} `{NETWORK ;; FlipEff -<< Fx} {M : freerMonad Fx}.
Context (p : {prob R}).

Definition drop_packet s d : M unit := ptrigger (DROP s d).

(** The packet in the slot (s, d) is lost with probability [p]. *)
Definition transmit s d : M unit :=
  flip p >>= fun lost => when lost (drop_packet s d).
End transmit.

Section link_syntax.
Context {Fx : effect} `{NETWORK ;; FlipEff -<< Fx} {M : freerMonad Fx}.
Context (p : {prob R}).

Lemma syn_flip : providesOnlyF (F := FlipEff) (flip p : M bool).
Proof. by exists (frTrigger (flipe p)). Qed.

Lemma syn_drop_packet s d :
  providesOnlyF (F := NETWORK) (drop_packet s d : M unit).
Proof. by exists (frTrigger (DROP s d)). Qed.

End link_syntax.

(* We split because of the provideT we will go through *)
Section transmit_syntax.
Context {LinkF Fx : effect} `{Hlink : NETWORK ;; FlipEff -<< LinkF}.
Context `{HL : LinkF -< Fx} {M : freerMonad Fx} (p : {prob R}).
Lemma syn_transmit s d :
  providesOnlyF (F := LinkF)
    (transmit p s d : M unit).
Proof.
exists (frBind (frTrigger (inj (flipe p))) (fun lost =>
  if lost then frBind (frTrigger (inj (DROP s d))) (fun=> frRet tt)
  else frRet tt)).
by congr (_ >>= _); apply: funext=> -[].
Qed.
End transmit_syntax.

#[local] Hint Extern 0 (providesOnlyF (flip _)) =>
  solve [exact: syn_flip] : core.
#[local] Hint Extern 0 (providesOnlyF (drop_packet _ _)) =>
  solve [exact: syn_drop_packet] : core.
#[local] Hint Extern 0 (providesOnlyF (transmit _ _ _)) =>
  solve [exact: syn_transmit] : core.

Section transmit_s.
Context {Fx : effect} `{NETWORK ;; FlipEff -<< Fx} {M : freerMonad Fx}.
Context (p : {prob R}) (s d : side).

Lemma pre_transmit ns :
  holds_packet s d ns -> pre (link_c |~ (transmit p s d : M unit)) ns.
Proof.
move=> queued; rewrite freer_to_hoare_bindE freer_contract_right //.
split; first by rewrite pre_to_hoare_triggerP.
move=> lost ? /post_to_hoare_triggerP [-> _]; rewrite pre_to_hoare_whenP.
case: lost=> //=; rewrite freer_contract_left //.
by rewrite pre_to_hoare_triggerP.
Qed.

Lemma post_transmit ns u ns' :
  post (link_c |~ (transmit p s d : M unit)) ns u ns' ->
  ns' = ns \/ ns' = consume_queue s d ns.
Proof.
rewrite freer_to_hoare_bindE freer_contract_right //.
case=> lost [?] [/post_to_hoare_triggerP [-> _]].
rewrite post_to_hoare_whenP; case: lost=> /=; last by move=> ->; left.
case=> -[]; rewrite freer_contract_left //.
by move/post_to_hoare_triggerP=> [-> _]; right.
Qed.

End transmit_s.

Section lossy_components.
Context {Fx : effect} `{NETWORK ;; FlipEff -<< Fx} {M : freerMonad Fx}.
Context (p : {prob R}).

Definition lossy_client `{socket_api msg Client -< Fx} :
    component (M := M) CLIENT Fx :=
  fun _ cmd => match cmd with
  | ASK => send >> transmit p Client Server
  | ANSWER => answer
  end.

Definition lossy_server `{socket_api msg Server -< Fx} :
    component (M := M) SERVER Fx :=
  fun _ cmd => match cmd with
  | SERVE => serve_of (fun=> recv) (reply >> transmit p Server Client) tt
  end.
End lossy_components.

Section lossy_protocol.
Context {Link Apis ProtoF : effect}.
Context `{Hlink : NETWORK ;; FlipEff -<< Link}.
Context `{Happ : socket_api msg Client ;; socket_api msg Server -<< Apis}.
Context `{Hproto : Apis ;; Link -<< ProtoF}.
Context {M : inductiveFreerMonad ProtoF} (p : {prob R}).

Definition lossy_contract : contract ProtoF net_state :=
  (client_c -^- server_c) -^- link_c.

Local Abbreviation cl := (lossy_client (M := M) p).
Local Abbreviation sv := (lossy_server (M := M) p).

Definition lossy_ping : component (M := M) ping_round ProtoF :=
  ping_with cl sv.

Lemma lossy_run_preserves_inv A (prog : M A) :
  preserves_invariant chan_inv (lossy_contract |~ prog).
Proof.
apply: to_hoare_preserves_invariant=> X cmd.
apply: shared_preserves_invariant; last exact: link_handler_preserves_inv.
by apply: shared_preserves_invariant; exact: socket_handler_preserves_inv.
Qed.

Lemma pre_lossy_client T (cmd : CLIENT T) ns :
  pre (lossy_contract |~ cl cmd) ns.
Proof.
case: cmd=> /=; last first.
  rewrite freer_contract_left // freer_contract_prodT freer_contract_left //.
  exact: (pre_client ANSWER).
rewrite freer_to_hoare_bindE freer_contract_left // freer_contract_prodT.
rewrite freer_contract_left //; split; first exact: (pre_client ASK).
move=> _ ns1 /send_run ->.
rewrite freer_contract_right // freer_contract_prodT.
by apply: pre_transmit; rewrite /holds_packet fill_queue_slot.
Qed.

Lemma lossy_client_correct :
  correct_component cl (no_contract CLIENT) lossy_contract (fun=> chan_inv).
Proof.
move=> ? ns inv ? cmd _; split; first exact: pre_lossy_client.
move=> t ns' run; split=> //.
exact/lossy_run_preserves_inv/inv/run/pre_lossy_client.
Qed.

Lemma pre_lossy_server T (cmd : SERVER T) ns :
  pre (lossy_contract |~ sv cmd) ns.
Proof.
case: cmd=> /=; rewrite freer_to_hoare_bindE.
rewrite freer_contract_left // freer_contract_prodT freer_contract_right //.
split; first by rewrite recv_respect.
move=> [[]|] * /=; [|by rewrite pre_ret..].
rewrite freer_to_hoare_bindE; split; last by move=> *; rewrite pre_ret.
rewrite freer_to_hoare_bindE.
rewrite freer_contract_left // freer_contract_prodT freer_contract_right //.
split; first by rewrite reply_respect.
move=> _ ns2 /reply_run ->.
rewrite freer_contract_right // freer_contract_prodT.
by apply: pre_transmit; rewrite /holds_packet fill_queue_slot.
Qed.

Lemma lossy_server_correct :
  correct_component sv (no_contract SERVER) lossy_contract (fun=> chan_inv).
Proof.
move=> ? ns inv ? cmd _; split; first exact: pre_lossy_server.
move=> t ns' run; split=> //.
exact/lossy_run_preserves_inv/inv/run/pre_lossy_server.
Qed.

Lemma lossy_ask_run ns u ns' :
  post (lossy_contract |~ cl ASK) ns u ns' ->
  ns' = fill_queue Client Server Ping ns \/
  ns' = consume_queue Client Server (fill_queue Client Server Ping ns).
Proof.
rewrite freer_to_hoare_bindE freer_contract_left // freer_contract_prodT.
rewrite freer_contract_left //; case=> -[] [ns1] [/send_run ->].
by rewrite freer_contract_right // freer_contract_prodT=> /post_transmit.
Qed.

Lemma lossy_answer_run ns r ns' :
  post (lossy_contract |~ cl ANSWER) ns r ns' ->
  ns' = consume_queue Server Client ns.
Proof.
rewrite /= freer_contract_left // freer_contract_prodT.
rewrite freer_contract_left // freer_to_hoare_bindE.
case=> + [ns1] [/wait_run ->].
by case=> [[]|]; rewrite post_ret=> -[_ <-].
Qed.

Lemma lossy_serve_run ns r ns' :
  post (lossy_contract |~ sv SERVE) ns r ns' ->
  if r is Some _ then
    ns' = fill_queue Server Client Pong (consume_queue Client Server ns) \/
    ns' = consume_queue Server Client
      (fill_queue Server Client Pong (consume_queue Client Server ns))
  else ns' = consume_queue Client Server ns.
Proof.
rewrite freer_to_hoare_bindE freer_contract_left // freer_contract_prodT.
rewrite freer_contract_right //; case=> + [ns1] [/recv_run ->].
case=> [[]|] /=; [|by rewrite post_ret=> -[<- <-]..].
rewrite freer_to_hoare_bindE; case=> -[] [ns2] [+ /post_ret [<- <-]].
rewrite freer_to_hoare_bindE freer_contract_left // freer_contract_prodT.
rewrite freer_contract_right //; case=> -[] [ns3] [/reply_run ->].
by rewrite freer_contract_right // freer_contract_prodT=> /post_transmit.
Qed.

Local Abbreviation lossy_round := (round_with cl sv).

Lemma post_lossy_round_empty n r n' :
  ping_inv n -> post (lossy_contract |~ lossy_round) n r n' -> ping_inv n'.
Proof.
move=> pinv; rewrite freer_to_hoare_bindE.
case=> served [ns2] []; rewrite freer_to_hoare_bindE.
case=> -[] [ns1] [] /lossy_ask_run ask /lossy_serve_run.
case: served=> [[]|] serve; last first.
  rewrite post_ret=> -[_ <-]; rewrite serve.
  by case: ask=> -> s d; rewrite /consume_queue /fill_queue /=;
    do ?(case: ifP=> // -> /=); exact: pinv.
move=> /lossy_answer_run ->.
case: serve ask=> -> [] -> s d; rewrite /consume_queue /fill_queue /=.
all: by do ?(case: ifP=> // -> /=); exact: pinv.
Qed.

Lemma post_lossy_ping_empty T n r n' (cmd : ping_round T) :
  ping_inv n -> post (lossy_contract |~ lossy_ping cmd) n r n' -> ping_inv n'.
Proof.
case: cmd r=> [|fuel] r; first exact: post_lossy_round_empty.
exact: (post_retry_until post_lossy_round_empty).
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

Definition spec_client : CLIENT ~~> N :=
  fun _ cmd => match cmd in CLIENT T return N T with
  | ASK => get >>= fun ns =>
      let ns1 := fill_queue Client Server Ping ns in
      put (consume_queue Client Server ns1) <| p |> put ns1
  | ANSWER => get >>= fun ns =>
      let answer := if ns Server Client is Some Pong then GotPong
        else LostPong in
      put (consume_queue Server Client ns) >> Ret answer
  end.

Definition spec_server : SERVER ~~> N :=
  fun _ cmd => match cmd in SERVER T return N T with
  | SERVE => get >>= fun ns =>
      let ns0 := consume_queue Client Server ns in
      if ns Client Server is Some Ping then
        let ns1 := fill_queue Server Client Pong ns0 in
        (put (consume_queue Server Client ns1) <| p |> put ns1) >>
          Ret (Some tt)
      else put ns0 >> Ret None
  end.

(* A transmission succeeds with probability [1 - p]. *)
Definition ref_ping_pong : ping_round ~~> N :=
  fun _ cmd => match cmd in ping_round T return N T with
  | one_round =>
      ping_pong (transmit := ptransmit) p%:num.~%:i01
  | retry_round fuel =>
      ping_pongs (transmit := ptransmit) p%:num.~%:i01 fuel
  end.

End specs.
End LossySpecs.

Module SharedLink.
Import LossySpecs.

Section shared_link.
Context {Link Apis ProtoF : effect}.
Context `{Hlink : NETWORK ;; FlipEff -<< Link}.
Context `{Happ : socket_api msg Client ;; socket_api msg Server -<< Apis}.
Context `{Hproto : Apis ;; Link -<< ProtoF}.
Context {N : probDrStateMonad R net_state}.

Variable res : net_state -> forall X, ProtoF X -> X.
Hypothesis res_compliant : compliant (R := R) lossy_contract res.

Local Abbreviation h := (prob_handler (N := N) lossy_contract res).
Lemma h_send m :
  h (inj (SEND Client Server m)) =
  get >>= fun ns => put (fill_queue Client Server m ns) >> Ret tt.
Proof.
rewrite prob_handler_unit; first exact: injK_None.
by bind_ext=> ns; rewrite /= !injK_Some.
Qed.

Lemma h_wait :
  h (inj (RECV msg Client Server)) =
  get >>= fun ns =>
    put (consume_queue Server Client ns) >> Ret (ns Server Client).
Proof.
rewrite (prob_handler_promise (f := fun ns => ns Server Client) res_compliant).
- exact: injK_None.
- move=> ns r /=; rewrite /gen_promise !injK_Some.
  by case=> -[+ _] _; rewrite /gen_promise injK_Some.
- by bind_ext=> ns; rewrite /= !injK_Some.
Qed.

Lemma h_reply m :
  h (inj (SEND Server Client m)) =
  get >>= fun ns => put (fill_queue Server Client m ns) >> Ret tt.
Proof.
rewrite prob_handler_unit; first exact: injK_None.
by bind_ext=> ns; rewrite /= !injK_Some injK_None.
Qed.

Lemma h_recv :
  h (inj (RECV msg Server Client)) =
  get >>= fun ns =>
    put (consume_queue Client Server ns) >> Ret (ns Client Server).
Proof.
rewrite (prob_handler_promise (f := fun ns => ns Client Server) res_compliant).
- exact: injK_None.
- move=> ns r /=; rewrite /gen_promise !injK_Some.
  by case=> -[_ +] _; rewrite /gen_promise injK_Some.
by bind_ext=> ns; rewrite /= !injK_Some injK_None.
Qed.

Lemma h_drop s d :
  h (inj (DROP s d)) =
  get >>= fun ns => put (consume_queue s d ns) >> Ret tt.
Proof.
rewrite prob_handler_unit; first exact: injK_None.
by bind_ext=> ns; rewrite /= injK_None !injK_Some.
Qed.

Lemma h_flip q : h (inj (flipe q)) = bcoin q.
Proof. exact: prob_handler_flip. Qed.

Context (M : inductiveFreerMonad ProtoF) (p : {prob R}).

Lemma put_transmit ns s d :
  put ns >> denote _ h _ (transmit (M := M) p s d) =
  put (consume_queue s d ns) <| p |> put ns.
Proof.
rewrite denote_bind denote_trigger h_flip compE choice_bindDl !bindretf /=.
rewrite denote_ret choice_bindDr !bindmskip denote_trigger h_drop.
by rewrite -bindA putgetput bindmskip putput.
Qed.

Lemma lossy_client_prob_correct :
  forall T (cmd : CLIENT T),
    denote _ h _ (lossy_client (M := M) p cmd) =
    spec_client p cmd.
Proof.
move=> _ [] /=;
  rewrite denote_bind denote_trigger ?h_send ?h_wait bindA;
  bind_ext=> ns; rewrite bindA bindretf.
- exact: put_transmit.
- by case: (ns Server Client)=> [[]|]; rewrite compE denote_ret.
Qed.

Lemma lossy_server_prob_correct :
  forall T (cmd : SERVER T),
    denote _ h _ (lossy_server (M := M) p cmd) =
    spec_server p cmd.
Proof.
move=> _ [] /=; rewrite denote_bind denote_trigger h_recv bindA.
bind_ext=> ns; rewrite bindA bindretf compE.
case: (ns Client Server)=> [[]|]; [| by rewrite denote_ret ..].
rewrite !denote_bind denote_trigger h_reply !bindA.
rewrite -bindA putgetput !bindA bindretf compE.
rewrite -bindA putput -bindA put_transmit.
by congr (_ >>= _); apply: funext=> -[]; rewrite compE denote_ret.
Qed.

Local Abbreviation lossy_ping := (lossy_ping (M := M) p).

Lemma lossy_round_denote :
  denote _ h _
    (round_with (lossy_client (M := M) p) (lossy_server p)) =
  round_of (spec_client p ASK) (fun=> spec_server p SERVE)
    (fun=> spec_client p ANSWER).
Proof.
rewrite 2!denote_bind lossy_client_prob_correct.
congr (_ >>= _).
- by congr (_ >>= _); apply: funext; case; exact: lossy_server_prob_correct.
- apply: funext; case; [case|]; rewrite compE.
  + exact: lossy_client_prob_correct.
  + by rewrite denote_ret.
Qed.

Lemma lossy_ping_distribution :
  put empty_net >> denote _ h _ (lossy_ping one_round) =
  put empty_net >> exchange_once (M := N) (choose := choice) p%:num.~%:i01.
Proof.
rewrite lossy_round_denote /round_of !bindA.
rewrite -bindA putgetput /= choiceC !choice_bindDl !choice_bindDr.
rewrite -!bindA putput putgetput /= putput ?fill_queue_slot ?consume_queue_slot.
rewrite !bindA !bindretf !choice_bindDl !choice_bindDr.
do 2 rewrite -!bindA putput putgetput /= !putput 1?putgetput /=
  ?fill_queue_slot ?consume_queue_slot.
rewrite !bindA !bindretf -bindA putput.
rewrite ?consume_fill_queue ?consume_empty_queues.
by congr (_ <| _ |> _); exact: choiceC.
Qed.

Lemma lossy_pings_exchanges fuel :
  put empty_net >> denote _ h _ (lossy_ping (retry_round fuel)) =
  put empty_net >> exchanges (M := N) (choose := choice) p%:num.~%:i01 fuel.
Proof.
have := lossy_ping_distribution; rewrite denote_retry_until !lossy_round_denote.
set round := round_of _ _ _=> one.
elim: fuel=> // fuel IH.
by rewrite -bindA one bindA !choice_bindDl !bindretf /= !choice_bindDr IH.
Qed.

Lemma denote_lossy_ping :
  put empty_net >> denote _ h _ (lossy_ping one_round) =
  put empty_net >> ping_pong (transmit := ptransmit) p%:num.~%:i01.
Proof.
by rewrite lossy_ping_distribution ping_pong_distribution.
Qed.

Lemma denote_lossy_pings fuel :
  put empty_net >> denote _ h _ (lossy_ping (retry_round fuel)) =
  put empty_net >> ping_pongs (transmit := ptransmit) p%:num.~%:i01 fuel.
Proof.
by rewrite lossy_pings_exchanges prob_monad_ping.ping_pongs_exchanges.
Qed.

Lemma lossy_ping_success_probability :
  put empty_net >> success_of (denote _ h _ (lossy_ping one_round)) =
  put empty_net >> bcoin (p_exchange_once p%:num.~%:i01).
Proof.
rewrite success_ofE -bindA denote_lossy_ping bindA -success_ofE.
by rewrite -ping_pong_successE ping_pong_success_probability.
Qed.

Lemma lossy_ping_retry_success_probability fuel :
  put empty_net >> success_of (denote _ h _ (lossy_ping (retry_round fuel))) =
  put empty_net >> bcoin (p_exchanges p%:num.~%:i01 fuel).
Proof.
rewrite success_ofE -bindA denote_lossy_pings bindA -success_ofE.
by rewrite -ping_pongs_successE ping_pong_retry_success_probability.
Qed.

Theorem lossy_ping_hoare_and_prob :
  correct_component lossy_ping (no_contract ping_round) lossy_contract
    (fun _ ns => chan_inv ns /\ ping_inv ns) /\
  prob_correct_component (N := N) lossy_ping lossy_contract res
    empty_net (ref_ping_pong p).
Proof.
split; first exact: lossy_ping_correct.
by move=> _ [|fuel]; [exact: denote_lossy_ping | exact: denote_lossy_pings].
Qed.

End shared_link.
End SharedLink.
