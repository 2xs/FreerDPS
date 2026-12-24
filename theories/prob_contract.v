From mathcomp Require Import boot boolp functions ssrnum ssralg.
From mathcomp Require Import interval_inference reals.
From infotheo Require Import realType_ext.
From monae Require Import preamble hierarchy proba_lib state_lib.
From FreerDPS Require Import hoare.
From FreerDPS Require Import init monae_extra effect freer free_choice contract
  component.
From FreerDPS Require Import prob_state.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope proba_monad_scope.
Local Open Scope monae_scope.

(******************************************************************************)
(* Probabilistic contracts.                                                   *)
(*                                                                            *)
(* TODO                                                                       *)
(*                                                                            *)
(*       compliant c psem == TODO                                             *)
(*   prob_contract R Fx S == TODO                                             *)
(*     prob_of_contract c == TODO                                             *)
(*                 c !~ p == TODO                                             *)
(* prob_correct_component == TODO                                             *)
(*       flip_compliant c == TODO                                             *)
(*           always s m Q == TODO                                             *)
(*             prob_sound == TODO                                             *)
(******************************************************************************)

(* [psem] respects the Hoare spec of every non-flip command. *)
Definition compliant {R : realType} {Fx : effect} `{HF : @FlipEff R -< Fx}
    {S : UU0} (c : contract Fx S) (psem : S -> forall X, Fx X -> X) :=
  forall s X (cmd : Fx X), prj (F := @FlipEff R) cmd = None ->
    pre (hoare_of_contract c cmd) s ->
    post (hoare_of_contract c cmd) s (psem s X cmd)
      (state_update c s cmd (psem s X cmd)).

Definition flip_compliant {R : realType} {Fx : effect}
    `{HF : @FlipEff R -< Fx} {S : UU0} (c : contract Fx S) :=
  forall s X (cmd : Fx X) (f : @FlipEff R X) (x : X),
    prj (F := @FlipEff R) cmd = Some f -> @flip_promise R S s X f x ->
    promise c s cmd x /\ state_update c s cmd x = s.

Record prob_contract (R : realType) (Fx : effect) `{@FlipEff R -< Fx}
    (S : UU0) := make_prob_contract {
  hoare_side :> contract Fx S ;
  psem : S -> forall X, Fx X -> X ;
  psem_compliant : compliant (R := R) hoare_side psem ;
  coin_compliant : flip_compliant (R := R) hoare_side }.

Arguments prob_contract R Fx {_} S.
Arguments make_prob_contract {R Fx _ S} [hoare_side psem] psem_compliant
  coin_compliant.
Arguments psem {R Fx _ S} p s [X] _.
Arguments psem_compliant {R Fx _ S} p s [X].
Arguments coin_compliant {R Fx _ S} p [s X cmd f x].

Section prob_of_contract.
Context {R : realType} {Fx : effect} `{HF : @FlipEff R -< Fx} {S : UU0}.
Context {N : probSemanticsMonad R S}.
Variable c : prob_contract R Fx S.

Definition store_op X (cmd : Fx X) : N X :=
  get >>= fun s =>
    let t := psem c s cmd in put (state_update c s cmd t) >> Ret t.

Definition prob_of_contract : Fx ~~> N :=
  fun X cmd => match prj (F := @FlipEff R) cmd with
  | Some f => match f in FlipEff Y return N Y with
              | flipe q => bcoin q
              end
  | None => store_op cmd
  end.

Lemma prob_of_contract_flip q : prob_of_contract (inj (flipe q)) = bcoin q.
Proof. by rewrite /prob_of_contract injK_Some. Qed.

Lemma prob_of_contract_store X (cmd : Fx X) :
  prj (F := @FlipEff R) cmd = None -> prob_of_contract cmd = store_op cmd.
Proof. by rewrite /prob_of_contract=> ->. Qed.

Lemma prob_of_contract_unit (cmd : Fx unit) :
  prj (F := @FlipEff R) cmd = None ->
  prob_of_contract cmd =
  get >>= fun s => put (state_update c s cmd tt) >> Ret tt.
Proof.
move/prob_of_contract_store=> ->; rewrite /store_op; bind_ext=> s.
by case: (psem c s cmd).
Qed.

(* A non-flip command, always allowed, whose promise fixes its result to
   [f s]. *)
Lemma prob_of_contract_promise X (cmd : Fx X) (f : S -> X) :
  prj (F := @FlipEff R) cmd = None ->
  (forall s, requirement c s cmd) ->
  (forall s r, promise c s cmd r -> r = f s) ->
  prob_of_contract cmd =
  get >>= fun s => put (state_update c s cmd (f s)) >> Ret (f s).
Proof.
move=> flip0 req promise_f; rewrite prob_of_contract_store // /store_op.
bind_ext=> s.
by case: (psem_compliant c s cmd flip0 (req s))=> _ /promise_f ->.
Qed.

End prob_of_contract.

Section freer_to_prob.
Context {R : realType} {Fx : effect} `{HF : @FlipEff R -< Fx} {S : UU0}.
Context {M : freerMonad Fx} {N : probSemanticsMonad R S}.
Variable c : prob_contract R Fx S.

Definition freer_to_prob : M ~~> N := denote N (prob_of_contract c).

Lemma freer_to_prob_retE A (a : A) : freer_to_prob (Ret a) = Ret a.
Proof. exact: denote_ret. Qed.

Lemma freer_to_prob_bindE A B (p : M A) (f : A -> M B) :
  freer_to_prob (p >>= f) = freer_to_prob p >>= fun x => freer_to_prob (f x).
Proof. exact: denote_bind. Qed.

Lemma to_prob_triggerE A (cmd : Fx A) :
  freer_to_prob (trigger A cmd) = prob_of_contract c cmd.
Proof. exact: denote_trigger. Qed.

Lemma freer_to_prob_retry_until A (stop : pred A) (run : M A) fuel :
  freer_to_prob (retry_until stop run fuel) =
  retry_until stop (freer_to_prob run) fuel.
Proof. exact: denote_retry_until. Qed.

End freer_to_prob.
Arguments freer_to_prob {R Fx _ S M N} c {U} : rename, simpl never.

Notation "c !~ p" := (freer_to_prob c p) (at level 60, no associativity).

(** A client program run on top of a component, seen through the
    probabilistic contract, is the client denoted with the component's
    probabilistic view. *)
Lemma freer_to_prob_component {R : realType} {Fin Fx : effect}
    `{HF : @FlipEff R -< Fx} {S : UU0} {MI : freerMonad Fin}
    {M : freerMonad Fx} {N : probSemanticsMonad R S} (c : prob_contract R Fx S)
    (compo : Fin ~~> M) (A : UU0) (p : MI A) :
  (c !~ denote M compo A p : N A) = denote N (fun X cmd => c !~ compo X cmd) A p.
Proof. exact: denote_fusion. Qed.

(** ** Vertical Composition *)

Section prob_implements.
Context {R : realType} {Fin Fx : effect} `{HF : @FlipEff R -< Fx}.
Context {S : UU0} {M : freerMonad Fx} {N : probSemanticsMonad R S}.

(** [compo], seen through [c], is the handler [spec]. *)
Definition prob_implements (compo : component (M := M) Fin Fx)
    (c : prob_contract R Fx S) (spec : Fin ~~> N) :=
  forall T (cmd : Fin T), c !~ compo T cmd = spec T cmd.

(** A client program run on such a component is the client denoted with
    [spec]. *)
Lemma prob_implements_client (compo : component (M := M) Fin Fx)
    (c : prob_contract R Fx S) (spec : Fin ~~> N) {MI : freerMonad Fin}
    (A : UU0) (p : MI A) :
  prob_implements compo c spec -> c !~ denote M compo A p = denote N spec A p.
Proof.
move=> ok; rewrite freer_to_prob_component; congr (denote N _ A p).
by apply: functional_extensionality_dep=> X; apply: funext=> cmd; exact: ok.
Qed.

End prob_implements.

(** Stacking [compo1] on [compo2]: [compo2] implements [spec2] through [c],
    and [compo1], denoted with [spec2], is [spec1]. *)
Lemma prob_implements_vcomp {R : realType} {Fin Fmid Fx : effect}
    `{HF : @FlipEff R -< Fx} {S : UU0} {MM : freerMonad Fmid}
    {M : freerMonad Fx} {N : probSemanticsMonad R S}
    (compo1 : component (M := MM) Fin Fmid)
    (compo2 : component (M := M) Fmid Fx) (c : prob_contract R Fx S)
    (spec1 : Fin ~~> N) (spec2 : Fmid ~~> N) :
  (forall T (cmd : Fin T), denote N spec2 T (compo1 T cmd) = spec1 T cmd) ->
  prob_implements compo2 c spec2 ->
  prob_implements (M := M) (fun X cmd => denote M compo2 X (compo1 X cmd))
    c spec1.
Proof. by move=> ok1 ok2 T cmd; rewrite -ok1; exact: prob_implements_client. Qed.

(** ** Horizontal Composition *)

(** Two components implementing [spec1] and [spec2] through the same [c]:
    their sum implements the sum of the specs. *)
Lemma prob_implements_hcomp {R : realType} {F G Fx : effect}
    `{HF : @FlipEff R -< Fx} {S : UU0} {M : freerMonad Fx}
    {N : probSemanticsMonad R S}
    (compo1 : component (M := M) F Fx) (compo2 : component (M := M) G Fx)
    (c : prob_contract R Fx S) (spec1 : F ~~> N) (spec2 : G ~~> N) :
  prob_implements compo1 c spec1 -> prob_implements compo2 c spec2 ->
  prob_implements (M := M) (hcomp compo1 compo2) c (hcomp spec1 spec2).
Proof. by move=> ok1 ok2 T [cmd|cmd]; [exact: ok1 | exact: ok2]. Qed.

(** ** Frame Rule *)

(** [c] on [Fx] and [cF] on [F] run each command of [F] the same way.  Then
    [c] reads a program that only uses [F] as [cF] does. *)
Section prob_frame.
Context {R : realType} {Fx F : effect} `{HFx : @FlipEff R -< Fx}.
Context `{HF : @FlipEff R -< F} `{HP : F -< Fx}.
Context {S : UU0} {M : freerMonad Fx} {MF : freerMonad F}.
Context {N : probSemanticsMonad R S}.
Context (c : prob_contract R Fx S) (cF : prob_contract R F S).
Hypothesis agree : forall X (cmd : F X),
  prob_of_contract (N := N) c (inj cmd) = prob_of_contract cF cmd.

Lemma freer_to_prob_lift (A : UU0) (m : MF A) :
  (c !~ denote M (fun X (cmd : F X) => ptrigger cmd) A m : N A) = cF !~ m.
Proof.
rewrite freer_to_prob_component; congr (denote N _ A m).
apply: functional_extensionality_dep=> X; apply: funext=> cmd.
by rewrite /ptrigger to_prob_triggerE agree.
Qed.

Lemma freer_to_prob_only (A : UU0) (m : M A)
    (syn : providesOnlyF (F := F) m) :
  (c !~ m : N A) = cF !~ (freerSem (sval syn) : MF A).
Proof.
case: syn=> syntax syn_m; rewrite /= -syn_m {syn_m m} /freer_to_prob.
elim: syntax=> [X x | X Y prefix IHprefix suffix IHsuffix | X cmd] /=.
- by rewrite !denote_ret.
- rewrite !denote_bind IHprefix; congr (_ >>= _).
  by apply: funext=> x; rewrite !compE IHsuffix.
- by rewrite /ptrigger !denote_trigger agree.
Qed.

End prob_frame.

Section prob_correct_component.
Context {R : realType} {Fin Fx : effect} `{HF : @FlipEff R -< Fx}.
Context {S : UU0} {M : freerMonad Fx} {N : probSemanticsMonad R S}.

Definition prob_correct_component (compo : component (M := M) Fin Fx)
    (c : prob_contract R Fx S) (s0 : S)
    (event : forall T, Fin T -> pred T) (pr : forall T, Fin T -> {prob R}) :=
  forall T (cmd : Fin T),
    put s0 >> ((c !~ compo T cmd : N T) >>= fun t => Ret (event T cmd t)) =
    put s0 >> bcoin (pr T cmd).

End prob_correct_component.

Section prob_sound.
Context {R : realType} {Fx : effect} `{HF : @FlipEff R -< Fx} {S : UU0}.
Context {M : freerMonad Fx} {N : probSemanticsMonad R S}.
Import Num.Theory.
Local Open Scope ring_scope.

Local Definition test (A : UU0) (Q : A -> S -> Prop) (a : A) :
    N (A * bool)%type :=
  get >>= fun s => Ret (a, `[< Q a s >]).

Local Definition pass (A : UU0) (a : A) : N (A * bool)%type :=
  get >>= fun=> Ret (a, true).

(* Started in [s], [m] satisfies [Q] with probability 1. *)
Definition always (A : UU0) (s : S) (m : N A) (Q : A -> S -> Prop) :=
  put s >> (m >>= test Q) = put s >> (m >>= @pass A).

(* [h] respects [c]: every allowed command returns, with probability 1, a
   result and a state allowed by the Hoare spec of the command.  This is the
   prob counterpart of FreeSpec's [compliant_semantics]. *)
Definition prob_compliant (c : contract Fx S) (h : Fx ~~> N) :=
  forall s X (cmd : Fx X), pre (hoare_of_contract c cmd) s ->
    always s (h X cmd) (post (hoare_of_contract c cmd) s).

Let always_ret (A : UU0) s (a : A) (Q : A -> S -> Prop) :
  Q a s -> always s (Ret a) Q.
Proof.
by move=> Qas; rewrite /always !bindretf /test /pass -!bindA !putgetput asboolT.
Qed.

(* Under [always s m Q], the continuation can take [Q] for granted. *)
Let always_tag (A B : UU0) s (m : N A) Q (F : A -> S -> bool -> N B) :
  always s m Q ->
  put s >> (m >>= fun a => get >>= fun s' => F a s' `[< Q a s' >]) =
  put s >> (m >>= fun a => get >>= fun s' => F a s' true).
Proof.
move=> mQ; pose G (x : A * bool) := get >>= fun s' => F x.1 s' x.2.
have getE a (b : S -> bool) :
    get >>= (fun s' => F a s' (b s')) = (get >>= fun s1 => Ret (a, b s1)) >>= G.
  rewrite bindA; under [RHS]eq_bind do rewrite bindretf.
  by rewrite (@getget S N _ (fun s1 s2 => F a s2 (b s1))).
rewrite (funext (fun a => getE a _)) (funext (fun a => getE a (fun=> true))).
by rewrite -!bindA; congr (_ >>= _); rewrite !bindA.
Qed.

Let always_bind (A B : UU0) s (m : N A) (f : A -> N B) Q
    (Q' : B -> S -> Prop) :
  always s m Q -> (forall a s', Q a s' -> always s' (f a) Q') ->
  always s (m >>= f) Q'.
Proof.
move=> mQ fQ'.
pose F a s' (b : bool) := put s' >> (f a >>= if b then @pass B else test Q').
have testE a : f a >>= test Q' = get >>= fun s' => F a s' `[< Q a s' >].
  rewrite -[LHS]get_put_bind; bind_ext=> s'; rewrite /F.
  by case: (asboolP (Q a s'))=> [Qas|//]; exact: fQ'.
have passE a : f a >>= @pass B = get >>= fun s' => F a s' true.
  by rewrite -[LHS]get_put_bind.
rewrite /always !bindA (funext testE) (funext passE).
exact: (always_tag F mQ).
Qed.

Let always_wk (A : UU0) s (m : N A) (Q Q' : A -> S -> Prop) :
  (forall a s', Q a s' -> Q' a s') -> always s m Q -> always s m Q'.
Proof.
move=> QQ' mQ; rewrite -[m]bindmret.
by apply: always_bind mQ _ => a s' /QQ' Q'as; exact: always_ret.
Qed.

Let always_choice (A : UU0) s q (m1 m2 : N A) Q :
  (q != 0%:i01 -> always s m1 Q) -> (q != 1%:i01 -> always s m2 Q) ->
  always s (m1 <| q |> m2) Q.
Proof.
move=> m1Q m2Q; have [q0|q_neq0] := eqVneq q 0%:i01.
  by rewrite q0 choice0; apply: m2Q; rewrite q0; apply/prob_lt1; exact: ltr01.
have [q1|q_neq1] := eqVneq q 1%:i01; first by rewrite q1 choice1; exact: m1Q.
rewrite /always !choice_bindDl !put_choice.
by congr (_ <| _ |> _); [exact: m1Q | exact: m2Q].
Qed.

(* Hoare -> prob, for any compliant prob semantics [h]. *)
Section prob_sound_handler.
Variables (c : contract Fx S) (h : Fx ~~> N).
Hypothesis h_ok : prob_compliant c h.

Let always_post (A : UU0) (p : M A) s :
  pre (c |~ p) s -> always s (denote N h A p) (post (c |~ p) s).
Proof.
move: s; rewrite /freer_to_hoare.
elim/denote_ind2: _.
- by move=> B x s _; apply: always_ret.
- move=> B C h1 h2 k1 k2 IHh IHk s [pre1 pre2].
  apply: always_bind (IHh s pre1) _ => b s1 h_post.
  apply: always_wk (IHk b s1 (pre2 b s1 h_post)) => x s2 k_post.
  by exists b, s1.
- by move=> X cmd s; exact: h_ok.
Qed.

(* What the Hoare post implies holds with probability 1 on the prob side. *)
Theorem prob_sound_handler (A : UU0) (p : M A) s (Q : A -> S -> Prop) :
  pre (c |~ p) s -> (forall a s', post (c |~ p) s a s' -> Q a s') ->
  always s (denote N h A p) Q.
Proof. by move=> pre_p post_Q; exact: always_wk post_Q (always_post pre_p). Qed.

End prob_sound_handler.

Variable c : prob_contract R Fx S.

Let put_store_op (A B : UU0) (cmd : Fx A) s (f : A -> N B) :
  put s >> (store_op c cmd >>= f) =
  put (state_update c s cmd (psem c s cmd)) >> (Ret (psem c s cmd) >>= f).
Proof.
by rewrite /store_op bindA -bindA putgetput bindA bindretf -bindA putput.
Qed.

Lemma prob_of_contract_compliant : prob_compliant c (prob_of_contract c).
Proof.
move=> s A cmd req.
case prj_cmd : (HF.(may_prov).(prj) cmd)=> [f|]; last first.
  rewrite prob_of_contract_store // /always !put_store_op.
  by apply: always_ret; exact: psem_compliant.
have branch x : @flip_promise R S s A f x ->
    post (hoare_of_contract c cmd) s x s.
  by move=> /(coin_compliant c prj_cmd) [x_ok x_upd]; split.
rewrite /prob_of_contract prj_cmd.
case: f cmd prj_cmd req branch=> q cmd _ _ branch; rewrite /bcoin.
by apply: always_choice=> q_neq; apply: always_ret; apply: branch=> /=;
  rewrite implybT (negbTE q_neq).
Qed.

Theorem prob_sound (A : UU0) (p : M A) s (Q : A -> S -> Prop) :
  pre (c |~ p) s -> (forall a s', post (c |~ p) s a s' -> Q a s') ->
  always s (c !~ p : N A) Q.
Proof. exact/prob_sound_handler/prob_of_contract_compliant. Qed.

(* Prob -> Hoare.

   [always] is an equation between programs, and the laws alone cannot give
   a fact back from such an equation: in the one-point model, where all
   programs are equal, [always] holds even for [False].  The converse uses
   the two non-equational properties of [probSemanticsMonad] (see
   prob_state.v): [put_ret_inj] at the last step, and [choice_converse] at
   each coin flip.

   Reading: S.-C. Mu, "Equational reasoning for non-determinism monad: the
   case of Spark aggregation", TR-IIS-19-002, 2019, arXiv:2101.09408 (the
   hypotheses of monae's [example_spark.v]). *)

(* [t] only returns pairs tagged [true]. *)
Definition tagged_true (A : UU0) (t : N (A * bool)%type) :=
  t >>= (fun x => Ret (x.1, true)) = t.

(* [c] is exact: off flips, the promise allows at most one result; on a
   flip, it only allows results the coin can produce.  [prob_complete] needs
   it; a contract using it proves it. *)
Definition exact_contract :=
  (forall s X (cmd : Fx X) (x y : X), prj (F := @FlipEff R) cmd = None ->
     pre (hoare_of_contract c cmd) s ->
     promise c s cmd x -> promise c s cmd y -> x = y) /\
  (forall s X (cmd : Fx X) (f : @FlipEff R X) (x : X),
     prj (F := @FlipEff R) cmd = Some f -> promise c s cmd x ->
     @flip_promise R S s X f x).

Section prob_complete.
Hypothesis ex : exact_contract.

Let always_retP (A : UU0) s (a : A) (Q : A -> S -> Prop) :
  always s (Ret a) Q -> Q a s.
Proof.
rewrite /always !bindretf /test /pass -!bindA !putgetput.
by move=> H; move: (put_ret_inj _ _ _ _ H)=> -[] /asboolP.
Qed.

Let pass_mark (A : UU0) s (m : N A) Q :
  put s >> (m >>= @pass A) =
  (put s >> (m >>= test Q)) >>= fun x => Ret (x.1, true).
Proof.
rewrite bindA; bind_ext=> _; rewrite bindA; bind_ext=> a.
by rewrite /test /pass bindA; bind_ext=> s'; rewrite bindretf.
Qed.

Let always_tagged (A : UU0) s (m : N A) Q :
  always s m Q <-> tagged_true (put s >> (m >>= test Q)).
Proof. by rewrite /always /tagged_true (@pass_mark _ s m Q); split=> /esym. Qed.

Let always_choiceL (A : UU0) s q (m1 m2 : N A) Q : q != 0%:i01 ->
  always s (m1 <| q |> m2) Q -> always s m1 Q.
Proof.
move=> q0 /always_tagged; rewrite /tagged_true choice_bindDl put_choice=> mix.
pose g (x : A * bool) := (x.1, true).
have gg : g \o g = g by [].
apply/always_tagged; rewrite /tagged_true.
exact: (choice_converse _ _ _ _ _ gg q0 mix).
Qed.

Let always_choiceR (A : UU0) s q (m1 m2 : N A) Q : q != 1%:i01 ->
  always s (m1 <| q |> m2) Q -> always s m2 Q.
Proof.
move=> q1; rewrite choiceC; apply: always_choiceL.
by apply/prob_gt0; rewrite /= onemE subr_gt0; exact/prob_lt1.
Qed.

Let always_cont (A : UU0) (p : M A) s (B : UU0) (f : A -> N B) Q :
  pre (c |~ p) s -> always s ((c !~ p : N A) >>= f) Q ->
  forall a s', post (c |~ p) s a s' -> always s' (f a) Q.
Proof.
move: s B f Q; rewrite /freer_to_prob /freer_to_hoare.
elim/denote_ind2: _.
- by move=> X x s B f Q _; rewrite bindretf=> fQ a s' [<- <-].
- move=> X Y h1 m1 k1 g IH1 IH2 s B f Q [pre1 pre2].
  rewrite bindA=> fQ a s2 [y [s1 [post1 post2]]].
  exact: IH2 (pre2 y s1 post1) (IH1 _ _ _ _ pre1 fQ y s1 post1) a s2 post2.
- move=> X cmd s B f Q req fQ a s1 [s1E prom].
  move: fQ; case prj_cmd : (HF.(may_prov).(prj) cmd)=> [g|]; last first.
    have [_ prom_psem] := psem_compliant c s cmd prj_cmd req.
    have aE := proj1 ex _ _ _ _ _ prj_cmd req prom prom_psem.
    rewrite prob_of_contract_store // /always !(bindA (store_op c cmd)).
    by rewrite !put_store_op !bindretf s1E aE.
  have fp := proj2 ex _ _ _ _ _ prj_cmd prom.
  have [_ upd] := coin_compliant c prj_cmd fp.
  have -> : s1 = s by rewrite s1E; exact: upd.
  clear s1E upd prom req; rewrite /prob_of_contract prj_cmd.
  case: g cmd prj_cmd f a fp=> q cmd _ f a fp /=.
  rewrite /bcoin choice_bindDl !bindretf.
  case: a fp=> -[]; rewrite ?implybT ?implybF=> q1 q0.
    exact: always_choiceL.
  exact: always_choiceR.
Qed.

(* What holds with probability 1 on the prob side holds in every Hoare
   post. *)
Theorem prob_complete (A : UU0) (p : M A) s (Q : A -> S -> Prop) :
  pre (c |~ p) s -> always s (c !~ p : N A) Q ->
  forall a s', post (c |~ p) s a s' -> Q a s'.
Proof.
move=> pre_p pQ a s' post_p.
have := @always_cont A p s A Ret Q pre_p; rewrite bindmret.
by move/(_ pQ a s' post_p); exact: always_retP.
Qed.

(* [compo] works: from a state [s0] related to [sin], the Hoare spec holds
   in proba (with probability 1, the promise of [cin] holds and the states
   stay related), and the proba spec holds in Hoare (an event of probability
   1 holds in every Hoare post). *)
Definition component_works (Fin : effect) (Sin : UU0)
    (compo : component (M := M) Fin Fx) (cin : contract Fin Sin)
    (rel : Sin -> S -> Prop) (s0 : S)
    (event : forall T, Fin T -> pred T) (pr : forall T, Fin T -> {prob R}) :=
  forall sin T (cmd : Fin T), rel sin s0 -> requirement cin sin cmd ->
  always s0 (c !~ compo T cmd : N T) (fun t s' =>
    promise cin sin cmd t /\ rel (state_update cin sin cmd t) s') /\
  (pr T cmd = 1%:i01 ->
    forall t s', post (c |~ compo T cmd) s0 t s' -> event T cmd t).

(* A component verified both ways works. *)
Theorem correct_component_works (Fin : effect) (Sin : UU0)
    (compo : component (M := M) Fin Fx) (cin : contract Fin Sin)
    (rel : Sin -> S -> Prop) (s0 : S)
    (event : forall T, Fin T -> pred T) (pr : forall T, Fin T -> {prob R}) :
  correct_component compo cin c rel ->
  prob_correct_component (N := N) compo c s0 event pr ->
  component_works compo cin rel s0 event pr.
Proof.
move=> hoare_ok prob_ok sin T cmd rel0 req.
have [pre_ok post_ok] := hoare_ok sin s0 rel0 T cmd req.
split; first by apply: prob_sound pre_ok _ => t s'; exact: post_ok.
move=> pr1 t s' post_t.
apply: (always_retP (s := s') (Q := fun (b : bool) _ => b)).
suff hm : always s0 ((c !~ compo T cmd : N T) >>= fun t =>
    Ret (event T cmd t)) (fun b _ => b).
  exact (always_cont pre_ok hm post_t).
have := prob_ok T cmd; rewrite pr1 /bcoin choice1 /always -!bindA => ->.
by rewrite !bindA !bindretf /test /pass; bind_ext=> s1; rewrite asboolT.
Qed.

End prob_complete.

End prob_sound.
