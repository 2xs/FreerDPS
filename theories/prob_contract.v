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

Definition compliant {R : realType} {Fx : effect} `{HF : @FlipEff R -< Fx}
    {S : UU0} (c : contract Fx S) (psem : S -> forall X, Fx X -> X) :=
  forall s X (cmd : Fx X), prj (F := @FlipEff R) cmd = None ->
    promise c s cmd (psem s X cmd).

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
Context {N : probDrStateMonad R S}.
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

(* A non-flip command whose promise fixes its result to [f s]. *)
Lemma prob_of_contract_promise X (cmd : Fx X) (f : S -> X) :
  prj (F := @FlipEff R) cmd = None ->
  (forall s r, promise c s cmd r -> r = f s) ->
  prob_of_contract cmd =
  get >>= fun s => put (state_update c s cmd (f s)) >> Ret (f s).
Proof.
move=> flip0 promise_f; rewrite prob_of_contract_store // /store_op.
bind_ext=> s.
by have -> := promise_f s _ (psem_compliant c s cmd flip0).
Qed.

End prob_of_contract.

Section freer_to_prob.
Context {R : realType} {Fx : effect} `{HF : @FlipEff R -< Fx} {S : UU0}.
Context {M : freerMonad Fx} {N : probDrStateMonad R S}.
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
    {M : freerMonad Fx} {N : probDrStateMonad R S} (c : prob_contract R Fx S)
    (compo : Fin ~~> M) (A : UU0) (p : MI A) :
  (c !~ denote M compo A p : N A) = denote N (fun X cmd => c !~ compo X cmd) A p.
Proof. exact: denote_fusion. Qed.

(** ** Vertical Composition *)

Section prob_implements.
Context {R : realType} {Fin Fx : effect} `{HF : @FlipEff R -< Fx}.
Context {S : UU0} {M : freerMonad Fx} {N : probDrStateMonad R S}.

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
    {M : freerMonad Fx} {N : probDrStateMonad R S}
    (compo1 : component (M := MM) Fin Fmid)
    (compo2 : component (M := M) Fmid Fx) (c : prob_contract R Fx S)
    (spec1 : Fin ~~> N) (spec2 : Fmid ~~> N) :
  (forall T (cmd : Fin T), denote N spec2 T (compo1 T cmd) = spec1 T cmd) ->
  prob_implements compo2 c spec2 ->
  prob_implements (M := M) (fun X cmd => denote M compo2 X (compo1 X cmd))
    c spec1.
Proof. by move=> ok1 ok2 T cmd; rewrite -ok1; exact: prob_implements_client. Qed.

(** ** Frame Rule *)

(** [c] on [Fx] and [cF] on [F] run each command of [F] the same way.  Then
    [c] reads a program that only uses [F] as [cF] does. *)
Section prob_frame.
Context {R : realType} {Fx F : effect} `{HFx : @FlipEff R -< Fx}.
Context `{HF : @FlipEff R -< F} `{HP : F -< Fx}.
Context {S : UU0} {M : freerMonad Fx} {MF : freerMonad F}.
Context {N : probDrStateMonad R S}.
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
Context {S : UU0} {M : freerMonad Fx} {N : probDrStateMonad R S}.

Definition prob_correct_component (compo : component (M := M) Fin Fx)
    (c : prob_contract R Fx S) (s0 : S)
    (event : forall T, Fin T -> pred T) (pr : forall T, Fin T -> {prob R}) :=
  forall T (cmd : Fin T),
    put s0 >> ((c !~ compo T cmd : N T) >>= fun t => Ret (event T cmd t)) =
    put s0 >> bcoin (pr T cmd).

End prob_correct_component.

Section prob_sound.
Context {R : realType} {Fx : effect} `{HF : @FlipEff R -< Fx} {S : UU0}.
Context {M : freerMonad Fx} {N : probDrStateMonad R S}.
Variable c : prob_contract R Fx S.
Import Num.Theory.
Local Open Scope ring_scope.

Local Definition test (A : UU0) (Q : A -> S -> Prop) (a : A) :
    N (A * bool)%type :=
  get >>= fun s => Ret (a, `[< Q a s >]).

Local Definition pass (A : UU0) (a : A) : N (A * bool)%type :=
  get >>= fun=> Ret (a, true).

Local Definition always (A : UU0) (s : S) (m : N A) (Q : A -> S -> Prop) :=
  put s >> (m >>= test Q) = put s >> (m >>= @pass A).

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
rewrite /always !choice_bindDl !choice_bindDr.
by congr (_ <| _ |> _); [exact: m1Q | exact: m2Q].
Qed.

Let put_store_op (A B : UU0) (cmd : Fx A) s (f : A -> N B) :
  put s >> (store_op c cmd >>= f) =
  put (state_update c s cmd (psem c s cmd)) >> (Ret (psem c s cmd) >>= f).
Proof.
by rewrite /store_op bindA -bindA putgetput bindA bindretf -bindA putput.
Qed.

Let handler_sound (A : UU0) (cmd : Fx A) s :
  always s (prob_of_contract c cmd : N A) (post (hoare_of_contract c cmd) s).
Proof.
case prj_cmd : (HF.(may_prov).(prj) cmd)=> [f|]; last first.
  rewrite prob_of_contract_store // /always !put_store_op.
  by apply: always_ret; split=> //; exact: psem_compliant.
have branch x : @flip_promise R S s A f x ->
    post (hoare_of_contract c cmd) s x s.
  by move=> /(coin_compliant c prj_cmd) [x_ok x_upd]; split.
rewrite /prob_of_contract prj_cmd.
case: f cmd prj_cmd branch=> q cmd _ branch; rewrite /bcoin.
by apply: always_choice=> q_neq; apply: always_ret; apply: branch=> /=;
  rewrite implybT (negbTE q_neq).
Qed.

Let always_post (A : UU0) (p : M A) s :
  always s (c !~ p : N A) (post (c |~ p) s).
Proof.
move: s; rewrite /freer_to_prob /freer_to_hoare.
elim/denote_ind2: _.
- by move=> B x s; apply: always_ret.
- move=> B C h1 h2 k1 k2 IHh IHk s.
  apply: always_bind (IHh s) _ => b s1 h_post.
  by apply: always_wk (IHk b s1) => x s2 k_post; exists b, s1.
- exact: handler_sound.
Qed.

(* What the Hoare post implies holds with probability 1 on the prob side. *)
Theorem prob_sound (A : UU0) (p : M A) s (Q : A -> S -> Prop) :
  (forall a s', post (c |~ p) s a s' -> Q a s') -> always s (c !~ p : N A) Q.
Proof. by move=> post_Q; exact: always_wk post_Q (always_post p s). Qed.

End prob_sound.
