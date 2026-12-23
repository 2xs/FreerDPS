(* This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at https://mozilla.org/MPL/2.0/. *)

(* Copyright (C) 2018–2020 ANSSI *)

From HB Require Import structures.
From mathcomp Require Import boot functions boolp classical_sets.
From monae Require Import hierarchy.
From FreerDPS Require Import mathcomp_extra monae_extra init effect freer
  contract.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** To reason about impure computations, we introduce the “Hoare
    monad,” also called the “specification monad.” An instance of the
    specification monad is a couple of [pre] and [post] conditions,
    such that [pre p T] means the program specified by [p] can be
    executed safely from a state [T], and [post p T x T'] means the
    execution of [p] from [T] may compute a result [x] and bring the
    system to a state [T'].

    We equip this couple of predicate with a [bind] function to
    sequentially compose specifications. *)

Local Open Scope classical_set_scope.

(* model *)
Module Hoare.

Record hoare (T U : Type) : Type := mk_hoare {
  pre : set T ;
  post : T -> U -> set T }.

Arguments mk_hoare {T U} (pre post).
Arguments pre {T U} (_ _).
Arguments post {T U} (_ _ _).

Definition hoare_ret {T U} (x : U) : hoare T U :=
  mk_hoare [set: T] (fun s y s' => (x = y) /\ (s = s')).

Definition hoare_bind {T U V}
    (m : hoare T U) (k : U -> hoare T V) : hoare T V :=
  mk_hoare (fun s => pre m s /\ (forall x, post m s x `<=` pre (k x)))
           (fun s x s2 => exists y s', post m s y s' /\ post (k y) s' x s2).

Lemma hoare_ext {T U : Type} (h1 h2 : hoare T U) :
    (forall s, pre h1 s = pre h2 s) ->
    (forall s x s', post h1 s x s' = post h2 s x s') ->
  h1 = h2.
Proof.
case: h1 h2=> [pre1 post1] [pre2 post2] /= pre_eq post_eq.
by congr mk_hoare; [exact: funext | exact: eq3_fun].
Qed.

Section hm.
Variable T : Type.
Let ret := @hoare_ret T.
Let bind := @hoare_bind T.

Let right_neutral : BindLaws.right_neutral bind ret.
Proof.
move=> A [pr po].
rewrite /bind /ret /hoare_bind /hoare_ret/=; congr mk_hoare.
- by apply/seteqP; split => // s [].
- apply/eq3_fun => s a s''.
  under eq2_exists do rewrite andA.
  by rewrite ex2C ex2_eqr ex_eqr.
Qed.

Let left_neutral : BindLaws.left_neutral bind ret.
Proof.
move=> A B a f; rewrite /bind /ret /hoare_bind /hoare_ret/=.
move fa : (f a) => [pr po].
apply: hoare_ext=> [s | s b s'] /=.
- rewrite andTP; apply/propext; split.
  + by move=> /(_ a s); rewrite fa/=; exact.
  + by move=> prs _ _ [<- <-]; rewrite fa.
- under eq2_exists do rewrite andC andA.
  rewrite ex2C.
  under eq_exists do rewrite ex_andl.
  by rewrite ex_eqr_sym ex_eqr_sym fa.
Qed.

Let assoc : BindLaws.associative bind.
Proof.
move=> A B C m f g; rewrite /bind /ret /hoare_bind /hoare_ret/=.
case: m => prA poA/=; apply: hoare_ext=> [s | s c s'] /=.
- apply/propext; split.
  + move=> [[prAs poApre postpre]].
    split => // a s1 sas1; split=> [|b s2 s'bs2].
      exact: poApre.
    by apply: postpre; exists a, s1.
  + move=> [prAs poApre]; split.
      by split=> // a s1 /poApre[].
    move=> b s1 [x [s2]] [] /poApre [fxs2] /[swap] s2bs1.
    exact.
- under eq2_exists do rewrite -ex_andl.
  rewrite ex3C; apply: eq_exists => a.
  under eq2_exists do rewrite -ex_andl.
  rewrite ex3C; apply: eq_exists => s2.
  rewrite -ex_andr.
  under [in RHS]eq_exists do rewrite -ex_andr.
  by under [in RHS]eq2_exists do rewrite andA.
Qed.

HB.instance Definition _ := isMonad_ret_bind.Build (hoare T)
  left_neutral right_neutral assoc.

End hm.

End Hoare.

HB.export Hoare.

(* State *)

Module hoare_state.
Section hoare_state.
Variable T : UU0.

Definition hoare_get : hoare T T :=
  mk_hoare setT (fun s x s' => x = s /\ s' = s).

Definition hoare_put (s : T) : hoare T unit :=
  mk_hoare setT (fun _ _ s' => s' = s).

Let get_bindE A (f : T -> hoare T A) :
  hoare_get >>= f = mk_hoare (fun s => pre (f s) s) (fun s => post (f s) s).
Proof.
apply: hoare_ext=> [s|s x s'] /=; apply: propext.
  by split=> [[_ pre_f]|pre_f]; [apply: pre_f|split=> // ? ? [-> ->]].
by split=> [[? [? [[-> ->]]]] //|post_f]; exists s, s.
Qed.

(** Binding after put s runs the continuation from s. *)
Let put_bindE s A (f : unit -> hoare T A) :
  hoare_put s >>= f = mk_hoare (fun=> pre (f tt) s) (fun=> post (f tt) s).
Proof.
apply: hoare_ext=> [s0|s0 x s1] /=; apply: propext.
- by split=> [[[]]|] pre_f; [| split=>// -[] ? ->]; exact: pre_f.
- by split=> [[[]] [?] [->] // | post_f]; exists tt, s.
Qed.

Let putput s s' : hoare_put s >> hoare_put s' = hoare_put s'.
Proof. exact: put_bindE. Qed.

Let putget s : hoare_put s >> hoare_get = hoare_put s >> Ret s.
Proof.
rewrite !put_bindE; congr mk_hoare.
by apply: eq3_fun=> a b c; apply: propext; split; case=>-> ->.
Qed.

Let getput : hoare_get >>= hoare_put = skip.
Proof.
rewrite get_bindE; congr mk_hoare.
by apply: eq3_fun=> a [] c; apply: propext; split=>[-> | [_->]].
Qed.

Let getget A (k : T -> T -> hoare T A) :
  hoare_get >>= (fun s => hoare_get >>= k s) =
  hoare_get >>= fun s => k s s.
Proof.
by under eq_bind do rewrite get_bindE; rewrite !get_bindE.
Qed.

#[export]
HB.instance Definition _ :=
  isMonadState.Build T (hoare T) putput putget getput (@getget).

End hoare_state.
End hoare_state.
HB.export hoare_state.

(** ** Nondeterminism *)

Module hoare_nd.
Section hoare_nd.
Variable T : UU0.

(* demonic choice because it makes more sense I think *)
Definition hoare_alt {A} (a b : hoare T A) : hoare T A :=
  mk_hoare (pre a `&` pre b) (fun s x => post a s x `|` post b s x).

(* fail never terminates, if we can't enter its abort *)
Definition hoare_fail {A} : hoare T A :=
  mk_hoare setT (fun _ _ => set0).

Let altA A (a b c : hoare T A) :
  hoare_alt a (hoare_alt b c) = hoare_alt (hoare_alt a b) c.
Proof. by apply: hoare_ext=> * /=; apply: propext; tauto. Qed.

Let altC A (a b : hoare T A) : hoare_alt a b = hoare_alt b a.
Proof. by apply: hoare_ext=> * /=; apply: propext; tauto. Qed.

Let altmm A (a : hoare T A) : hoare_alt a a = a.
Proof. by case: a=> ??; apply: hoare_ext=> * /=; apply: propext; tauto. Qed.

Let altfailm A (a : hoare T A) : hoare_alt hoare_fail a = a.
Proof. by case: a=> ??; apply: hoare_ext=> * /=; apply: propext; tauto. Qed.

Let altmfail A (a : hoare T A) : hoare_alt a hoare_fail = a.
Proof. by rewrite altC altfailm. Qed.

Let bindfailf A B (k : A -> hoare T B) : hoare_fail >>= k = hoare_fail.
Proof.
apply: hoare_ext=> * /=; apply: propext; split=> // [ [] ].
- by split=> // ?? [].
- by move=> ? [?] [].
Qed.

Let alt_bindDl A B (a b : hoare T A) (k : A -> hoare T B) :
  hoare_alt a b >>= k = hoare_alt (a >>= k) (b >>= k).
Proof.
apply: hoare_ext=> * /=; apply: propext.
- split=> [[[pre_a pre_b] sub]|[[pre_a sub_a] [pre_b sub_b]]].
  + by split; split=> // x s1 po; apply: sub; [left|right].
  + by split=> // x s1 [po|po]; [exact: sub_a|exact: sub_b].
- split=> [ [x] [s1] [ [|] ??] | [ [x] [s1] [??] | [x] [s1] [??] ] ].
  + by left; exists x, s1.
  + by right; exists x, s1.
  + by exists x, s1; split=> //; left.
  + by exists x, s1; split=> //; right.
Qed.

#[export]
HB.instance Definition _ := isMonadFail.Build (hoare T) bindfailf.

#[export]
HB.instance Definition _ := isMonadAlt.Build (hoare T) altA alt_bindDl.

#[export]
HB.instance Definition _ := isMonadAltCI.Build (hoare T) altmm altC.

#[export]
HB.instance Definition _ := isMonadNondet.Build (hoare T) altfailm altmfail.

End hoare_nd.
End hoare_nd.
HB.export hoare_nd.

(** ** Invariant Preservation *)

Definition preserves_invariant {S A}
    (invariant : set S) (h : hoare S A) :=
  forall state result state',
    pre h state ->
    post h state result state' ->
    invariant state ->
    invariant state'.

Lemma preserves_invariant_ret {S A}
    (invariant : set S) (result : A) :
  preserves_invariant invariant (@ret (hoare S) A result).
Proof. by move=>???? [_ <-]. Qed.

Lemma preserves_invariant_bind {S A B} (invariant : set S)
    (h : hoare S A) (k : A -> hoare S B) :
  preserves_invariant invariant h ->
  (forall result, preserves_invariant invariant (k result)) ->
  preserves_invariant invariant (h >>= k).
Proof.
move=> h_preserves k_preserves ??? [h_pre k_pre] [? [? [h_post k_post]]] Hsafe.
apply: k_preserves.
- exact/k_pre/h_post.
- exact: k_post.
by move: h_pre h_post Hsafe; exact: h_preserves.
Qed.

Lemma denote_preserves_invariant {Fx : effect} {M : freerMonad Fx}
  {S : UU0} (invariant : set S) (handler : Fx ~~> hoare S) (A : UU0) (p : M A) :
  (forall (X : Type) (cmd : Fx X),
    preserves_invariant invariant (handler _ cmd)) ->
  preserves_invariant invariant
    (denote (hoare S) handler A p).
Proof.
move=> handler_inv.
elim/denote_ind: _.
- by move=> X x; exact: preserves_invariant_ret.
- by move=> X Y h k; exact: preserves_invariant_bind.
- exact: handler_inv.
Qed.

Section hoare_of_contract.
Context {Fx F : effect} `{F -<? Fx} (S : Type) (c : contract F S).

Local Open Scope classical_set_scope.

Definition hoare_of_contract : Fx ~~> hoare S :=
  fun U cmd => mk_hoare
    (gen_requirement c ^~ cmd)
    (fun s (x : U) s' => s' = gen_state_update c s cmd x /\
                         gen_promise c s cmd x).

Definition freer_to_hoare {M : freerMonad Fx} : M ~~> hoare S :=
  denote _ hoare_of_contract.

End hoare_of_contract.
Arguments hoare_of_contract : simpl never.
Arguments freer_to_hoare {Fx F _ M S} c {U} : rename, simpl never.

(** A Hoare triple can be interpreted from the program `p`
  * through the contract `c`.
  *)
Notation "c |~ p" := (@freer_to_hoare _ _ _ _ c _ _ p)
  (at level 60, no associativity).

Section freer_to_hoare_lemmas.
Context {Fx F : effect} `{F -<? Fx} {M : freerMonad Fx}
 (S : Type) (c : contract F S).

Local Open Scope classical_set_scope.

Lemma pre_ret {U : Type} (u : U) : pre (c |~ (Ret u : M _)) = [set: S].
Proof. by rewrite /freer_to_hoare denote_ret. Qed.

Lemma pre_skip : pre (c |~ (skip : M _)) = [set: S].
Proof. by rewrite pre_ret. Qed.

Lemma post_ret {U : Type} (u v : U) (s s' : S) :
  post (c |~ (Ret u : M _)) s v s' <-> u = v /\ s = s'.
Proof. by rewrite /freer_to_hoare denote_ret. Qed.

Lemma post_skip (s s' : S) (x : unit) :
  post (c |~ (skip : M _)) s x s' <-> s = s'.
Proof.
by rewrite /freer_to_hoare/= post_ret; split=> [[]//|<-]; case: x.
Qed.

End freer_to_hoare_lemmas.

Section GenericToHoareSection.
Context {Fx F : effect} `{F -<? Fx} {M : freerMonad Fx}
    (S : Type) (c : contract F S).

Lemma to_hoare_triggerE (a : Type) (cmd : Fx a) :
  (c |~ (trigger a cmd : M _)) = hoare_of_contract c cmd.
Proof. exact: denote_trigger. Qed.

Lemma freer_to_hoare_bindE {a b : Type} (p : M a) (f : a -> M b) :
  c |~ (p >>= f) = (c |~ p) >>= fun x => (c |~ (f x)).
Proof. exact: denote_bind. Qed.

Section BindFacts.
Context {A B : Type} (p : M A) (f : A -> M B).

Lemma pre_bindmskip : pre (c |~ p >> skip) = pre (c |~ p).
Proof.
apply/funext => s; rewrite freer_to_hoare_bindE.
apply/propext; split=> [[]//|cps/=]; split => //.
by rewrite pre_skip.
Qed.

Lemma post_bindmskip s s' u (x : unit) :
  post (c |~ p) s u s' -> post (c |~ p >> skip) s x s'.
Proof.
move=> tut'; rewrite freer_to_hoare_bindE/=.
by exists u, s'; split => //; rewrite post_skip.
Qed.

End BindFacts.

Section WhenFacts.
Context {U : Type} (p : M U).

Lemma pre_to_hoare_whenP b (s : S) :
  pre (c |~ when b p) s <-> if b then pre (c |~ p) s else True.
Proof. by case: b => /=; [rewrite pre_bindmskip|rewrite pre_skip]. Qed.

Lemma post_to_hoare_whenP b (s : S) (x : unit) (s' : S) :
  post (c |~ when b p) s x s' <->
  if b
  then exists y, post (c |~ p) s y s'
  else s' = s.
Proof.
case: x.
case: b => /=; last by rewrite post_skip; split => /esym.
split.
  rewrite freer_to_hoare_bindE/= => -[u' [t2 [H1 H2]]].
  exists u'.
  by move: H2; rewrite post_skip => <-.
move=> [u tut'].
rewrite freer_to_hoare_bindE/=.
exists u, s'; split => //.
by rewrite post_skip.
Qed.

End WhenFacts.

Section RetryFacts.
Context {A : UU0} (stop : pred A) (run : M A).

Lemma pre_retry_until (P : S -> Prop) :
  (forall s, P s -> pre (c |~ run) s) ->
  (forall s a s', P s -> post (c |~ run) s a s' -> P s') ->
  forall fuel s, P s -> pre (c |~ retry_until stop run fuel) s.
Proof.
move=> run_pre run_post; elim=> [|fuel IH] s s_ok /=; first exact: run_pre.
rewrite freer_to_hoare_bindE; split; first exact: run_pre.
move=> a1 s1 /run_post=> /(_ s_ok).
by case: (stop a1); [rewrite pre_ret | exact: IH].
Qed.

Lemma post_retry_until (P : S -> Prop) :
  (forall s a s', P s -> post (c |~ run) s a s' -> P s') ->
  forall fuel s a s', P s ->
    post (c |~ retry_until stop run fuel) s a s' -> P s'.
Proof.
move=> run_post; elim=> [|fuel IH] s a s' s_ok /=; first exact: run_post.
rewrite freer_to_hoare_bindE; case=> a1 [s1] [/run_post] => /( _ s_ok) ?.
by case: (stop a1); [rewrite post_ret=> -[_ <-] | exact: IH].
Qed.
End RetryFacts.

End GenericToHoareSection.

Lemma freer_to_hoare_component {Fin Fx F : effect} `{F -<? Fx}
    {MI : freerMonad Fin} {M : freerMonad Fx} {S : Type} (c : contract F S)
    (compo : Fin ~~> M) (A : UU0) (p : MI A) :
  (c |~ denote M compo A p) = denote _ (fun X cmd => c |~ compo X cmd) A p.
Proof. exact: denote_fusion. Qed.

Lemma to_hoare_preserves_invariant {Fx F : effect} `{F -<? Fx}
  {M : freerMonad Fx} {S : Type}
  (invariant : set S) (c : contract F S)
  (handler_preserves : forall (A : UU0) (cmd : Fx A),
    preserves_invariant invariant (hoare_of_contract c cmd)) (A : UU0) (p : M A) :
  preserves_invariant invariant (c |~ p).
Proof. exact: denote_preserves_invariant. Qed.

(** ** Trigger Views *)

Section contract_trigger_helpers.
Context {Fx F : effect} `{F -< Fx} {M : freerMonad Fx}
    (S : Type) (c : contract F S) {A : Type}.

Lemma pre_to_hoare_triggerP (cmd : F A) (s : S) :
  pre (c |~ (ptrigger cmd : M _)) s <->
  requirement c s cmd.
Proof. by rewrite to_hoare_triggerE /= provided_callerP. Qed.

Lemma post_to_hoare_triggerP (cmd : F A) (s : S) (a : A) (s' : S) :
  post (c |~ (ptrigger cmd : M _)) s a s' <->
  s' = state_update c s cmd a /\ promise c s cmd a.
Proof. by rewrite to_hoare_triggerE /= provided_calleeP. Qed.

End contract_trigger_helpers.

(* Frame rule machinery *)
(* TODO: DELETE ME PLEASE*)
Module frame_rule.
Module Export SyntaxFreer.

Inductive fSyntax {F : effect} : Type -> Type :=
| ret : forall A, A -> fSyntax A
| bind : forall B A, fSyntax B -> (B -> fSyntax A) -> fSyntax A
| trigger : forall A, F A -> fSyntax A.

Fixpoint fSem {Fx F : effect} `{F -< Fx} {M : freerMonad Fx} {A}
    (m : @fSyntax F A) : M A :=
  match m with
  | ret A a => Ret a
  | bind A B m f => fSem m >>= (fSem \o f)
  | trigger A cmd => ptrigger cmd
  end.

Abbreviation freerSyntax := fSyntax.
Abbreviation frRet := ret.
Abbreviation frBind := bind.
Abbreviation frTrigger := trigger.
Abbreviation freerSem := fSem.
End SyntaxFreer.

(** A witness records that a program uses only one of the two effects. *)
(* TODO: Delete me please *)
Section split_effects.
Context {Fx F : effect} `{F -< Fx}.
Context {M : freerMonad Fx} {A : UU0}.

Definition providesOnlyF (n : M A) := {m | freerSem (F := F) m = n}.
End split_effects.

(** On a command of the member [i], the shared contract is the contract
    of [i]. *)
Section shared_member.
Context {Fx : effect} {Fs : seq effect} `{sp : Fs -<< Fx} {S : Type}.
Context (cs : contracts S Fs) (i : 'I_(size Fs)).

Lemma shared_injE X (cmd : nth eempty Fs i X) :
  hoare_of_contract (shared cs) (@inj _ _ (sp_prov sp i) _ cmd) =
  hoare_of_contract (cnth cs i) cmd.
Proof.
have dist j : i != j ->
    @prj _ _ (@may_prov _ _ (sp_prov sp j)) _ (@inj _ _ (sp_prov sp i) _ cmd)
    = None.
  by move=> ij; have D := sp_dist sp i j ij; exact: injK_None.
have [Hu Hr Hp] := shared_rec_inj cs _ i _ X cmd (injK_Some cmd) dist.
rewrite /hoare_of_contract /gen_requirement /gen_state_update /gen_promise /=.
by apply: hoare_ext=> [s|s x s'] /=; rewrite ?Hu ?Hr ?Hp.
Qed.

(* solves things like : *)
(* c1 -^- c2 |~ p = c1 |~ p *)
Lemma freer_shared_lift {M : freerMonad Fx}
    {MF : freerMonad (nth eempty Fs i)} {U : UU0} (m : MF U) :
  (shared cs |~
     denote M (fun X cmd => @ptrigger _ _ (sp_prov sp i) _ X cmd) U m) =
  (cnth cs i |~ m).
Proof.
rewrite /freer_to_hoare denote_fusion; congr (denote _ _ U m).
apply: functional_extensionality_dep=> A; apply: boolp.funext=> cmd.
by rewrite denote_trigger shared_injE.
Qed.

End shared_member.

(* TODO: Delete me please *)
Section contract_correspondance.
Context {Fx F G : effect} `{[:: F; G] -<< Fx} {M : freerMonad Fx}
  {T : Type} {U : UU0} (cf : contract F T) (cg : contract G T).

Lemma freer_contract_left (m : M U) :
  providesOnlyF (F:=F) m -> (cf -^- cg |~ m) = (cf |~ m).
Proof.
rewrite /freer_to_hoare.
case=> syntax; elim: syntax m=>
    [X x m <- | X Y prefix IHprefix suffix IHsuffix m <- | X cmd m <-] /=.
- by rewrite !denote_ret.
- rewrite !denote_bind.
  under eq_bind=> x do rewrite !compE (IHsuffix x) //=.
  by rewrite IHprefix.
- rewrite !denote_trigger (shared_injE (cf -^- cg) (i := @Ordinal 2 0 isT)).
  by rewrite /hoare_of_contract /gen_requirement /gen_state_update
    /gen_promise /= !injK_Some.
Qed.

Lemma freer_contract_right (m : M U) :
  providesOnlyF (F:=G) m -> (cf -^- cg |~ m) = (cg |~ m).
Proof.
rewrite /freer_to_hoare.
case=> syntax; elim: syntax m=>
    [X x m <- | X Y prefix IHprefix suffix IHsuffix m <- | X cmd m <-] /=.
- by rewrite !denote_ret.
- rewrite !denote_bind.
  under eq_bind=> x do rewrite !compE (IHsuffix x) //=.
  by rewrite IHprefix.
- rewrite !denote_trigger (shared_injE (cf -^- cg) (i := @Ordinal 2 1 isT)).
  by rewrite /hoare_of_contract /gen_requirement /gen_state_update
    /gen_promise /= !injK_Some.
Qed.

End contract_correspondance.

Section contract_lift.
Context {Fx F G : effect} `{[:: F; G] -<< Fx} {M : freerMonad Fx}
  {T : Type} {U : UU0} (cf : contract F T) (cg : contract G T).

Lemma freer_contract_liftl {MF : freerMonad F} (m : MF U) :
  (cf -^- cg |~ denote M (fun X (cmd : F X) => ptrigger cmd) U m) =
  (cf |~ m).
Proof. exact: (freer_shared_lift (cf -^- cg) (i := @Ordinal 2 0 isT)). Qed.

Lemma freer_contract_liftr {MG : freerMonad G} (m : MG U) :
  (cf -^- cg |~ denote M (fun X (cmd : G X) => ptrigger cmd) U m) =
  (cg |~ m).
Proof. exact: (freer_shared_lift (cf -^- cg) (i := @Ordinal 2 1 isT)). Qed.

End contract_lift.

(* TODO: Delete me please *)
Section syntax_inclusion.
Context {Fx F G : effect} `{F -< G} `{G -< Fx}.
Context {M : freerMonad Fx} {A : Type}.

Lemma providesOnlyFT (m : M A) :
  providesOnlyF (F:=F) m -> providesOnlyF (F:=G) m.
Proof.
case=> syntax <-.
elim: syntax=>
    [X x | X Y prefix [prefix' prefixE] suffix IHsuffix | X cmd].
- by exists (frRet x).
- exists (frBind prefix' (fun x=> sval (IHsuffix x))).
  rewrite /= prefixE.
  congr (_ >>= _).
  apply: boolp.funext=> x.
  exact: svalP (IHsuffix x).
- by exists (frTrigger (inj cmd)).
Qed.
End syntax_inclusion.

Section lift_shared_contract.
Context {Fx Fg F G : effect} `{[:: F; G] -<< Fg} `{Fg -< Fx}.
Context {M : freerMonad Fx} {T : Type} {U : Type}.
Variables (cf : contract F T) (cg : contract G T).

(* allows to go through an effect indirection *)
Lemma freer_contract_prodT (m : M U) :
  ((cf -^- cg : contract Fg T) |~ m) =
  ((cf -^- cg : contract Fx T) |~ m).
Proof.
rewrite /freer_to_hoare; congr (denote _ _ U m).
apply: functional_extensionality_dep=> A.
apply: boolp.funext=> cmd.
rewrite /hoare_of_contract /gen_requirement /gen_state_update /gen_promise /=.
by case: (prj cmd).
Qed.
End lift_shared_contract.

Section shared_invariant.
Context {Fx F E : effect} `{[:: F; E] -<< Fx} {S : Type} (inv : set S).
Context (cf : contract F S) (ce : contract E S).

(** A shared contract preserves an invariant as soon as both parts do. *)
Lemma shared_preserves_invariant :
  (forall X (cmd : F X), preserves_invariant inv (hoare_of_contract cf cmd)) ->
  (forall X (cmd : E X), preserves_invariant inv (hoare_of_contract ce cmd)) ->
  forall X (cmd : Fx X),
    preserves_invariant inv (hoare_of_contract (cf -^- ce) cmd).
Proof.
move=> cf_ok ce_ok X cmd s x s' /=.
rewrite /hoare_of_contract /gen_requirement /gen_state_update /gen_promise /=.
case: (prj (F:=F) cmd)=> [f|].
  by move=> f_req [-> f_prom]; exact: (cf_ok _ f).
case: (prj (F:=E) cmd)=> [e|]; last by move=> _ [->].
by move=> e_req [-> e_prom]; exact: (ce_ok _ e).
Qed.

End shared_invariant.

(** ** Product Contracts *)

(** [hoare_fst h] runs [h] on the first component of the state, and leaves
    the second one unchanged; [hoare_snd h] does the same on the second
    component. *)
Definition hoare_fst {S1 S2 : Type} {A : UU0} (h : hoare S1 A) :
    hoare (S1 * S2) A :=
  mk_hoare (fun s => pre h s.1) (fun s x s' => post h s.1 x s'.1 /\ s'.2 = s.2).

Definition hoare_snd {S1 S2 : Type} {A : UU0} (h : hoare S2 A) :
    hoare (S1 * S2) A :=
  mk_hoare (fun s => pre h s.2) (fun s x s' => post h s.2 x s'.2 /\ s'.1 = s.1).

Section hoare_frame.
Context {S1 S2 : Type}.

Lemma hoare_fst_ret {A : UU0} (x : A) :
  hoare_fst (S2 := S2) (Ret x : hoare S1 A) = Ret x.
Proof.
apply: hoare_ext=> [//|[s1 s2] y [s1' s2']] /=; apply: propext.
by split=> [[[-> ->] ->] | [-> [-> ->]]].
Qed.

Lemma hoare_fst_bind {A B : UU0} (m : hoare S1 A) (f : A -> hoare S1 B) :
  hoare_fst (S2 := S2) (m >>= f) =
  hoare_fst m >>= fun x => hoare_fst (f x).
Proof.
apply: hoare_ext=> [[s1 s2]|[s1 s2] y [s1' s2']] /=; apply: propext.
- split=> -[pre_m post_m]; split=> // x.
    by move=> [t1 t2] /= [/post_m].
  by move=> t1 /(fun run => post_m x (t1, s2) (conj run erefl)).
- split=> [[[x [t1 [run1 run2]]] ->] | [x [[t1 t2] [[run1 ->] [run2 ->]]]]].
    by exists x, (t1, s2).
  by split=> //; exists x, t1.
Qed.

Lemma hoare_snd_ret {A : UU0} (x : A) :
  hoare_snd (S1 := S1) (Ret x : hoare S2 A) = Ret x.
Proof.
apply: hoare_ext=> [//|[s1 s2] y [s1' s2']] /=; apply: propext.
by split=> [[[-> ->] ->] | [-> [-> ->]]].
Qed.

Lemma hoare_snd_bind {A B : UU0} (m : hoare S2 A) (f : A -> hoare S2 B) :
  hoare_snd (S1 := S1) (m >>= f) =
  hoare_snd m >>= fun x => hoare_snd (f x).
Proof.
apply: hoare_ext=> [[s1 s2]|[s1 s2] y [s1' s2']] /=; apply: propext.
- split=> -[pre_m post_m]; split=> // x.
    by move=> [t1 t2] /= [/post_m].
  by move=> t2 /(fun run => post_m x (s1, t2) (conj run erefl)).
- split=> [[[x [t2 [run1 run2]]] ->] | [x [[t1 t2] [[run1 ->] [run2 ->]]]]].
    by exists x, (s1, t2).
  by split=> //; exists x, t2.
Qed.

End hoare_frame.

(** A program respecting [cf] and [ce] separately respects their
    product. *)
Section contractprod_pre.
Context {Fx F E : effect} `{[:: F; E] -<< Fx} {M : freerMonad Fx}.
Context {SF SE : Type} (cf : contract F SF) (ce : contract E SE).

(** The two views side by side, as one monad. *)
Let acto (A : UU0) : UU0 := (hoare SF A * hoare SE A)%type.

Let ret : idfun ~~> acto := fun A x => (Ret x, Ret x).

Let bind A B (m : acto A) (f : A -> acto B) : acto B :=
  (m.1 >>= fun x => (f x).1, m.2 >>= fun x => (f x).2).

Let left_neutral : BindLaws.left_neutral bind ret.
Proof. by move=> A B a f; rewrite /bind /= !bindretf -surjective_pairing. Qed.

Let right_neutral : BindLaws.right_neutral bind ret.
Proof. by move=> A m; rewrite /bind /= !bindmret -surjective_pairing. Qed.

Let assoc : BindLaws.associative bind.
Proof. by move=> A B C m f g; rewrite /bind /= !bindA. Qed.

Let acto_monad : monad := HB.pack_for monad acto
  (isMonad_ret_bind.Build acto left_neutral right_neutral assoc).

Let h : Fx ~~> acto_monad :=
  fun A cmd => (hoare_of_contract cf cmd, hoare_of_contract ce cmd).

Let fstE (A : UU0) (p : M A) : (denote acto_monad h A p).1 = (cf |~ p).
Proof.
rewrite /freer_to_hoare.
have <- := denote_unique _ (hoare_of_contract cf)
  (fun X m => (denote acto_monad h X m).1) => //.
- by move=> X x; rewrite denote_ret.
- by move=> X Y m f; rewrite denote_bind.
- by move=> X cmd; rewrite denote_trigger.
Qed.

Let sndE (A : UU0) (p : M A) : (denote acto_monad h A p).2 = (ce |~ p).
Proof.
rewrite /freer_to_hoare.
have <- := denote_unique _ (hoare_of_contract ce)
  (fun X m => (denote acto_monad h X m).2) => //.
- by move=> X x; rewrite denote_ret.
- by move=> X Y m f; rewrite denote_bind.
- by move=> X cmd; rewrite denote_trigger.
Qed.

Lemma to_hoare_contractprod (A : UU0) (p : M A) sf se :
  pre (cf |~ p) sf -> pre (ce |~ p) se -> pre (cf -*- ce |~ p) (sf, se).
Proof.
rewrite -fstE -sndE => pre_f pre_e.
pose P := fun X (h12 : hoare (SF * SE) X) (hp : acto_monad X) => forall s,
  pre hp.1 s.1 -> pre hp.2 s.2 ->
  pre h12 s /\ forall x s', post h12 s x s' ->
    post hp.1 s.1 x s'.1 /\ post hp.2 s.2 x s'.2.
set c12 := (X in pre X (sf, se)).
suff key : P A c12 (denote _ h A p) by case: (key (sf, se) pre_f pre_e).
rewrite /c12 /freer_to_hoare; apply: denote_ind2=>
  [X x | X Y h12 hp k12 kp IHh IHk | X cmd] s.
- by move=> _ _; split=> // y s' [<- <-].
- move=> [pre1 post1] [pre2 post2]; have [pre12 post12] := IHh s pre1 pre2.
  split.
    split=> // x s' /post12 [/post1 prek1 /post2 prek2].
    by case: (IHk x s' prek1 prek2).
  move=> y s'' [x [s' [/post12 [run1 run2] run12]]].
  have [_ /(_ _ _ run12) [r1 r2]] := IHk x s' (post1 _ _ run1) (post2 _ _ run2).
  by split; exists x, s'.1 + exists x, s'.2.
- rewrite /= /gen_requirement /gen_state_update /gen_promise /=.
  by move=> rf re; split=> // x s' [-> [pf pe]].
Qed.

End contractprod_pre.

Section contractprod_correspondance.
Context {Fx F G : effect} `{[:: F; G] -<< Fx} {M : freerMonad Fx}.
Context {SF SG : Type} {U : UU0} (cf : contract F SF) (cg : contract G SG).

Let prod_triggerl X (cmd : F X) :
  hoare_of_contract (cf -*- cg) (inj (Fx := Fx) cmd) =
  hoare_fst (mk_hoare (fun s => requirement cf s cmd)
    (fun s x s' => s' = state_update cf s cmd x /\ promise cf s cmd x)).
Proof.
rewrite /hoare_of_contract /contractprod /=.
rewrite /gen_state_update /gen_requirement /gen_promise /= injK_Some injK_None.
apply: hoare_ext=> [s|[s1 s2] x [s1' s2']] /=; apply: propext; first tauto.
by split=> [[[-> ->] [? _]] | [[-> ?] ->]].
Qed.

Let prod_triggerr X (cmd : G X) :
  hoare_of_contract (cf -*- cg) (inj (Fx := Fx) cmd) =
  hoare_snd (mk_hoare (fun s => requirement cg s cmd)
    (fun s x s' => s' = state_update cg s cmd x /\ promise cg s cmd x)).
Proof.
rewrite /hoare_of_contract /contractprod /=.
rewrite /gen_state_update /gen_requirement /gen_promise /= injK_Some injK_None.
apply: hoare_ext=> [s|[s1 s2] x [s1' s2']] /=; apply: propext; first tauto.
by split=> [[[-> ->] [_ ?]] | [[-> ?] ->]].
Qed.

Lemma freer_contractprod_left (m : M U) :
  providesOnlyF (F:=F) m -> (cf -*- cg |~ m) = hoare_fst (cf |~ m).
Proof.
rewrite /freer_to_hoare.
case=> syntax; elim: syntax m=>
    [X x m <- | X Y prefix IHprefix suffix IHsuffix m <- | X cmd m <-] /=.
- by rewrite !denote_ret hoare_fst_ret.
- rewrite !denote_bind hoare_fst_bind.
  under eq_bind=> x do rewrite !compE (IHsuffix x) //=.
  by rewrite IHprefix.
- rewrite !denote_trigger prod_triggerl; congr hoare_fst.
  rewrite /hoare_of_contract /gen_state_update /gen_requirement /gen_promise.
  by rewrite injK_Some.
Qed.

Lemma freer_contractprod_right (m : M U) :
  providesOnlyF (F:=G) m -> (cf -*- cg |~ m) = hoare_snd (cg |~ m).
Proof.
rewrite /freer_to_hoare.
case=> syntax; elim: syntax m=>
    [X x m <- | X Y prefix IHprefix suffix IHsuffix m <- | X cmd m <-] /=.
- by rewrite !denote_ret hoare_snd_ret.
- rewrite !denote_bind hoare_snd_bind.
  under eq_bind=> x do rewrite !compE (IHsuffix x) //=.
  by rewrite IHprefix.
- rewrite !denote_trigger prod_triggerr; congr hoare_snd.
  rewrite /hoare_of_contract /gen_state_update /gen_requirement /gen_promise.
  by rewrite injK_Some.
Qed.

(** The same, for a program over [F] (resp. [G]) lifted into [Fx]. *)
Lemma freer_contractprod_liftl {MF : freerMonad F} (m : MF U) :
  (cf -*- cg |~ denote M (fun X (cmd : F X) => ptrigger cmd) U m) =
  hoare_fst (cf |~ m).
Proof.
rewrite /freer_to_hoare denote_fusion.
apply: esym; apply: (denote_unique _ _
  (fun X (m : MF X) => hoare_fst (S2 := SG) (cf |~ m))).
- by move=> X x; rewrite /freer_to_hoare denote_ret hoare_fst_ret.
- by move=> X Y m' f; rewrite /freer_to_hoare denote_bind hoare_fst_bind.
- move=> X cmd; rewrite to_hoare_triggerE /ptrigger denote_trigger.
  by rewrite prod_triggerl.
Qed.

Lemma freer_contractprod_liftr {MG : freerMonad G} (m : MG U) :
  (cf -*- cg |~ denote M (fun X (cmd : G X) => ptrigger cmd) U m) =
  hoare_snd (cg |~ m).
Proof.
rewrite /freer_to_hoare denote_fusion.
apply: esym; apply: (denote_unique _ _
  (fun X (m : MG X) => hoare_snd (S1 := SF) (cg |~ m))).
- by move=> X x; rewrite /freer_to_hoare denote_ret hoare_snd_ret.
- by move=> X Y m' f; rewrite /freer_to_hoare denote_bind hoare_snd_bind.
- move=> X cmd; rewrite to_hoare_triggerE /ptrigger denote_trigger.
  by rewrite prod_triggerr.
Qed.

End contractprod_correspondance.

Section lift_contractprod.
Context {Fx Fg F G : effect} `{[:: F; G] -<< Fg} `{Fg -< Fx}.
Context {M : freerMonad Fx} {SF SG : Type} {U : Type}.
Variables (cf : contract F SF) (cg : contract G SG).

Lemma freer_contractprodT (m : M U) :
  ((cf -*- cg : contract Fg (SF * SG)) |~ m) =
  ((cf -*- cg : contract Fx (SF * SG)) |~ m).
Proof.
rewrite /freer_to_hoare.
congr (denote _ _ U m).
apply: functional_extensionality_dep=> A.
apply: boolp.funext=> cmd.
rewrite /hoare_of_contract /contractprod /gen_requirement
   /gen_state_update /gen_promise /=.
case: (prj cmd)=> [op|] //=.
by apply: hoare_ext=> [[s1 s2]|[s1 s2] x s'] /=; apply: propext; tauto.
Qed.
End lift_contractprod.

Section prod_invariant.
Context {Fx F E : effect} `{[:: F; E] -<< Fx} {SF SE : Type}.
Context (invf : set SF) (inve : set SE).
Context (cf : contract F SF) (ce : contract E SE).

(** A product contract preserves the product of two invariants as soon as
    each part preserves its own. *)
Lemma prod_preserves_invariant :
  (forall X (cmd : F X), preserves_invariant invf (hoare_of_contract cf cmd)) ->
  (forall X (cmd : E X), preserves_invariant inve (hoare_of_contract ce cmd)) ->
  forall X (cmd : Fx X),
    preserves_invariant (fun s => invf s.1 /\ inve s.2)
      (hoare_of_contract (cf -*- ce) cmd).
Proof.
move=> cf_ok ce_ok X cmd s x s' /=.
rewrite /gen_requirement /gen_state_update /gen_promise /=.
rewrite /gen_requirement /gen_state_update /gen_promise.
move=> [rf re] [-> [pf pe]] [hf he] /=; split.
  move: rf pf; case: (prj (F:=F) cmd)=> [f|] // rf pf.
  exact: (cf_ok _ f s.1 x).
move: re pe; case: (prj (F:=E) cmd)=> [e|] // re pe.
exact: (ce_ok _ e s.2 x).
Qed.

End prod_invariant.

#[export] Hint Extern 0 (providesOnlyF _) =>
  multimatch goal with
  | inner : ?F -< ?Fx |- @providesOnlyF _ ?Fx _ _ _ _ =>
      solve [by apply: (providesOnlyFT (F:=F))]
  | inner : [:: ?F; ?G] -<< ?Fx
      |- @providesOnlyF _ ?Fx _ _ _ _ =>
      solve [by apply: (providesOnlyFT (F:=F))
            | by apply: (providesOnlyFT (F:=G))]
  end : core.
End frame_rule.
Export frame_rule.
