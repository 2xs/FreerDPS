(* This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at https://mozilla.org/MPL/2.0/. *)

(* Copyright (C) 2018–2020 ANSSI *)

(******************************************************************************)
(* Definition of effects *)
(*                                                                            *)
(* effect := Type -> Type *)
(* MayProvide, -<? == TODO *)
(* prj == TODO *)
(* Provide, -< == TODO *)
(* inj == TODO (see Kiselyov) *)
(* Distinguish == *)
(*                                                                            *)
(* Examples of effect: *)
(* eempty == empty effect *)
(* STORE s == example of effect *)
(* FlipEff == effect for a probabilistic boolean choice *)
(*                                                                            *)
(* References: Kiselyov, FreeSpec *)
(******************************************************************************)

From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq fintype.
From monae Require Import hierarchy.

Local Open Scope monae_scope.

(** * Definition  *)

(** Following the definition of the <<operational>> package, effects in
    FreeSpec are parameterized inductive types whose terms purposely describe
    the primitives the effect provides. *)

Definition effect := Type -> Type.

Declare Scope effect_scope.
Bind Scope effect_scope with effect.

(** Given [F : effect], a term of type [F T] identifies a primitive of [F]
    expected to produce a result of type [T]. *)

(** * Polymorphic Effect Composites *)
Class MayProvide (Fx F : effect) : Type :=
  { prj: Fx ~~> option \o F}.
Arguments prj {_ _ _ _} _.

Notation "F -<? Fx" := (MayProvide Fx F)
  (at level 92, left associativity) : type_scope.

Class Provide (Fx F : effect) : Type :=
  { may_prov :: F -<? Fx ;
    inj : F ~~> Fx ;
    injK_Some {A} : forall cmd : F A, may_prov.(prj) (inj _ cmd) = Some cmd }.
Arguments inj {_ _ _ _} _.

Notation "F -< Fx" := (Provide Fx F)
  (at level 92, left associativity) : type_scope.

(** We provide a default instance for [MayProvide] in the form of a function
    [proj] which always return [None].  We give to this default instance a
    ridiculously high priority number to ensure it is selected only if no other
    instances are found. *)

Instance default_MayProvide (F E : effect) : (E -<? F) |1000 :=
  { prj := fun _ _ => None }.

(** It is expected that, for an effect composite [Fx] which provides [F] and
    may provide [E], [inj] and [proj] do not mix up [F] and [E]
    primitives. That is, injecting a primitive [cmd] of [F] inside [Fx], then
    projecting the resulting primitive into [E] returns [None] as long as [F]
    and [E] are two different effects. *)

(* F -< Fx/G *)
Class Distinguish (Fx F E : effect) `{F -< Fx} `{E -<? Fx} : Prop :=
  { injK_None : forall {A} (cmd: F A), prj (inj cmd) = None }.

#[global] Hint Mode MayProvide + + : typeclass_instances.
#[global] Hint Mode Provide + + : typeclass_instances.
#[global] Hint Mode Distinguish + + + - -:
  typeclass_instances.

(** * Composing Effects *)

(** We provide the [eplus] operator to compose effects together. That is,
    [eplus] can be used to build _concrete_ (as opposed to polymorphic)
    effect composite. *)

Inductive eplus (F E : effect) (T : Type) :=
| in_left (cmd : F T) : eplus F E T
| in_right (cmd : E T) : eplus F E T.

Arguments in_left [F E T] (cmd).
Arguments in_right [F E T] (cmd).

Register eplus as freespec.core.eplus.type.
Register in_left as freespec.core.eplus.in_left.
Register in_right as freespec.core.eplus.in_right.

Infix "+" := eplus : effect_scope.

(** For [eplus] to be used seamlessly as a concrete effect composite, we
    provide the necessary instances for the [MayProvide], [Provide] and
    [Distinguish] type classes. Note that these instances always prefer the
    left operand of [eplus]. For instance, considering a situation where
    there is an instance for [F -< Fx] and an instance for [F -< Ex],
    the instance of [F -< (Fx + Ex)] will rely on [Fx].

    The main use case for [eplus] is to locally provide an additional
    effect. For instance, we can consider a [with_state] function which would
    locally give access to the [STORE] effect, that is [with_state : forall
    Fx s T, s -> freer (Fx + STORE s) T -> freer Fx T]. In such a case, the
    effect made locally available shall be the right operand of [eplus]. This
    way, functions such as [with_state] are reentrant. If we take an example,
    the following impure computation:

<<
with_state true (with_state false get)
>>

    will return false (that is, the variable in the inner store). *)

(** Not an instance: [F -<? F] is found as the [may_prov] of [refl_Provide],
    the form the lemmas over [F -< Fx] unify with. *)
Definition refl_MayProvide (F : effect) : F -<? F :=
  {| prj := fun _ cmd => Some cmd |}.

Program Instance refl_Provide (F : effect) : F -< F :=
  { may_prov := refl_MayProvide F ; inj := fun (a : Type) (cmd : F a) => cmd }.
Next Obligation. by move=> */=. Qed.

Instance eplus_left_MayProvide (Fx F E : effect) `{F -<? Fx}
  : F -<? (Fx + E) :=
  { prj := fun A cmd => if cmd is in_left cmd then prj cmd else None }.

Program Instance eplus_left_Provide (Fx F E : effect) `{F -< Fx}
  : F -< (Fx + E) :=
  { inj := fun (a : Type) (cmd : F a) => in_left (inj cmd)
  }.
Next Obligation. by move=> */=; rewrite injK_Some. Qed.

Instance eplus_right_MayProvide (F Ex E : effect) `{E -<? Ex}
  : E -<? (F + Ex) :=
  { prj := fun _ cmd => if cmd is in_right cmd then prj cmd else None }.

Program Instance eplus_right_Provide (F Ex E : effect) `{E -< Ex}
  : E -< (F + Ex) :=
  { inj := fun _ cmd => in_right (inj cmd) }.
Next Obligation. by move=> */=; rewrite injK_Some. Qed.

(** By default, Coq's inference algorithm for type classe instances inference is
    a depth-first search. This is not without consequence in our case. For
    instance, if we consider the search of an instance for [E -<? (F + E)],
    Coq will first try [eplus_right_MayProvide] (as explained previously),
    meaning he now searches for [E -<? F]. It turns out such an instance
    exists: [default_MayProvide].

    To circumvent this issue, we write a dedicated tactic [find_may_provide]
    which attempts to find an instance for [?F -<? (?Fx + ?Ex)] with
    [refl_MayProvide], [eplus_left_MayProvide] and [eplus_right_MayProvide]. *)

Ltac find_may_provide :=
  eapply refl_MayProvide +
  (eapply eplus_left_MayProvide; find_may_provide) +
  (eapply eplus_right_MayProvide; find_may_provide).

#[global] Hint Extern 1 (_ -<? (eplus _ _)) =>
  find_may_provide : typeclass_instances.

Program Instance refl_Distinguish (F E : effect)
  : @Distinguish F F E (refl_Provide F) (default_MayProvide F E).

Program Instance eplus_left_default_Distinguish (Fx Ex F E : effect)
   `{P1 : F -< Fx}
  : @Distinguish (Fx + Ex) F E
                 (eplus_left_Provide Fx F Ex)
                 (default_MayProvide _ E).

Program Instance eplus_right_default_Distinguish (Fx Ex F E : effect)
   `{P1 : F -< Ex}
  : @Distinguish (Fx + Ex) F E
                 (eplus_right_Provide Fx Ex F)
                 (default_MayProvide _ E).

Program Instance eplus_left_may_right_Distinguish (Fx Ex F E : effect)
   `{P1 : F -< Fx} `{M2 : E -<? Ex}
  : @Distinguish (Fx + Ex) F E
                 (eplus_left_Provide Fx F Ex)
                 (eplus_right_MayProvide Fx Ex E).

Program Instance eplus_right_may_left_Distinguish (Fx Ex F E : effect)
   `{P1 : F -< Ex} `{M2 : E -<? Fx}
  : @Distinguish (Fx + Ex) F E
                 (eplus_right_Provide Fx Ex F)
                 (eplus_left_MayProvide Fx E Ex).

Program Instance eplus_left_distinguish_left_Distinguish (Fx Ex F E : effect)
   `{P1 : F -< Fx} `{M2 : E -<? Fx}
   `{@Distinguish Fx F E P1 M2}
  : @Distinguish (Fx + Ex) F E
                 (eplus_left_Provide Fx F Ex)
                 (eplus_left_MayProvide Fx E Ex).
Next Obligation. by move=> */=. Qed.
Next Obligation. by move=> */=; exact: injK_None. Defined.
Next Obligation. by move=> */=. Defined.

Program Instance eplus_right_distinguish_right_Distinguish (Fx Ex F E : effect)
   `{P1 : F -< Ex} `{M2 : E -<? Ex}
   `{@Distinguish Ex F E P1 M2}
  : @Distinguish (Fx + Ex) F E
                 (eplus_right_Provide Fx Ex F)
                 (eplus_right_MayProvide Fx Ex E).
Next Obligation. by move=> */=. Qed.
Next Obligation. by move=> */=; exact: injK_None. Defined.
Next Obligation. by move=> */=. Qed.
Next Obligation. by move=> */=. Qed.

Global Instance may_provideT (FX Fx F : effect) `{F -<? Fx}
    `{H' : Fx -<? FX} : F -<? FX :=
  {| prj := fun A fX =>
       match H'.(prj) fX with
       | Some fx => H.(prj) fx
       | None => None
       end |}.

Local Definition injT (FX Fx F : effect) `{F -< Fx} `{H' : Fx -< FX} :=
  fun (A : Type) (f : F A) => H'.(inj) (H.(inj) f).
Local Lemma injK_SomeT (FX Fx F : effect) `{F -< Fx}
    `{H' : Fx -< FX} :
  forall A cmd,
    (@may_provideT FX Fx F H.(may_prov) H'.(may_prov)).(prj)
      (@injT FX Fx F H H' A cmd) = Some cmd.
Proof.
by move=> A cmd /=; rewrite !injK_Some.
Qed.

Definition provideT (FX Fx F : effect) `{F -< Fx} `{H' : Fx -< FX}
    : F -< FX :=
  {| may_prov := may_provideT FX Fx F;
     inj := @injT FX Fx F H H';
     injK_Some := @injK_SomeT FX Fx F H H' |}.

Instance distinguish_provideT
    (FX Fx F G : effect)
    (pf : F -< Fx) (pg : G -< Fx)
    (different : @Distinguish Fx F G pf pg.(may_prov))
    (outer : Fx -< FX) :
    @Distinguish FX F G
      (@provideT FX Fx F pf outer)
      (@provideT FX Fx G pg outer).(may_prov).
Proof. by constructor=> A cmd /=; rewrite !injK_Some injK_None. Defined.

Inductive eempty : effect := .

Class ProvideEach (Fx : effect) (Fs : seq effect) : Type := {
  sp_prov : forall i : 'I_(size Fs), nth eempty Fs i -< Fx }.
Arguments sp_prov {Fx Fs} _ _.

Notation "Fs -<* Fx" := (ProvideEach Fx Fs)
  (at level 50, no associativity) : type_scope.

#[global] Hint Mode ProvideEach - - : typeclass_instances.

Class StrictProvide (Fx : effect) (Fs : seq effect) : Type := {
  sp_each ::> Fs -<* Fx ;
  sp_dist : forall i j : 'I_(size Fs), i != j ->
    @Distinguish Fx (nth eempty Fs i) (nth eempty Fs j)
      (sp_prov sp_each i) (sp_prov sp_each j).(may_prov) }.
Arguments sp_each {Fx Fs} _.
Arguments sp_dist {Fx Fs} _ _ _ _.

Notation "Fs -<< Fx" := (StrictProvide Fx Fs)
  (at level 50, no associativity) : type_scope.

#[global] Hint Mode StrictProvide - - : typeclass_instances.

(* nothing to say, we have no effect provided *)
Definition pe_nil (Fx : effect) : [::] -<* Fx :=
  @Build_ProvideEach Fx [::] (fun i => False_rect _ (notF (ltn_ord i))).

Definition pe_cons {Fx F : effect} {Fs : seq effect} (pF : F -< Fx)
    (pe : Fs -<* Fx) : (F :: Fs) -<* Fx :=
  @Build_ProvideEach Fx (F :: Fs)
    (fun i => match i return nth eempty (F :: Fs) i -< Fx with
              | Ordinal 0 _ => pF
              | Ordinal i'.+1 Hi => sp_prov pe (Ordinal (Hi : i' < size Fs))
              end).

Definition sp_nil (Fx : effect) : [::] -<< Fx :=
  @Build_StrictProvide Fx [::] (pe_nil Fx)
    (fun i => False_rect _ (notF (ltn_ord i))).

Definition sp_cons {Fx F : effect} {Fs : seq effect} (pF : F -< Fx)
    (sp : Fs -<< Fx)
    (dl : forall j : 'I_(size Fs), @Distinguish Fx F (nth eempty Fs j) pF
                      (sp_prov sp j).(may_prov))
    (dr : forall j : 'I_(size Fs), @Distinguish Fx (nth eempty Fs j) F (sp_prov sp j)
                      pF.(may_prov)) :
    (F :: Fs) -<< Fx.
Proof.
apply: (@Build_StrictProvide Fx (F :: Fs) (pe_cons pF sp) _).
case=> -[|i] Hi [[|j] Hj] ij //=.
- exact: (dl (@Ordinal (size Fs) j Hj)).
- exact: (dr (@Ordinal (size Fs) i Hi)).
- exact: (sp_dist sp (@Ordinal (size Fs) i Hi) (@Ordinal (size Fs) j Hj)).
Defined.

(** Effects below two different members of a strict composite are
    distinguished, whether they are members themselves or lie below one. *)
Section sp_distinguish.
Context {FX : effect} {Fs : seq effect} (sp : Fs -<< FX).
Context (i j : 'I_(size Fs)).
Context (ij : i != j).

Let D := sp_dist sp i j ij.
#[local] Existing Instance D.

Lemma sp_distTT {F G : effect} (pf : F -< nth eempty Fs i)
    (pg : G -< nth eempty Fs j) :
  @Distinguish FX F G (@provideT FX _ F pf (sp_prov sp i))
    (@provideT FX _ G pg (sp_prov sp j)).(may_prov).
Proof.
by constructor=> A cmd /=; rewrite injK_None.
Qed.

Lemma sp_distDT {G : effect} (pg : G -< nth eempty Fs j) :
  @Distinguish FX (nth eempty Fs i) G (sp_prov sp i)
    (@provideT FX _ G pg (sp_prov sp j)).(may_prov).
Proof.
by constructor=> A cmd /=; rewrite injK_None.
Qed.

Lemma sp_distTD {F : effect} (pf : F -< nth eempty Fs i) :
  @Distinguish FX F (nth eempty Fs j) (@provideT FX _ F pf (sp_prov sp i))
    (sp_prov sp j).(may_prov).
Proof.
by constructor=> A cmd /=; rewrite injK_None.
Qed.

End sp_distinguish.

(** ** Inference *)

(** [F -< FX] is found, in this order:
    - by a hypothesis [F -< FX] or [refl_Provide] (plain resolution);
    - as a member of a hypothesis [Fs -<< FX] or [Fs -<* FX]: [sp_prov];
    - below an outer layer [G -< FX] with [G] other than [F], that is a member
      of such a hypothesis or a hypothesis [G -< FX]: [provideT] of the
      instance found for [F -< G].
    Members are compared to [F] up to conversion, so [NETWORK (Equality.sort
    agent)] is found as the member [NETWORK agent].  Each goal has one answer:
    the first one found.  A goal [F -< G] already being searched on the
    current path is not searched again, so cyclic hypotheses fail instead of
    looping. *)

Ltac provide_member pe Fs :=
  let rec go r k :=
    lazymatch r with
    | _ :: ?r' =>
        first [ exact (sp_prov pe (@Ordinal (size Fs) k isT))
              | go r' constr:(S k) ]
    end in
  go Fs constr:(0).

Ltac provide_below FX F G outer :=
  assert_fails (unify F G);
  lazymatch goal with
  | _ := (G, F) : (effect * effect)%type |- _ => fail
  | _ =>
      let inner := constr:(ltac:(let v := fresh "visit" in
                                  pose (v := (G, F) : (effect * effect)%type);
                                  exact _) : @Provide G F) in
      let inner := eval cbv zeta in inner in
      exact (@provideT FX G F inner outer)
  end.

Ltac provide_member_below FX F pe Fs :=
  let rec go r k :=
    lazymatch r with
    | ?G :: ?r' =>
        first [ provide_below FX F G (sp_prov pe (@Ordinal (size Fs) k isT))
              | go r' constr:(S k) ]
    end in
  go Fs constr:(0).

Ltac find_provide :=
  lazymatch goal with
  | |- @Provide ?FX ?F =>
      first [ match goal with
              | sp : ?Fs -<< FX |- _ => provide_member (sp_each sp) Fs
              | pe : ?Fs -<* FX |- _ => provide_member pe Fs
              end
            | match goal with
              | sp : ?Fs -<< FX |- _ => provide_member_below FX F (sp_each sp) Fs
              | pe : ?Fs -<* FX |- _ => provide_member_below FX F pe Fs
              | outer : @Provide FX ?G |- _ => provide_below FX F G outer
              end ]
  end.

#[global] Hint Extern 498 (@Provide _ _) => find_provide : typeclass_instances.

Ltac find_distinguish_strict :=
  lazymatch goal with
  | |- @Distinguish ?FX _ _ ?pF ?mG =>
      match constr:((pF, mG)) with
      | (@sp_prov FX ?Fs (@sp_each FX ?Fs ?sp) ?i,
         @may_prov FX _ (@sp_prov FX ?Fs (@sp_each FX ?Fs ?sp) ?j)) =>
          exact (sp_dist sp i j isT)
      | (@provideT FX _ _ ?pf (@sp_prov FX ?Fs (@sp_each FX ?Fs ?sp) ?i),
         @may_prov FX _
           (@provideT FX _ _ ?pg (@sp_prov FX ?Fs (@sp_each FX ?Fs ?sp) ?j))) =>
          exact (@sp_distTT FX Fs sp i j isT _ _ pf pg)
      | (@sp_prov FX ?Fs (@sp_each FX ?Fs ?sp) ?i,
         @may_prov FX _
           (@provideT FX _ _ ?pg (@sp_prov FX ?Fs (@sp_each FX ?Fs ?sp) ?j))) =>
          exact (@sp_distDT FX Fs sp i j isT _ pg)
      | (@provideT FX _ _ ?pf (@sp_prov FX ?Fs (@sp_each FX ?Fs ?sp) ?i),
         @may_prov FX _ (@sp_prov FX ?Fs (@sp_each FX ?Fs ?sp) ?j)) =>
          exact (@sp_distTD FX Fs sp i j isT _ pf)
      end
  end.

#[global] Hint Extern 500 (@Distinguish _ _ _ _ _) =>
  find_distinguish_strict : typeclass_instances.

(** A strict composite over a concrete list is built member by member: each
    member is found by instance search, and so are the distinctions. *)
Ltac sp_dist_solve :=
  let j := fresh "j" in
  let Hj := fresh "Hj" in
  intros [j Hj]; cbn [nat_of_ord];
  repeat first [ exact (False_rect _ (Bool.diff_false_true Hj))
               | destruct j as [|j];
                 [ cbn [nth sp_prov sp_each sp_cons pe_cons]; exact _ | ];
                 cbn [nth sp_prov sp_each sp_cons pe_cons] ];
  lazymatch goal with
  | |- ?g => fail "sp_build: cannot distinguish the members in" g
  end.

Ltac sp_build :=
  lazymatch goal with
  | |- [::] -<< ?Fx => exact (sp_nil Fx)
  | |- (?F :: ?Fs) -<< ?Fx =>
      let pF := constr:(_ : @Provide Fx F) in
      let rest := constr:(ltac:(sp_build) : Fs -<< Fx) in
      refine (@sp_cons Fx F Fs pF rest _ _); sp_dist_solve
  end.

#[global] Hint Extern 500 (StrictProvide _ _) =>
  sp_build : typeclass_instances.

(** A composite whose members may repeat: each member by instance search. *)
Ltac pe_build :=
  lazymatch goal with
  | |- [::] -<* ?Fx => exact (pe_nil Fx)
  | |- (?F :: ?Fs) -<* ?Fx =>
      let pF := constr:(_ : @Provide Fx F) in
      let rest := constr:(ltac:(pe_build) : Fs -<* Fx) in
      exact (@pe_cons Fx F Fs pF rest)
  end.

#[global] Hint Extern 501 (ProvideEach _ _) =>
  pe_build : typeclass_instances.


(** Another example of general-purpose effect we can define is the [STORE s]
    effect, where [s] is a type for a state, and [STORE s] allows for
    manipulating a global, mutable variable of type [s] within an impure
    computation. *)

Inductive STORE (S : Type) : effect :=
| Get : STORE S S
| Put : S -> STORE S unit.

Arguments Get {S}.
Arguments Put [S] (_).

(** According to the definition of [STORE s], an impure computation can use two
    primitives. The term [Get : STORE s s] describes a primitive expected to
    produce a result of type [s], that is the current value of the mutable
    variable.  Terms of the form [Put x : STORE s unit] describe a primitive
    which does not produce any meaningful result, but is expected to update the
    current value of the mutable variable.

    The use of the word “expected” to describe the primitive of [STORE s] is
    voluntary.  The definition of an effect does not attach any particular
    semantics to the primitives it describes.  This will come later, and in
    fact, one effect may have many legitimate semantics.

    Impure computations are likely to use more than one effect, but the
    [freer] monad takes only one argument.  We introduce [eplus] (denoted by
    [<+>] or [⊕]) to compose effects together.  An impure computation
    parameterized by [F ⊕ E] can therefore leverage the primitives of both [F]
    and [E]. *)
