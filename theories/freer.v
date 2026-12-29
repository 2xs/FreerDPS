(* This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at https://mozilla.org/MPL/2.0/. *)

(* Copyright (C) 2018–2020 ANSSI *)
Local Close Scope nat_scope.
From mathcomp Require Import boot order.
From mathcomp Require Import boolp functions.
From monae Require Import hierarchy.
From FreerDPS Require Import init monae_extra effect.
From HB Require Import structures.

Require Import Morphisms.

(* isMonadFreer == interface of the Freer monad *)
(* trigger == TODO *)
(* ptrigger == TODO *)
(* Module FreerFlipDenote == denotation for the freerMonad of the Flip effect *)

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope monae_scope.

(** * Definition *)

(** The [freer] monad is an inductive datatype with two parameters: the
    effect [F] to be used, and the type [A] of the result of the computation.
    The fact that [freer] is inductive rather than co-inductive means it is not
    possible to describe infinite computations.  This also means it is possible
    to interpret impure computations within Coq, providing an operational
    semantics for [F]. *)

(* model of the freer monad *)
Module FreerMonadModel.
Section freer.
Inductive freer (F : effect) (A : Type) :=
| pure (x : A) : freer F A
| impure {B} (cmd : F B) (f : B -> freer F A) : freer F A.

Arguments pure [F A] (x).
Arguments impure [F A B] (cmd f).

Fixpoint freer_bind (F : effect) {A B} (p : freer F A) (f : A -> freer F B)
    : freer F B :=
  match p with
  | pure x => f x
  | impure Y cmd g => impure cmd (fun x => freer_bind (g x) f)
  end.

Declare Scope freer_scope.
Bind Scope freer_scope with freer.
Delimit Scope freer_scope with freer.

Context (F : effect).
Abbreviation acto := (@freer F).

Let ret : idfun ~~> acto := fun x => @pure F x.

Let bind := fun A B m f => @freer_bind F A B m f.

Let left_neutral : BindLaws.left_neutral bind ret.
Proof. by []. Qed.

Let right_neutral : BindLaws.right_neutral bind ret.
Proof. by move=> T; elim => //b cmd f ih/=; congr impure; exact/funext. Qed.

Let assoc : BindLaws.associative bind.
Proof. by move=> A B C + f g; elim=>//= *; congr impure; exact/funext. Qed.

#[export]
HB.instance Definition _ := @isMonad_ret_bind.Build acto ret bind
  left_neutral right_neutral assoc.

(** * Defining Freer Computations *)

(** FreeSpec users shall not use the [freer] monad constructors directly.  The
    [pure] function from the [Applicative] typeclass allows for defining pure
    computations which do not depend on any freer primitive.  The [bind]
    function from the [Monad] typeclass allows for seamlessly combine freer
    computations together.

    To complete these two monadic operations, we introduce the [request]
    function, whose purpose is to define an freer computation that uses a given
    primitive [cmd] from an effect [F], and returns its result.  [request] does
    not parameterize the [freer] monad with [F] directly, but rather with a
    generic effect [Fx].  [Fx] is constrained with the [-<] notation, so
    that it has to provide at least [F]'s primitives.  *)

End freer.
End FreerMonadModel.
HB.export FreerMonadModel.

HB.mixin Record isMonadFreer (F : effect) (M : Type -> Type) of Monad M := {
  trigger : F ~~> M ;
  denote (N : monad) (h : F ~~> N) : M ~~> N ;
  denote_ret : forall (N : monad) (h : F ~~> N) X (x : X),
    denote N h X (Ret x) = Ret x ;
  denote_bind : forall (N : monad) (h : F ~~> N) X Y m (f : X -> M Y),
    denote N h Y (m >>= f) = denote N h X m >>= (denote N h Y \o f) ;
  denote_trigger : forall (N : monad) (h : F ~~> N) X (cmd : F X),
    denote N h X (trigger X cmd) = h X cmd ;
  denote_unique : forall (N : monad) (h : F ~~> N) (denote' : M ~~> N),
      (forall X (x : X), denote' X (ret X x) = Ret x) ->
      (forall X Y (m : M X) (f : X -> M Y), denote' Y (m >>= f) =
         denote' X m >>= (denote' Y \o f)) ->
      (forall X (cmd : F X), denote' X (trigger X cmd) = h X cmd) ->
    forall X (m : M X), denote' X m = denote N h X m }.

#[short(type=freerMonad)]
HB.structure Definition MonadFreer (F : effect) :=
  {M of isMonadFreer F M & isMonad M & isFunctor M}.

(** * Monad Instances *)
Module Freer.
Section freer.
Variable F : effect.

Import FreerMonadModel.

Abbreviation acto := (@freer F).

Definition trigger_effect : F ~~> acto := fun A cmd =>
  impure (inj cmd) (@pure _ _).

Definition dnt (M : monad) (h : F ~~> M) : acto ~~> M :=
  fix aux a (p : acto a) :=
    match p with
    | pure x => Ret x
    | impure Y cmd f => h _ cmd >>= fun x => aux a (f x)
    end.

Let dnt_ret (cm : monad) (h : F ~~> cm) X (x : X) :
  dnt h (ret X x) = @hierarchy.ret cm X x.
Proof. by []. Qed.

Let dnt_bind : forall (cm : monad) (h : F ~~> cm) X Y m
    (f : X -> acto Y),
  dnt h (m >>= f) =
  dnt h m >>= (fun x => dnt h (f x)).
Proof.
    move=>cm h X Y m f.
    elim:m=>[x | Z fz k]/=.
    - by rewrite !bindretf.
    rewrite bindA=>H.
    congr bind.
    exact/boolp.funext/H.
Qed.

Let dnt_trigger (cm : monad) (h : F ~~> cm) X (cmd : F X) :
  dnt h (trigger_effect cmd) = h X cmd.
Proof. by rewrite /dnt /trigger_effect/= bindmret. Qed.

Let dnt_unique : forall (cm : monad) (h : F ~~> cm)
    (h' : acto ~~> cm),
  (forall X (x : X), h' X (ret X x) = @hierarchy.ret cm X x) ->
  (forall X Y (m : acto X) (f : X -> acto Y),
    h' Y (m >>= f) = h' X m >>= (fun x => h' Y (f x))) ->
  (forall X (cmd : F X),
    h' X (trigger_effect cmd) = h X cmd) ->
  forall X (m : acto X), h' X m = dnt h m.
Proof.
    move=>cm h h' dret' dbind' dtrigger' X m.
    rewrite/dnt.
    elim:m=>[x| Y fy k Hy]/=.
    - exact/dret'.
    under [in RHS]eq_bind do rewrite -Hy.
    by rewrite -dtrigger'-dbind'/trigger_effect.
Qed.

#[export]
HB.instance Definition _ := isMonadFreer.Build F acto
  dnt_ret dnt_bind dnt_trigger dnt_unique.

End freer.
End Freer.
HB.export Freer.

Lemma denote_if : forall (F : effect) (M : freerMonad F) (cm : monad)
   (h : F ~~> cm) X (m m' : M X) b,
  denote cm h X (if b then m else m') =
  if b then (denote cm h X m) else (denote cm h X m').
Proof. by move=> ? ? ? ? ? ? ?; case. Qed.

Lemma denote_when_trigger (Fx : effect) (M : freerMonad Fx) (cm : monad)
    (h : Fx ~~> cm) (A X : Type) (guard : A -> bool) (cmd : Fx X) :
  denote cm h unit \o
      (fun x => when (guard x) (trigger X cmd : M X)) =
    fun x =>
      if guard x then
        h X cmd >>= (denote cm h unit \o fun=> (skip : M unit))
      else denote cm h unit (skip : M unit).
Proof.
by apply/funext=> x; rewrite compE denote_if;
  case: (guard x)=> //=;
  rewrite denote_bind denote_trigger.
Qed.

Section denote_ind.
Context {Fx : effect} {M : freerMonad Fx} (N : monad) (handler : Fx ~~> N).
Variable P : forall A : UU0, N A -> Prop.
Hypothesis P_ret : forall (A : UU0) (x : A), P (Ret x).
Hypothesis P_bind : forall (A B : UU0) (h : N A) (k : A -> N B),
  P h -> (forall x : A, P (k x)) -> P (h >>= k).
Hypothesis P_handler : forall (A : UU0) (cmd : Fx A), P (handler cmd).

Let acto (A : UU0) : UU0 := {n : N A | P n}.

Let acto_inj (A : UU0) (m n : acto A) : sval m = sval n -> m = n.
Proof. by move=> mn; apply: eq_sig_hprop=> // ?; exact: Prop_irrelevance. Qed.

Let ret : idfun ~~> acto := fun A x => exist _ (Ret x) (P_ret x).

Let bind A B (m : acto A) (f : A -> acto B) : acto B :=
  exist _ (sval m >>= fun x => sval (f x))
    (P_bind (svalP m) (fun x => svalP (f x))).

Let left_neutral : BindLaws.left_neutral bind ret.
Proof. by move=> A B a f; apply: acto_inj; rewrite /= bindretf. Qed.

Let right_neutral : BindLaws.right_neutral bind ret.
Proof. by move=> A m; apply: acto_inj; rewrite /= bindmret. Qed.

Let assoc : BindLaws.associative bind.
Proof. by move=> A B C m f g; apply: acto_inj; rewrite /= bindA. Qed.

Let acto_monad : monad := HB.pack_for monad acto
  (isMonad_ret_bind.Build acto left_neutral right_neutral assoc).

Let h : Fx ~~> acto_monad := fun A cmd => exist _ _ (P_handler cmd).

Let sval_bind A B (m : acto_monad A) (f : A -> acto_monad B) :
  sval (m >>= f) = sval m >>= fun x => sval (f x).
Proof. by []. Qed.

Lemma denote_ind (A : UU0) (p : M A) : P (denote N handler A p).
Proof.
have <- := @denote_unique Fx M N handler
  (fun X m => sval (denote acto_monad h X m)).
- by move=> X x; rewrite denote_ret.
- by move=> X Y m f; rewrite denote_bind sval_bind.
- by move=> X cmd; rewrite denote_trigger.
exact: svalP.
Qed.
End denote_ind.
Arguments denote_ind [Fx M N handler P] _ _ _ [A] p.

Section denote_ind2.
Context {Fx : effect} {M : freerMonad Fx} (N1 N2 : monad).
Context (handler1 : Fx ~~> N1) (handler2 : Fx ~~> N2).
Variable P : forall A : UU0, N1 A -> N2 A -> Prop.
Hypothesis P_ret : forall (A : UU0) (x : A), P (Ret x) (Ret x).
Hypothesis P_bind : forall (A B : UU0) (h1 : N1 A) (h2 : N2 A)
    (k1 : A -> N1 B) (k2 : A -> N2 B),
  P h1 h2 -> (forall x : A, P (k1 x) (k2 x)) -> P (h1 >>= k1) (h2 >>= k2).
Hypothesis P_handler : forall (A : UU0) (cmd : Fx A),
  P (handler1 cmd) (handler2 cmd).

Let acto (A : UU0) : UU0 := {n : N1 A * N2 A | P n.1 n.2}.

Let acto_inj (A : UU0) (m n : acto A) : sval m = sval n -> m = n.
Proof. by move=> mn; apply: eq_sig_hprop=> // ?; exact: Prop_irrelevance. Qed.

Let ret : idfun ~~> acto := fun A x => exist _ (Ret x, Ret x) (P_ret x).

Let bind A B (m : acto A) (f : A -> acto B) : acto B :=
  exist _ ((sval m).1 >>= (fun x => (sval (f x)).1),
           (sval m).2 >>= (fun x => (sval (f x)).2))
    (P_bind (svalP m) (fun x => svalP (f x))).

Let left_neutral : BindLaws.left_neutral bind ret.
Proof.
by move=> A B a f; apply: acto_inj; rewrite /= !bindretf -surjective_pairing.
Qed.

Let right_neutral : BindLaws.right_neutral bind ret.
Proof.
by move=> A m; apply: acto_inj; rewrite /= !bindmret -surjective_pairing.
Qed.

Let assoc : BindLaws.associative bind.
Proof. by move=> A B C m f g; apply: acto_inj; rewrite /= !bindA. Qed.

Let acto_monad : monad := HB.pack_for monad acto
  (isMonad_ret_bind.Build acto left_neutral right_neutral assoc).

Let h : Fx ~~> acto_monad :=
  fun A cmd => exist _ (handler1 cmd, handler2 cmd) (P_handler cmd).

Lemma denote_ind2 (A : UU0) (p : M A) :
  P (denote N1 handler1 A p) (denote N2 handler2 A p).
Proof.
have <- := denote_unique N1 handler1
  (fun X m => (sval (denote acto_monad h X m)).1).
- by move=> X x; rewrite denote_ret.
- by move=> X Y m f; rewrite denote_bind.
- by move=> X cmd; rewrite denote_trigger.
have <- := denote_unique N2 handler2
  (fun X m => (sval (denote acto_monad h X m)).2).
- by move=> X x; rewrite denote_ret.
- by move=> X Y m f; rewrite denote_bind.
- by move=> X cmd; rewrite denote_trigger.
exact: svalP (denote acto_monad h A p).
Qed.
End denote_ind2.
Arguments denote_ind2 [Fx M N1 N2 handler1 handler2 P] _ _ _ [A] p.

(** Denoting with a pair of handlers gives the pair of the denotations. *)
Lemma denote_pair {Fx : effect} {M : freerMonad Fx} (N1 N2 : monad)
    (h1 : Fx ~~> N1) (h2 : Fx ~~> N2) (A : UU0) (p : M A) :
  denote (prod_monad N1 N2) (fun X cmd => (h1 X cmd, h2 X cmd)) A p =
  (denote N1 h1 A p, denote N2 h2 A p).
Proof.
rewrite [LHS]surjective_pairing; congr pair.
  apply: (denote_unique N1 h1 (fun X m => (denote (prod_monad N1 N2)
    (fun X cmd => (h1 X cmd, h2 X cmd)) X m).1)).
  - by move=> X x; rewrite denote_ret.
  - by move=> X Y m f; rewrite denote_bind.
  - by move=> X cmd; rewrite denote_trigger.
apply: (denote_unique N2 h2 (fun X m => (denote (prod_monad N1 N2)
  (fun X cmd => (h1 X cmd, h2 X cmd)) X m).2)).
- by move=> X x; rewrite denote_ret.
- by move=> X Y m f; rewrite denote_bind.
- by move=> X cmd; rewrite denote_trigger.
Qed.

Lemma denote_fusion {F Fx : effect} {MF : freerMonad F} {M : freerMonad Fx}
    (N : monad) (k : F ~~> M) (h : Fx ~~> N) (A : UU0) (m : MF A) :
  denote N h A (denote M k A m) =
  denote N (fun X cmd => denote N h X (k X cmd)) A m.
Proof.
apply: (denote_unique N _ (fun X m => denote N h X (denote M k X m))).
- by move=> X x; rewrite !denote_ret.
- by move=> X Y m' f; rewrite !denote_bind.
- by move=> X cmd; rewrite denote_trigger.
Qed.

Lemma denote_retry_until {Fx : effect} {M : freerMonad Fx} {N : monad}
    (h : Fx ~~> N) {A : UU0} (stop : pred A) (run : M A) fuel :
  denote N h A (retry_until stop run fuel) =
  retry_until stop (denote N h A run) fuel.
Proof.
elim: fuel=> [//|fuel IH] /=; rewrite denote_bind.
by congr (_ >>= _); apply: funext=> r; rewrite compE denote_if denote_ret IH.
Qed.

Definition ptrigger {Fx F : effect} `{F -< Fx} {M : freerMonad Fx} : F ~~> M :=
  fun a cmd => trigger a (inj cmd).
Arguments ptrigger {_ _ _ _ _} _.

Definition iget {S} {Fx : effect} `{STORE S -< Fx} {M : freerMonad Fx}
    : M S :=
  ptrigger Get.

Definition iput {S} {Fx : effect} `{STORE S -< Fx} {M : freerMonad Fx} (s : S)
    : M unit :=
  ptrigger (Put s).
