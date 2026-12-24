(* This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at https://mozilla.org/MPL/2.0/. *)

(* Copyright (C) 2018–2020 ANSSI *)

From FreerDPS Require Import init effect freer contract hoare.
From mathcomp Require Import ssreflect classical_sets.
From monae Require Import hierarchy.

(** * Definition *)

(** In FreeSpec, a _component_ is an entity which exposes an effect [F],
    and uses primitives of an effect [E] to compute the results of primitives
    of [F].  Besides, a component is likely to carry its own internal state (of
    type [s]).

<<
                           F +-------------------+      E
                           | |                   |      |
                   +------>| | c : component F E |----->|
                           | |                   |      |
                             +-------------------+
>>

    Thus, a component [c : component F E] is a polymorphic function which
    maps primitives of [F] to impure computations using [E]. *)

Definition component (Fin Fout : effect) `{M : freerMonad Fout} : Type :=
  Fin ~~> M.

Definition correct_component {Fx Fin Fout : effect} `{Fout -<? Fx}
    {M : freerMonad Fx} {Sin Sout : UU0}
    (compo : component Fin Fx) (cin : contract Fin Sin)
    (cout : contract Fout Sout) (rel_inv : Sin -> set Sout) :
  Prop :=
  forall (sin : Sin) (sout : Sout) (init : rel_inv sin sout) (T : UU0)
      (cmd : Fin T) (req : requirement cin sin cmd),
    pre (cout |~ compo T cmd) sout /\
    forall (t : T) (sout' : Sout),
      post (cout |~ (compo T cmd : M _)) sout t sout' ->
      promise cin sin cmd t /\
        rel_inv (state_update cin sin cmd t) sout'.

(* TODO: Delete this section. *)
Section correct_component_views.
Context {Fx Fin Fout : effect} `{Fout -<? Fx} {M : freerMonad Fx}.
Context {Sin Sout : UU0} (compo : component (M:=M) Fin Fx).
Context (cin : contract Fin Sin) (cout : contract Fout Sout).
Context (rel_inv : Sin -> set Sout).
Hypothesis compo_ok : correct_component compo cin cout rel_inv.

Local Open Scope classical_set_scope.

Lemma correct_pre sin T (cmd : Fin T) :
  requirement cin sin cmd -> rel_inv sin `<=` pre (cout |~ compo T cmd).
Proof. by move=> req sout inv; case: (compo_ok sin sout inv T cmd req). Qed.

Lemma correct_post sin sout T (cmd : Fin T) t sout' :
  rel_inv sin sout -> requirement cin sin cmd ->
  post (cout |~ compo T cmd) sout t sout' ->
  promise cin sin cmd t /\ rel_inv (state_update cin sin cmd t) sout'.
Proof.
move=> inv req run.
by case: (compo_ok sin sout inv T cmd req)=> _ /(_ t sout' run).
Qed.

End correct_component_views.
Arguments correct_pre {Fx Fin Fout _ M Sin Sout compo cin cout rel_inv}
  compo_ok sin {T} cmd.
Arguments correct_post {Fx Fin Fout _ M Sin Sout compo cin cout rel_inv}
  compo_ok {sin sout T cmd t sout'}.

(** * Vertical Composition *)
Section correct_component_denote.
Context {Fx Fin Fout : effect} `{Fout -<? Fx} {M : freerMonad Fx}.
Context {Sin Sout : Type} (compo : component (M := M) Fin Fx).
Context (cin : contract Fin Sin) (cout : contract Fout Sout).
Context (rel_inv : Sin -> Sout -> Prop).
Hypothesis compo_ok : correct_component compo cin cout rel_inv.

Lemma correct_component_denote {MI : freerMonad Fin} (A : UU0) (p : MI A)
    sin sout :
  rel_inv sin sout -> pre (cin |~ p) sin ->
  pre (cout |~ denote M compo A p) sout /\
  forall a sout', post (cout |~ denote M compo A p) sout a sout' ->
    exists sin', post (cin |~ p) sin a sin' /\ rel_inv sin' sout'.
Proof.
rewrite freer_to_hoare_component /freer_to_hoare; move: sin sout.
elim/denote_ind2: _=> [X x | X Y h1 h2 k1 k2 IHh IHk | X cmd] sin sout inv Hy.
- by split=> // ?? [<- <-]; exists sin.
- case: Hy IHh=> Hpr Hpo=> /(_ _ _ inv Hpr) [pre post]; split.
  + by split=> // x ? /post [?] [Hpo'] Hr; move: IHk=> /(_ x _ _ Hr);
      case; [ exact: Hpo | done ].
  + move=> ?? [x] [?] [Hpo' Kpo1].
    have [sin' [Hpo2 Hr]] := post _ _ Hpo'.
    have [Kpr1 Kpo2] := IHk _ _ _ Hr (Hpo _ _ Hpo2).
    have [sin'' [*]] := Kpo2 _ _ Kpo1.
    by exists sin''; split=> //; exists x, sin'.
- have [? post_c] := compo_ok sin sout inv X cmd Hy.
  split=> //= a? /post_c [??].
  pose s := state_update cin sin cmd a.
  by exists s; split.
Qed.

End correct_component_denote.
Arguments correct_component_denote {Fx Fin Fout _ M Sin Sout compo cin cout
  rel_inv} compo_ok {MI A p sin sout}.

Definition vcomp {Fin Fmid Fx : effect} {MM : freerMonad Fmid}
    {M : freerMonad Fx} (compo1 : component (M := MM) Fin Fmid)
    (compo2 : component (M := M) Fmid Fx) : component (M := M) Fin Fx :=
  fun _ cmd => denote M compo2 _ (compo1 _ cmd).

Lemma correct_component_vcomp {Fx Fin Fmid Fout : effect} `{Fout -<? Fx}
    {MM : freerMonad Fmid} {M : freerMonad Fx} {Sin Smid Sout : UU0}
    (compo1 : component (M := MM) Fin Fmid)
    (compo2 : component (M := M) Fmid Fx)
    (cin : contract Fin Sin) (cmid : contract Fmid Smid)
    (cout : contract Fout Sout)
    (R1 : Sin -> set Smid) (R2 : Smid -> set Sout) :
  correct_component compo1 cin cmid R1 ->
  correct_component compo2 cmid cout R2 ->
  correct_component (vcomp compo1 compo2) cin cout
    (fun sin sout => exists smid, R1 sin smid /\ R2 smid sout).
Proof.
move=> ok1 ok2 ?? [?] [inv1 inv2] ?? req.
have [pre1 post1] := ok1 _ _ inv1 _ _ req.
have [? post2] := correct_component_denote ok2 inv2 pre1.
split=> // ?? /post2 [s] [/post1] [???].
by split=> //; exists s.
Qed.

(** * Horizontal Composition *)

(** [hcomp hf hg] handles the commands of [F + G]: those of [F] with [hf],
    those of [G] with [hg].  The sum has to be the concrete [eplus]: a
    handler gives a result for every command, and [[:: F; G] -<< Fin] does
    not say that [Fin] has no other commands. *)
Definition hcomp {F G : effect} {M : UU0 -> UU0} (hf : F ~~> M)
    (hg : G ~~> M) : eplus F G ~~> M :=
  fun X cmd => match cmd with
  | in_left cmd => hf X cmd
  | in_right cmd => hg X cmd
  end.

(** Two components correct against the same lower contract, with the same
    relation, give a correct component for the shared contract of the sum. *)
Lemma correct_component_hcomp {Fx F G Fout : effect} `{Fout -<? Fx}
    {M : freerMonad Fx} {Sin Sout : Type}
    (compo1 : component (M := M) F Fx) (compo2 : component (M := M) G Fx)
    (cf : contract F Sin) (cg : contract G Sin) (cout : contract Fout Sout)
    (rel_inv : Sin -> Sout -> Prop) :
  correct_component compo1 cf cout rel_inv ->
  correct_component compo2 cg cout rel_inv ->
  correct_component (M := M) (hcomp compo1 compo2)
    (sharedcontractprod cf cg : contract (eplus F G) Sin) cout rel_inv.
Proof.
move=> ok1 ok2 sin sout inv T [cmd|cmd] /= [req1 req2].
- have [pre1 post1] := ok1 sin sout inv T cmd req1.
  by split=> // t sout' /post1 [prom inv']; rewrite /gen_promise.
- have [pre2 post2] := ok2 sin sout inv T cmd req2.
  by split=> // t sout' /post2 [prom inv']; rewrite /gen_promise.
Qed.
