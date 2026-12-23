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
    {M : freerMonad Fx} {Sin Sout : Type}
    (compo : component Fin Fx) (cin : contract Fin Sin)
    (cout : contract Fout Sout) (rel_inv : Sin -> Sout -> Prop) :
  Prop :=
  forall (sin : Sin) (sout : Sout) (init : rel_inv sin sout) (T : Type)
      (cmd : Fin T) (req : requirement cin sin cmd),
    pre (cout |~ compo T cmd) sout /\
    forall (t : T) (sout' : Sout),
      post (cout |~ (compo T cmd : M _)) sout t sout' ->
      promise cin sin cmd t /\
      rel_inv (state_update cin sin cmd t) sout'.

(** The two halves of [correct_component], for one command. *)
Section correct_component_views.
Context {Fx Fin Fout : effect} `{Fout -<? Fx} {M : freerMonad Fx}.
Context {Sin Sout : Type} (compo : component (M := M) Fin Fx).
Context (cin : contract Fin Sin) (cout : contract Fout Sout).
Context (rel_inv : Sin -> Sout -> Prop).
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

(** A program [p] over [Fin], run on a correct component, respects
    [cout] from any state related to one where [p] respects [cin], and
    each of its runs is matched by a run of [p] under [cin]. *)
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
apply: (denote_ind2 (P := fun X h1 h2 => forall sin sout, rel_inv sin sout ->
  pre h1 sin -> pre h2 sout /\ forall a sout', post h2 sout a sout' ->
    exists sin', post h1 sin a sin' /\ rel_inv sin' sout'))
  => [X x | X Y h1 h2 k1 k2 IHh IHk | X cmd] sin sout inv.
- by move=> _; split=> // a s' [<- <-]; exists sin.
- case=> pre1 post1; have [pre2 post2] := IHh _ _ inv pre1; split.
    split=> // x s1 /post2 [sin1 [/[dup] run1 /post1 pre_k inv1]].
    by case: (IHk x _ _ inv1 pre_k).
  move=> a sout' [x [s1 [/post2 [sin1 [run1 inv1]] run2]]].
  have [_ /(_ _ _ run2) [sin' [run' inv']]] := IHk x _ _ inv1 (post1 _ _ run1).
  by exists sin'; split=> //; exists x, sin1.
- move=> /= req; have [pre_c post_c] := compo_ok sin sout inv X cmd req.
  split=> // a sout' /post_c [prom inv'].
  by exists (state_update cin sin cmd a).
Qed.

End correct_component_denote.
Arguments correct_component_denote {Fx Fin Fout _ M Sin Sout compo cin cout
  rel_inv} compo_ok {MI A p sin sout}.

(** Stacking two correct components gives a correct component, with the
    composed relation. *)
Lemma correct_component_vcomp {Fx Fin Fmid Fout : effect} `{Fout -<? Fx}
    {MM : freerMonad Fmid} {M : freerMonad Fx} {Sin Smid Sout : Type}
    (compo1 : component (M := MM) Fin Fmid)
    (compo2 : component (M := M) Fmid Fx)
    (cin : contract Fin Sin) (cmid : contract Fmid Smid)
    (cout : contract Fout Sout)
    (R1 : Sin -> Smid -> Prop) (R2 : Smid -> Sout -> Prop) :
  correct_component compo1 cin cmid R1 ->
  correct_component compo2 cmid cout R2 ->
  correct_component (M := M) (fun X cmd => denote M compo2 X (compo1 X cmd))
    cin cout (fun sin sout => exists smid, R1 sin smid /\ R2 smid sout).
Proof.
move=> ok1 ok2 sin sout [smid [inv1 inv2]] T cmd req.
have [pre1 post1] := ok1 _ _ inv1 T cmd req.
have [pre2 post2] := correct_component_denote ok2 inv2 pre1.
split=> // t sout' /post2 [smid' [/post1 [prom inv1'] inv2']].
by split=> //; exists smid'.
Qed.
