(* This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at https://mozilla.org/MPL/2.0/. *)

(* Copyright (C) 2018–2020 ANSSI *)

From HB Require Import structures.
From mathcomp Require Import ssreflect ssrfun.
From monae Require Import preamble hierarchy monad_model monad_transformer.
From FreerDPS Require Import init effect freer contract hoare component.

(** In FreeSpec, there is no particular semantics attached to the primitives
    of an effect.  Once an effect has been defined, we can provide one (or
    more) operational semantics to interpret its primitives. *)

(** * Definition *)

(** An operational [semantics] for the effect [F] is coinductively defined as
    a function which interprets any primitive of [F], and produces both a
    result and the semantics to use for the next primitive.  This is
    necessary to model impurity: the same primitive may or may not return the
    same result when called several times. *)

CoInductive semantics (F : effect) : Type :=
| mk_semantics (f : forall A : Type, F A -> A * semantics F).

Arguments mk_semantics [F] (f).

Declare Scope semantics_scope.
Bind Scope semantics_scope with semantics.
Delimit Scope semantics_scope with semantics.

Definition run_effect {F : effect} {A : UU0} (sem : semantics F)
    (cmd : F A) : A * semantics F :=
  let: mk_semantics f := sem in f A cmd.

Definition eval_effect {F : effect} {A : UU0} (sem : semantics F)
    (cmd : F A) : A :=
  (run_effect sem cmd).1.

Definition exec_effect {F : effect} {A : UU0} (sem : semantics F)
    (cmd : F A) : semantics F :=
  (run_effect sem cmd).2.

Lemma run_effectE {F : effect} {A : UU0} (sem : semantics F) (cmd : F A) :
  run_effect sem cmd = (eval_effect sem cmd, exec_effect sem cmd).
Proof. by rewrite /eval_effect /exec_effect; case: run_effect. Qed.

Definition eempty_semantics : semantics eempty :=
  mk_semantics (fun (A : UU0) (cmd : eempty A) =>
    match cmd return A * semantics eempty with end).

(** We also provide a semantics for the [STORE S] effect. *)

CoFixpoint store {S : UU0} (s : S) : semantics (STORE S) :=
  mk_semantics (fun (A : UU0) (cmd : STORE S A) =>
    match cmd in STORE _ A return A * semantics (STORE S) with
    | Get => (s, store s)
    | Put s' => (tt, store s')
    end).

(** Operational semantics can be composed horizontally with [semprod]. *)

CoFixpoint semprod {F E : effect} (sem_f : semantics F)
    (sem_e : semantics E) : semantics (eplus F E) :=
  mk_semantics (fun (A : UU0) (cmd : eplus F E A) =>
    match cmd with
    | in_left cmd =>
        let: (x, next) := run_effect sem_f cmd in (x, semprod next sem_e)
    | in_right cmd =>
        let: (x, next) := run_effect sem_e cmd in (x, semprod sem_f next)
    end).

Infix "*" := semprod : semantics_scope.

(** * Interpreting Impure Computations *)

Definition effect_to_state {F : effect} {M : stateMonad (semantics F)} :
    F ~~> M :=
  fun A cmd => get >>= fun sem : semantics F =>
    put (exec_effect sem cmd) >> (Ret (eval_effect sem cmd) : M A).

Section run_freer.
Context {F : effect} {M : freerMonad F}.

Definition run_freer {A : UU0} (sem : semantics F) (p : M A) :
    A * semantics F :=
  denote (StateMonad.acto _) effect_to_state A p sem.

Definition eval_freer {A : UU0} (sem : semantics F) (p : M A) : A :=
  (run_freer sem p).1.

Definition exec_freer {A : UU0} (sem : semantics F) (p : M A) :
    semantics F :=
  (run_freer sem p).2.

Lemma run_freer_ret {A : UU0} (sem : semantics F) (x : A) :
  run_freer sem (Ret x : M A) = (x, sem).
Proof. by rewrite /run_freer denote_ret. Qed.

Lemma run_freer_bind {A B : UU0} (sem : semantics F) (p : M A)
    (f : A -> M B) :
  run_freer sem (p >>= f) =
  let: (x, next) := run_freer sem p in run_freer next (f x).
Proof.
rewrite /run_freer denote_bind state_bindE /= up_compE.
by case: (run_freer sem p).
Qed.

Lemma run_freer_trigger {A : UU0} (sem : semantics F) (cmd : F A) :
  run_freer sem (freer.trigger A cmd : M A) = run_effect sem cmd.
Proof.
by rewrite /run_freer denote_trigger /effect_to_state state_bindE up_compE /=
  run_effectE.
Qed.

End run_freer.

(** * In-place Primitives Handling *)

Section with_semantics.
Context {Fx G : effect} {M : freerMonad (eplus Fx G)} {N : freerMonad Fx}.

Definition with_semantics_handler :
    eplus Fx G ~~> stateT (semantics G) N :=
  fun A cmd =>
    match cmd with
    | in_left cmd => liftS (freer.trigger A cmd : N A)
    | in_right cmd => effect_to_state A cmd
    end.

Definition with_semantics {A : UU0} (sem : semantics G) (p : M A) : N A :=
  denote _ with_semantics_handler A p sem >>= fun res => Ret res.1.

End with_semantics.

(** [with_store] locally provides a mutable variable. *)

Definition with_store {Fx : effect} {S : Type}
    {M : freerMonad (eplus Fx (STORE S))} {N : freerMonad Fx} {A : UU0}
    (s : S) (p : M A) : N A :=
  with_semantics (store s) p.

(** * Semantics Compliance *)

(** A semantics [sem] complies with a contract [c] from the witness [s] if it
    computes results which satisfy the promise of [c] for the primitives
    which satisfy the requirement of [c], and if the semantics it produces
    complies with [c] from the updated witness. *)

CoInductive compliant_semantics {Fx F : effect} `{F -<? Fx} {S : Type}
    (c : contract F S) : S -> semantics Fx -> Prop :=
| compliant_semantics_rec (s : S) (sem : semantics Fx)
    (callee : forall (A : Type) (cmd : Fx A),
      gen_requirement c s cmd -> gen_promise c s cmd (eval_effect sem cmd))
    (next : forall (A : Type) (cmd : Fx A),
      gen_requirement c s cmd ->
      compliant_semantics c (gen_state_update c s cmd (eval_effect sem cmd))
        (exec_effect sem cmd)) :
  compliant_semantics c s sem.

Section compliant_semantics_facts.
Context {Fx F : effect} `{F -<? Fx} {S : Type} (c : contract F S).

Lemma compliant_semantics_promise (s : S) (sem : semantics Fx)
    {A : UU0} (cmd : Fx A) (req : gen_requirement c s cmd) :
  compliant_semantics c s sem -> gen_promise c s cmd (eval_effect sem cmd).
Proof. by move=> comp; case: s sem / comp req => s sem callee _ /callee. Qed.

Lemma compliant_semantics_next (s : S) (sem : semantics Fx)
    {A : UU0} (cmd : Fx A) (req : gen_requirement c s cmd) :
  compliant_semantics c s sem ->
  compliant_semantics c (gen_state_update c s cmd (eval_effect sem cmd))
    (exec_effect sem cmd).
Proof. by move=> comp; case: s sem / comp req => s sem _ next /next. Qed.

End compliant_semantics_facts.

Arguments compliant_semantics_promise {Fx F _ S c s sem A cmd} req comp.
Arguments compliant_semantics_next {Fx F _ S c s sem A cmd} req comp.

Lemma no_contract_compliant_semantics {Fx F : effect} `{F -<? Fx}
    (u : unit) (sem : semantics Fx) :
  compliant_semantics (no_contract F) u sem.
Proof.
move: u sem; cofix no_contract_compliant=> u sem.
constructor=> A cmd _.
  by rewrite /gen_promise; case: prj.
exact: no_contract_compliant.
Qed.

(** Semantics obtained from the [store] function comply with [store_specs]. *)

Lemma store_complies_to_store_specs {S : UU0} (s : S) :
  compliant_semantics (store_specs S) s (store s).
Proof.
move: s; cofix store_compliant=> s.
constructor=> A cmd _.
- by case: cmd.
- by case: A / cmd=> [|s']; apply: store_compliant.
Qed.

Section instrument.
Context {Fx F : effect} `{F -<? Fx} {S : Type} (c : contract F S).

Definition instrument_effect {N : stateMonad (S * semantics Fx)} :
    Fx ~~> N :=
  fun A cmd => get >>= fun '(s, sem) =>
    put (gen_state_update c s cmd (eval_effect sem cmd), exec_effect sem cmd)
      >> (Ret (eval_effect sem cmd) : N A).

Definition run_instrument {M : freerMonad Fx} {A : UU0} (s : S)
    (sem : semantics Fx) (p : M A) : A * (S * semantics Fx) :=
  denote (StateMonad.acto _) instrument_effect A p (s, sem).

Section runs.
Context {M : freerMonad Fx}.

Lemma run_instrumentE {A : UU0} (s : S) (sem : semantics Fx) (p : M A) :
  ((run_instrument s sem p).1, (run_instrument s sem p).2.2) =
  run_freer sem p.
Proof.
rewrite /run_instrument /run_freer; move: s sem.
elim/denote_ind2: _ => [B x | B C mf mi kf ki IHm IHk | B cmd] s sem.
- by [].
- rewrite !state_bindE !up_compE /= -(IHm s sem).
  by case: (mi (s, sem))=> x [s' sem'] /=; exact: IHk.
- by rewrite /instrument_effect /effect_to_state !state_bindE !up_compE.
Qed.

Lemma run_instrument_hoare {A : UU0} (s : S) (sem : semantics Fx) (p : M A) :
  compliant_semantics c s sem -> pre (c |~ p) s ->
  post (c |~ p) s (run_instrument s sem p).1 (run_instrument s sem p).2.1 /\
  compliant_semantics c (run_instrument s sem p).2.1
    (run_instrument s sem p).2.2.
Proof.
rewrite /run_instrument /freer_to_hoare; move: s sem.
elim/denote_ind2: _ => [B x | B C m h k1 k2 IHm IHk | B cmd] s sem comp.
- by [].
- rewrite state_bindE up_compE /= => -[pre_h pre_k].
  case: (IHm s sem comp pre_h); case: (m (s, sem))=> x [s' sem'] /= post_h comp'.
  have [post_k comp''] := IHk x s' sem' comp' (pre_k x s' post_h).
  by split=> //; exists x, s'.
- rewrite /instrument_effect !state_bindE !up_compE /= => req.
  split; first by split=> //; exact: compliant_semantics_promise.
  exact: compliant_semantics_next.
Qed.

End runs.

End instrument.

(** * Semantics Derivation *)

(** Given a semantics for [Fout], we derive from a component
    [c : component Fin Fout] an operational semantics for [Fin]: each
    primitive of [Fin] is interpreted by running its implementation in [c].
    [derive_semantics] composes components vertically, and [semprod]
    composes semantics horizontally. *)

CoFixpoint derive_semantics {Fin Fout : effect} {M : freerMonad Fout}
    (c : component (M := M) Fin Fout) (sem : semantics Fout) :
    semantics Fin :=
  mk_semantics (fun A cmd =>
    (eval_freer sem (c A cmd), derive_semantics c (exec_freer sem (c A cmd)))).

Section derive_semantics_facts.
Context {Fin Fout : effect} {M : freerMonad Fout}
  (c : component (M := M) Fin Fout) (sem : semantics Fout).

Lemma eval_derive_semantics {A : UU0} (cmd : Fin A) :
  eval_effect (derive_semantics c sem) cmd = eval_freer sem (c A cmd).
Proof. by []. Qed.

Lemma exec_derive_semantics {A : UU0} (cmd : Fin A) :
  exec_effect (derive_semantics c sem) cmd =
  derive_semantics c (exec_freer sem (c A cmd)).
Proof. by []. Qed.

End derive_semantics_facts.

Definition bootstrap {Fin : effect} {M : freerMonad eempty}
    (c : component (M := M) Fin eempty) : semantics Fin :=
  derive_semantics c eempty_semantics.

(** * In-place Primitives Handling *)

(** [with_component] locally provides the effect [G] within a program, its
    primitives being handled by the component [c].  [init] runs before the
    program and [final] after it. *)

Section with_component.
Context {Fx G : effect} {M : freerMonad (eplus Fx G)} {N : freerMonad Fx}.

Definition with_component_handler (c : component (M := N) G Fx) :
    eplus Fx G ~~> N :=
  fun A cmd =>
    match cmd with
    | in_left cmd => freer.trigger A cmd
    | in_right cmd => c A cmd
    end.

Definition with_component {A : UU0} (init : N unit)
    (c : component (M := N) G Fx) (final : N unit) (p : M A) : N A :=
  init >> (denote _ (with_component_handler c) A p >>= fun res =>
    final >> Ret res).

End with_component.

(** If [compo] is correct with respect to [cin] and [cout], with [rel_inv]
    relating their witnesses, then the semantics derived from [compo] and a
    semantics complying with [cout] complies with [cin]. *)

Lemma correct_component_derives_compliant_semantics {Fx Fin Fout : effect}
    `{Fout -<? Fx} {M : freerMonad Fx} {Sin Sout : Type}
    (compo : component (M := M) Fin Fx)
    (cin : contract Fin Sin) (cout : contract Fout Sout)
    (rel_inv : Sin -> Sout -> Prop)
    (correct : correct_component compo cin cout rel_inv)
    (sin : Sin) (sout : Sout) (init : rel_inv sin sout)
    (sem : semantics Fx) (comp : compliant_semantics cout sout sem) :
  compliant_semantics cin sin (derive_semantics compo sem).
Proof.
move: sin sout sem init comp.
cofix derives_compliant=> sin sout sem init comp.
constructor=> A cmd req; last first.
  apply: (derives_compliant _ (run_instrument cout sout sem (compo A cmd)).2.1).
    have [pre_c post_c] := correct sin sout init A cmd req.
    have [_ inv_next] :=
      post_c _ _ (run_instrument_hoare cout sout sem _ comp pre_c).1.
    by rewrite eval_derive_semantics /eval_freer -(run_instrumentE cout sout).
  have [pre_c _] := correct sin sout init A cmd req.
  rewrite /exec_freer -(run_instrumentE cout sout).
  exact: (run_instrument_hoare cout sout sem _ comp pre_c).2.
have [pre_c post_c] := correct sin sout init A cmd req.
have [promise_x _] :=
  post_c _ _ (run_instrument_hoare cout sout sem _ comp pre_c).1.
by rewrite eval_derive_semantics /eval_freer -(run_instrumentE cout sout).
Qed.
