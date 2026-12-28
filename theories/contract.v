(* This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at https://mozilla.org/MPL/2.0/. *)

(* Copyright (C) 2018–2020 ANSSI *)

(** In this library, we provide the necessary material to reason about FreeSpec
    components both in isolation, and in composition.  To do that, we focus our
    reasoning principles on effs, by defining how their primitives shall
    be used, and what to expect the result computed by “correct” operational
    semantics (according to a certain definition of “correct”). *)

From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq fintype.
From FreerDPS Require Import init monae_extra effect freer mathcomp_extra.
From HB Require Import structures.

#[local]
Open Scope signature_scope.
Open Scope monae_scope.

(** * Definition *)

(** A contract dedicated to [F : effect] primarily provides two
    predicates.

    - [caller_obligation] distinguishes between primitives that can be used (by
      an impure computation), and primitives that cannot be used.
    - [callee_obligation] specifies which guarantees can be expected from
      primitives results, as computed by a “good” operational semantics.

    Both [caller_obligation] and [callee_obligation] model properties that may
    vary in time, e.g., a primitive may be forbidden at a given time, but
    authorized later.  To take this possibility into account, contracts are
    parameterized by what we have called a “witness.”  A witness is a term which
    describes the necessary information of the past, and allows for taking
    decision for the present.  It can be seen as an abstraction of the concrete
    state of the effect implementor.

    To keep this state up-to-date after each primitive interpretation,
    contracts also define a dedicated function [state_update]. *)
Declare Scope contract_scope.

Record contract (F : effect) (T : Type) : Type := make_contract {
  state_update : T -> forall U : Type, F U -> U -> T ;
  requirement : T -> forall U : Type, F U -> Prop ;
  promise : T -> forall U : Type, F U -> U -> Prop }.

Arguments make_contract [F T] (_ _ _).
Arguments state_update [F T] (c _) [U] (_ _).
Arguments requirement [F T] (c _) [U] (_).
Arguments promise [F T] (c _) [U] (_ _).

Bind Scope contract_scope with contract.

(** The most simple contract we can define is the one that requires
    anything both for the impure computations which uses the primitives of a
    given effect, and for the operational semantics which compute results for
    these primitives. *)

Definition const_witness {F : effect} {S : Type}
    (s : S) (T : Type) (cmd : F T) (t : T) : S :=
  s.

Definition no_requirement {F : effect} {S : Type}
    (s : S) (T : Type) (cmd : F T) : Prop :=
  True.

Definition no_promise {F : effect} {S : Type}
    (s : S) (T : Type) (cmd : F T) (t : T) : Prop :=
  True.

Definition no_contract (F : effect) : contract F unit :=
  make_contract const_witness no_requirement no_promise.

(** A similar —and as simple— contract is the one that forbids the use of a
    given effect. *)

Definition do_no_use {F : effect} {S : Type}
    (s : S) (T : Type) (cmd : F T) : Prop :=
  False.


Definition forbid_specs (F : effect) : contract F unit :=
  {|
    state_update := const_witness
   ; requirement := do_no_use
   ; promise := no_promise
   |}.

(** * Composing Contracts *)

(** As we compose effs and operational semantics, we can easily compose
    contracts together. Given the members [Fs] of a strict composite
    [Fs -<< Fx], if we can reason about them independently (e.g., the
    caller obligations of one member do not vary when we use another),
    then a contract for each member gives a contract for [Fx]. *)

Definition gen_state_update {Fx F : effect} `{F -<? Fx}
    {S T : Type} (c : contract F S)
    (s : S) (cmd : Fx T) (t : T)
  : S :=
  if prj cmd is Some cmd then state_update c s cmd t else s.
Arguments gen_state_update : simpl never.

Definition gen_requirement [Fx F] `{F -<? Fx}
    {S T : Type} (c : contract F S)
    (s :  S) (cmd : Fx T)
  : Prop :=
  if prj cmd is Some cmd then requirement c s cmd else True.

Definition gen_promise [Fx F] `{F -<? Fx}
    {S T : Type} (c : contract F S)
    (s :  S) (cmd : Fx T) (t : T)
  : Prop :=
  if prj cmd is Some cmd then promise c s cmd t else True.

(** The first composition operator shares the witness state among the
    members of a strict composite [Fs -<< Fx].  Each member keeps a contract over its own effect; [contracts S Fs]
    lists them, in the order of [Fs]. *)
Inductive contracts (S : Type) : seq effect -> Type :=
| cnil : contracts S [::]
| ccons {F : effect} {Fs : seq effect} :
    contract F S -> contracts S Fs -> contracts S (F :: Fs).
Arguments cnil {S}.
Arguments ccons {S F Fs} _ _.
Bind Scope contract_scope with contracts.

(** The contract at position [n]; past the end, a contract over [eempty]. *)
Fixpoint cnth {S : Type} {Fs : seq effect} (cs : contracts S Fs) (n : nat)
  : contract (nth eempty Fs n) S :=
  match cs in contracts _ Fs return contract (nth eempty Fs n) S with
  | cnil => make_contract const_witness no_requirement no_promise
  | @ccons _ F Fs c cs =>
      match n return contract (nth eempty (F :: Fs) n) S with
      | 0%N => c
      | n'.+1%N => cnth cs n'
      end
  end.

Section shared_contract.
Context {Fx : effect} {S : Type}.

Definition shared_nil : contract Fx S :=
  make_contract const_witness no_requirement no_promise.

(** [c] handles the commands that [mF] projects, [r] the others. *)
Definition shared_cons {F : effect} (mF : F -<? Fx) (c : contract F S)
    (r : contract Fx S) : contract Fx S :=
  {| state_update := fun (s : S) (T : Type) (cmd : Fx T) (t : T) =>
       if @prj _ _ mF _ cmd is Some cmd' then state_update c s cmd' t
       else state_update r s cmd t ;
     requirement := fun (s : S) (T : Type) (cmd : Fx T) =>
       if @prj _ _ mF _ cmd is Some cmd' then requirement c s cmd'
       else requirement r s cmd ;
     promise := fun (s : S) (T : Type) (cmd : Fx T) (t : T) =>
       if @prj _ _ mF _ cmd is Some cmd' then promise c s cmd' t
       else promise r s cmd t |}.

(** The projections of the members after the first one. *)
Definition mp_tail {F : effect} {Fs : seq effect}
    (mp : forall i : 'I_(size (F :: Fs)), nth eempty (F :: Fs) i -<? Fx)
  : forall i : 'I_(size Fs), nth eempty Fs i -<? Fx :=
  fun i => match i as i0 return nth eempty Fs i0 -<? Fx with
           | Ordinal k Hk => mp (@Ordinal (size (F :: Fs)) k.+1 Hk)
           end.
Arguments mp_tail {F Fs} mp i /.

Fixpoint shared_rec {Fs : seq effect} (cs : contracts S Fs)
  : (forall i : 'I_(size Fs), nth eempty Fs i -<? Fx) -> contract Fx S :=
  match cs in contracts _ Fs
    return (forall i : 'I_(size Fs), nth eempty Fs i -<? Fx) -> contract Fx S
  with
  | cnil => fun _ => shared_nil
  | @ccons _ F Fs c cs => fun mp =>
      shared_cons (mp (@Ordinal (size (F :: Fs)) 0 isT)) c
        (shared_rec cs (mp_tail mp))
  end.

(** A command no member projects leaves the witness unchanged. *)
Lemma shared_rec_none {Fs} (cs : contracts S Fs) mp X (cmd : Fx X) :
  (forall j, @prj _ _ (mp j) _ cmd = None) ->
  forall s, [/\ forall t, state_update (shared_rec cs mp) s cmd t = s,
               requirement (shared_rec cs mp) s cmd &
               forall t, promise (shared_rec cs mp) s cmd t].
Proof.
elim: cs mp=> [|F Fs' c cs IH] mp Hn s; first by [].
rewrite /= Hn.
have Hn' (j : 'I_(size Fs')) : @prj _ _ (mp_tail mp j) _ cmd = None.
  by case: j=> k Hk; exact (Hn (@Ordinal (size (F :: Fs')) k.+1 Hk)).
exact: IH.
Qed.

(** A command of the member [i] is handled by the contract of [i]. *)
Lemma shared_rec_inj {Fs} (cs : contracts S Fs) mp (i : 'I_(size Fs))
    (p : nth eempty Fs i -< Fx) X (cmd : nth eempty Fs i X) :
  @prj _ _ (mp i) _ (@inj _ _ p _ cmd) = Some cmd ->
  (forall j, i != j -> @prj _ _ (mp j) _ (@inj _ _ p _ cmd) = None) ->
  forall s,
  [/\ forall t, state_update (shared_rec cs mp) s (inj cmd) t =
                state_update (cnth cs i) s cmd t,
      requirement (shared_rec cs mp) s (inj cmd) =
        requirement (cnth cs i) s cmd &
      forall t, promise (shared_rec cs mp) s (inj cmd) t =
                promise (cnth cs i) s cmd t].
Proof.
elim: cs mp i p cmd=> [|F Fs' c cs IH] mp [[|i] Hi] //= p cmd H1 H2 s.
  by rewrite (bool_irrelevance Hi isT) in H1; rewrite H1.
rewrite (H2 (@Ordinal (size (F :: Fs')) 0 isT)) //.
have Hn (j : 'I_(size Fs')) : @Ordinal _ i Hi != j ->
    @prj _ _ (mp_tail mp j) _ (@inj _ _ p _ cmd) = None.
  by case: j=> k Hk ij; exact (H2 (@Ordinal (size (F :: Fs')) k.+1 Hk) ij).
exact: IH (mp_tail mp) (@Ordinal _ i Hi) p cmd H1 Hn s.
Qed.

End shared_contract.

Definition shared {Fx : effect} {Fs : seq effect} `{sp : Fs -<< Fx}
    {S : Type} (cs : contracts S Fs) : contract Fx S :=
  shared_rec cs (fun i => @may_prov _ _ (sp_prov sp i)).
Arguments shared {Fx Fs sp S} cs.

(** [c1 -^- c2 -^- c3] lists the members of a strict composite; the last
    one, and the whole list, are coerced. *)
Definition csingle {F : effect} {S : Type} (c : contract F S)
  : contracts S [:: F] := ccons c cnil.
Coercion csingle : contract >-> contracts.
Coercion shared : contracts >-> contract.

Infix "-^-" := ccons (at level 20, right associativity) : contract_scope.

(** The product composition gives each member its own witness.
    [pcontracts Fs W] lists the members, built from the left: [W] is the
    product of their witnesses, nested to the left, and [Fs] lists their
    effects in reverse order (the last member added comes first). *)
Inductive pcontracts : seq effect -> Type -> Type :=
| psingle {F : effect} {W : Type} : contract F W -> pcontracts [:: F] W
| psnoc {Fs : seq effect} {W : Type} {F : effect} {T : Type} :
    pcontracts Fs W -> contract F T -> pcontracts (F :: Fs) (W * T).
Arguments psingle {F W} _.
Arguments psnoc {Fs W F T} _ _.
Bind Scope contract_scope with pcontracts.

Section product_contract.
Context {Fx : effect}.

(** A contract over a member, read on the whole composite. *)
Definition gen_contract {F : effect} (mF : F -<? Fx) {W : Type}
    (c : contract F W) : contract Fx W :=
  make_contract
    (fun (s : W) (U : Type) (cmd : Fx U) (t : U) =>
       @gen_state_update _ _ mF _ _ c s cmd t)
    (fun (s : W) (U : Type) (cmd : Fx U) =>
       @gen_requirement _ _ mF _ _ c s cmd)
    (fun (s : W) (U : Type) (cmd : Fx U) (t : U) =>
       @gen_promise _ _ mF _ _ c s cmd t).

(** [c] handles the commands that [mF] projects, on the second component
    of the witness; [r] the others, on the first component. *)
Definition prod_snoc {F : effect} {W T : Type} (r : contract Fx W)
    (mF : F -<? Fx) (c : contract F T) : contract Fx (W * T) :=
  {| state_update := fun (s : W * T) (U : Type) (cmd : Fx U) (t : U) =>
       if @prj _ _ mF _ cmd is Some cmd' then (s.1, state_update c s.2 cmd' t)
       else (state_update r s.1 cmd t, s.2) ;
     requirement := fun (s : W * T) (U : Type) (cmd : Fx U) =>
       if @prj _ _ mF _ cmd is Some cmd' then requirement c s.2 cmd'
       else requirement r s.1 cmd ;
     promise := fun (s : W * T) (U : Type) (cmd : Fx U) (t : U) =>
       if @prj _ _ mF _ cmd is Some cmd' then promise c s.2 cmd' t
       else promise r s.1 cmd t |}.

Fixpoint prod_rec {Fs : seq effect} {W : Type} (cs : pcontracts Fs W)
  : (forall i : 'I_(size Fs), nth eempty Fs i -<? Fx) -> contract Fx W :=
  match cs in pcontracts Fs W
    return (forall i : 'I_(size Fs), nth eempty Fs i -<? Fx) -> contract Fx W
  with
  | @psingle F W c => fun mp => gen_contract (mp (@Ordinal 1 0 isT)) c
  | @psnoc Fs W F T cs c => fun mp =>
      prod_snoc (prod_rec cs (mp_tail mp))
        (mp (@Ordinal (size (F :: Fs)) 0 isT)) c
  end.

End product_contract.

Definition contractprod {Fx : effect} {Fs : seq effect} `{sp : Fs -<< Fx}
    {W : Type} (cs : pcontracts Fs W) : contract Fx W :=
  prod_rec cs (fun i => @may_prov _ _ (sp_prov sp i)).
Arguments contractprod {Fx Fs sp W} cs.

(** [c1 -*- c2 -*- c3] has witness [W1 * W2 * W3]; the first member, and
    the whole list, are coerced. *)
Coercion psingle : contract >-> pcontracts.
Coercion contractprod : pcontracts >-> contract.

Infix "-*-" := psnoc (at level 21, left associativity) : contract_scope.
(** * Contract By Example *)

(** Finally, and as an example, we define a contract for the effect
    [STORE s] we discuss in [FreerDPS.Freer].

    For [STORE s], the best witness is the actual value of the mutable
    variable.  Therefore, the contract for [STORE s] may be [specs (STORE
    s) s], and the witness will be updated after each [Put] call. *)

Definition store_update (S : Type) :=
  fun (s : S) (T : Type) (cmd : STORE S T) (_ : T) =>
    match cmd with
    | Get => s
    | Put s' => s'
    end.

(** Assuming the mutable variable is being initialized prior to any impure
    computation interpretation, we do not have any obligations over the use of
    [STORE s] primitives.  We will get back to this assertion once we have
    defined our contract, but in the meantime, we define its callee obligation.

    The logic of these callee obligations is as follows: [Get] is expected to
    produce a result strictly equivalent to the witness, and we do not have any
    obligations about the result of [Put] (which belongs to [unit] anyway, so
    there is not much to tell). *)

Definition o_callee_store (S : Type) (x : S) :
    forall T, STORE S T -> T -> Prop :=
  fun T cmd =>
    match cmd in STORE _ T return T -> Prop with
    | Get => fun x' => x = x'
    | Put _ => fun _ => True
    end.

(** The actual contract can therefore be defined as follows: *)

Definition store_specs (S : Type) : contract (STORE S) S := make_contract
  (store_update S) no_requirement (o_callee_store S).

(** Now, as we briefly mentionned, this contract allows for reasoning about an
    impure computation which uses the [STORE s] effect, assuming the mutable,
    global variable has been initialized.  We can define another contract that
    does not rely on such assumption, and on the contrary, requires an impure
    computation to initialize the variable prior to using it.

    In this context, the witness can solely be a boolean which tells if the
    variable has been initialized, and the [promise] will require the
    witness to be [true] to authorize a call of [Get].

    This is one of the key benefits of the FreeSpec approach: because the
    contracts are defined independently from impure computations and
    effs, we can actually define several contracts to consider
    different set of hypotheses. *)


Section contract_helpers.
Context {Fx F : effect} `{F -< Fx} {S : Type} {X Y : Type}
    (c : contract F S) (s s' : S) (cmd : F X) (cmd' : F Y)
    (x : X) (concl : Prop).

Local Abbreviation inj := (inj (Fx:=Fx)).

Lemma provided_callerP :
  gen_requirement c s (inj cmd)
  <-> requirement c s cmd.
Proof.
by rewrite /gen_requirement !injK_Some.
Qed.

Lemma provided_calleeP :
  (s' = gen_state_update c s (inj cmd) x /\ gen_promise c s (inj cmd) x )
  <-> (s' = state_update c s cmd x /\ promise c s cmd x) .
Proof.
by split; rewrite /gen_promise /gen_state_update !injK_Some.
Qed.

End contract_helpers.

Section contract_distinguish_helpers.
Context {Fx F G : effect} `{F -<? Fx} `{G -< Fx}
    `{Distinguish Fx G F}
    {S : Type} {X : Type} (c : contract F S) (s s' : S) (cmd : G X) (x : X).

Local Abbreviation inj := (inj (Fx:=Fx)).

Lemma distinguished_caller :
  gen_requirement c s (inj cmd).
Proof.
by rewrite /gen_requirement injK_None.
Qed.

Lemma distinguished_callee :
  (s' = gen_state_update c s (inj cmd) x /\ gen_promise c s (inj cmd) x)
  <-> s' = s.
Proof.
rewrite /gen_state_update /gen_promise injK_None.
by split=> [[-> _] | ->].
Qed.
End contract_distinguish_helpers.
