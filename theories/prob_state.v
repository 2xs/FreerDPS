From HB Require Import structures.
From mathcomp Require Import boot boolp functions ssrnum ssralg.
From mathcomp Require Import interval_inference.
From mathcomp Require Import unstable reals Rstruct.
From mathcomp Require Import finmap.
From infotheo Require Import realType_ext fsdist.
From monae Require Import preamble hierarchy monad_lib proba_lib state_lib.
From monae Require Import monad_transformer proba_model.
From FreerDPS Require Import init.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope proba_monad_scope.
Local Open Scope reals_ext_scope.
Local Open Scope ring_scope.
Local Open Scope monae_scope.
Import GRing.Theory.

(******************************************************************************)
(* State and probabilistic choice.                                            *)
(*                                                                            *)
(*            retInjMonad == a monad where returning different values gives *)
(*                           different programs ([injective_return])          *)
(*  choiceConverseMonad R == a prob monad where a choice with weight q != 0   *)
(*                           cannot hide what its first branch does           *)
(*                           ([choice_converse])                              *)
(*    probConverseMonad R == both                                             *)
(* probSemanticsMonad R S == prob + state, with [choice_converse], [put]      *)
(*                           distributing over choice ([put_choice]) and      *)
(*                           [put s >> Ret] injective ([put_ret_inj])         *)
(*                                                                            *)
(* These are not equations: the one-point model satisfies every law of        *)
(* monae, and there [Ret true = Ret false].  monae states the same kind of     *)
(* properties as hypotheses in applications/example_spark.v                    *)
(* ([injective_return], [idempotent_converse]).                                *)
(*                                                                            *)
(* [injective_return] does not lift through state: over an empty state type    *)
(* every program is equal.  [probSemanticsMonad] carries [put_ret_inj]         *)
(* instead, which lifts.                                                       *)
(*                                                                            *)
(* Instances: monae's finitely supported distributions are a                  *)
(* probConverseMonad, and state over any probConverseMonad is a                *)
(* probSemanticsMonad.                                                         *)
(******************************************************************************)

HB.mixin Record isMonadChoiceConverse (R : realType) (M : UU0 -> UU0)
    of MonadProb R M := {
  choice_converse : forall (B : UU0) (g : B -> B) (q : {prob R}) (t1 t2 : M B),
    g \o g = g -> q != 0%:i01 ->
    (t1 <| q |> t2) >>= (Ret \o g) = t1 <| q |> t2 ->
    t1 >>= (Ret \o g) = t1 }.

#[short(type=choiceConverseMonad)]
HB.structure Definition MonadChoiceConverse (R : realType) :=
  {M of isMonadChoiceConverse R M}.

HB.mixin Record isMonadRetInj (M : UU0 -> UU0) of Monad M := {
  injective_return : forall (C : UU0) (x1 x2 : C),
    Ret x1 = Ret x2 :> M C -> x1 = x2 }.

#[short(type=retInjMonad)]
HB.structure Definition MonadRetInj := {M of isMonadRetInj M}.

#[short(type=probConverseMonad)]
HB.structure Definition MonadProbConverse (R : realType) :=
  {M of isMonadChoiceConverse R M & isMonadRetInj M}.

HB.mixin Record isMonadProbSemantics (R : realType) (S : UU0)
    (M : UU0 -> UU0) of MonadProb R M & MonadState S M := {
  put_choice : forall s (A : UU0) (p : {prob R}) (a b : M A),
    put s >> (a <| p |> b) = (put s >> a) <| p |> (put s >> b) ;
  put_ret_inj : forall s (C : UU0) (x1 x2 : C),
    put s >> Ret x1 = put s >> Ret x2 :> M C -> x1 = x2 }.

#[short(type=probSemanticsMonad)]
HB.structure Definition MonadProbSemantics (R : realType) (S : UU0) :=
  {M of isMonadChoiceConverse R M & MonadState S M &
        isMonadProbSemantics R S M}.

Module ProbConvModel.
Section prob_conv_model.
Variable R : realType.
Local Notation M := (MonadProbModel.acto R).

(* For an idempotent [g], [d] is unchanged by [g] exactly when [g] fixes
   every point of its support. *)
Let fixed_bind (B : choiceType) (g : B -> B) (d : R.-dist B) : g \o g = g ->
  (d >>= (fun x => fsdist1 (g x)))%fsdist = d <->
  {in finsupp d, forall x, g x = x}.
Proof.
move=> gg; split=> [dE x xd|gfix].
  apply/eqP; apply: contraTT xd => gx.
  rewrite memNfinsupp -dE fsdistbindE; apply/eqP; apply: big1_seq=> a _.
  rewrite fsdist10 ?mulr0 //; apply/eqP=> xga; move/eqP: gx; apply.
  by rewrite xga -[g (g a)]/((g \o g) a) gg.
rewrite -[RHS]fsdistbind1; apply: fsdist_ext=> x; rewrite !fsdistbindE.
by apply: eq_big_seq=> a ad; rewrite gfix.
Qed.

Let choice_converseD (B : UU0) (g : B -> B) (q : {prob R}) (t1 t2 : M B) :
  g \o g = g -> q != 0%:i01 ->
  (t1 <| q |> t2) >>= (Ret \o g) = t1 <| q |> t2 ->
  t1 >>= (Ret \o g) = t1.
Proof.
move=> gg q0 /(@fixed_bind (choice_of_Type B) g _ gg) mixE.
apply/(@fixed_bind (choice_of_Type B) g _ gg)=> x xt1.
by apply: mixE; exact: (fsubsetP (finsupp_conv_subr t1 t2 q0)).
Qed.

Let injective_returnD (C : UU0) (x1 x2 : C) : Ret x1 = Ret x2 :> M C -> x1 = x2.
Proof. exact: fsdist1_inj. Qed.

HB.instance Definition _ := isMonadChoiceConverse.Build R M choice_converseD.
HB.instance Definition _ := isMonadRetInj.Build M injective_returnD.

End prob_conv_model.
End ProbConvModel.
HB.export ProbConvModel.

Module ProbStateModel.
Section prob_state_model.
Context {R : realType} (S : UU0) (N : probConverseMonad R).

Let choiceS (p : {prob R}) (A : UU0) (m1 m2 : MS S N A) : MS S N A :=
  fun s => m1 s <| p |> m2 s.

Let choiceS1 (A : UU0) (a b : MS S N A) : choiceS 1%:i01 a b = a.
Proof. by apply: funext=> s; exact: choice1. Qed.

Let choiceSC (A : UU0) p (a b : MS S N A) :
  choiceS p a b = choiceS (p%:num.~%:i01) b a.
Proof. by apply: funext=> s; exact: choiceC. Qed.

Let choiceSmm (A : UU0) p : idempotent_op (@choiceS p A).
Proof. by move=> a; apply: funext=> s; exact: choicemm. Qed.

Let choiceSA (A : UU0) (p q : {prob R}) (a b c : MS S N A) :
  choiceS p a (choiceS q b c) =
  choiceS [s_of p, q] (choiceS [r_of p, q] a b) c.
Proof. by apply: funext=> s; exact: choiceA. Qed.

HB.instance Definition _ := isMonadConvex.Build R (MS S N)
  choiceS choiceS1 choiceSC choiceSmm choiceSA.

Let bindDl p :
  BindLaws.left_distributive (@hierarchy.bind (MS S N)) (choice p).
Proof.
by move=> A B m1 m2 k; apply: funext=> s; rewrite !MS_bindE choice_bindDl.
Qed.

HB.instance Definition _ := isMonadProb.Build R (MS S N) bindDl.

Let choiceSE (A : UU0) p (a b : MS S N A) s : (a <| p |> b) s = a s <| p |> b s.
Proof. by []. Qed.

Let choice_converseS (B : UU0) (g : B -> B) (q : {prob R}) (t1 t2 : MS S N B) :
  g \o g = g -> q != 0%:i01 ->
  (t1 <| q |> t2) >>= (Ret \o g) = t1 <| q |> t2 ->
  t1 >>= (Ret \o g) = t1.
Proof.
move=> gg q0 mixE; apply: funext=> s.
pose g' (x : B * S) := (g x.1, x.2).
have g'g' : g' \o g' = g'.
  apply: funext=> -[b s']; rewrite /g' /comp /=; congr pair.
  exact: (congr1 (fun f => f b) gg).
have bindE (t : MS S N B) s' : (t >>= (Ret \o g)) s' = t s' >>= (Ret \o g').
  by rewrite MS_bindE; congr (_ >>= _); apply: funext=> -[].
rewrite bindE; have := congr1 (fun m => m s) mixE; rewrite /= bindE choiceSE.
exact: (choice_converse _ _ _ _ _ g'g' q0).
Qed.

Let put_choiceS s (A : UU0) (p : {prob R}) (a b : MS S N A) :
  put s >> (a <| p |> b) = (put s >> a) <| p |> (put s >> b).
Proof. by apply: funext=> s'; rewrite choiceSE !MS_bindE /= !bindretf. Qed.

Let put_ret_injS s (C : UU0) (x1 x2 : C) :
  put s >> Ret x1 = put s >> Ret x2 :> MS S N C -> x1 = x2.
Proof.
move=> E; have := congr1 (fun m => m s) E.
rewrite /= !MS_bindE /= !bindretf /=.
by rewrite /retS /= => E'; case: (injective_return _ _ _ E').
Qed.

HB.instance Definition _ := isMonadChoiceConverse.Build R (MS S N)
  choice_converseS.
HB.instance Definition _ := isMonadProbSemantics.Build R S (MS S N)
  put_choiceS put_ret_injS.

End prob_state_model.
End ProbStateModel.
HB.export ProbStateModel.

Succeed Definition test (R : realType) (S : UU0) :=
  MS S (MonadProbModel.acto R) : probSemanticsMonad R S.
