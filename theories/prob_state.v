From HB Require Import structures.
From mathcomp Require Import boot boolp ssrnum ssralg.
From mathcomp Require Import interval_inference.
From mathcomp Require Import reals Rstruct.
From mathcomp Require Import finmap.
From infotheo Require Import realType_ext fsdist.
From monae Require Import preamble hierarchy monad_lib proba_lib state_lib.
From monae Require Import monad_transformer proba_model.
From FreerDPS Require Import init monae_extra.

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
(* probSemanticsMonad R S == prob + state, with [choice_converse], [put]      *)
(*                           distributing over choice ([put_choice]) and      *)
(*                           [put s >> Ret] injective ([put_ret_inj])         *)
(*                                                                            *)
(******************************************************************************)

HB.mixin Record isMonadProbSemantics {R : realType} (S : UU0)
    (M : UU0 -> UU0) of MonadProb R M & MonadState S M := {
  put_choice : forall s (A : UU0) (p : {prob R}) (a b : M A),
    put s >> (a <| p |> b) = (put s >> a) <| p |> (put s >> b) ;
  put_ret_inj : forall s (A : UU0) (x1 x2 : A),
    put s >> Ret x1 = put s >> Ret x2 :> M A -> x1 = x2 }.

#[short(type=probSemanticsMonad)]
HB.structure Definition MonadProbSemantics {R : realType} (S : UU0) :=
  {M of isMonadChoiceConverse R M & MonadState S M &
        isMonadProbSemantics R S M}.

Arguments put_ret_inj {_ _ _ _ _ _ _}.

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

Let choice_converseD (A : UU0) (f : A -> A) (q : {prob R}) (t1 t2 : M A) :
  f \o f = f -> q != 0%:i01 ->
  (M # f) (t1 <| q |> t2) = t1 <| q |> t2 -> (M # f) t1 = t1.
Proof.
rewrite !fmapE; move=> ff q0 /(@fixed_bind (choice_of_Type A) f _ ff) mixE.
apply/(@fixed_bind (choice_of_Type A) f _ ff)=> x xt1.
by apply: mixE; exact: (fsubsetP (finsupp_conv_subr t1 t2 q0)).
Qed.

Let injective_returnD (A : UU0) (x1 x2 : A) : Ret x1 = Ret x2 :> M A -> x1 = x2.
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

Let choice_converseS (A : UU0) (f : A -> A) (q : {prob R}) (t1 t2 : MS S N A) :
  f \o f = f -> q != 0%:i01 ->
  (MS S N # f) (t1 <| q |> t2) = t1 <| q |> t2 -> (MS S N # f) t1 = t1.
Proof.
move=> ff q0 mixE; apply: funext=> s.
have fmapS (t : MS S N A) s' :
    (MS S N # f) t s' = (N # (fun x => (f x.1, x.2))) (t s').
  by rewrite !fmapE MS_bindE; congr (_ >>= _); apply: funext=> -[].
rewrite fmapS; apply: (choice_converse (t2 := t2 s) _ _ q0).
  by apply: funext=> -[a s']; rewrite /comp /= -[f (f a)]/((f \o f) a) ff.
by rewrite -choiceSE -fmapS mixE.
Qed.

Let put_choiceS s (A : UU0) (p : {prob R}) (a b : MS S N A) :
  put s >> (a <| p |> b) = (put s >> a) <| p |> (put s >> b).
Proof. by apply: funext=> s'; rewrite choiceSE !MS_bindE /= !bindretf. Qed.

Let put_ret_injS s (A : UU0) (x1 x2 : A) :
  put s >> Ret x1 = put s >> Ret x2 :> MS S N A -> x1 = x2.
Proof.
move=> E; have := congr1 (fun m => m s) E.
rewrite /= !MS_bindE /= !bindretf /=.
by rewrite /retS /= => E'; case: (injective_return E').
Qed.

HB.instance Definition _ := isMonadChoiceConverse.Build R (MS S N)
  choice_converseS.
HB.instance Definition _ := isMonadProbSemantics.Build R S (MS S N)
  put_choiceS put_ret_injS.

End prob_state_model.
End ProbStateModel.
HB.export ProbStateModel.
