From mathcomp Require Import ssreflect ssrbool seq fintype.
From monae Require Import hierarchy.
From FreerDPS Require Import effect freer contract hoare.

(** These examples exercise automatic [Provide] transitivity through the
    projections of [StrictProvide].  The path alternates between left and
    right projections so that both branches of the hint are tested. *)

Section three_levels.
Variables L0 S0 S1 S2 N1 N2 N3 : effect.
Context `{h1 : [:: L0; S0] -<< N1}.
Context `{h2 : [:: S1; N1] -<< N2}.
Context `{h3 : [:: N2; S2] -<< N3}.

Goal L0 -< N3.
Proof. exact: _. Qed.

Goal S0 -< N3.
Proof. exact: _. Qed.
End three_levels.

(** This tree is uneven: leaves [A] and [B] are three edges from [Root],
    [C] is two edges away, and [D] is directly below it. *)
Section three_levels_uneven.
Variables A B C D AB ABC Root : effect.
Context `{hab : [:: A; B] -<< AB}.
Context `{habc : [:: AB; C] -<< ABC}.
Context `{hroot : [:: D; ABC] -<< Root}.

Goal A -< Root.
Proof. exact: _. Qed.

Goal B -< Root.
Proof. exact: _. Qed.

Goal C -< Root.
Proof. exact: _. Qed.

Goal D -< Root.
Proof. exact: _. Qed.
End three_levels_uneven.

(* Plain [Provide] chains can also occur below strict-provider nodes.  These
   leaves have paths of different lengths to [Root]. *)
Section uneven_with_inner_provides.
Variables LA LB LC A BMid B C AB Root : effect.
Context `{la_to_a : LA -< A}.
Context `{lb_to_bmid : LB -< BMid}.
Context `{bmid_to_b : BMid -< B}.
Context `{ab_children : [:: A; B] -<< AB}.
Context `{lc_to_c : LC -< C}.
Context `{root_children : [:: AB; C] -<< Root}.

Goal LA -< Root.
Proof. exact: _. Qed.

Goal LB -< Root.
Proof. exact: _. Qed.

Goal LC -< Root.
Proof. exact: _. Qed.
End uneven_with_inner_provides.

Section direct_outer_branch.
Variables L0 N1 N2 N3 Root : effect.
Context `{level1 : L0 -< N1}.
Context `{level2 : N1 -< N2}.
Context `{level3 : N2 -< N3}.
Context `{direct_to_root : N3 -< Root}.

Goal L0 -< Root.
Proof. exact: _. Qed.

Goal N1 -< Root.
Proof. exact: _. Qed.

Goal N2 -< Root.
Proof. exact: _. Qed.

Goal N3 -< Root.
Proof. exact: _. Qed.
End direct_outer_branch.

(** A complete binary tree with three provider edges from every leaf to the
    root. *)
Section three_level_full_tree.
Variables L00 L01 L02 L03 L04 L05 L06 L07 : effect.
Variables N10 N11 N12 N13 N20 N21 Root : effect.

Context `{n10_children : [:: L00; L01] -<< N10}.
Context `{n11_children : [:: L02; L03] -<< N11}.
Context `{n12_children : [:: L04; L05] -<< N12}.
Context `{n13_children : [:: L06; L07] -<< N13}.

Context `{n20_children : [:: N10; N11] -<< N20}.
Context `{n21_children : [:: N12; N13] -<< N21}.
Context `{root_children : [:: N20; N21] -<< Root}.

Goal L05 -< N21.
Proof. exact: _. Qed.

Goal L00 -< Root.
Proof. exact: _. Qed.

Goal L03 -< Root.
Proof. exact: _. Qed.

Goal L04 -< Root.
Proof. exact: _. Qed.

Goal L07 -< Root.
Proof. exact: _. Qed.

Goal N10 -< Root.
Proof. exact: _. Qed.

Goal N13 -< Root.
Proof. exact: _. Qed.

Goal N20 -< Root.
Proof. exact: _. Qed.
End three_level_full_tree.

(** A leaf of one child paired with its sibling, built by [sp_build]. *)
Section inner_with_sibling.
Variables F G L FG Root : effect.
Context `{inner : [:: F; G] -<< FG}.
Context `{outer : [:: FG; L] -<< Root}.

Goal [:: F; L] -<< Root.
Proof. exact: _. Qed.

Goal [:: G; L] -<< Root.
Proof. exact: _. Qed.
End inner_with_sibling.

(** Effects below the two children of a strict pair are distinguished:
    [sp_distTT]. *)
Section distinguish_across.
Variables Fl Fr F G FX : effect.
Context `{sp : [:: Fl; Fr] -<< FX} `{pf : F -< Fl} `{pg : G -< Fr}.

Goal forall A (cmd : F A),
  @prj FX G (@provideT FX Fr G pg (sp_prov sp ord_max)).(may_prov) _
    (@inj FX F (@provideT FX Fl F pf (sp_prov sp ord0)) _ cmd) = None.
Proof. by move=> A cmd; exact: injK_None. Qed.
End distinguish_across.

(** * N-ary strict composites *)

(** Flat composites of three and four effects: every member, every ordered
    pair, a reordered sub-list, and the distinctions between members. *)
Section flat_n.
Variables A B C D F3 F4 : effect.
Context `{t : [:: A; B; C] -<< F3}.
Context `{q : [:: A; B; C; D] -<< F4}.

Goal A -< F3. Proof. exact: _. Qed.
Goal C -< F3. Proof. exact: _. Qed.
Goal D -< F4. Proof. exact: _. Qed.

Goal [:: A; C] -<< F3. Proof. exact: _. Qed.
Goal [:: C; A] -<< F3. Proof. exact: _. Qed.
Goal [:: B; C] -<< F3. Proof. exact: _. Qed.
Goal [:: D; A] -<< F4. Proof. exact: _. Qed.
Goal [:: D; B; A] -<< F4. Proof. exact: _. Qed.
Goal [:: A] -<< F4. Proof. exact: _. Qed.

Goal forall X (cmd : A X), prj (F := C) (inj (Fx := F3) cmd) = None.
Proof. by move=> X cmd; rewrite injK_None. Qed.

Goal forall X (cmd : D X), prj (F := B) (inj (Fx := F4) cmd) = None.
Proof. by move=> X cmd; rewrite injK_None. Qed.
End flat_n.

(** A triple as a child of a pair, and a pair as a member of a triple. *)
Section mixed_nesting.
Variables A B C D E ABC Root : effect.
Variables P Q R DE Root2 : effect.
Context `{abc : [:: A; B; C] -<< ABC}.
Context `{root : [:: ABC; D] -<< Root}.
Context `{de : [:: D; E] -<< DE}.
Context `{root2 : [:: P; DE; Q] -<< Root2}.

Goal A -< Root. Proof. exact: _. Qed.
Goal C -< Root. Proof. exact: _. Qed.
Goal D -< Root. Proof. exact: _. Qed.
Goal [:: B; D] -<< Root. Proof. exact: _. Qed.
Goal [:: A; C; D] -<< Root. Proof. exact: _. Qed.

Goal E -< Root2. Proof. exact: _. Qed.
Goal [:: E; P] -<< Root2. Proof. exact: _. Qed.
Goal [:: P; D; Q] -<< Root2. Proof. exact: _. Qed.
End mixed_nesting.

(** A member of a triple replaced by the two effects below it. *)
Section inner_with_siblings.
Variables F G L M FG Root : effect.
Context `{inner : [:: F; G] -<< FG}.
Context `{outer : [:: FG; L; M] -<< Root}.

Goal [:: F; L; M] -<< Root. Proof. exact: _. Qed.
Goal [:: G; M; L] -<< Root. Proof. exact: _. Qed.
Goal [:: F; G; L; M] -<< Root. Proof. exact: _. Qed.
End inner_with_siblings.

(** A concrete composite, built by [sp_build] like any other goal. *)
Section concrete.
Variables F G H : effect.

Goal [:: F; G; H] -<< eplus (eplus F G) H. Proof. exact: _. Qed.
Goal [:: H; F] -<< eplus F (eplus G H). Proof. exact: _. Qed.
End concrete.

(** Coherence: a pair derived from a triple is the one the shared contract
    and the frame lemmas use. *)
Section coherence.
Local Open Scope contract_scope.
Variables F G H Fx : effect.
Context `{t : [:: F; G; H] -<< Fx} {M : freerMonad Fx} {MF : freerMonad F}.
Context {T : Type} {U : UU0} (cf : contract F T) (ch : contract H T).

Goal forall m : MF U,
  ((cf -^- ch : contract Fx T) |~ denote M (fun X (cmd : F X) => ptrigger cmd) U m) = (cf |~ m).
Proof. exact: freer_contract_liftl. Qed.
End coherence.

(** Members are compared up to conversion and found as themselves, and a
    missing effect fails at once, next to a plain [Provide] hypothesis. *)
Section conversion.
Variables A B C D Fx : effect.
Context `{ab : [:: A; B] -<< Fx} `{pc : C -< Fx}.
Let B' := B.

Goal (_ : B' -< Fx) = sp_prov ab (@Ordinal 2 1 isT).
Proof. by []. Qed.

Timeout 10 Fail Definition missing : D -< Fx := _.
End conversion.
