module

import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import HigherToposTheory.Chapter7.SheafLimits

/-!
# Limits of sheaves of truth values

A sheaf with values in the nerve of the poset `Prop` is a family of open subsets closed under
covers. Each open subset `W` of a space gives the sheaf `U ↦ (U ≤ W)`. The limit of two such
sheaves is computed on sections, so it is the sheaf of `W₁ ⊓ W₂`.

On the discrete two-point space, the sheaf of `{true}` has a final value at the empty set, but its
value at the whole space is not final. So it is not a final sheaf, and testing a limit cone on one
open subset is not enough.
-/

open CategoryTheory Limits Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories (IsFinal)
open HigherToposTheory
open scoped Simplicial

namespace HigherToposTheory.Examples.SheafLimits

noncomputable section

variable {X : Type} [TopologicalSpace X]

/-- The presheaf of truth values `U ↦ (U ≤ W)`. -/
def below (W : Opens X) : (Opens X)ᵒᵖ ⥤ Prop where
  obj U := U.unop ≤ W
  map f := homOfLE fun h ↦ (leOfHom f.unop).trans h

/-- The truth values `U ≤ W` form a sheaf, because an open set covered by subsets of `W` is
contained in `W`. -/
theorem isSheaf_below (W : Opens X) : IsSheaf (nerveMap (below W)) := by
  intro U S hS
  have hapex : leftConeApex (posetCone (· ∈ S) U ≫ nerveMap (below W)) = (U ≤ W) :=
    congrArg (fun f : (Δ[0] : SSet.{0}) ⟶ nerve (Opens X)ᵒᵖ ↦
      nerveEquiv ((f ≫ nerveMap (below W)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
        (posetCone_inl (· ∈ S) U)
  have hbase : simplicialJoinInr (Δ[0] : SSet.{0}) _ ≫ posetCone (· ∈ S) U ≫ nerveMap (below W) =
      nerveMap (posetSubBelowIncl (· ∈ S) U) ≫ nerveMap (below W) := by
    rw [← Category.assoc, posetCone_inr]
  rw [isLimitDiagram_nerve_iff, hapex, hbase]
  constructor
  · rintro _ ⟨v, rfl⟩ h
    exact (v.obj 0).unop.2.1.trans h
  · intro P hP hPt x hx
    obtain ⟨V, hV, hxV⟩ := Set.mem_iUnion₂.1 (hS.2.2 hx)
    exact hP ⟨nerveVertex (op ⟨V, hS.2.1 V hV, hV⟩), rfl⟩ hPt hxV

/-- The nerve of `Prop` has all small limits. -/
theorem exists_limitDiagram_prop {K : SSet.{0}} (p : K ⟶ nerve Prop) :
    ∃ c : simplicialLeftCone K ⟶ nerve Prop,
      simplicialLeftConeDiagram.app K ≫ c = p ∧ IsLimitDiagram c := by
  let P : Prop := ∀ k, posetNerveEval p k
  let c := (nervePosetJoinHomEquiv (Δ[0] : SSet.{0}) K Prop).symm
    ⟨(SSet.const (nerveVertex P), p), fun _ k h ↦ h k⟩
  have hinl : simplicialJoinInl (Δ[0] : SSet.{0}) K ≫ c = SSet.const (nerveVertex P) :=
    nervePosetJoinHomEquiv_symm_inl _
  have hinr : simplicialJoinInr (Δ[0] : SSet.{0}) K ≫ c = p := nervePosetJoinHomEquiv_symm_inr _
  have hapex : leftConeApex c = P :=
    congrArg (fun f : (Δ[0] : SSet.{0}) ⟶ nerve Prop ↦
      nerveEquiv (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) hinl
  refine ⟨c, hinr, ?_⟩
  rw [isLimitDiagram_nerve_iff, hapex]
  change IsGLB (Set.range (posetNerveEval (simplicialJoinInr (Δ[0] : SSet.{0}) K ≫ c))) P
  rw [hinr]
  exact ⟨by rintro _ ⟨k, rfl⟩ h; exact h k, fun Q hQ h k ↦ hQ ⟨k, rfl⟩ h⟩

/-- The vertex of `Shv(X; Prop)` given by an open subset. -/
def belowSheaf (W : Opens X) : (sheavesOfSpace X (nerve Prop) : SSet.{0}) _⦋0⦌ :=
  ⟨functionSpaceVertexEquiv _ _ (nerveMap (below W)),
    (mem_sheavesOfSpace_vertex _).2 (isSheaf_below W)⟩

/-- The truth value of the sections of a sheaf over an open subset. -/
def sectionsHold (F : (sheavesOfSpace X (nerve Prop) : SSet.{0}) _⦋0⦌) (U : Opens X) : Prop :=
  nerveEquiv ((sheafEvaluation (nerve Prop) U).app (op ⦋0⦌) F)

theorem sectionsHold_belowSheaf (W U : Opens X) : sectionsHold (belowSheaf W) U = (U ≤ W) := by
  rw [sectionsHold, sheafEvaluation_app_vertex, belowSheaf, Equiv.symm_apply_apply]
  rfl

/-- The sections of a limit of truth value sheaves hold exactly when those of each sheaf in the
diagram do. -/
theorem sectionsHold_limit {K : SSet.{0}}
    (q : simplicialLeftCone K ⟶ (sheavesOfSpace X (nerve Prop) : SSet.{0}))
    (hq : IsLimitDiagram q) (U : Opens X) :
    sectionsHold (q.app (op ⦋0⦌) (simplicialLeftConeVertex K)) U ↔
      ∀ k : K _⦋0⦌, sectionsHold ((simplicialLeftConeDiagram.app K ≫ q).app (op ⦋0⦌) k) U := by
  have h := (isLimitDiagram_nerve_iff _).1
    ((isLimitDiagram_sheavesOfSpace_iff q fun _ ↦ exists_limitDiagram_prop _).1 hq U)
  rw [simplicialLeftConeVertex_eq]
  exact ⟨fun hv k ↦ h.1 ⟨k, rfl⟩ hv, fun hv ↦ h.2 (by rintro _ ⟨k, rfl⟩ _; exact hv k) trivial⟩

/-- The diagram of two sheaves `W₁`, `W₂`, with no maps between them. -/
def pairDiagram (W : Bool → Opens X) :
    nerve (Discrete Bool) ⟶ (sheavesOfSpace X (nerve Prop) : SSet.{0}) where
  app n := TypeCat.ofHom fun x ↦ (SSet.const (X := nerve (Discrete Bool))
    (belowSheaf (W (x.obj 0).as))).app n x
  naturality {m n} g := by
    ext x
    have h : (x.obj (g.unop 0)).as = (x.obj 0).as :=
      (Discrete.eq_of_hom (x.map (homOfLE (Fin.zero_le _)))).symm
    change (SSet.const (X := nerve (Discrete Bool)) (belowSheaf (W (x.obj (g.unop 0)).as))).app n
      ((nerve (Discrete Bool)).map g x) = _
    rw [h]
    exact NatTrans.naturality_apply (SSet.const (X := nerve (Discrete Bool))
      (belowSheaf (W (x.obj 0).as))) g x

theorem pairDiagram_vertex (W : Bool → Opens X) (b : Bool) :
    (pairDiagram W).app (op ⦋0⦌) (nerveVertex ⟨b⟩) = belowSheaf (W b) := by
  change (sheavesOfSpace X (nerve Prop) : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
    (belowSheaf (W b)) = _
  rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]
  rfl

/-- A sheaf of truth values is determined by the open subsets on which its sections hold. -/
theorem sheaf_ext {F G : (sheavesOfSpace X (nerve Prop) : SSet.{0}) _⦋0⦌}
    (h : ∀ U, sectionsHold F U ↔ sectionsHold G U) : F = G := by
  apply Subtype.ext
  apply (functionSpaceVertexEquiv (nerve (Opens X)ᵒᵖ) (nerve Prop)).symm.injective
  apply nerve_poset_hom_ext
  intro x
  obtain ⟨U, rfl⟩ := nerveVertex_surjective x
  have hU := propext (h U.unop)
  rw [sectionsHold, sectionsHold, sheafEvaluation_app_vertex, sheafEvaluation_app_vertex] at hU
  exact nerveEquiv.injective hU

/-- The limit of the sheaves of `W₁` and `W₂` is the sheaf of `W₁ ⊓ W₂`. -/
example (W : Bool → Opens X) :
    ∃ q : simplicialLeftCone (nerve (Discrete Bool)) ⟶ (sheavesOfSpace X (nerve Prop) : SSet.{0}),
      simplicialLeftConeDiagram.app _ ≫ q = pairDiagram W ∧ IsLimitDiagram q ∧
        q.app (op ⦋0⦌) (simplicialLeftConeVertex _) = belowSheaf (W true ⊓ W false) := by
  obtain ⟨q, hq, hlim, -⟩ :=
    exists_limitDiagram_sheavesOfSpace (pairDiagram W) fun _ ↦ exists_limitDiagram_prop _
  refine ⟨q, hq, hlim, sheaf_ext fun U ↦ ?_⟩
  rw [sectionsHold_limit q hlim U, hq, sectionsHold_belowSheaf, le_inf_iff]
  have hv (b : Bool) :
      sectionsHold ((pairDiagram W).app (op ⦋0⦌) (nerveVertex ⟨b⟩)) U ↔ U ≤ W b := by
    rw [pairDiagram_vertex, sectionsHold_belowSheaf]
  refine ⟨fun h ↦ ⟨(hv true).1 (h _), (hv false).1 (h _)⟩, fun h k ↦ ?_⟩
  obtain ⟨⟨b⟩, rfl⟩ := nerveVertex_surjective k
  exact (hv b).2 (by cases b; exacts [h.2, h.1])

/-- Sections over one open subset do not detect final sheaves. -/
example : ∃ F : (sheavesOfSpace Bool (nerve Prop) : SSet.{0}) _⦋0⦌,
    IsFinal (nerve Prop) ((sheafEvaluation (nerve Prop) ⊥).app (op ⦋0⦌) F) ∧
      ¬ IsFinal (sheavesOfSpace Bool (nerve Prop) : SSet.{0}) F := by
  have hfin (P : Prop) : IsFinal (nerve Prop) (nerveVertex P) ↔ P := by
    refine (isFinal_nerve_iff_nonempty_isTerminal P).trans ⟨fun ⟨h⟩ ↦ ?_, fun h ↦ ⟨?_⟩⟩
    · exact leOfHom (h.from True) trivial
    · exact IsTerminal.ofUniqueHom (fun _ ↦ homOfLE fun _ ↦ h) fun _ _ ↦ Subsingleton.elim _ _
  let W : Opens Bool := ⟨{true}, isOpen_discrete _⟩
  have hW (U : Opens Bool) :
      (sheafEvaluation (nerve Prop) U).app (op ⦋0⦌) (belowSheaf W) = nerveVertex (U ≤ W) :=
    nerveEquiv.injective (sectionsHold_belowSheaf W U)
  refine ⟨belowSheaf W, ?_, fun h ↦ ?_⟩
  · rw [hW, hfin]
    exact bot_le
  · have h' := (isFinal_sheavesOfSpace_iff ⟨_, (hfin True).2 trivial⟩ _).1 h ⊤
    rw [hW, hfin] at h'
    exact Bool.false_ne_true (h' (Set.mem_univ false))

/-- Sheaves of spaces on the two-point space have finite limits and a final object. -/
example : AdmitsFiniteColimits (sheavesOfSpace (ULift.{1} Bool) spaces.{0} : SSet.{1}).op ∧
    ∃ F, IsFinal (sheavesOfSpace (ULift.{1} Bool) spaces.{0} : SSet.{1}) F :=
  ⟨admitsFiniteColimits_op_sheavesOfSpace _ admitsFiniteColimits_op_spaces,
    exists_isFinal_sheavesOfSpace _ ⟨_, isFinal_onePointSpace⟩⟩

end

end HigherToposTheory.Examples.SheafLimits
