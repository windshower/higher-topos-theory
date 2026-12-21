module

import HigherToposTheory.Chapter7.RelativeNerveMappingSections
import HigherToposTheory.Chapter1.GeometricKanLifting
import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
import LeanFormalizations.Quasicategories.FixedEdgeKanCriterion
import LeanFormalizations.Quasicategories.StandardSimplexInitialEdgeFace
import LeanFormalizations.Quasicategories.TriangleSectionFamilies

/-! Mapping complexes and sections over the walking arrow, for a diagram which is not constant.
Restriction to the source is a weak equivalence. Restriction to the target misses a vertex. -/

open CategoryTheory Limits Opposite MonoidalCategory SSet
open CartesianMonoidalCategory hiding lift
open HigherToposTheory HigherToposTheory.RelativeNerve
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

private def step : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)

private def indexEdge : ComposableArrows (Fin 2) 1 := ComposableArrows.mk₁ step

private abbrev edge : (Δ[1] : SSet.{0}) ⟶ nerve (Fin 2) := SSet.yonedaEquiv.symm indexEdge

private def sourceFace : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.const ⦋0⦌ ⦋1⦌ 0

private def targetFace : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.const ⦋0⦌ ⦋1⦌ 1

private abbrev Point := (SimplicialObject.const Type).obj PUnit
private abbrev Two := (SimplicialObject.const Type).obj Bool

/-- The diagram sending the source to a point and the target to two points. The
transition map has value `true`. -/
private def family : Fin 2 ⥤ SSet.{0} :=
  ComposableArrows.mk₁ (SSet.const true : Point ⟶ Two)

private theorem family_kan (c : Fin 2) : (family.obj c).KanComplex := by
  fin_cases c
  · exact kanComplex_const PUnit
  · exact kanComplex_const Bool

/-- The map of free diagrams induced by a vertex of the edge. -/
private abbrev faceMap (a : ⦋0⦌ ⟶ ⦋1⦌) :=
  leftAdjointFunctor.map
    (Over.homMk (stdSimplex.map a) : Over.mk (stdSimplex.map a ≫ edge) ⟶ Over.mk edge)

-- The source vertex is initial. Sections over the edge are therefore determined up to a
-- contractible choice by their value there, and the comparison moves this to mapping complexes.
example : simplicialGeometricWeakEquivalences
    (simplicialPresheafMappingPrecomp family (faceMap sourceFace)) := by
  rw [← simplicialGeometricWeakEquivalences_sectionSpaceRestriction_iff]
  have hi := leftAnodyneExtensions_initialVertex.{0} 1
  have hp := leftFibrations_relativeNerveProjection family family_kan
  let : Mono (stdSimplex.{0}.map sourceFace) := stdSimplex.isTerminalObj₀.mono_from _
  let q := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom
    (stdSimplex.{0}.map sourceFace) (relativeNerveProjection family)
  have h := (rlp_monomorphisms_internalHomComparison_iff_sectionSpaceRestriction _ _ hp q).1
    (rlp_monomorphisms_internalHomComparison_of_leftAnodyne hi hp q) edge
  let : HomotopicalAlgebra.Fibration
      (sectionSpaceRestriction (stdSimplex.map sourceFace) (relativeNerveProjection family) edge) :=
    (modelCategoryQuillen.fibration_iff _).2
      (MorphismProperty.antitone_rlp modelCategoryQuillen.J_le_monomorphisms _ h)
  exact (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).1 h

/-- The vertex of the relative nerve over the target with value `false`. -/
private def falseVertex : Simplex family 0 where
  base := (nerve (Fin 2)).map targetFace.op indexEdge
  value _ := (SSet.const false : _ ⟶ Two)
  compatible _ := rfl

private theorem value_face {n : ℕ} (w : (Δ[n] : SSet.{0}) ⟶ Two) (a : ⦋0⦌ ⟶ ⦋n⦌) :
    (SSet.yonedaEquiv (stdSimplex.map a ≫ w) : Bool) = SSet.yonedaEquiv w :=
  (SSet.yonedaEquiv_naturality a w).symm

private theorem restrict_ne_falseVertex (y : Simplex family 1) (hy : y.base = indexEdge) :
    y.restrict targetFace ≠ falseVertex := by
  obtain ⟨b, v, c⟩ := y
  change b = indexEdge at hy
  subst b
  intro h
  injection h with _ h
  have hFalse : (SSet.yonedaEquiv (v 1) : Bool) = false :=
    (value_face (v 1) (prefixRestriction targetFace 0)).symm.trans
      (congrArg (fun w : ((j : Fin 1) → (Δ[j.val] : SSet.{0}) ⟶ Two) ↦
        (SSet.yonedaEquiv (w 0) : Bool)) h)
  have hTrue : (SSet.yonedaEquiv (v 1) : Bool) = true :=
    (value_face (v 1) (prefixInclusion (Nat.zero_le 1))).symm.trans
      (congrArg SSet.yonedaEquiv (c (show (0 : Fin 2) ≤ 1 by decide)))
  exact Bool.false_ne_true (hFalse.symm.trans hTrue)

-- The vertex `false` over the target does not extend to a section over the edge. The
-- corresponding restriction of mapping complexes is not surjective on vertices.
example : ¬ Function.Surjective
    ((simplicialPresheafMappingPrecomp family (faceMap targetFace)).app (op ⦋0⦌)) := by
  intro h
  let ψ : (Δ[0] : SSet.{0}) ⟶ relativeNerve family := SSet.yonedaEquiv.symm falseVertex
  have hψ : ψ ≫ relativeNerveProjection family = stdSimplex.map targetFace ≫ edge := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_naturality]
    erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  let s : (Δ[0] : SSet.{0}) ⟶
      sectionSpace (relativeNerveProjection family) (stdSimplex.map targetFace ≫ edge) :=
    (sectionSpaceHomEquiv _ _ _).symm
      ⟨fst _ _ ≫ ψ, by rw [Category.assoc, hψ]⟩
  let eA := leftAdjointMappingSpaceIso (Over.mk (stdSimplex.map targetFace ≫ edge)) family
  let eB := leftAdjointMappingSpaceIso (Over.mk edge) family
  obtain ⟨α, hα⟩ := h (eA.inv.app _ (SSet.yonedaEquiv s))
  let t : (Δ[0] : SSet.{0}) ⟶ sectionSpace (relativeNerveProjection family) edge :=
    SSet.yonedaEquiv.symm (eB.hom.app _ α)
  have ht : t ≫ sectionSpaceRestriction (stdSimplex.map targetFace) _ edge = s := by
    apply SSet.yonedaEquiv.injective
    have hc := ConcreteCategory.congr_hom (NatTrans.congr_app
      (leftAdjointMappingSpaceIso_restriction (stdSimplex.map targetFace) edge family) (op ⦋0⦌)) α
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    refine hc.symm.trans ((congrArg (eA.hom.app _) hα).trans ?_)
    exact ConcreteCategory.congr_hom (eA.inv_hom_id_app (op ⦋0⦌)) _
  let T := sectionSpaceHomEquiv _ _ _ t
  let j {K : SSet.{0}} : K ⟶ K ⊗ (Δ[0] : SSet.{0}) :=
    CartesianMonoidalCategory.lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K)
  have hT : stdSimplex.map targetFace ≫ j ≫ T.val = ψ := by
    have hr := (sectionSpaceHomEquiv_comp_restriction _ edge
      (stdSimplex.map targetFace) t).symm.trans
        (congrArg (fun a ↦ (sectionSpaceHomEquiv _ _ _ a).val) ht)
    rw [Equiv.apply_symm_apply] at hr
    have hj : stdSimplex.map targetFace ≫ j =
        j ≫ stdSimplex.map targetFace ▷ (Δ[0] : SSet.{0}) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [j]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← Category.assoc, hj, Category.assoc, hr, lift_fst_assoc, Category.id_comp]
  have hbase : (SSet.yonedaEquiv (j ≫ T.val) : Simplex family 1).base = indexEdge := by
    change (relativeNerveProjection family).app _ (SSet.yonedaEquiv (j ≫ T.val)) = _
    rw [← SSet.yonedaEquiv_comp, Category.assoc, T.property, lift_fst_assoc, Category.id_comp]
    exact Equiv.apply_symm_apply _ _
  refine restrict_ne_falseVertex _ hbase ?_
  have hy := congrArg SSet.yonedaEquiv hT
  rw [← SSet.yonedaEquiv_naturality] at hy
  exact hy.trans (Equiv.apply_symm_apply _ _)

end
