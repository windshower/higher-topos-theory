module

import HigherToposTheory.Chapter6.TruncatedCoproductMorphisms
import all HigherToposTheory.Chapter6.DisjointCoproductPullback
import LeanFormalizations.Quasicategories.Isofibrations
import all Examples.UniversalColimitsLocalization

/-!
The coproduct of two arrows in the walking isomorphism is tested at degree
`-1`. The source and target of the original coproduct arrow are different
vertices, and the original cocones both have a nonconstant inclusion.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint curry_arrowEndpoint leftCylinderEndpoint)
open scoped CategoryTheory.Prod Simplicial

namespace HigherToposTheory.Examples

open TruncatedCoproductMorphisms DisjointCoproductPullback

noncomputable section

set_option backward.isDefEq.respectTransparency false

private def collapseFamily : CoproductShape Bool ⟶ (Δ[1] : SSet.{0}) :=
  simplicialJoinBifunctor.map ((stdSimplex.isTerminalObj₀.from _) ×ₘ 𝟙 (Δ[0] : SSet.{0})) ≫
    (simplicialJoinStdIso 0 0).hom

private theorem collapseFamily_summand (i : Bool) : summand collapseFamily i = 𝟙 _ := by
  unfold summand collapseFamily
  rw [← Category.assoc (simplicialJoinBifunctor.map _) _ _, ← Functor.map_comp,
    CategoryTheory.prod_comp, Category.id_comp, stdSimplex.isTerminalObj₀.hom_ext
      (discreteNerveVertex Bool i ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 _),
    ← CategoryTheory.prod_id, CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]

private def movingSquare : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ SSet.coherentIso.{0} :=
  (SSet.coherentIso.homEquivVertices _).symm fun v ↦
    if stdSimplex.obj₀Equiv v.1 = stdSimplex.obj₀Equiv v.2
    then WalkingIso.zero else WalkingIso.one

private def coproductArrow : CoproductArrow Bool SSet.coherentIso.{0} :=
  curry (((Δ[1] : SSet.{0}) ◁ collapseFamily) ≫ movingSquare)

private theorem originalInclusion (i : Fin 2) (j : Bool) :
    summand (coproductArrow ≫ arrowEndpoint SSet.coherentIso.{0} i) j =
      leftCylinderEndpoint i (Δ[1] : SSet.{0}) ≫ movingSquare := by
  let e := summand (𝟙 (CoproductShape Bool)) j
  have hLeg {X : SSet.{0}} (s : CoproductShape Bool ⟶ X) : summand s j = e ≫ s := by
    simp only [e, summand, Category.assoc, Category.id_comp]
  have hCollapse : e ≫ collapseFamily = 𝟙 _ := (hLeg collapseFamily).symm.trans
    (collapseFamily_summand j)
  have hw : leftCylinderEndpoint i (CoproductShape Bool) ≫ ((Δ[1] : SSet.{0}) ◁ collapseFamily) =
      collapseFamily ≫ leftCylinderEndpoint i (Δ[1] : SSet.{0}) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint, SSet.comp_const]
  rw [hLeg, coproductArrow, curry_arrowEndpoint, ← Category.assoc (leftCylinderEndpoint i _), hw,
    ← Category.assoc, ← Category.assoc, hCollapse, Category.id_comp]

private theorem colimits_walkingIso : HasSmallColimits SSet.coherentIso.{0} := by
  intro K d
  let i := simplicialJoinInl K (Δ[0] : SSet.{0})
  let : Mono i := LeanFormalizations.Quasicategories.mono_inl K _
  obtain ⟨q, hq⟩ := extends_to_walkingIso i d
  exact ⟨q, hq, colimitDiagram_walkingIso q⟩

private theorem universal_walkingIso : HasUniversalColimits SSet.coherentIso.{0} := by
  intro K
  exact (hasUniversalColimitsOfShape_iff_cartesianTransformation pullbacks_walkingIso
    (fun d ↦ colimitExistence_walkingIso d)).2 (fun α _ _ ↦ colimitDiagram_walkingIso _)

private theorem disjoint_walkingIso : HasDisjointCoproducts SSet.coherentIso.{0} :=
  fun s _ _ ↦ (isPullbackSquare_iff_isLimitDiagram_cospan s).2 (limitDiagram_walkingIso _)

private theorem truncated_summand (i : Bool) :
    IsTruncatedMorphism (-1) (arrowVertexEdge (summandVertex coproductArrow i)) := by
  let p := terminal.from SSet.coherentIso.{0}
  let e := arrowVertexEdge (summandVertex coproductArrow i)
  have hRight : IsRightFibration p := by
    apply (isRightFibration_iff_rightFibrations _).2
    rintro _ _ _ ⟨i, _⟩
    exact SSet.coherentIso.rlp_terminal_from _ inferInstance
  have hEdge := ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge p).1 hRight).2
    (SSet.yonedaEquiv.symm e.edge)
  have hEq := (isCartesianEdge_iff_isIso_homMk_of_isTerminal p terminalIsTerminal e).1 hEdge
  exact ((isTruncatedMorphism_neg_two_iff_isIso e).2 hEq).mono (by decide)

/-- The actual coproduct arrow is `(-1)`-truncated. The two original
inclusions in its source and target cones are different edges. -/
example :
    IsTruncatedMorphism (-1) (arrowVertexEdge (apexVertex coproductArrow)) ∧
      summand (coproductArrow ≫ arrowEndpoint SSet.coherentIso.{0} 0) false ≠
        summand (coproductArrow ≫ arrowEndpoint SSet.coherentIso.{0} 1) false := by
  refine ⟨isTruncatedMorphism_coproduct_of_universal_colimits colimits_walkingIso
    universal_walkingIso disjoint_walkingIso (by decide) coproductArrow
    (colimitDiagram_walkingIso _) (colimitDiagram_walkingIso _) truncated_summand, ?_⟩
  rw [originalInclusion, originalInclusion]
  intro h
  have he := congrArg (fun f : (Δ[1] : SSet.{0}) ⟶ SSet.coherentIso.{0} ↦
    SSet.coherentIso.homEquivVertices _ f (stdSimplex.obj₀Equiv.symm 0)) h
  rw [SSet.coherentIso.homEquivVertices_comp_apply,
    SSet.coherentIso.homEquivVertices_comp_apply, movingSquare, Equiv.apply_symm_apply] at he
  exact Bool.false_ne_true (congrArg WalkingIso.equivBool he)

end

end HigherToposTheory.Examples
