import HigherToposTheory.Chapter7.PointSheavesTrivialShape

open CategoryTheory Opposite SSet TopologicalSpace
open scoped Simplicial

namespace HigherToposTheory.PointSheavesTrivialShapeImports

/-- Export inventory for HTT Remark 7.1.6.10, Definition 7.1.6.11, Remark 7.1.6.12, and
Lemma 7.3.6.11. -/
def exportedDeclarations : List Lean.Name :=
  [ ``HigherToposTheory.PointSheavesTrivialShape.OpenSieve
  , ``HigherToposTheory.PointSheavesTrivialShape.OpenSieve.IsCovering
  , ``HigherToposTheory.PointSheavesTrivialShape.OpenSieve.empty
  , ``HigherToposTheory.PointSheavesTrivialShape.OpenSieve.empty_isCovering
  , ``HigherToposTheory.PointSheavesTrivialShape.LiftedOpensOp
  , ``HigherToposTheory.PointSheavesTrivialShape.LiftedOpensOp.of
  , ``HigherToposTheory.PointSheavesTrivialShape.liftedOpensOpPartialOrder
  , ``HigherToposTheory.PointSheavesTrivialShape.OpenSieve.LiftedOpPoset
  , ``HigherToposTheory.PointSheavesTrivialShape.liftedOpensVertex
  , ``HigherToposTheory.PointSheavesTrivialShape.sieveLeftCone
  , ``HigherToposTheory.PointSheavesTrivialShape.sieveLeftCone_inl
  , ``HigherToposTheory.PointSheavesTrivialShape.sieveLeftCone_inr
  , ``HigherToposTheory.PointSheavesTrivialShape.sieveLeftCone_edge
  , ``HigherToposTheory.PointSheavesTrivialShape.uliftNerveOpensOpIso
  , ``HigherToposTheory.PointSheavesTrivialShape.presheafEval
  , ``HigherToposTheory.PointSheavesTrivialShape.sieveCone
  , ``HigherToposTheory.PointSheavesTrivialShape.IsSpaceSheaf
  , ``HigherToposTheory.PointSheavesTrivialShape.spaceSheaves
  , ``HigherToposTheory.PointSheavesTrivialShape.spaceSheaves.quasicategory
  , ``HigherToposTheory.PointSheavesTrivialShape.mem_spaceSheaves_vertex_iff
  , ``HigherToposTheory.PointSheavesTrivialShape.opensPUnitOpNerveIso
  , ``HigherToposTheory.PointSheavesTrivialShape.opensPUnitUliftOpIso
  , ``HigherToposTheory.PointSheavesTrivialShape.pointPresheavesIsoArrow
  , ``HigherToposTheory.PointSheavesTrivialShape.isSpaceSheaf_punit_iff_isFinal_bot
  , ``HigherToposTheory.PointSheavesTrivialShape.finalTargetArrows
  , ``HigherToposTheory.PointSheavesTrivialShape.finalTargetArrowsTarget
  , ``HigherToposTheory.PointSheavesTrivialShape.finalTargetArrowsSource
  , ``HigherToposTheory.PointSheavesTrivialShape.isPullback_finalTargetArrows
  , ``HigherToposTheory.PointSheavesTrivialShape.finalTargetArrows.quasicategory
  , ``HigherToposTheory.PointSheavesTrivialShape.pointSheavesIsoFinalTargetArrows
  , ``HigherToposTheory.PointSheavesTrivialShape.fixedTargetArrows
  , ``HigherToposTheory.PointSheavesTrivialShape.fixedTargetArrowsInclusion
  , ``HigherToposTheory.PointSheavesTrivialShape.fixedTargetArrowsSource
  , ``HigherToposTheory.PointSheavesTrivialShape.fixedTargetArrowsToFinalTarget
  , ``HigherToposTheory.PointSheavesTrivialShape.fixedTargetArrowsToFinalTarget_ι
  , ``HigherToposTheory.PointSheavesTrivialShape.isCategoricalEquivalence_fixedTargetArrowsToFinalTarget
  , ``HigherToposTheory.PointSheavesTrivialShape.fixedTargetArrowsSpacesIso
  , ``HigherToposTheory.PointSheavesTrivialShape.pointSheavesEvalTop
  , ``HigherToposTheory.PointSheavesTrivialShape.pointSheavesSpacesEmbed
  , ``HigherToposTheory.PointSheavesTrivialShape.pointSheavesSpacesEmbed_comp_evalTop
  , ``HigherToposTheory.PointSheavesTrivialShape.isCategoricalEquivalence_pointSheavesSpacesEmbed
  , ``HigherToposTheory.PointSheavesTrivialShape.isCategoricalEquivalence_pointSheavesEvalTop
  , ``HigherToposTheory.PointSheavesTrivialShape.isFullyFaithful_leftAdjoint_iff_isIso_unit
  , ``HigherToposTheory.PointSheavesTrivialShape.HasTrivialShape
  , ``HigherToposTheory.PointSheavesTrivialShape.hasTrivialShape_iff_exists_unit_isIso
  , ``HigherToposTheory.PointSheavesTrivialShape.isQuasicategoryLeftAdjoint_pointSheavesSpacesEmbed_evalTop
  , ``HigherToposTheory.PointSheavesTrivialShape.piInv
  , ``HigherToposTheory.PointSheavesTrivialShape.irreducibleMap
  , ``HigherToposTheory.PointSheavesTrivialShape.irreducibleMapOp
  , ``HigherToposTheory.PointSheavesTrivialShape.irreducibleMapSSet
  , ``HigherToposTheory.PointSheavesTrivialShape.irreducibleMapSSet_eq
  , ``HigherToposTheory.PointSheavesTrivialShape.piStarLowerPresheaves
  , ``HigherToposTheory.PointSheavesTrivialShape.piStarUpperPresheaves
  , ``HigherToposTheory.PointSheavesTrivialShape.vertexEquiv_piStarUpperPresheaves
  , ``HigherToposTheory.PointSheavesTrivialShape.piStarLower
  , ``HigherToposTheory.PointSheavesTrivialShape.piStarUpper
  , ``HigherToposTheory.PointSheavesTrivialShape.piStarUpper_comp_piStarLower
  , ``HigherToposTheory.PointSheavesTrivialShape.isQuasicategoryLeftAdjoint_piStarUpper_piStarLower
  , ``HigherToposTheory.PointSheavesTrivialShape.isFullyFaithful_piStarUpper
  , ``HigherToposTheory.PointSheavesTrivialShape.constSpaceSheaf
  , ``HigherToposTheory.PointSheavesTrivialShape.globalSections
  , ``HigherToposTheory.PointSheavesTrivialShape.constSpaceSheaf_comp_globalSections
  , ``HigherToposTheory.PointSheavesTrivialShape.isQuasicategoryLeftAdjoint_constSpaceSheaf_globalSections
  , ``HigherToposTheory.PointSheavesTrivialShape.isFullyFaithful_constSpaceSheaf
  , ``HigherToposTheory.PointSheavesTrivialShape.isLeftExact_constSpaceSheaf
  , ``HigherToposTheory.PointSheavesTrivialShape.hasTrivialShape_spaceSheaves_of_irreducibleSpace ]

example : exportedDeclarations.length = 66 := rfl

end HigherToposTheory.PointSheavesTrivialShapeImports
