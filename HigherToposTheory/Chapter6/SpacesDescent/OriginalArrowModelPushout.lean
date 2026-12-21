module

public import HigherToposTheory.Chapter4.PointedColimitGeometricConverse
public import HigherToposTheory.Chapter4.PushoutPasting
public import HigherToposTheory.Chapter6.KanArrowPushout
import all HigherToposTheory.Chapter4.CoherentFilteredRightCones
import all HigherToposTheory.Chapter4.FilteredPointedRightCones
import HigherToposTheory.Chapter4.GeometricUniverseLift

public section

open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed SSet HomotopicalAlgebra
open HigherToposTheory.RelativeNerve LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- The relative-nerve test on the actual base inclusion of the given strict
Kan cocone. The indexing category is arbitrary and small. -/
theorem isColimitDiagram_strictKanCoconeNerve_iff_relativeNerveCoconeMap
    {C : Type u} [SmallCategory C] {F : C ⥤ SSet.{u}}
    (c : Cocone F) (hF : ∀ x, (F.obj x).KanComplex) (hc : c.pt.KanComplex) :
    IsColimitDiagram (strictKanCoconeNerve c hF hc) ↔
      simplicialGeometricWeakEquivalences (relativeNerveCoconeMap (opFunctor.mapCocone c).ι) := by
  let K := (SSet.uliftFunctor.{u + 1, u}).obj (nerve C)
  let : FunctorToTypes.Small.{u} K := fun d ↦ by
    change Small.{u} (ULift.{u + 1} ((nerve C).obj d))
    infer_instance
  rw [isColimitDiagram_iff_geometric_pointedBaseInclusion]
  let e := (isPullback_strictKanCoconePointedBase c hF hc).isoPullback
  rw [← MorphismProperty.cancel_left_of_respectsIso simplicialGeometricWeakEquivalences e.hom,
    (isPullback_strictKanCoconePointedBase c hF hc).isoPullback_hom_fst,
    MorphismProperty.cancel_right_of_respectsIso simplicialGeometricWeakEquivalences,
    simplicialGeometricWeakEquivalences_uliftFunctor_map_iff]
  let d := opFunctor.mapCocone c
  have hd : ∀ x, ((F ⋙ opFunctor).obj x).KanComplex :=
    fun x ↦ kanComplex_op_of_kan _ (hF x)
  rw [← MorphismProperty.cancel_left_of_respectsIso simplicialGeometricWeakEquivalences
      (isPullback_coherentUnstraighteningRightConeBase d).isoPullback.hom,
    (isPullback_coherentUnstraighteningRightConeBase d).isoPullback_hom_fst,
    coherentUnstraighteningRightConeReindex, simplicialGeometricWeakEquivalences_opFunctor_map_iff,
    geometricWeakEquivalence_ordinaryOppositeUnstraighteningReindex_iff _ _
      (coconeExtendToRightCone_kanComplex d hd (kanComplex_op_of_kan _ hc)),
    simplicialGeometricWeakEquivalences_opFunctor_map_iff]
  change simplicialGeometricWeakEquivalences (relativeNerveRightConeInclusion d) ↔ _
  rw [← relativeNerveRightConeBaseIso_hom_fst,
    MorphismProperty.cancel_left_of_respectsIso simplicialGeometricWeakEquivalences,
    simplicialGeometricWeakEquivalences_relativeNerveRightConeBase_iff d hd (kanComplex_op_of_kan _ hc)]

end
end HigherToposTheory
