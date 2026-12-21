import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import HigherToposTheory.Chapter2.PathSpaceTruncation
import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter4.SpacesColimitExistence
import HigherToposTheory.Chapter4.SpacesLimitExistence
import HigherToposTheory.Chapter6.SmallUniversalColimits
import LeanFormalizations.Quasicategories.CylinderMappingComponents

open CategoryTheory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
  (arrowEndpoint cylinderMappingFiberComponentsEquiv)
open scoped Simplicial

namespace HigherToposTheory.Examples

private theorem spacesPullbacks : IsCartesianFibration (arrowEndpoint spaces.{0} 1) := by
  apply isCartesianFibration_arrowTarget_iff_cospanLimits.mpr
  intro p
  let : FunctorToTypes.Small.{0} (Λ[2, 2] : SSet.{1}) := fun _ ↦ inferInstance
  obtain ⟨q, hq, _, hlim⟩ := exists_limitDiagram_spaces p
  refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩,
    (isInfinityLimit_iff_isLimitDiagram _ _).mpr ?_⟩
  simpa only [Equiv.apply_symm_apply] using hlim

private theorem spacesSmallColimits (K : SSet.{1}) [FunctorToTypes.Small.{0} K]
    (p : K ⟶ spaces.{0}) : ∃ c, IsInfinityColimit p c := by
  obtain ⟨q, hq, hcolim⟩ := exists_colimitDiagram_spaces p
  refine ⟨(simplicialUndercategoryVertexEquiv p).symm ⟨q, hq⟩,
    (isInfinityColimit_iff_isColimitDiagram _ _).mpr ?_⟩
  simpa only [Equiv.apply_symm_apply] using hcolim

private theorem spacesHasDistinctParallelMaps :
    ∃ f g : HomotopyCategory.mk (spaces.ofKan (discreteKan Unit)) ⟶
        HomotopyCategory.mk (spaces.ofKan (discreteKan Bool)), f ≠ g := by
  let A := discreteKan Unit
  let B := discreteKan Bool
  let L := SSet.uliftFunctor.{1, 0}
  let H := (ihom A.obj).obj B.obj
  let r := spacesInternalHomToRightMapping A B
  let s := rightMappingSpaceToCylinderMappingFiber (spaces.ofKan A) (spaces.ofKan B)
  have h : Function.Injective (mapπ₀ (r ≫ s)) :=
    ((isIso_iff_bijective (π₀Functor.map (r ≫ s))).mp
      (simplicialGeometricWeakEquivalences_invertedBy_components _
        (simplicialGeometricWeakEquivalences.comp_mem _ _
          (simplicialGeometricWeakEquivalences_of_homotopyInverse
            (spacesInternalHomToRightMapping_homotopyInverse A B))
          (rightMappingSpaceToCylinderMappingFiber_geometricWeakEquivalence _ _)))).1
  let e := cylinderMappingFiberComponentsEquiv (spaces.ofKan A) (spaces.ofKan B)
  let v : A.obj _⦋0⦌ := ()
  let a := functionSpaceVertexEquiv A.obj A.obj (𝟙 A.obj)
  let c (b : Bool) : A.obj ⟶ B.obj := SSet.const (show B.obj _⦋0⦌ from b)
  let p (b : Bool) : π₀ (L.obj H) := π₀.mk ⟨((ihom A.obj).map (c b)).app _ a⟩
  refine ⟨e (mapπ₀ (r ≫ s) (p false)), e (mapπ₀ (r ≫ s) (p true)), fun he ↦ ?_⟩
  let value : π₀ (L.obj B.obj) → Bool :=
    π₀.lift (fun b ↦ b.down) (fun _ _ edge ↦ congrArg ULift.down (edge.src_eq.symm.trans edge.tgt_eq))
  have hv (b : Bool) : value (mapπ₀ (L.map (evalAtVertex v B.obj)) (p b)) = b := by
    change (((ihom A.obj).map (c b) ≫ evalAtVertex v B.obj).app (op ⦋0⦌) a) = b
    rw [ihom_map_comp_evalAtVertex]
    rfl
  have hb := congrArg (fun p ↦ value (mapπ₀ (L.map (evalAtVertex v B.obj)) p))
    (h (e.injective he))
  exact Bool.noConfusion ((hv false).symm.trans (hb.trans (hv true)))

/-- The bounded criterion applies to small spaces, with both existence hypotheses
discharged by their small Kan models. The two maps from a point to the discrete
two-point space remain distinct in the homotopy category. -/
example :
    (HasSmallUniversalColimits.{1, 0} spaces.{0} ↔
      ∀ (K : SSet.{1}) [FunctorToTypes.Small.{0} K]
        (α : simplicialRightCone K ⟶ (ihom Δ[1]).obj spaces.{0}),
        IsCartesianTransformation α →
        IsColimitDiagram (α ≫ arrowEndpoint spaces.{0} 1) →
        IsColimitDiagram (α ≫ arrowEndpoint spaces.{0} 0)) ∧
    (∃ f g : HomotopyCategory.mk (spaces.ofKan (discreteKan Unit)) ⟶
        HomotopyCategory.mk (spaces.ofKan (discreteKan Bool)), f ≠ g) :=
  ⟨(hasSmallUniversalColimits_tfae spacesPullbacks spacesSmallColimits).out 1 5,
    spacesHasDistinctParallelMaps⟩

end HigherToposTheory.Examples
