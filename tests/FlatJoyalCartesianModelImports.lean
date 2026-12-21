module

import HigherToposTheory

open CategoryTheory MonoidalCategory MonoidalClosed SSet
open HigherToposTheory HigherToposTheory.MarkedSSet
open scoped Simplicial

universe u

noncomputable section

private abbrev hornMap := (horn.{u} 2 1).ι

private abbrev endpoint := stdSimplex.δ.{u} (0 : Fin 2)

private abbrev overEndpoint :
    Over.mk endpoint.{u} ⟶ Over.mk (𝟙 (Δ[1] : SSet.{u})) :=
  Over.homMk endpoint.{u} (Category.comp_id _)

private abbrev sliceMap := (flatOver (Δ[1] : SSet.{u})).map overEndpoint.{u}

private theorem hornEquivalence : SimplicialMap.IsCategoricalEquivalence hornMap.{u} :=
  SimplicialMap.isCategoricalEquivalence_of_innerAnodyneExtensions
    (innerAnodyneExtensions.horn_ι (by decide) (by decide))

-- The horn parameter and the slice object both move, over a nonterminal base.
example :
    let P := flatTensorPushoutProduct hornMap.{u} sliceMap.{u}
    cofibrations P.ι.left ∧ IsCartesianEquivalence P.ι ∧
      (P.inl ≫ P.ι).left.hom = (Δ[2] : SSet.{u}) ◁ endpoint.{u} ∧
      (P.inr ≫ P.ι).left.hom = hornMap.{u} ▷ (Δ[1] : SSet.{u}) := by
  let P := flatTensorPushoutProduct hornMap.{u} sliceMap.{u}
  have hi : cofibrations sliceMap.{u}.left := (cofibrations_iff _).2 (by
    change Mono endpoint.{u}
    infer_instance)
  obtain ⟨hc, he⟩ := cartesian_flatTensorPushoutProduct hornMap.{u} sliceMap.{u} hi inferInstance
  refine ⟨hc, he (Or.inr hornEquivalence), ?_, ?_⟩
  · rw [P.inl_ι]
    rfl
  · rw [P.inr_ι]
    rfl

example :
    IsCartesianEquivalence ((flatTensorOver ((flatOver (Δ[1] : SSet.{u})).obj
      (Over.mk (𝟙 _)))).map hornMap.{u}) :=
  isCartesianEquivalence_flatTensorOver_map _ hornEquivalence

-- These are the original flat mapping objects under the ordinary slice enrichment.
example {S : SSet.{u}} (X Y Z : MarkedSSetOver S) :
    letI := (flatOrdinarySliceEnrichment S).toEnrichedCategory
    (eComp SSet.{u} X Y Z :
      (flatMapOver X Y : SSet.{u}) ⊗ (flatMapOver Y Z : SSet.{u}) ⟶
        (flatMapOver X Z : SSet.{u})) = flatMapOverComp X Y Z := rfl

example {S : SSet.{u}} (X : MarkedSSetOver S) :
    (flatTensorUnitIso X).hom.left = CartesianMonoidalCategory.snd (flat.obj (𝟙_ SSet.{u})) X.left :=
  flatTensorUnitIso_hom_left X

example {S : SSet.{u}} (X Y : MarkedSSetOver S) :
    uncurry (flatTensorMappingIso (Δ[1] : SSet.{u}) X Y).hom =
      CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.fst _ _ ≫ flatTensorUniversal (Δ[1] : SSet.{u}) X)
        (CartesianMonoidalCategory.snd _ _) ≫
          flatMapOverComp X (flatTensor (Δ[1] : SSet.{u}) X) Y :=
  flatTensorMappingIso_uncurry _ X Y

-- The mounted failure involves the actual flat functor at the marked unit.
example :
    let f := stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})
    simplicialGeometricWeakEquivalences f ∧
      ¬ IsCartesianEquivalence ((flatTensorOver tensorUnitOverPoint.{u}).map f) :=
  intervalCollapse_flatTensorOverUnit_counterexample
