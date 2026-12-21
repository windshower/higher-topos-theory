module

import HigherToposTheory

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra SSet
open HigherToposTheory HigherToposTheory.EnrichedModel
open HigherToposTheory.EnrichedModel.WalkingArrow (Obj)
open LeanFormalizations.Quasicategories.EnrichedEquivalence (IsEquivalence)
open scoped Simplicial

universe u

noncomputable section

attribute [local instance] enrichedCategory

private local instance : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}
private local instance : (weakEquivalences SSet.{u}).IsMonoidal :=
  inferInstanceAs simplicialGeometricWeakEquivalences.{u}.IsMonoidal

private abbrev collapse := stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})

private abbrev walkingCollapse :
    walkingArrow.{0} (Δ[1] : SSet.{u}) ⟶ walkingArrow.{0} (Δ[0] : SSet.{u}) :=
  walkingArrowMap collapse.{u}

private theorem walkingCollapse_weak : enrichedWeakEquivalences SSet.{u} walkingCollapse.{u} := by
  apply enrichedWeakEquivalences_of_surjective
  · rintro (_ | _)
    · exact ⟨Obj.source, rfl⟩
    · exact ⟨Obj.target, rfl⟩
  · rintro (_ | _) (_ | _)
    · exact (weakEquivalence_iff _).2 ((weakEquivalences SSet.{u}).id_mem (𝟙_ SSet.{u}))
    · exact (weakEquivalence_iff _).2 (simplicialGeometricWeakEquivalences_stdSimplex collapse.{u})
    · change WeakEquivalence (initial.to (⊥_ SSet.{u}))
      rw [initialIsInitial.hom_ext (initial.to _) (𝟙 _)]
      infer_instance
    · exact (weakEquivalence_iff _).2 ((weakEquivalences SSet.{u}).id_mem (𝟙_ SSet.{u}))

private theorem collapse_not_iso : ¬ IsIso collapse.{u} := by
  intro h
  let := h
  apply SimplicialMap.not_isCategoricalEquivalence_stdSimplex_one_toPoint
  exact (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences collapse.{u}).2
    (categoricalEquivalences.of_isIso _)

-- The original noninvertible forward Hom is weak, and the transported
-- enriched functor itself has both enriched quasi-inverse isomorphisms.
example :
    walkingCollapse.{u}.map Obj.source Obj.target = collapse.{u} ∧
      WeakEquivalence (walkingCollapse.{u}.map Obj.source Obj.target) ∧
      ¬ IsIso (walkingCollapse.{u}.map Obj.source Obj.target) ∧
      IsEquivalence (transport (homotopyBase SSet.{u}) walkingCollapse.{u}) :=
  ⟨rfl, walkingCollapse_weak.1 Obj.source Obj.target, collapse_not_iso,
    (enrichedWeakEquivalences_iff_localizedEnrichedEquivalence walkingCollapse.{u}).1
      walkingCollapse_weak⟩

-- The displayed mixed map in the homotopy enrichment is the literal localized
-- image of the original collapsing interval, with the same two objects.
example :
    (transport (homotopyBase SSet.{u}) walkingCollapse.{u}).map
        (show TransportEnrichment _ (walkingArrow.{0} (Δ[1] : SSet.{u})) from Obj.source)
        (show TransportEnrichment _ (walkingArrow.{0} (Δ[1] : SSet.{u})) from Obj.target) =
      (homotopyBase SSet.{u}).map collapse.{u} := rfl
