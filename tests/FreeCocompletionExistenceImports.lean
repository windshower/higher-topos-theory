module

import HigherToposTheory.Chapter5.FreeCocompletionExistence

open CategoryTheory Limits MonoidalClosed Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

-- The hypotheses on localizations concern the presheaves alone. For an ∞-category `A` one
-- application gives both the free cocompletion and the full faithfulness of its map, when the
-- relations hold in `A`.
example {A : SSet.{u}} [A.Quasicategory] {𝒦 : ObjectProperty SSet.{u + 1}}
    {R : DiagramCollection ((SSet.uliftFunctor.{u + 1, u}).obj A)} [Small.{u} R]
    (h𝒦 : ∀ K, 𝒦 K → FunctorToTypes.Small.{u} K) (hR : ∀ x ∈ R, 𝒦 x.1)
    (hcolim : ∀ x ∈ R, IsColimitDiagram x.2)
    (hrefl : ∀ S : Set ((Δ[1] : SSet.{u + 1}) ⟶ printedPresheaves A), Small.{u} S →
      IsReflectiveSubcategory (fun x ↦ LocalEquivalences.IsLocal S (HomotopyCategory.objEquiv x)))
    (hsat : ∀ S : Set ((Δ[1] : SSet.{u + 1}) ⟶ printedPresheaves A), Small.{u} S →
      ∀ f, LocalEquivalences.IsLocalEquivalence S f →
        f ∈ stronglySaturatedClosure.{u + 1, u} S) :
    ∃ (P : SSet.{u + 1}) (j : (SSet.uliftFunctor.{u + 1, u}).obj A ⟶ P),
      IsFreeCocompletion 𝒦 R j ∧ SimplicialMap.IsFullyFaithful j := by
  obtain ⟨P, j, hj, -⟩ := exists_isFreeCocompletion h𝒦 hR hrefl hsat
  exact ⟨P, j, hj, hj.isFullyFaithful hcolim h𝒦 hR hrefl hsat⟩

example : List Lean.Name :=
  [``PresentsRelations.isFreeCocompletion,
    ``PresentsRelations.isFullyFaithful,
    ``exists_presentsRelations,
    ``exists_isFreeCocompletion_lift,
    ``IsFreeCocompletion.isColimitGenerated,
    ``isColimitGenerated_toColimitClosure,
    ``isFreeCocompletion_generatedYoneda]

end HigherToposTheory
