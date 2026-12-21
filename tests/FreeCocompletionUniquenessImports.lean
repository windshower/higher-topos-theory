module

import HigherToposTheory.Chapter5.FreeCocompletionUniqueness

open CategoryTheory Limits MonoidalClosed SSet
open scoped Simplicial

namespace HigherToposTheory

-- Uniqueness applies to the unlifted presheaves on a concrete shape. No hypothesis on the
-- shapes of the collection of diagrams is requested.
example (f : printedPresheaves (Δ[1] : SSet.{0}) ⟶ printedPresheaves (Δ[1] : SSet.{0}))
    (hf : PreservesColimitsIndexedBy smallShapes.{0, 1} f)
    (h : AreHomotopic (printedYonedaEmbedding (Δ[1] : SSet.{0}) ≫ f)
      (printedYonedaEmbedding (Δ[1] : SSet.{0}))) :
    AreHomotopic f (𝟙 _) ∧ categoricalEquivalences f :=
  have hy := isFreeCocompletion_printedYonedaEmbedding (Δ[1] : SSet.{0})
  ⟨hy.comparison_unique hy hf (.id _ _) h (by rw [Category.comp_id]; exact .refl _),
    hy.categoricalEquivalences_of_comparison hy hf h⟩

example : List Lean.Name :=
  [``coherentFiber_contractibleKan,
    ``extensionSpace,
    ``IsFreeCocompletion.comparisonSpace_contractibleKan,
    ``IsFreeCocompletion.comp_categoricalEquivalences,
    ``IsFreeCocompletion.of_areHomotopic,
    ``IsFreeCocompletion.iff_exists_categoricalEquivalence]

end HigherToposTheory
