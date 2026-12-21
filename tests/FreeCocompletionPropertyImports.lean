module

import HigherToposTheory.Chapter5.FreeCocompletionProperty

open CategoryTheory MonoidalClosed
open scoped Simplicial

namespace HigherToposTheory

-- The hypotheses on the target can be met above the universe `1` of the unlifted presheaves:
-- take the target to be the presheaves on `Δ[1]` in universe `2`, with `0`-small shapes.
example :
    let P := PresheafAmbient.presheaves.{0, 2} (Δ[1] : SSet.{0})
    SSet.categoricalEquivalences ((functorsPreservingColimits smallShapes.{0, 2} P P).ι ≫
      (pre (PresheafAmbient.yoneda.{0, 2} (Δ[1] : SSet.{0}))).app P) :=
  have h := isFreeCocompletion_yoneda.{0, 2} (Δ[1] : SSet.{0})
  have := h.quasicategory
  (IsFreeCocompletion.empty_iff.1 h).2.2 _ h.admits

-- The unlifted Yoneda map has targets in universe `u + 1`.
example : List Lean.Name :=
  [``isFreeCocompletion_printedYonedaEmbedding,
    ``isFullyFaithful_ambientYoneda,
    ``functorsCarryingToColimits_empty,
    ``IsFreeCocompletion.carriesToColimits,
    ``IsFreeCocompletion.iff_restriction,
    ``freeCocompletionRestriction_ι]

end HigherToposTheory
