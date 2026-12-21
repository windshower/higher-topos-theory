module

import HigherToposTheory

open CategoryTheory HigherToposTheory.IntervalProjection

example : List Lean.Name :=
  [``fiberToComma_initial, ``weakEquivalence_rightKanTranspose,
    ``exists_injectiveReplacement_rightKanTranspose]

/-- The Book root exposes the original projection of the moving morphism
from the interval (1,0) to the interval (0,0). -/
example :
    (projection (Fin 2)).map (homOfLE (show
      (⟨(OrderDual.toDual 1, 0), by decide⟩ : Intervals (Fin 2)) ≤
        ⟨(OrderDual.toDual 0, 0), by decide⟩ from by decide)) =
      (homOfLE (show (0 : Fin 2) ≤ 1 by decide)).op :=
  Subsingleton.elim _ _
