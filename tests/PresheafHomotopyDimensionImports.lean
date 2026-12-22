module

import HigherToposTheory.Chapter7.PresheafHomotopyDimension

open HigherToposTheory

example : List Lean.Name := [
  ``nonempty_vertex_of_isFinal_spaces,
  ``exists_isFinal_spaces,
  ``hasHomotopyDimensionLE_zero_spaces,
  ``not_hasHomotopyDimensionLE_bot_spaces,
  ``IsEffectiveEpimorphism.map_evalAtVertex,
  ``IsEffectiveEpimorphism.nonempty_value_of_isFinal,
  ``nonempty_edge_printedYonedaVertex,
  ``isFinal_printedYonedaVertex,
  ``exists_isFinal_presheaves,
  ``hasHomotopyDimensionLE_zero_presheaves]
