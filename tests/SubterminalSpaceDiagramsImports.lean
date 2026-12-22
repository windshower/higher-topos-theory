module

import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams

/-!
Import check for `HigherToposTheory.Chapter6.SubterminalSpaceDiagrams`.
-/

open HigherToposTheory

example : List Lean.Name := [
  ``isLimitDiagram_of_forall_isFinal,
  ``isLimitDiagram_of_isEmpty_value,
  ``isTruncatedObject_functionSpace_of_forall,
  ``isFinal_functionSpace_of_forall,
  ``nonempty_edge_functionSpace_of_cylinder,
  ``nonempty_vertex_of_isFinal_spaces,
  ``subsingleton_π₀_of_isFinal_spaces,
  ``exists_rightCone_of_isFinal,
  ``IsTruncatedObject.of_fullSubcategory,
  ``nonempty_edge_fullSubcategory,
  ``IsEffectiveEpimorphism.nonempty_edge_of_isTruncatedObject]
