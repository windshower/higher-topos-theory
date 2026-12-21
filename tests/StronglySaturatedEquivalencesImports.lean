module

import HigherToposTheory.Chapter5.StronglySaturatedEquivalences

/-! The single module import exposes HTT Remark 5.5.4.6 and Example 5.5.4.9. -/

open HigherToposTheory HigherToposTheory.LocalEquivalences

example : List Lean.Name :=
  [ ``hasInitialObject_of_admitsSmallColimits
  , ``isColimitDiagram_pointCone_of_isEquivalenceEdge
  , ``IsStronglySaturated.mem_of_isEquivalenceEdge
  , ``IsStronglySaturated.mem_of_isEdgeRetract
  , ``IsStronglySaturated.mem_iff_of_homMk_eq
  , ``isLeast_isStronglySaturated_equivalences ]
