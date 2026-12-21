module

import HigherToposTheory.Chapter5.SaturatedClassExamples

/-! The single module import exposes HTT Examples 5.5.5.5 and 5.5.5.6. -/

open HigherToposTheory HigherToposTheory.LocalEquivalences

example : List Lean.Name :=
  [ ``IsStronglySaturated.isSaturated
  , ``isSaturated_leftOrthogonal
  , ``IsFactorizationSystem.isSaturated_left ]
