module

import HigherToposTheory.Chapter6.GroupoidObjectLeftHorns

/-! The single module import exposes the horn criterion with the last horns omitted. -/

open HigherToposTheory

example : List Lean.Name :=
  [ ``trivialKanFibrations_of_bijective_vertices_of_left_horn_lifts
  , ``isGroupoidObject_iff_leftHorn_trivialKan ]
