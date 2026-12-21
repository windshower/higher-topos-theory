module

import HigherToposTheory.Chapter6.TerminalShiftGroupoidCriterion

/-! The single module import exposes the comparison transformation and HTT Remark 6.1.3.18. -/

open HigherToposTheory

example : List Lean.Name :=
  [ ``SimplicialObjectIn.terminalShiftTransformation
  , ``SimplicialObjectIn.isGroupoidObject_of_isCartesianTransformation_terminalShift
  , ``SimplicialObjectIn.isGroupoidObject_iff_isCartesianTransformation_terminalShift ]
