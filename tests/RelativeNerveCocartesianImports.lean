module

import HigherToposTheory.Chapter3.RelativeNerveCocartesian

open HigherToposTheory RelativeNerve

example : List Lean.Name := [
  ``RelativeNerve.edgeTargetValue,
  ``RelativeNerve.IsEquivalenceInTarget,
  ``RelativeNerve.isEquivalenceInTarget_reindex_iff,
  ``RelativeNerve.isEquivalenceInTarget_fiberInclusion_iff,
  ``RelativeNerve.innerFibration_relativeNerveProjection,
  ``RelativeNerve.isCocartesianEdge_of_isEquivalenceInTarget,
  ``RelativeNerve.isCocartesianFibration_relativeNerveProjection,
  ``RelativeNerve.isCocartesianEdge_iff_isEquivalenceInTarget]
