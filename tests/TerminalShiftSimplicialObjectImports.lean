module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [ ``EndpointSimplexCategory.toSimplexCategory
  , ``TerminalShift.ordinal
  , ``TerminalShift.inclusion
  , ``SimplicialObjectIn.terminalShift
  , ``SimplicialObjectIn.terminalShiftExtension_restrict
  , ``SimplicialObjectIn.terminalShift_forget
  , ``SimplicialObjectIn.terminalShift_augmentationVertex
  , ``SimplicialObjectIn.isGeometricRealization_terminalShift
  , ``SimplicialObjectIn.terminalShiftTransformation
  , ``SimplicialObjectIn.terminalShiftTransformation_source
  , ``SimplicialObjectIn.terminalShiftTransformation_target
  , ``SimplicialObjectIn.isCartesianTransformation_terminalShift
  ]
