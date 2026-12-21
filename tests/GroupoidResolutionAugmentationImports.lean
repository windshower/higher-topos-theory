module

import HigherToposTheory

open HigherToposTheory.GroupoidResolution

example : List Lean.Name :=
  [``componentAt, ``hasZeroTruncationLimits_of_smallLimits,
   ``ExhibitsGroupoidResolution.isIso_augmentation_and_degreeZero]
