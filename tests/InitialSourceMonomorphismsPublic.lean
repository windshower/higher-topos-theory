module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``isMonomorphism_of_isInitialSource, ``isMonomorphism_of_strictInitial,
    ``HasUniversalSmallColimits.isMonomorphism_of_isInitialSource,
    ``isMonomorphism_of_isInitial_of_universalEmptyColimits]
