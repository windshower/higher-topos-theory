module

import HigherToposTheory.Chapter1.SimplicialSetProjectivePosetColimits

open HigherToposTheory

example : List Lean.Name :=
  [``IsClosedUnderProjectivePosetColimits, ``IsStableUnderSimplicialWeakEquivalences,
   ``IsClosedUnderProjectivePosetColimits.mem_of_isPushout,
   ``simplicialSet_mem_of_projectivePosetColimits]
