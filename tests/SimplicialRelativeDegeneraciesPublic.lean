module

import HigherToposTheory

open HigherToposTheory.SimplicialRelativeDegeneracies

example : List Lean.Name :=
  [``latchingIsoDegenerate, ``latchingIsoDegenerate_ι,
    ``latchingIsoDegenerate_hom_comp, ``latchingIsoDegenerate_natural, ``mono_latchingMap,
    ``relativeLatchingIsoDegenerate, ``relativeLatchingIsoDegenerate_hom_comp,
    ``mono_iff_mono_relativeLatchingMap]
