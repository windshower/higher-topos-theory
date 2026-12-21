module

import HigherToposTheory

example : List Lean.Name :=
  [``HigherToposTheory.IsSourceWeaklySaturated.sInf,
    ``HigherToposTheory.isSourceWeaklySaturated_iff_with_iso_comp,
    ``HigherToposTheory.isLeast_sourceWeaklySaturated_weakSaturation,
    ``HigherToposTheory.weakSaturation_eq_sInf_sourceWeaklySaturated,
    ``HigherToposTheory.isSourceWeaklySaturated_llp]
