module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``IsSaturated, ``isSaturated_sInter, ``isSaturated_iInter, ``saturatedClosure,
    ``isLeast_saturatedClosure, ``saturatedClosure_subset_iff, ``IsSmallGeneratedSaturated,
    ``isSmallGeneratedSaturated_saturatedClosure]
