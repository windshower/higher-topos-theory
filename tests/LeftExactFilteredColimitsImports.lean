module

import HigherToposTheory.Chapter7.LeftExactFilteredColimits

/-!
The module on filtered colimits of spaces alone gives its public names.
-/

open HigherToposTheory.FunctorFilteredColimits

example : List Lean.Name :=
  [``spacesLeftExactColimit,
    ``colimitFunctorFromSection_spacesLeftExactColimit,
    ``hasLeftExactFilteredColimits_spaces,
    ``LeftExactColimit.exists_fullSubcategory,
    ``LeftExactColimit.isTruncatedObject_colimitConeApex,
    ``LeftExactColimit.exists_truncatedObjects,
    ``hasLeftExactFilteredColimits_truncatedObjects,
    ``hasLeftExactFilteredColimits_truncatedSpaces]
