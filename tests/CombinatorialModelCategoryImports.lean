module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``IsCombinatorialModelCategory, ``IsCombinatorialModelCategory.of_generators,
    ``IsCombinatorialModelCategory.of_rlp, ``IsCombinatorialModelCategory.exists_generators,
    ``IsCombinatorialModelCategory.isAccessibleSubcategory_weakEquivalences,
    ``IsCombinatorialModelCategory.isPerfectMorphismClass_weakEquivalences_iff,
    ``IsPerfectMorphismClass.of_accessible, ``cofibrations_eq_weakSaturation_iff_rlp,
    ``trivialCofibrations_eq_weakSaturation_iff_rlp, ``ArisesFromPerfectMorphismClass,
    ``arisesFromPerfectMorphismClass_iff]
