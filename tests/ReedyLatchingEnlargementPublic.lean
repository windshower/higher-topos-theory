module

import HigherToposTheory

open HigherToposTheory.ReedyCategory

example : List Lean.Name :=
  [``factorLatchingTriangle_isInitial, ``latchingInclusion_final,
    ``latchingEnlargement_contains_iff_printed, ``rightEndomorphisms_eq_id_of_printed,
    ``latchingEnlargementIso, ``latchingEnlargementIso_ι, ``latchingEnlargementIso_comp,
    ``matchingInclusion_initial, ``matchingEnlargementIso, ``matchingEnlargementIso_inv_π,
    ``enlargedMatchingMap_comp_matchingEnlargementIso_inv]
