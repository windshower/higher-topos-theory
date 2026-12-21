module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``IsQuillenAdjunction.localizedWeakEquivalenceIso,
    ``IsQuillenAdjunction.localizedLeftReplacement,
    ``IsQuillenAdjunction.localizedRightReplacement,
    ``IsQuillenAdjunction.localizedLeftReplacement_map,
    ``IsQuillenAdjunction.localizedRightReplacement_map,
    ``IsQuillenAdjunction.leftReplacementIso,
    ``IsQuillenAdjunction.rightReplacementIso,
    ``IsQuillenAdjunction.leftReplacementIso_hom_app,
    ``IsQuillenAdjunction.rightReplacementIso_inv_app,
    ``IsQuillenAdjunction.replacement_unit_app,
    ``IsQuillenAdjunction.replacement_counit_app,
    ``IsQuillenAdjunction.transportedReplacementUnit,
    ``IsQuillenAdjunction.transportedReplacementCounit]
