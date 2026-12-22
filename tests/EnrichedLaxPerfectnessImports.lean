module

import HigherToposTheory

open HigherToposTheory.EnrichedModel

example : List Lean.Name :=
  [``enrichedWeakEquivalencesAlong, ``enrichedWeakEquivalencesAlong_stableUnderFilteredColimits,
    ``enrichedWeakEquivalencesAlong_colimitComparison, ``enrichedWeakEquivalencesAlong_perfect,
    ``LocalizedUnitComparison.ofLocalization, ``weakEquivalence_of_isIso_modelLocalizationMap]
