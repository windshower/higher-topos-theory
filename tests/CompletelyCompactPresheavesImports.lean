module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name := [
  ``IsCompletelyCompact,
  ``isCompletelyCompact_iff_covariantYoneda,
  ``isCompletelyCompact_iff_preservesSmallColimits,
  ``IsCompletelyCompact.of_retract,
  ``IsCompletelyCompact.of_retractTriangle,
  ``isCompletelyCompact_iff_of_iso,
  ``printedYonedaDensityLeg,
  ``printedYonedaDensityLeg_interval,
  ``IsCompletelyCompact.exists_printedYonedaDensity_retractTriangle,
  ``isCompletelyCompact_printedYonedaVertex,
  ``isCompletelyCompact_iff_printedYoneda_retractTriangle,
  ``isCompletelyCompact_iff_printedYoneda_retract]
