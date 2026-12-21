module

import HigherToposTheory

open HigherToposTheory.EnrichedFunctorCategory

example : List Lean.Name :=
  [``restriction, ``restriction_map_component, ``extensionLeftAdjunction, ``extensionRightAdjunction,
   ``extensionLeft_isQuillen_projective, ``extensionRight_isQuillen_injective,
   ``exists_enrichedDiagramRestrictionQuillen]
