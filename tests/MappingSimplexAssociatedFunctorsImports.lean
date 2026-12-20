module

import HigherToposTheory.Chapter5.MappingSimplexAssociatedFunctors

open HigherToposTheory

example : List Lean.Name := [
  ``IsCartesianMappingSimplexQuasiEquivalence.intervalCorrespondence_isAssociatedRight,
  ``IsCartesianMappingSimplexQuasiEquivalence.edgeCorrespondence,
  ``IsCartesianMappingSimplexQuasiEquivalence.edgeCorrespondence_sourceInclusion_fst,
  ``IsCartesianMappingSimplexQuasiEquivalence.edgeCorrespondence_targetInclusion_fst,
  ``IsCartesianMappingSimplexQuasiEquivalence.edgeCorrespondence_isAssociatedRight]
