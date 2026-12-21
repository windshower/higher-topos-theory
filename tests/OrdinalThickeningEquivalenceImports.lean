module

import HigherToposTheory

/-! An ordinary Book import exposes the coherent ordinal equivalence and its
actual-map and vertex comparisons. -/

open HigherToposTheory

example : List Lean.Name :=
  [``ThickeningEndpointComposite.chain_spec,
    ``thickeningEndpointComposite_vertex_existsUnique,
    ``thickeningToOrdinal_unique,
    ``thickeningToOrdinal_map_app,
    ``thickeningToOrdinal_map_weakEquivalence,
    ``coherentRealizationOrdinalAugmentation_isGeometricEquivalence]
