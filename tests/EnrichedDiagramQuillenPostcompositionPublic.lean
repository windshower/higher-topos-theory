module

import HigherToposTheory

open HigherToposTheory.EnrichedFunctorCategory

example : List Lean.Name :=
  [``postcomposeAdjunction, ``postcomposeAdjunction_unit_app, ``postcomposeAdjunction_counit_app,
   ``diagramEnrichedHom, ``postcomposeEnrichedHomObjectIso, ``postcomposeEnrichedHomObjectIso_hom_projection,
   ``isQuillenAdjunction_postcompose_projective, ``isQuillenAdjunction_postcompose_injective,
   ``exists_postcompositionQuillenModels]
