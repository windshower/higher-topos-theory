module

import HigherToposTheory

open HigherToposTheory.TruncatedCoproductMorphisms

example : List Lean.Name :=
  [``isTruncatedMorphism_coproduct, ``isTruncatedMorphism_coproduct_of_universal_colimits,
    ``isCartesian_summand, ``summandVertex, ``apexVertex]
