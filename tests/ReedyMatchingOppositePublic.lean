module

import HigherToposTheory

open HigherToposTheory.ReedyCategory

example : List Lean.Name :=
  [``matchingDiagram, ``matchingMap, ``matchingMap_π, ``matchingIndexEquivOpLatching,
    ``matchingDiagram_eq_oppositeLatchingDiagram, ``matchingIsoOppositeLatching,
    ``matchingIsoOppositeLatching_inv_π, ``matchingMap_comp_matchingIsoOppositeLatching]
