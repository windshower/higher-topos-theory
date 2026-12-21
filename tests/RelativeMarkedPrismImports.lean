module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``MarkedSSet.vertexPrismEdge,
    ``MarkedSSet.vertexPrismEdge_comp_whiskerRight,
    ``MarkedSSet.finalVertexPrismEdge_eq_vertexPrismEdge,
    ``MarkedSSet.verticalMarkedPrism,
    ``MarkedSSet.relativeFinalVertexMarkedPrismInclusion,
    ``MarkedSSet.sigmaFinalVertexMarkedPrism,
    ``MarkedSSet.sigmaFinalVertexMarkedPrismι,
    ``MarkedSSet.isColimitSigmaFinalVertexMarkedPrism,
    ``MarkedSSet.markedAnodyne_verticalMarkedPrism_step,
    ``MarkedSSet.markedAnodyne_relativeFinalVertexMarkedPrismInclusion]
