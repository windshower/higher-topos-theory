module

import HigherToposTheory

open HigherToposTheory.ProductPreservingDiagramModel

example : List Lean.Name :=
  [``Diagram, ``inclusion, ``reflection, ``reflectionAdjunction,
    ``weakEquivalences_eq, ``fibrations_eq, ``weakEquivalences_iff, ``fibrations_iff, ``reflection_isQuillenAdjunction,
    ``tensor, ``cotensor, ``HigherToposTheory.ProductPreservingDiagramSimplicial.diagramEnrichment, ``isSimplicialModelCategory]
