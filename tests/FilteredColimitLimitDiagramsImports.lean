module

import HigherToposTheory.Chapter5.FilteredColimitLimitDiagrams

/-!
The module on filtered colimits of functors which preserve a small limit diagram gives its public
names.
-/

example : List Lean.Name :=
  [``HigherToposTheory.IsKappaFiltered.isLimitDiagram_comp_of_pointwise_colimitDiagram,
    ``HigherToposTheory.IsKappaFiltered.isPullbackSquare_comp_of_pointwise_colimitDiagram,
    ``HigherToposTheory.spaceColimitDiagramSection,
    ``HigherToposTheory.spaceColimitDiagramSection_restriction,
    ``HigherToposTheory.colimitFunctorFromSection_spaceColimitDiagramSection]
