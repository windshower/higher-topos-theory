module

import HigherToposTheory.Chapter5.PointwiseLimitDiagrams

/-! The module on pointwise limits alone gives its public names. -/

example : List Lean.Name :=
  [``HigherToposTheory.leftConeBaseVertex,
    ``HigherToposTheory.simplicialLeftConeVertex_eq,
    ``HigherToposTheory.isLimitDiagram_productLeftCones,
    ``HigherToposTheory.isLimitDiagram_comp_of_base_eq,
    ``HigherToposTheory.isLimitDiagram_functor_iff,
    ``HigherToposTheory.exists_pointwiseLimitDiagram,
    ``HigherToposTheory.isLimitDiagram_functor_of_pointwise,
    ``HigherToposTheory.evalAtVertex_app_functionSpaceVertexEquiv,
    ``HigherToposTheory.isLimitDiagram_comp_of_pointwise]
