module

import HigherToposTheory.Chapter7.FunctorFilteredColimits

/-!
The module on left exact colimits in functor categories gives the names on pointwise colimits of
functors that preserve a limit diagram, and those on colimit functors that moved to an earlier
module.
-/

open HigherToposTheory.FunctorFilteredColimits

example : List Lean.Name :=
  [``HigherToposTheory.isLimitDiagram_comp_of_colimitFunctorFromSection,
    ``HigherToposTheory.colimitConeApex_eq_app_coneApex,
    ``HigherToposTheory.FunctorFilteredColimits.colimitDiagramRestriction_eq,
    ``HigherToposTheory.FunctorFilteredColimits.coneApex,
    ``HigherToposTheory.FunctorFilteredColimits.colimitFunctor_eq_apex,
    ``LeftExactColimit.isLimitDiagram_comp_of_pointwise_colimitDiagram,
    ``LeftExactColimit.isPullbackSquare_comp_of_pointwise_colimitDiagram,
    ``LeftExactColimit.isPullbackSquare_colimitConeApex]
