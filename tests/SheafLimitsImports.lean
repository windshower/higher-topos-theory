module

import HigherToposTheory.Chapter7.SheafLimits

/-!
The module on limits of sheaves alone gives its public names and exposes the definition of
sections over an open subset.
-/

open CategoryTheory HigherToposTheory Opposite SSet TopologicalSpace
open scoped Simplicial

example : List Lean.Name :=
  [``HigherToposTheory.sheafEvaluation_app_vertex,
    ``HigherToposTheory.isSheaf_of_pointwise_limitDiagram,
    ``HigherToposTheory.isLimitDiagram_sheavesOfSpace_of_evaluation,
    ``HigherToposTheory.exists_limitDiagram_sheavesOfSpace,
    ``HigherToposTheory.isLimitDiagram_sheavesOfSpace_iff,
    ``HigherToposTheory.isLimitDiagram_sheavesOfSpace_ι_iff,
    ``HigherToposTheory.isLimitDiagram_sheavesOfSpace_iff_of_finite,
    ``HigherToposTheory.admitsFiniteColimits_op_sheavesOfSpace,
    ``HigherToposTheory.isLeftExact_sheafEvaluation,
    ``HigherToposTheory.isLeftExact_sheavesOfSpace_ι,
    ``HigherToposTheory.isPullbackSquare_sheavesOfSpace_iff,
    ``HigherToposTheory.exists_isPullbackSquare_sheavesOfSpace,
    ``HigherToposTheory.isFinal_sheavesOfSpace_iff,
    ``HigherToposTheory.isSheaf_const_of_isFinal,
    ``HigherToposTheory.exists_isFinal_sheavesOfSpace,
    ``HigherToposTheory.admitsFiniteColimits_op_spaces,
    ``HigherToposTheory.exists_limitDiagram_sheavesOfSpace_spaces,
    ``HigherToposTheory.isLimitDiagram_sheavesOfSpace_spaces_iff]

example {X : Type} [TopologicalSpace X] (C : SSet.{0}) (U : Opens X) :
    sheafEvaluation C U = (sheavesOfSpace X C).ι ≫ evalAtVertex (posetOpVertex U) C := rfl
