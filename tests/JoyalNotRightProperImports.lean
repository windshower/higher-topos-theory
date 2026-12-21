module

import HigherToposTheory

/-!
Root-import checks for HTT Remark 2.2.5.3 (`HigherToposTheory.Chapter2.JoyalNotRightProper`).
The names resolve without ambiguity under `open SSet HigherToposTheory`.
-/

open CategoryTheory HomotopicalAlgebra HigherToposTheory SSet
open scoped Simplicial

namespace JoyalNotRightProperImportTests

example : List Lean.Name :=
  [``categoricalFibrations_stdSimplex_of_quasicategory,
    ``categoricalFibrations_stdSimplex_δ_one,
    ``preimage_horn_two_one,
    ``isPullback_boundary_one_horn_two_one,
    ``eq_of_hom_homotopyCategory_boundary_one,
    ``SimplicialMap.not_isCategoricalEquivalence_boundary_one,
    ``joyalModelCategory_rightProperness_counterexample,
    ``joyalModelCategory_not_isRightProper,
    ``not_isRightProper_of_weakEquivalences_eq_of_fibrations_eq]

-- A client that installs the Joyal structure as a local instance in another universe reads the
-- conclusion against its own instance.
noncomputable local instance : ModelCategory SSet.{1} := joyalModelCategory

example : ¬ IsRightProper SSet.{1} := joyalModelCategory_not_isRightProper

end JoyalNotRightProperImportTests
