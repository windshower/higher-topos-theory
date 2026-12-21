module

import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration

/-!
Import regression test for HTT Lemma 5.4.5.3. The narrow module exports the comparison of the
categorical-fibration tests, both forms of the lemma and, through its public import, the lifting
transport.
-/

example : List Lean.Name :=
  [ ``HigherToposTheory.hasLiftingProperty_simplicialUndercategoryPostcomp
  , ``HigherToposTheory.SimplicialMap.isCategoricalFibration_iff_categoricalFibrations
  , ``HigherToposTheory.categoricalFibrations_simplicialUndercategoryPostcomp
  , ``HigherToposTheory.isCategoricalFibration_simplicialUndercategoryPostcomp
  ]
