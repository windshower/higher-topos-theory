module

import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import HigherToposTheory.Chapter4.RelativeColimitBaseChange
import LeanFormalizations.Quasicategories.CategoricalAnodyneRestriction

/-!
Three applications of HTT Lemma 5.4.5.3. The projection of an undercategory in a quasicategory
is a left fibration. So cones under a diagram `g` in `C_{p/}` map to cones under its image in `C`
by a categorical fibration, which in particular lifts coherent isomorphisms. The projection
from a quasicategory to the point passes the Book test. A product projection `Q ⨯ S ⟶ S` onto
an arbitrary simplicial set `S` is a categorical fibration whose target need not be a
quasicategory.
-/

open CategoryTheory Limits MorphismProperty SSet HigherToposTheory

universe u

namespace UndercategoryCategoricalFibrationExamples

-- Cones under a diagram `g` in `C_{p/}` map to cones under its image in `C` by a categorical
-- fibration.
example {K L C : SSet.{u}} [C.Quasicategory] (p : K ⟶ C) (g : L ⟶ simplicialUndercategory p) :
    quasicategoryIsofibrations
      (simplicialUndercategoryPostcomp g (simplicialUndercategoryProjection p)) :=
  categoricalFibrations_le_quasicategoryIsofibrations _
    (categoricalFibrations_simplicialUndercategoryPostcomp g
      (categoricalFibrations_of_isLeftFibration
        (isLeftFibration_simplicialUndercategoryProjection p)))

-- Over the point, the Book test reduces to inner fibrancy of a quasicategory.
example {K X : SSet.{u}} [X.Quasicategory] (f : K ⟶ X) :
    SimplicialMap.IsCategoricalFibration (simplicialUndercategoryPostcomp f (terminal.from X)) :=
  isCategoricalFibration_simplicialUndercategoryPostcomp f
    ((SimplicialMap.isCategoricalFibration_iff_innerFibration_of_isTerminal _
      terminalIsTerminal).2 ((quasicategory_iff_innerFibration X).1 inferInstance))

-- The base of the product projection is arbitrary, beyond the printed ∞-category hypotheses.
example {K Q S : SSet.{u}} [Q.Quasicategory] (f : K ⟶ Q ⨯ S) :
    categoricalFibrations (simplicialUndercategoryPostcomp f prod.snd) :=
  categoricalFibrations_simplicialUndercategoryPostcomp f
    (of_isPullback (IsPullback.of_hasBinaryProduct' Q S)
      ((quasicategory_iff_categoricalFibrations_terminal_from Q).1 inferInstance))

end UndercategoryCategoricalFibrationExamples
