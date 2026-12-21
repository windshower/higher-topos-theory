module

import HigherToposTheory.Chapter5.KappaCompactLeftFibrations

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

namespace HigherToposTheory

-- The two clauses combine without assumptions on the relative sizes of the indexing shapes,
-- the quasicategories and the cardinal, here in universes 0, 1 and 2.
example {C D : SSet.{1}} {κ : Cardinal.{2}} (f : C ⟶ D)
    (hf : IsSmallKappaContinuous.{1, 2, 0} f κ) (y : D _⦋0⦌)
    (hy : y ∈ (kappaCompactObjects.{1, 2, 0} D κ).obj (op ⦋0⦌)) :
    IsKappaCompactLeftFibration.{1, 2, 0} κ ((Over.pullback f).obj
      (Over.mk (simplicialUndercategoryProjection (SSet.const y : (Δ[0] : SSet.{1}) ⟶ D)))) :=
  ((isKappaCompactObject_iff_isKappaCompactLeftFibration y).1
    ((mem_kappaCompactObjects_obj_zero y).1 hy)).baseChange hf

-- Instance search finds the size comparison used by the classifier criterion, and the
-- criterion then applies to the canonical classifier in place of the corepresented functor.
example {C : SSet.{1}} (x : C _⦋0⦌) (hx : IsCompactObject.{1, 0} x) :
    IsSmallKappaContinuous.{2, 0, 0} (smallLeftFibrationDiagram (simplicialUndercategoryProjection
      (SSet.const x : (Δ[0] : SSet.{1}) ⟶ C))) Cardinal.aleph0 := by
  have h := (isKappaCompactObject_iff_isKappaCompactLeftFibration x).1 hx
  exact (isKappaCompactLeftFibration_iff_of_classification h.2.1 _
    (smallLeftFibration_classification _ h.2.1)).1 h

example : List Lean.Name :=
  [``isKappaCompactObject_iff_isSmallKappaContinuous,
    ``isKappaCompactLeftFibration_iff_exists_classifier,
    ``isCompletelyCompactLeftFibration_iff_exists_classifier,
    ``LeftFibrationCovariantZigzag.isKappaCompactLeftFibration_iff]

end HigherToposTheory
