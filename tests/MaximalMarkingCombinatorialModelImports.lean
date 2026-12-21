module

import HigherToposTheory

open CategoryTheory HomotopicalAlgebra Limits SSet
open HigherToposTheory HigherToposTheory.MarkedSSet

universe u

-- A client of the Book root applies left properness to its supplied square.
example {S : SSet.{u}} {A B C D : MarkedSSetOver S}
    {i : A ⟶ B} {j : A ⟶ C} {k : B ⟶ D} {l : C ⟶ D}
    (sq : IsPushout i j k l) (hi : cofibrationsOver S i) (hj : maximalMarkingEquivalences S j) :
    maximalMarkingEquivalences S k := by
  obtain ⟨M, hProper, _, hC, hW, _, _, _⟩ := exists_leftProperCombinatorialMaximalMarkingModel S
  let := M
  have hCo : Cofibration i := (cofibration_iff i).2 (hC.symm ▸ hi)
  have hWe : WeakEquivalence j := (weakEquivalence_iff j).2 (hW.symm ▸ hj)
  exact hW ▸ (weakEquivalence_iff k).1 ((isLeftProper_iff _).1 hProper sq hCo hWe)
