module

import HigherToposTheory

open CategoryTheory HomotopicalAlgebra SSet
open HigherToposTheory HigherToposTheory.MarkedSSet

universe u

-- A client of the root applying the class change to an arbitrary original
-- marked slice map sees the actual identity map of functors.
example {S : SSet.{u}} {X Y : MarkedSSetOver S} (f : X ⟶ Y)
    (hC : cofibrationsOver S f) (hW : IsCartesianEquivalence f) :
    ∃ (M₁ M₂ : ModelCategory (MarkedSSetOver S)),
      let I := 𝟭 (MarkedSSetOver S)
      I.map f = f ∧
      @trivialCofibrations (MarkedSSetOver S) _ M₁.categoryWithCofibrations
        M₁.categoryWithWeakEquivalences _ _ f ∧
      @trivialCofibrations (MarkedSSetOver S) _ M₂.categoryWithCofibrations
        M₂.categoryWithWeakEquivalences _ _ (I.map f) := by
  obtain ⟨M₁, M₂, hC₁, hW₁, _, _, hQuillen⟩ :=
    exists_cartesianMaximalMarkingQuillenAdjunction S
  have hSource : @trivialCofibrations (MarkedSSetOver S) _ M₁.categoryWithCofibrations
      M₁.categoryWithWeakEquivalences _ _ f := by
    rw [trivialCofibrations, hC₁, hW₁]
    exact ⟨hC, hW⟩
  exact ⟨M₁, M₂, rfl, hSource,
    @IsQuillenAdjunction.map_trivialCofibration _ _ _ _ M₁ M₂ _ _ Adjunction.id hQuillen _ _ f hSource⟩
