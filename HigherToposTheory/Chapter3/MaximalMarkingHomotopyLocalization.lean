module

public import HigherToposTheory.Chapter3.CartesianMaximalMarkingLocalization
import HigherToposTheory.Chapter3.MaximalMarkingCombinatorialModel
import all HigherToposTheory.Chapter3.MaximalMarkingQuillenEquivalence
public import Mathlib.CategoryTheory.Localization.Composition

/-!
# Localization of the Cartesian model by maximal marking

[HTT Remark 3.1.5.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=185)
(April 2017, printed p. 167). The two actual model structures have the
same cofibrations, and the identity induces a further localization on
their homotopy categories. A functor out of the marked slice inverting
the Cartesian weak equivalences inverts the enlarged class exactly when
it inverts the original maximal-marking units.
-/

public section

open CategoryTheory HomotopicalAlgebra SSet

universe u v w

namespace HigherToposTheory.MarkedSSet

noncomputable section

variable {S : SSet.{u}}

private theorem cartesianEquivalences_le_maximalMarkingEquivalences :
    cartesianEquivalences S ≤ maximalMarkingEquivalences S :=
  fun _ _ _ hf ↦ maximalMarkingEquivalences_of_isCartesianEquivalence hf

/-- The actual identity comparison between the homotopy categories of the two
marked model structures. -/
def cartesianToMaximalMarkingHomotopy (S : SSet.{u}) :
    (cartesianEquivalences S).Localization ⥤ (maximalMarkingEquivalences S).Localization :=
  Localization.lift (maximalMarkingEquivalences S).Q
    (fun _ _ f hf ↦ Localization.inverts (maximalMarkingEquivalences S).Q
      (maximalMarkingEquivalences S) f (cartesianEquivalences_le_maximalMarkingEquivalences _ hf))
    (cartesianEquivalences S).Q

/-- The comparison acts on maps of the original marked slice via the identity. -/
def cartesianToMaximalMarkingHomotopy_fac (S : SSet.{u}) :
    (cartesianEquivalences S).Q ⋙ cartesianToMaximalMarkingHomotopy S ≅
      (maximalMarkingEquivalences S).Q :=
  Localization.fac _ _ _

/-- Passage from the Cartesian model to the maximal-marking model localizes the
Cartesian homotopy category at the images of the enlarged weak-equivalence class. -/
theorem isLocalization_cartesianToMaximalMarkingHomotopy (S : SSet.{u}) :
    (cartesianToMaximalMarkingHomotopy S).IsLocalization
      ((maximalMarkingEquivalences S).map (cartesianEquivalences S).Q) := by
  have : ((cartesianEquivalences S).Q ⋙ cartesianToMaximalMarkingHomotopy S).IsLocalization
      (maximalMarkingEquivalences S) :=
    Functor.IsLocalization.of_iso _ (cartesianToMaximalMarkingHomotopy_fac S).symm
  exact Functor.IsLocalization.of_comp _ _ _ _ (maximalMarkingEquivalences S)
    cartesianEquivalences_le_maximalMarkingEquivalences rfl

/-- In the Cartesian homotopy theory, imposing the original maximal-marking units
is equivalent to imposing all maximal-marking weak equivalences. -/
theorem maximalMarkingEquivalences_isInvertedBy_iff
    {E : Type w} [Category.{v} E] (F : MarkedSSetOver S ⥤ E)
    (hF : (cartesianEquivalences S).IsInvertedBy F) :
    (maximalMarkingEquivalences S).IsInvertedBy F ↔
      ∀ X : MarkedSSetOver S, IsIso (F.map ((sharpOverAdjunction S).unit.app X)) := by
  constructor
  · intro h X
    exact h _ (maximalMarkingEquivalences_sharpOverAdjunction_unit X)
  · intro h X Y f hf
    let η := (sharpOverAdjunction S).unit
    have : IsIso (F.map (η.app X)) := h X
    have : IsIso (F.map (η.app Y)) := h Y
    unfold maximalMarkingEquivalences at hf
    have : IsIso (F.map ((forgetOver S ⋙ sharpOver S).map f)) := hF _ hf
    have naturality :
        F.map f ≫ F.map (η.app Y) =
          F.map (η.app X) ≫ F.map ((forgetOver S ⋙ sharpOver S).map f) := by
      rw [← F.map_comp, ← F.map_comp]
      exact congrArg F.map (η.naturality f)
    have : IsIso (F.map f ≫ F.map (η.app Y)) := by
      rw [naturality]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (F.map (η.app Y))

/-- **HTT Remark 3.1.5.5.** The maximal-marking model on the marked slice is a
left Bousfield localization of the Cartesian model with the same cofibrations
and a larger weak-equivalence class. -/
theorem exists_cartesianMaximalMarkingBousfieldLocalization (S : SSet.{u}) :
    ∃ (M₁ M₂ : ModelCategory (MarkedSSetOver S)),
      (letI := M₁; HomotopicalAlgebra.cofibrations (MarkedSSetOver S) = cofibrationsOver S) ∧
      (letI := M₂; HomotopicalAlgebra.cofibrations (MarkedSSetOver S) = cofibrationsOver S) ∧
      (letI := M₁; weakEquivalences (MarkedSSetOver S) = cartesianEquivalences S) ∧
      (letI := M₂; weakEquivalences (MarkedSSetOver S) = maximalMarkingEquivalences S) ∧
      cartesianEquivalences S ≤ maximalMarkingEquivalences S := by
  obtain ⟨M₁, _, hC₁, hW₁, _, _⟩ := exists_cartesianModelCategory S
  obtain ⟨M₂, _, _, hC₂, hW₂, _, _, _⟩ := exists_leftProperCombinatorialMaximalMarkingModel S
  exact ⟨M₁, M₂, hC₁, hC₂, hW₁, hW₂, cartesianEquivalences_le_maximalMarkingEquivalences⟩

end

end HigherToposTheory.MarkedSSet
