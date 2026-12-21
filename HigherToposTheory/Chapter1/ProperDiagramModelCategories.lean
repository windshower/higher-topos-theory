module

public import HigherToposTheory.Chapter1.DiagramModelStructures
public import HigherToposTheory.Chapter1.ProperModelCategories

import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.LiftingProperties.Limits
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Proper diagram model categories

[HTT Remark A.2.8.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=850),
April 2017, printed p. 832. The projective and injective model structures on
the original functor category inherit left and right properness.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty

universe w v u

namespace HigherToposTheory

variable {J : Type w} [SmallCategory J] {A : Type u} [Category.{v} A] [ModelCategory A]

private theorem projectiveCofibrations_le_injectiveCofibrations [HasProducts.{w} A] :
    projectiveCofibrations J A ≤ injectiveCofibrations J A := by
  intro F G f hf
  apply (injectiveCofibrations_iff f).2
  intro j
  apply (cofibration_iff _).2
  rw [← trivialFibrations_llp]
  intro X Y p hp
  apply ((evaluationAdjunctionLeft A j).hasLiftingProperty_iff f p).2
  apply hf
  rw [show projectiveFibrations J A ⊓ diagramWeakEquivalences J A =
      (trivialFibrations A).functorCategory J by
    ext X Y q
    exact forall_and.symm]
  intro k
  rw [← cofibrations_rlp]
  intro U V i hi
  change HasLiftingProperty i (Limits.Pi.lift (fun g : k ⟶ j ↦ Limits.Pi.π _ g ≫ p))
  have hProduct : Limits.Pi.lift (fun g : k ⟶ j ↦ Limits.Pi.π _ g ≫ p) =
      Limits.Pi.map (fun _ : k ⟶ j ↦ p) := by
    apply Limits.Pi.hom_ext
    intro g
    simp
  rw [hProduct]
  let : ∀ _ : k ⟶ j, HasLiftingProperty i p :=
    fun _ ↦ hasLiftingProperty_of_wfs _ _ hi hp
  infer_instance

/-- Evaluation of the supplied pushout detects left properness when
cofibrations are componentwise cofibrations and weak equivalences are
componentwise weak equivalences. -/
theorem isLeftProper_diagramModel
    (M : ModelCategory (J ⥤ A))
    (hW : letI := M; weakEquivalences (J ⥤ A) = diagramWeakEquivalences J A)
    (hM : letI := M; cofibrations (J ⥤ A) ≤ injectiveCofibrations J A)
    (hA : IsLeftProper A) : letI := M; IsLeftProper (J ⥤ A) := by
  let := M
  apply (isLeftProper_iff (J ⥤ A)).2
  intro F G F' G' i j j' i' sq hi hj
  apply (weakEquivalence_iff j').2
  rw [hW]
  apply (diagramWeakEquivalences_iff j').2
  intro k
  have hi' := (injectiveCofibrations_iff i).1 (hM _ ((cofibration_iff i).1 hi)) k
  have hj' := (weakEquivalence_iff j).1 hj
  rw [hW] at hj'
  exact (isLeftProper_iff A).1 hA (((evaluation J A).obj k).map_isPushout sq)
    hi' ((diagramWeakEquivalences_iff j).1 hj' k)

/-- Evaluation of the supplied pullback detects right properness when
fibrations are componentwise fibrations and weak equivalences are
componentwise weak equivalences. -/
theorem isRightProper_diagramModel
    (M : ModelCategory (J ⥤ A))
    (hW : letI := M; weakEquivalences (J ⥤ A) = diagramWeakEquivalences J A)
    (hM : letI := M; fibrations (J ⥤ A) ≤ projectiveFibrations J A)
    (hA : IsRightProper A) : letI := M; IsRightProper (J ⥤ A) := by
  let := M
  apply (isRightProper_iff (J ⥤ A)).2
  intro F' G' F G p' q' q p sq hp hq
  apply (weakEquivalence_iff q').2
  rw [hW]
  apply (diagramWeakEquivalences_iff q').2
  intro k
  have hp' := (projectiveFibrations_iff p).1 (hM _ ((fibration_iff p).1 hp)) k
  have hq' := (weakEquivalence_iff q).1 hq
  rw [hW] at hq'
  exact (isRightProper_iff A).1 hA (((evaluation J A).obj k).map_isPullback sq)
    hp' ((diagramWeakEquivalences_iff q).1 hq' k)

/-- **HTT A.2.8.4.** Each properness condition passes separately to both
original diagram models. The hypotheses on their classes are the equalities
for the projective and injective structures in A.2.8.2. -/
theorem diagramModelStructures_proper [HasProducts.{w} A] [HasCoproducts.{w} A]
    (P I : ModelCategory (J ⥤ A))
    (hP : letI := P
      cofibrations (J ⥤ A) = projectiveCofibrations J A ∧
        weakEquivalences (J ⥤ A) = diagramWeakEquivalences J A ∧
        fibrations (J ⥤ A) = projectiveFibrations J A)
    (hI : letI := I
      cofibrations (J ⥤ A) = injectiveCofibrations J A ∧
        weakEquivalences (J ⥤ A) = diagramWeakEquivalences J A ∧
        fibrations (J ⥤ A) = injectiveFibrations J A) :
    (IsLeftProper A → (letI := P; IsLeftProper (J ⥤ A)) ∧ (letI := I; IsLeftProper (J ⥤ A))) ∧
      (IsRightProper A → (letI := P; IsRightProper (J ⥤ A)) ∧ (letI := I; IsRightProper (J ⥤ A))) := by
  constructor
  · intro h
    exact ⟨isLeftProper_diagramModel P hP.2.1
      (hP.1 ▸ projectiveCofibrations_le_injectiveCofibrations) h, isLeftProper_diagramModel I hI.2.1 hI.1.le h⟩
  · intro h
    exact ⟨isRightProper_diagramModel P hP.2.1 hP.2.2.le h,
      isRightProper_diagramModel I hI.2.1
        (hI.2.2 ▸ injectiveFibrations_le_projectiveFibrations J A) h⟩

end HigherToposTheory

end
