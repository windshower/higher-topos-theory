module

import HigherToposTheory

open CategoryTheory HigherToposTheory HomotopicalAlgebra MorphismProperty

universe w v u

/-- A public consumer selects the properness direction independently for
each supplied diagram structure. -/
example {J : Type w} [SmallCategory J] {A : Type u} [Category.{v} A] [ModelCategory A]
    [Limits.HasProducts.{w} A] [Limits.HasCoproducts.{w} A]
    (P I : ModelCategory (J ⥤ A))
    (hP : letI := P
      cofibrations (J ⥤ A) = projectiveCofibrations J A ∧
        weakEquivalences (J ⥤ A) = diagramWeakEquivalences J A ∧
        fibrations (J ⥤ A) = projectiveFibrations J A)
    (hI : letI := I
      cofibrations (J ⥤ A) = injectiveCofibrations J A ∧
        weakEquivalences (J ⥤ A) = diagramWeakEquivalences J A ∧
        fibrations (J ⥤ A) = injectiveFibrations J A)
    (hL : IsLeftProper A) (hR : IsRightProper A) :
    (letI := I; IsLeftProper (J ⥤ A)) ∧ (letI := P; IsRightProper (J ⥤ A)) := by
  have h := diagramModelStructures_proper P I hP hI
  exact ⟨(h.1 hL).2, (h.2 hR).1⟩

/-- The witness from the mounted existence theorem supplies every model class
needed by the properness theorem. -/
example {J : Type w} [SmallCategory J] {A : Type u} [Category.{v} A] [ModelCategory A]
    [IsLocallyPresentable.{w} A] (I G : MorphismProperty A)
    [IsSmall.{w} I] [IsSmall.{w} G]
    (hI : I.rlp = trivialFibrations A) (hG : G.rlp = fibrations A)
    (hL : IsLeftProper A) (hR : IsRightProper A) :
    ∃ P Q : ModelCategory (J ⥤ A),
      (letI := P; weakEquivalences (J ⥤ A) = diagramWeakEquivalences J A ∧
        IsLeftProper (J ⥤ A) ∧ IsRightProper (J ⥤ A)) ∧
      (letI := Q; weakEquivalences (J ⥤ A) = diagramWeakEquivalences J A ∧
        IsLeftProper (J ⥤ A) ∧ IsRightProper (J ⥤ A)) := by
  let : Limits.HasLimitsOfSize.{w, w} A := hasLimitsOfSize_of_isLocallyPresentable
  obtain ⟨P, Q, _, _, _, _, _, hP, hQ⟩ := exists_diagramModelStructures J A I G hI hG
  have h := diagramModelStructures_proper P Q ⟨hP.1, hP.2.1, hP.2.2.1⟩ ⟨hQ.1, hQ.2.1, hQ.2.2.1⟩
  exact ⟨P, Q, ⟨hP.2.1, (h.1 hL).1, (h.2 hR).1⟩, ⟨hQ.2.1, (h.1 hL).2, (h.2 hR).2⟩⟩
