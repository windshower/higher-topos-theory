module

import HigherToposTheory

open CategoryTheory HomotopicalAlgebra HigherToposTheory MorphismProperty

universe w v₁ v₂ u₁ u₂

/-- Use the actual model structures from A.2.8.2 and compare the derived
functors of the original postcomposition adjunctions and the identity. -/
example {J : Type w} [SmallCategory J] {A : Type u₁} {B : Type u₂}
    [Category.{v₁} A] [Category.{v₂} B] [ModelCategory A] [ModelCategory B]
    [IsLocallyPresentable.{w} A] [IsLocallyPresentable.{w} B]
    {L : A ⥤ B} {R : B ⥤ A} {adj : L ⊣ R} (q : IsQuillenAdjunction adj)
    (hEq : q.leftDerived.IsEquivalence)
    (IA GA : MorphismProperty A) (IB GB : MorphismProperty B)
    [IsSmall.{w} IA] [IsSmall.{w} GA] [IsSmall.{w} IB] [IsSmall.{w} GB]
    (hIA : IA.rlp = trivialFibrations A) (hGA : GA.rlp = fibrations A)
    (hIB : IB.rlp = trivialFibrations B) (hGB : GB.rlp = fibrations B) :
    ∃ (P₁ I₁ : ModelCategory (J ⥤ A)) (P₂ I₂ : ModelCategory (J ⥤ B)),
      (∃ p : @IsQuillenAdjunction (J ⥤ A) (J ⥤ B) _ _ P₁ P₂ _ _ (adj.whiskerRight J),
        (@IsQuillenAdjunction.leftDerived _ _ _ _ P₁ P₂ _ _ _ p).IsEquivalence) ∧
      (∃ i : @IsQuillenAdjunction (J ⥤ A) (J ⥤ B) _ _ I₁ I₂ _ _ (adj.whiskerRight J),
        (@IsQuillenAdjunction.rightDerived _ _ _ _ I₁ I₂ _ _ _ i).IsEquivalence) ∧
      (∃ q₀ : @IsQuillenAdjunction (J ⥤ A) (J ⥤ A) _ _ P₁ I₁ _ _ Adjunction.id,
        (@IsQuillenAdjunction.leftDerived _ _ _ _ P₁ I₁ _ _ _ q₀).IsEquivalence) := by
  obtain ⟨P₁, I₁, _, _, _, _, _, hP₁, hI₁⟩ := exists_diagramModelStructures J A IA GA hIA hGA
  obtain ⟨P₂, I₂, _, _, _, _, _, hP₂, hI₂⟩ := exists_diagramModelStructures J B IB GB hIB hGB
  have hP₁' := And.intro hP₁.2.1 hP₁.2.2.1
  have hP₂' := And.intro hP₂.2.1 hP₂.2.2.1
  have hI₁' := And.intro hI₁.1 (And.intro hI₁.2.1 hI₁.2.2.1)
  have hI₂' := And.intro hI₂.1 (And.intro hI₂.2.1 hI₂.2.2.1)
  obtain ⟨⟨p, hp⟩, ⟨i, hi⟩⟩ :=
    diagramModelPostcomposition q P₁ I₁ P₂ I₂ hP₁' hP₂' hI₁' hI₂'
  exact ⟨P₁, I₁, P₂, I₂, ⟨p, hp hEq⟩,
    ⟨i, (@IsQuillenAdjunction.left_isEquivalence_iff_right _ _ _ _ I₁ I₂ _ _ _ i).1 (hi hEq)⟩,
    identity_quillenEquivalence_diagramModels P₁ I₁ hP₁' hI₁'⟩
