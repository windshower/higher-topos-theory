module

public import HigherToposTheory.Chapter1.DiagramModelStructures
public import HigherToposTheory.Chapter1.PerfectModelRecognition
public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction

/-!
# Restriction of projective and injective diagrams

[HTT Proposition A.2.8.7, printed p. 833](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=851).
For a functor (f : C \to D), precomposition is right Quillen on projective
diagrams and left Quillen on injective diagrams. The model structures come
from Proposition A.2.8.2, and local presentability supplies the small
limits and colimits for the two pointwise Kan extensions.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty

namespace HigherToposTheory

universe u₁ u₂ v₁ v₂ u v w

section

variable {C : Type u₁} {D : Type u₂} {A : Type u}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v} A] [ModelCategory A]

private theorem precomp_map_diagramWeakEquivalence (f : C ⥤ D)
    {X Y : D ⥤ A} {p : X ⟶ Y} (hp : diagramWeakEquivalences D A p) :
    diagramWeakEquivalences C A (((Functor.whiskeringLeft C D A).obj f).map p) :=
  (diagramWeakEquivalences_iff _).2 fun x ↦ (diagramWeakEquivalences_iff p).1 hp (f.obj x)

variable [ModelCategory (C ⥤ A)] [ModelCategory (D ⥤ A)]

/-- Left Kan extension is left Quillen for the projective diagram structures. -/
theorem isQuillenAdjunction_lan_projective [HasColimitsOfSize.{v₁, max u₁ v₂} A]
    (f : C ⥤ D)
    (hFibC : fibrations (C ⥤ A) = projectiveFibrations C A)
    (hFibD : fibrations (D ⥤ A) = projectiveFibrations D A)
    (hWEC : weakEquivalences (C ⥤ A) = diagramWeakEquivalences C A)
    (hWED : weakEquivalences (D ⥤ A) = diagramWeakEquivalences D A) :
    IsQuillenAdjunction (f.lanAdjunction A) := by
  have mapFib {X Y : D ⥤ A} (p : X ⟶ Y) (hp : fibrations (D ⥤ A) p) :
      fibrations (C ⥤ A) (((Functor.whiskeringLeft C D A).obj f).map p) := by
    rw [hFibD] at hp
    rw [hFibC]
    exact (projectiveFibrations_iff _).2 fun x ↦ (projectiveFibrations_iff p).1 hp (f.obj x)
  constructor
  · intro X Y i hi
    rw [← trivialFibrations_llp] at hi ⊢
    intro U V p hp
    apply ((f.lanAdjunction A).hasLiftingProperty_iff i p).2
    obtain ⟨hpFib, hpWE⟩ := hp
    change fibrations (D ⥤ A) p at hpFib
    change weakEquivalences (D ⥤ A) p at hpWE
    rw [hWED] at hpWE
    have hWE := precomp_map_diagramWeakEquivalence f hpWE
    rw [← hWEC] at hWE
    exact hi _ ⟨mapFib p hpFib, hWE⟩
  · intro X Y i hi
    rw [← fibrations_llp] at hi ⊢
    intro U V p hp
    exact ((f.lanAdjunction A).hasLiftingProperty_iff i p).2 (hi _ (mapFib p hp))

/-- Precomposition is left Quillen for the injective diagram structures. -/
theorem isQuillenAdjunction_ran_injective [HasLimitsOfSize.{v₁, max u₁ v₂} A]
    (f : C ⥤ D)
    (hCofC : cofibrations (C ⥤ A) = injectiveCofibrations C A)
    (hCofD : cofibrations (D ⥤ A) = injectiveCofibrations D A)
    (hWEC : weakEquivalences (C ⥤ A) = diagramWeakEquivalences C A)
    (hWED : weakEquivalences (D ⥤ A) = diagramWeakEquivalences D A) :
    IsQuillenAdjunction (f.ranAdjunction A) := by
  have mapCof {X Y : D ⥤ A} (i : X ⟶ Y) (hi : cofibrations (D ⥤ A) i) :
      cofibrations (C ⥤ A) (((Functor.whiskeringLeft C D A).obj f).map i) := by
    rw [hCofD] at hi
    rw [hCofC]
    exact (injectiveCofibrations_iff _).2 fun x ↦ (injectiveCofibrations_iff i).1 hi (f.obj x)
  constructor
  · intro X Y i hi
    exact mapCof i hi
  · intro X Y i hi
    obtain ⟨hiCof, hiWE⟩ := hi
    change cofibrations (D ⥤ A) i at hiCof
    change weakEquivalences (D ⥤ A) i at hiWE
    rw [hWED] at hiWE
    have hWE := precomp_map_diagramWeakEquivalence f hiWE
    rw [← hWEC] at hWE
    exact ⟨mapCof i hiCof, hWE⟩

end

/-- HTT Proposition A.2.8.7. For a functor between small categories and a
combinatorial model category, the two Kan-extension adjunctions are Quillen
for the projective and injective structures, respectively. -/
theorem exists_diagramQuillenAdjunctions
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {A : Type u} [Category.{v} A] [ModelCategory A] [IsLocallyPresentable.{w} A]
    (f : C ⥤ D) (I G : MorphismProperty A) [IsSmall.{w} I] [IsSmall.{w} G]
    (hI : weakSaturation.{w} I = cofibrations A)
    (hG : weakSaturation.{w} G = trivialCofibrations A) :
    letI : HasLimitsOfSize.{w, w} A := hasLimitsOfSize_of_isLocallyPresentable
    ∃ (PC : ModelCategory (C ⥤ A)) (PD : ModelCategory (D ⥤ A))
      (MC : ModelCategory (C ⥤ A)) (MD : ModelCategory (D ⥤ A)),
      (letI := PC
       letI := PD
       cofibrations (C ⥤ A) = projectiveCofibrations C A ∧
       cofibrations (D ⥤ A) = projectiveCofibrations D A ∧
       weakEquivalences (C ⥤ A) = diagramWeakEquivalences C A ∧
       weakEquivalences (D ⥤ A) = diagramWeakEquivalences D A ∧
       fibrations (C ⥤ A) = projectiveFibrations C A ∧
       fibrations (D ⥤ A) = projectiveFibrations D A ∧
       IsQuillenAdjunction (f.lanAdjunction A)) ∧
      (letI := MC
       letI := MD
       cofibrations (C ⥤ A) = injectiveCofibrations C A ∧
       cofibrations (D ⥤ A) = injectiveCofibrations D A ∧
       weakEquivalences (C ⥤ A) = diagramWeakEquivalences C A ∧
       weakEquivalences (D ⥤ A) = diagramWeakEquivalences D A ∧
       fibrations (C ⥤ A) = injectiveFibrations C A ∧
       fibrations (D ⥤ A) = injectiveFibrations D A ∧
       IsQuillenAdjunction (f.ranAdjunction A)) := by
  let : HasLimitsOfSize.{w, w} A := hasLimitsOfSize_of_isLocallyPresentable
  have hIr : I.rlp = trivialFibrations A := by
    simpa only [weakSaturation_eq_llp_rlp_of_isLocallyPresentable, rlp_llp_rlp, cofibrations_rlp]
      using congrArg MorphismProperty.rlp hI
  have hGr : G.rlp = fibrations A := by
    simpa only [weakSaturation_eq_llp_rlp_of_isLocallyPresentable, rlp_llp_rlp,
      trivialCofibrations_rlp] using congrArg MorphismProperty.rlp hG
  obtain ⟨PC, MC, _, _, _, _, _, ⟨hpcC, hpwC, hpfC, _⟩, ⟨hmcC, hmwC, hmfC, _⟩⟩ :=
    exists_diagramModelStructures C A I G hIr hGr
  obtain ⟨PD, MD, _, _, _, _, _, ⟨hpcD, hpwD, hpfD, _⟩, ⟨hmcD, hmwD, hmfD, _⟩⟩ :=
    exists_diagramModelStructures D A I G hIr hGr
  refine ⟨PC, PD, MC, MD, ⟨hpcC, hpcD, hpwC, hpwD, hpfC, hpfD, ?_⟩,
    ⟨hmcC, hmcD, hmwC, hmwD, hmfC, hmfD, ?_⟩⟩
  · let := PC
    let := PD
    exact isQuillenAdjunction_lan_projective f hpfC hpfD hpwC hpwD
  · let := MC
    let := MD
    exact isQuillenAdjunction_ran_injective f hmcC hmcD hmwC hmwD

end HigherToposTheory
