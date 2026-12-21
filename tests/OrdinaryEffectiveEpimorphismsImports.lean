module

import HigherToposTheory.Chapter6.OrdinaryEffectiveEpimorphisms

/-!
Narrow public import for HTT Remark 6.1.1.5. The hypotheses below use only what the module
exports: kernel pairs, Mathlib's effective epimorphisms and equivalence relations, and HTT's
equivalence relations.
-/

open CategoryTheory Limits HigherToposTheory

universe v u

variable {C : Type u} [Category.{v} C] {R X Y : C} {f : X ⟶ Y} {p₁ p₂ : R ⟶ X}

-- HTT's notion of an equivalence relation unfolds across the module boundary.
example {S : C} (q₁ q₂ : S ⟶ X) :
    IsHomEquivalenceRelation q₁ q₂ ↔ JointlyMono₂ q₁ q₂ ∧
      ∀ T : C, Equivalence fun a b : T ⟶ X ↦ ∃ s : T ⟶ S, s ≫ q₁ = a ∧ s ≫ q₂ = b :=
  Iff.rfl

/-- With only a kernel pair, an effective epimorphism is the quotient map of an effective
equivalence relation in HTT's sense. -/
example (h : IsKernelPair f p₁ p₂) [EffectiveEpi f] :
    ∃ (S : C) (q₁ q₂ : S ⟶ X) (w : q₁ ≫ f = q₂ ≫ f), IsHomEquivalenceRelation q₁ q₂ ∧
      IsKernelPair f q₁ q₂ ∧ Nonempty (IsColimit (Cofork.ofπ f w)) :=
  (exists_homEffectiveEquivalenceRelation_iff_precomp h).2 ((effectiveEpi_iff_precomp h).1 ‹_›)

/-- An effective epimorphism with a chosen pullback of its kernel pair is the quotient map of an
effective equivalence relation in Mathlib's sense. -/
example (h : IsKernelPair f p₁ p₂) [HasPullback p₂ p₁] [EffectiveEpi f] :
    ∃ (S : C) (q₁ q₂ : S ⟶ X), IsEquivalenceRelation q₁ q₂ ∧ IsKernelPair f q₁ q₂ ∧
      IsPushout q₁ q₂ f f :=
  (exists_effectiveEquivalenceRelation_iff_precomp h).2 ((effectiveEpi_iff_precomp h).1 ‹_›)

example : List Lean.Name :=
  [ ``range_precomp_subset,
    ``nonempty_isColimit_cofork_iff_precomp,
    ``IsHomEquivalenceRelation,
    ``isHomEquivalenceRelation_of_isKernelPair,
    ``exists_homEffectiveEquivalenceRelation_iff_precomp,
    ``exists_homEffectiveEquivalenceRelation_iff_effectiveEpi,
    ``pushoutCocone_inl_eq_inr_of_section,
    ``exists_effectiveEquivalenceRelation_iff_precomp,
    ``effectiveEpi_iff_nonempty_isColimit_cofork,
    ``effectiveEpi_iff_precomp,
    ``effectiveEpi_iff_epi_and_range_precomp]
