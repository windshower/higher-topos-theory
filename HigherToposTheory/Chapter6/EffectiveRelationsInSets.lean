module

public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.EquivalenceRelation
import HigherToposTheory.Chapter6.OrdinaryEffectiveEpimorphisms

/-!
# Effective relations in sets

[HTT Fact 6.1.1.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=553),
April 2017, printed p. 535. An internal equivalence relation in types is
the kernel pair of its quotient map, which is also its coequalizer.
Effective epimorphisms of types are exactly the surjective maps.
-/

public section

open CategoryTheory Limits

universe u

namespace HigherToposTheory

variable {R X : Type u} {p₁ p₂ : R ⟶ X}

/-- The setoid represented by the two projections of the given internal relation. -/
def setoidOfTypeEquivalenceRelation (e : EquivalenceRelation p₁ p₂) : Setoid X :=
  ⟨TypeCat.Rel.ofPair p₁ p₂, TypeCat.equivalence_of_equivalenceRelation e⟩

/-- The actual quotient map of the relation represented by the two projections. -/
def quotientOfTypeEquivalenceRelation (e : EquivalenceRelation p₁ p₂) :
    X ⟶ Quotient (setoidOfTypeEquivalenceRelation e) :=
  TypeCat.ofHom (Quotient.mk _)

/-- Two elements have the same quotient precisely when the original relation relates them. -/
theorem quotientOfTypeEquivalenceRelation_eq_iff (e : EquivalenceRelation p₁ p₂) (x y : X) :
    quotientOfTypeEquivalenceRelation e x = quotientOfTypeEquivalenceRelation e y ↔
      TypeCat.Rel.ofPair p₁ p₂ x y :=
  ⟨Quotient.exact, @Quotient.sound X (setoidOfTypeEquivalenceRelation e) x y⟩

/-- The two original projections form the kernel pair of the quotient map. -/
theorem isKernelPair_quotientOfTypeEquivalenceRelation (e : EquivalenceRelation p₁ p₂) :
    IsKernelPair (quotientOfTypeEquivalenceRelation e) p₁ p₂ := by
  rw [IsKernelPair, Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · ext r
    exact (quotientOfTypeEquivalenceRelation_eq_iff e _ _).2 ⟨r, rfl, rfl⟩
  · rintro r s ⟨h₁, h₂⟩
    let a : PUnit.{u + 1} ⟶ R := TypeCat.ofHom (fun _ ↦ r)
    let b : PUnit.{u + 1} ⟶ R := TypeCat.ofHom (fun _ ↦ s)
    have hab := e.right_cancellation a b (by ext; exact h₁) (by ext; exact h₂)
    exact congrArg (fun f : PUnit.{u + 1} ⟶ R ↦ f PUnit.unit) hab
  · intro x y h
    exact (quotientOfTypeEquivalenceRelation_eq_iff e _ _).1 h

private theorem relationPushoutCocone_inl_eq_inr (e : EquivalenceRelation p₁ p₂)
    (c : PushoutCocone p₁ p₂) : c.inl = c.inr :=
  pushoutCocone_inl_eq_inr_of_section e.reflexivity₁ e.reflexivity₂ c

/-- The original relation has its ordinary quotient as a coequalizer, presented as a pushout. -/
theorem isPushout_quotientOfTypeEquivalenceRelation (e : EquivalenceRelation p₁ p₂) :
    IsPushout p₁ p₂ (quotientOfTypeEquivalenceRelation e) (quotientOfTypeEquivalenceRelation e) := by
  let q := quotientOfTypeEquivalenceRelation e
  let w : p₁ ≫ q = p₂ ≫ q := (isKernelPair_quotientOfTypeEquivalenceRelation e).w
  let desc (c : PushoutCocone p₁ p₂) : Quotient (setoidOfTypeEquivalenceRelation e) ⟶ c.pt :=
    TypeCat.ofHom <| Quotient.lift c.inl (by
      rintro _ _ ⟨r, rfl, rfl⟩
      have h : c.inl (p₁ r) = c.inr (p₂ r) :=
        congrArg (fun f : R ⟶ c.pt ↦ f r) c.condition
      rwa [← relationPushoutCocone_inl_eq_inr e c] at h)
  apply IsPushout.of_isColimit (PushoutCocone.IsColimit.mk w desc ?_ ?_ ?_)
  · intro c
    rfl
  · intro c
    exact relationPushoutCocone_inl_eq_inr e c
  · intro c g h _
    ext z
    obtain ⟨x, rfl⟩ := Quotient.exists_rep z
    exact congrArg (fun f : X ⟶ c.pt ↦ f x) h

/-- The given equivalence relation in sets is effective, with its ordinary quotient. -/
noncomputable def effectiveTypeEquivalenceRelation (e : EquivalenceRelation p₁ p₂) :
    EffectiveEquivalenceRelation p₁ p₂ where
  toEquivalenceRelation := e
  B := Quotient (setoidOfTypeEquivalenceRelation e)
  π := quotientOfTypeEquivalenceRelation e
  isKernelPair := isKernelPair_quotientOfTypeEquivalenceRelation e
  isPushout := isPushout_quotientOfTypeEquivalenceRelation e

/-- In the category of sets, a map is an effective epimorphism exactly when it is surjective. -/
theorem effectiveEpi_iff_surjective_types {X Y : Type u} (f : X ⟶ Y) :
    EffectiveEpi f ↔ Function.Surjective f := by
  constructor
  · intro hf
    let := hf
    exact CategoryTheory.surjective_of_epi f
  · intro hf
    let := (CategoryTheory.isSplitEpi_iff_surjective f).2 hf
    infer_instance

end HigherToposTheory
