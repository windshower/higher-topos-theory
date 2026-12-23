module

import HigherToposTheory.Chapter6.GeometricMorphismTruncation
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter7.InfinityToposPoints

/-!
# Examples for HTT Propositions 5.5.6.28 and 6.3.1.9

1. **Pullback to a slice commutes with truncation.** For a space `y`, the projection
   `π_! : spaces_{/y} ⟶ spaces` has a right adjoint `π^*`, and `π^*` is the inverse image of a
   geometric morphism `spaces_{/y} ⟶ spaces`. For every `k ≥ -2`, `π^*` carries `k`-truncated
   spaces to `k`-truncated objects of the slice, and `τ≤k ∘ π^* ≃ τ≤k π^* ∘ τ≤k`.
2. **Uniqueness of truncation.** Applied to the identity geometric morphism of `spaces`, the
   comparison shows that any two `k`-truncation reflections of `spaces` are equivalent.
-/

open CategoryTheory SSet HigherToposTheory
open scoped Simplicial

namespace HigherToposTheoryExamples.GeometricMorphismTruncation

noncomputable section

local instance : spaces.{0}.Quasicategory := isInfinityTopos_spaces.quasicategory_ambient

/-- The slice of `spaces` over a space `y`. -/
abbrev Slice (y : spaces.{0} _⦋0⦌) : SSet.{1} :=
  simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{1}) ⟶ spaces.{0})

/-- The slice of an ∞-topos is an ∞-topos. -/
theorem isInfinityTopos_slice (y : spaces.{0} _⦋0⦌) : IsInfinityTopos.{0, 1} (Slice y) :=
  isInfinityTopos_simplicialOvercategory isInfinityTopos_spaces y

local instance (y : spaces.{0} _⦋0⦌) : (Slice y).Quasicategory :=
  (isInfinityTopos_slice y).quasicategory_ambient

/-! ### Pullback to a slice -/

/-- The étale geometric morphism `spaces_{/y} ⟶ spaces`. Its inverse image is the right adjoint
`π^*` of the projection `π_! : spaces_{/y} ⟶ spaces`. -/
theorem exists_sliceGeometricMorphism (y : spaces.{0} _⦋0⦌) :
    ∃ φ : GeometricMorphism.{0, 1} (Slice y) spaces.{0},
      IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection _) φ.inverseImage := by
  obtain ⟨g, h, hπ, hg, -, hgh⟩ := isInfinityTopos_spaces.exists_rightAdjoints_slice y
  exact ⟨{ sourceTopos := isInfinityTopos_slice y
           targetTopos := isInfinityTopos_spaces
           pushforward := h
           inverseImage := g
           adjunction := hgh
           leftExact := hg }, hπ⟩

/-- Pullback `π^* : spaces ⟶ spaces_{/y}` along `y ⟶ *` commutes with `k`-truncation, for every
`k ≥ -2`. It carries `k`-truncated spaces and `k`-truncated maps of spaces to `k`-truncated
objects and morphisms of the slice. -/
example (y : spaces.{0} _⦋0⦌) {k : ℤ} (hk : -2 ≤ k) :
    ∃ g : spaces.{0} ⟶ Slice y,
      IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection _) g ∧
      ∃ hg : ∀ x, IsTruncatedObject k x → IsTruncatedObject k (g.app _ x),
        (∀ {a b : spaces.{0} _⦋0⦌} (e : Edge a b), IsTruncatedMorphism k e →
          IsTruncatedMorphism k (e.map g)) ∧
        ∃ (R : spaces.{0} ⟶ (truncatedObjects k spaces.{0} : SSet.{1}))
          (RS : Slice y ⟶ (truncatedObjects k (Slice y) : SSet.{1})),
          IsQuasicategoryLeftAdjoint R (truncatedObjects k spaces.{0}).ι ∧
          IsQuasicategoryLeftAdjoint RS (truncatedObjects k (Slice y)).ι ∧
          AreHomotopic (g ≫ RS) (R ≫ truncatedObjectsMap g k hg) := by
  obtain ⟨φ, hπ⟩ := exists_sliceGeometricMorphism y
  obtain ⟨RS, R, hRS, hR, h⟩ := φ.exists_truncation_inverseImage hk
  exact ⟨φ.inverseImage, hπ, φ.isTruncatedObject_inverseImage k,
    fun e he ↦ φ.isTruncatedMorphism_inverseImage k e he, R, RS, hR, hRS, h⟩

/-! ### Uniqueness of truncation -/

/-- The identity geometric morphism of `spaces`. -/
def identity : GeometricMorphism.{0, 1} spaces.{0} spaces.{0} where
  sourceTopos := isInfinityTopos_spaces
  targetTopos := isInfinityTopos_spaces
  pushforward := 𝟙 _
  inverseImage := 𝟙 _
  adjunction := isQuasicategoryLeftAdjoint_of_iso (Iso.refl spaces.{0})
  leftExact := isLeftExact_of_isIso (𝟙 _)

/-- Any two `k`-truncation reflections of `spaces` are equivalent. -/
example {k : ℤ} {R R' : spaces.{0} ⟶ (truncatedObjects k spaces.{0} : SSet.{1})}
    (hR : IsQuasicategoryLeftAdjoint R (truncatedObjects k spaces.{0}).ι)
    (hR' : IsQuasicategoryLeftAdjoint R' (truncatedObjects k spaces.{0}).ι) :
    AreHomotopic R R' := by
  have h := identity.areHomotopic_truncation_inverseImage hR hR'
  have hid : truncatedObjectsMap identity.inverseImage k
      (identity.isTruncatedObject_inverseImage k) = 𝟙 _ :=
    (cancel_mono (truncatedObjects k spaces.{0}).ι).1 (by
      rw [truncatedObjectsMap_ι]
      rfl)
  rw [hid, Category.comp_id] at h
  exact h

end

end HigherToposTheoryExamples.GeometricMorphismTruncation
