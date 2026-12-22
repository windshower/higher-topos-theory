module

import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter7.LocalCoveringDimension
import all HigherToposTheory.Chapter7.LocalFillersHomotopyGroups
import HigherToposTheory.Chapter7.SheafStalks
import HigherToposTheory.Chapter7.SkyscraperSheaves

/-!
# Stalks of a skyscraper sheaf on the real line

Let `F` be the skyscraper sheaf at `0` on the real line with values in the discrete space `Bool`,
and let `f` be a morphism from `F` to the final sheaf. If `y ≠ 0`, then the sections of `F` near `y`
are contractible, so `f` is an equivalence on stalks at `y`. But `f` is not an equivalence, since
`F` has two components of global sections. The real line is metrizable of covering dimension `1`, so
the theorem on stalks shows that `f` is not an equivalence on stalks at `0`. In particular, all
points have to be considered in the theorem.
-/

open CategoryTheory HigherToposTheory SSet TopologicalSpace
open LeanFormalizations.Quasicategories (IsFinal)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.Examples.SheafStalks

/-- The real line in `Type 1`. -/
abbrev Line : Type 1 := ULift.{1} ℝ

/-- The skyscraper sheaf at `0` with values in `Bool`. -/
noncomputable abbrev skyscraper : (sheavesOfSpace Line spaces.{0} : SSet.{1}) _⦋0⦌ :=
  skyscraperSheaf (ULift.up 0) Bool

/-- Morphisms between final objects are equivalences. -/
theorem isIso_homMk_of_isFinal {x y : spaces.{0} _⦋0⦌} (hx : IsFinal spaces.{0} x)
    (hy : IsFinal spaces.{0} y) (e : Edge x y) : IsIso (homMk e) := by
  obtain ⟨tx⟩ := ((SimplicialMap.isHFinal_iff_isFinal x).2 hx).isTerminal_homotopyCategory
  obtain ⟨ty⟩ := ((SimplicialMap.isHFinal_iff_isFinal y).2 hy).isTerminal_homotopyCategory
  exact Limits.isIso_of_isTerminal tx ty _

/-- The values of a final sheaf are contractible. -/
theorem isFinal_sheafValue {t : (sheavesOfSpace Line spaces.{0} : SSet.{1}) _⦋0⦌}
    (ht : IsFinal _ t) (V : Opens Line) : IsFinal spaces.{0} (sheafValue t V) := by
  have h := (isFinal_sheavesOfSpace_iff ⟨_, isFinal_onePointSpace⟩ t).1 ht V
  rwa [sheafEvaluation_app_vertex] at h

variable {t : (sheavesOfSpace Line spaces.{0} : SSet.{1}) _⦋0⦌}

/-- Away from `0` the morphism is an equivalence on stalks. -/
theorem isStalkEquivalence_of_ne (ht : IsFinal _ t) (f : Edge skyscraper t) {y : Line}
    (hy : y ≠ ULift.up 0) : IsStalkEquivalence f y := by
  refine isStalkEquivalence_of_forall_exists fun V hV ↦
    ⟨V ⊓ ⟨{ULift.up 0}ᶜ, isOpen_compl_singleton⟩, inf_le_left, ⟨hV, hy⟩,
      isIso_homMk_of_isFinal ?_ (isFinal_sheafValue ht _) _⟩
  rw [sheafValue_skyscraperSheaf]
  have : IsEmpty (PLift ((ULift.up 0 : Line) ∈
      V ⊓ (⟨{ULift.up 0}ᶜ, isOpen_compl_singleton⟩ : Opens Line))) := ⟨fun h ↦ h.down.2 rfl⟩
  let : Unique (PLift ((ULift.up 0 : Line) ∈
      V ⊓ (⟨{ULift.up 0}ᶜ, isOpen_compl_singleton⟩ : Opens Line)) → Bool) := Pi.uniqueOfIsEmpty _
  exact isFinal_ofKan_discreteKan _

/-- The morphism is not an equivalence: the skyscraper sheaf has two global sections. -/
theorem not_isIso (ht : IsFinal _ t) (f : Edge skyscraper t) : ¬ IsIso (homMk f) := by
  intro hf
  have h := isIso_homMk_iff_forall_isIso_sheafValueMap.1 hf ⊤
  have hs : IsFinal spaces.{0} (sheafValue skyscraper ⊤) := by
    rw [← SimplicialMap.isHFinal_iff_isFinal, SimplicialMap.isHFinal_iff_of_homotopyCategoryIso
      (asIso (homMk (sheafValueMap f ⊤))), SimplicialMap.isHFinal_iff_isFinal]
    exact isFinal_sheafValue ht ⊤
  have : Subsingleton (π₀ (sheafSections skyscraper ⊤)) := subsingleton_π₀_of_isFinal_spaces hs
  have h' := (skyscraperSectionsEquiv (ULift.up 0 : Line) Bool ⊤).symm.injective
    (Subsingleton.elim ((skyscraperSectionsEquiv _ _ _).symm fun _ ↦ true)
      ((skyscraperSectionsEquiv _ _ _).symm fun _ ↦ false))
  exact Bool.noConfusion (congrFun h' ⟨trivial⟩)

/-- So by the theorem on stalks the morphism is not an equivalence on stalks at `0`. -/
theorem not_isStalkEquivalence_zero (ht : IsFinal _ t) (f : Edge skyscraper t) :
    ¬ IsStalkEquivalence f (ULift.up 0) := fun h ↦
  not_isIso ht f (hasCoveringDimLE_one_real.isIso_homMk_iff_forall_isStalkEquivalence.2 fun y ↦ by
    obtain rfl | hy := eq_or_ne y (ULift.up 0)
    exacts [h, isStalkEquivalence_of_ne ht f hy])

/-- A final sheaf and such a morphism exist, so the statements above are not vacuous. -/
theorem exists_edge : ∃ (t : (sheavesOfSpace Line spaces.{0} : SSet.{1}) _⦋0⦌) (_ : IsFinal _ t)
    (f : Edge skyscraper t), (∀ y ≠ ULift.up 0, IsStalkEquivalence f y) ∧
      ¬ IsStalkEquivalence f (ULift.up 0) ∧ ¬ IsIso (homMk f) := by
  obtain ⟨e, h₁, h₀⟩ := (isFinal_openSubterminal_top (X := Line)).exists_hom skyscraper
  exact ⟨_, isFinal_openSubterminal_top, Edge.mk e h₁ h₀,
    fun _ hy ↦ isStalkEquivalence_of_ne isFinal_openSubterminal_top _ hy,
    not_isStalkEquivalence_zero isFinal_openSubterminal_top _,
    not_isIso isFinal_openSubterminal_top _⟩

end HigherToposTheory.Examples.SheafStalks
