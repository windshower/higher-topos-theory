module

import HigherToposTheory.Chapter7.DirectImageStalks

/-!
The module on stalks of proper direct images alone gives its public names and is enough to deduce
equivalences on sections over the preimages of open subsets from equivalences on the fibres.
-/

open CategoryTheory HigherToposTheory SSet TopologicalSpace
open HigherToposTheory.CompactOrOpen
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

example : List Lean.Name :=
  [``AreHomotopic.isIso_homMk_map_iff, ``exists_isStalkTransformation_kSheafEvaluation,
    ``isStalkEquivalence_iff_isIso_kSheafEvaluation, ``isIso_homMk_fibre_of_isIso_sheafDirectImage,
    ``isStalkEquivalence_sheafDirectImage_iff, ``HasCoveringDimLE.isIso_homMk_sheafDirectImage_iff,
    ``HasCoveringDimLE.isIso_homMk_sheafDirectImage_iff_preimage]

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
  [LocallyCompactSpace X] [LocallyCompactSpace Y] [ParacompactSpace Y] {p : C(X, Y)} {n : ℕ}
  {F G : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}

-- If `f` induces equivalences on the global sections of all fibres, then it induces an equivalence
-- of sections over `p⁻¹(V)` for every open subset `V` of `Y`.
example (hY : HasCoveringDimLE Y n) (hp : IsProperMap p) [∀ y, CompactSpace (p ⁻¹' {y})]
    (f : Edge F G) (h : ∀ y, IsIso (homMk (f.map (sheafInverseImage
      hasLeftExactFilteredColimits_spaces admitsSmallLimits_spaces
        (i := uliftContinuousMap.{u, u + 1} (⟨((↑) : p ⁻¹' {y} → X), continuous_subtype_val⟩))
        (ULift.map_injective.2 Subtype.val_injective) ≫ sheafGlobalSections _ spaces.{u}))))
    (V : Opens (ULift.{u + 1} Y)) : IsIso (homMk (f.map
      (sheafEvaluation spaces.{u} (preimageOpens (uliftContinuousMap.{u, u + 1} p) V)))) := by
  have := (hY.isIso_homMk_sheafDirectImage_iff_preimage f hp).2 h
  rw [← sheafDirectImage_sheafEvaluation]
  exact inferInstanceAs (IsIso ((mapHomotopyCategory (sheafEvaluation spaces.{u} V)).map
    (homMk (f.map (sheafDirectImage (uliftContinuousMap.{u, u + 1} p) spaces.{u})))))
