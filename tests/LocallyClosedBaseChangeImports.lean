module

import HigherToposTheory.Chapter7.LocallyClosedBaseChange

/-!
The module on base change along locally closed embeddings alone gives its public names. The
inclusion of a locally closed subset of a locally compact Hausdorff space gives a fully faithful
direct image functor with a left adjoint, without further imports.
-/

open CategoryTheory HigherToposTheory SSet Topology
open HigherToposTheory.FunctorFilteredColimits

universe u v

example : List Lean.Name :=
  [``isPointwiseLeftKan_comp_imageCompactOrOpen, ``compactOrOpenRestriction_restrictionToSheaves,
    ``compactOrOpenRestriction_restrictionToKSheaves, ``kSheafRestriction_comp,
    ``areHomotopic_sheafInverseImage_sheafOpenRestriction, ``areHomotopic_sheafInverseImage_comp,
    ``exists_isClosedEmbedding_opens, ``isLeftAdjointableSquare_sheafDirectImage_locallyClosed,
    ``isLeftAdjointableSquare_sheafDirectImage_locallyClosed_subset,
    ``isLeftAdjointableSquare_sheafDirectImage_locallyClosed_spaces]

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y] [Small.{v} Y]
  {C : SSet.{u}} [C.Quasicategory]

-- The direct image from the intersection of an open and a closed subset has a left adjoint.
example (hC : HasLeftExactFilteredColimits.{u, v} C) (hLim : AdmitsSmallLimits.{u, v} C)
    {U T : Set Y} (hU : IsOpen U) (hT : IsClosed T) :
    ∃ f : (sheavesOfSpace Y C : SSet.{u}) ⟶ (sheavesOfSpace ↑(U ∩ T) C : SSet.{u}),
      IsQuasicategoryLeftAdjoint f (sheafDirectImage ⟨Subtype.val, continuous_subtype_val⟩ C) ∧
        AreHomotopic (sheafDirectImage ⟨Subtype.val, continuous_subtype_val⟩ C ≫ f) (𝟙 _) := by
  have hl : IsLocallyClosed (U ∩ T) := hU.isLocallyClosed.inter hT.isLocallyClosed
  have := hl.locallyCompactSpace
  have hr : IsLocallyClosed (Set.range (Subtype.val : ↑(U ∩ T) → Y)) := Subtype.range_coe ▸ hl
  exact ⟨_, sheafInverseImage_isLeftAdjoint_of_isLocallyClosed hC hLim .subtypeVal hr,
    areHomotopic_sheafDirectImage_sheafInverseImage_of_isLocallyClosed hC hLim .subtypeVal hr⟩
