module

import HigherToposTheory.Chapter7.ClosedBaseChange
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.UnitInterval

/-!
# Examples for proper base change along closed embeddings

1. The projection `p : ℝ × [0, 1] ⟶ ℝ` is proper. Base change holds along the inclusion of the
   closed half-line `T`, and the canonical map is an isomorphism for every choice of left adjoints
   of the direct images on homotopy categories.
2. The stalk of `p_* F` at `t` is the space of global sections of `F` on the segment `{t} × [0, 1]`.
   Here the fibre is given by the unit interval and its embedding, not by a subset of the product.
3. The stalk of `i_* F` at a point `i(z)`, for a closed embedding `i`, is the stalk of `F` at `z`.
   This is the case of the theorem on fibres in which the fibre is a point.
-/

open CategoryTheory Opposite SSet TopologicalSpace Topology
open HigherToposTheory HigherToposTheory.CompactOrOpen HigherToposTheory.KSheafLocality
open HigherToposTheory.FunctorFilteredColimits
open scoped Simplicial unitInterval

universe u v

namespace Examples.ClosedBaseChange

noncomputable section

/-- The projection of `ℝ × [0, 1]` to the real line. -/
def projection : C(ℝ × I, ℝ) := ContinuousMap.fst

theorem isProperMap_projection : IsProperMap projection := isProperMap_fst_of_compactSpace

/-! ### Base change to the closed half-line -/

/-- The closed half-line `t ≥ 0`. -/
abbrev T : Set ℝ := Set.Ici 0

/-- The inclusion of the closed half-line. -/
def halfLine : C(T, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The inclusion of `T × [0, 1]`. -/
def halfStrip : C(T × I, ℝ × I) := halfLine.prodMap (ContinuousMap.id I)

theorem isClosedEmbedding_halfLine : IsClosedEmbedding halfLine :=
  isClosed_Ici.isClosedEmbedding_subtypeVal

instance : LocallyCompactSpace T := isClosedEmbedding_halfLine.locallyCompactSpace

/-- Direct images of sheaves of spaces commute with the restriction to the half-line: the canonical
transformation is an isomorphism, for all left adjoints of the two direct images. -/
example {L : (sheavesOfSpace (ULift.{1} ℝ) spaces.{0} : SSet.{1}).HomotopyCategory ⥤
      (sheavesOfSpace (ULift.{1} T) spaces.{0} : SSet.{1}).HomotopyCategory}
    {L' : (sheavesOfSpace (ULift.{1} (ℝ × I)) spaces.{0} : SSet.{1}).HomotopyCategory ⥤
      (sheavesOfSpace (ULift.{1} (T × I)) spaces.{0} : SSet.{1}).HomotopyCategory}
    (adj : L ⊣ mapHomotopyCategory (sheafDirectImage (uliftContinuousMap.{0, 1} halfLine)
      spaces.{0}))
    (adj' : L' ⊣ mapHomotopyCategory (sheafDirectImage (uliftContinuousMap.{0, 1} halfStrip)
      spaces.{0})) :
    IsIso (pushPullTransform adj adj' (strictSquareIso (sheafDirectImage_square
      (p := uliftContinuousMap.{0, 1} projection)
      (p' := uliftContinuousMap.{0, 1} (ContinuousMap.fst : C(T × I, T)))
      spaces.{0} fun _ ↦ rfl)).hom) :=
  (isLeftAdjointable_iff_isIso_pushPullTransform adj adj' _).1
    (isLeftAdjointableSquare_sheafDirectImage_spaces isProperMap_projection
      isProperMap_fst_of_compactSpace isClosedEmbedding_halfLine
      (isClosedEmbedding_halfLine.prodMap IsClosedEmbedding.id) (fun _ ↦ rfl)
      fun x z h ↦ ⟨(z, x.2), Prod.ext h.symm rfl, rfl⟩)

/-! ### Fibres -/

/-- The segment `{t} × [0, 1]`, as a map from the unit interval. -/
def segment (t : ℝ) : C(ULift.{1} I, ULift.{1} (ℝ × I)) :=
  uliftContinuousMap ⟨fun s ↦ (t, s), by fun_prop⟩

/-- The stalk of `p_* F` at `t` is the space of global sections of `F` on the segment. -/
example (t : ℝ) (F : (sheavesOfSpace (ULift.{1} (ℝ × I)) spaces.{0} : SSet.{1}) _⦋0⦌) :
    ∃ q : simplicialRightCone (nerve (posetSub fun V : Opens (ULift.{1} ℝ) ↦
        {⟨t⟩} ⊆ (V : Set (ULift.{1} ℝ)))ᵒᵖ) ⟶ spaces.{0},
      simplicialRightConeDiagram.app _ ≫ q = nerveMap (posetSubIncl _) ≫
        sheafDiagram ((sheafDirectImage (uliftContinuousMap projection) _).app (op ⦋0⦌) F) ∧
      IsColimitDiagram q ∧
      colimitConeApex q = sheafValue ((sheafInverseImage hasLeftExactFilteredColimits_spaces
        admitsSmallLimits_spaces (i := segment t)
          fun _ _ h ↦ ULift.ext (congrArg (fun x ↦ x.down.2) h)).app (op ⦋0⦌) F) ⊤ := by
  refine exists_isColimitDiagram_sheafDirectImage_stalk _ (Set.ext fun x ↦ ⟨?_, fun hx ↦ ?_⟩) _ _
    (isProperMap_uliftContinuousMap isProperMap_projection) F
  · rintro ⟨s, rfl⟩
    rfl
  · exact ⟨⟨x.down.2⟩, ULift.ext (Prod.ext (congrArg ULift.down hx).symm rfl)⟩

/-- The stalk of `i_* F` at `i(z)` is the stalk of `F` at `z`, for a closed embedding `i`. -/
example {Z Y : Type u} [TopologicalSpace Z] [TopologicalSpace Y] [T2Space Z] [T2Space Y]
    [LocallyCompactSpace Z] [LocallyCompactSpace Y] [Small.{v} Z] [Small.{v} Y] {i : C(Z, Y)}
    (hi : IsClosedEmbedding i) (z : Z) {C : SSet.{u}} [C.Quasicategory]
    (hC : HasLeftExactFilteredColimits.{u, v} C) (hLim : AdmitsSmallLimits.{u, v} C) :
    AreHomotopic
      (sheafDirectImage i C ≫ sheavesToKSheaves Y C hC ≫ kSheafEvaluation C (pointCompact (i z)))
      (sheavesToKSheaves Z C hC ≫ kSheafEvaluation C (pointCompact z)) := by
  let j : C(PUnit.{u + 1}, Z) := ContinuousMap.const _ z
  have hj : Function.Injective j := fun _ _ _ ↦ rfl
  have hW : Set.range j = i ⁻¹' {i z} := by
    rw [← Set.image_singleton, Set.preimage_image_eq _ hi.injective]
    exact Set.range_const
  have h := areHomotopic_sheafDirectImage_stalk hi.isProperMap hj hW hC hLim
  rwa [sheafInverseImage_sheafGlobalSections, show imageCompacts j ⟨Set.univ, isCompact_univ⟩ =
    pointCompact z from Subtype.ext (Set.image_univ.trans Set.range_const)] at h

end

end Examples.ClosedBaseChange
