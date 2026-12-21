module

import HigherToposTheory.Chapter7.CoveringDimensionHomotopyDim

/-!
# Narrow import test for `HigherToposTheory.Chapter7.CoveringDimensionHomotopyDim`

Verifies that every public declaration of `CoveringDimensionHomotopyDim` (HTT Theorem `7.2.3.6`)
is accessible under a narrow `module` import, and checks `@[expose]` unfolding on key definitions.
-/

open HigherToposTheory

#check @ParacompactOpenBasis
#check @ParacompactOpenBasis.ext
#check @ParacompactOpenBasis.toOpen_top
#check @ParacompactOpenBasis.toOpen_bot
#check @ParacompactOpenBasis.toOpen_inf
#check @ParacompactOpenBasis.le_iff
#check @exists_paracompactOpenBasis_refinement
#check @openCoverCoverage
#check @IsRefinableOpenBasis
#check @isRefinableOpenBasis_opens
#check @isRefinableOpenBasis_paracompactOpenBasis
#check @IsLocallyConnective
#check @IsLocallyConnective.mono
#check @isLocallyConnective_iff_set
#check @coveringNerveVerts
#check @coveringNerveVerts_map_subset
#check @coveringNerveVerts_restrict
#check @coveringNerveSkeleton
#check @coveringNerveSkeletonInclusion
#check @mono_coveringNerveSkeletonInclusion_app
#check @coveringNerveSkeletonMono
#check @coveringNerveSkeletonZeroElim
#check @coveringNervePresheaf_map_of_le
#check @coveringNerveSkeleton_map_of_le
#check @factorOrderHom
#check @interOfFinset
#check @interOfFinset_le
#check @le_interOfFinset
#check @simplexOfFinset
#check @boundaryOfFinset
#check @extendCoveringNerveSkeleton
#check @rlp_monomorphisms_terminalFrom_bot
#check @exists_coveringNerve_hom_of_skeleton_of_orderLE
#check @exists_coveringNerveSkeleton_hom
#check @homotopyDim_le_of_hasCoveringDimLE
#check @homotopyDim_le_of_hasCoveringDimLE_paracompactOpenBasis
#check @homotopyDim_le_of_hasCoveringDimLE_paracompactHausdorff
#check @homotopyDim_le_of_hasCoveringDimLE_opens
#check @homotopyDim_empty

section ExposeChecks

open CategoryTheory Opposite TopologicalSpace

universe u

example {X : Type u} [TopologicalSpace X] {B : Type u} (toOpen : B → Opens X) (U : B) (S : Set B) :
    openCoverCoverage toOpen U S ↔ (toOpen U : Set X) ⊆ ⋃ V ∈ S, (toOpen V : Set X) :=
  Iff.rfl

example {X : Type u} [TopologicalSpace X] {B : Type u} [Preorder B]
    (toOpen : B → Opens X) (F : Bᵒᵖ ⥤ SSet.{u}) (n : ℕ) :
    IsLocallyConnective toOpen F n ↔
      ∀ (U : B) (k : ℕ), k ≤ n → ∀ (g : (SSet.boundary k : SSet.{u}) ⟶ F.obj (op U)),
        ∃ (ι : Type u) (V : ι → B) (hV : ∀ β, V β ≤ U),
          (toOpen U : Set X) ⊆ ⋃ β, (toOpen (V β) : Set X) ∧
          ∀ β, ∃ h : (SSet.stdSimplex.obj (SimplexCategory.mk k) : SSet.{u}) ⟶ F.obj (op (V β)),
            (SSet.boundary k).ι ≫ h = g ≫ F.map (homOfLE (hV β)).op :=
  Iff.rfl

example {B : Type u} [Preorder B] {I : Type u} [LinearOrder I] (s : I → B) (m : ℕ)
    (V : Bᵒᵖ) (q : SimplexCategoryᵒᵖ) :
    ((coveringNerveSkeleton s m).obj V).obj q =
      { σ : ((coveringNervePresheaf s).obj V).obj q // (coveringNerveVerts σ).card ≤ m } :=
  rfl

end ExposeChecks
