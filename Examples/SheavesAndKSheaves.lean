module

import Examples.CompactOpenNeighborhoods
import all Examples.CompactOpenNeighborhoods
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter5.FilteredContractible
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter7.LeftExactFilteredColimits
import HigherToposTheory.Chapter7.SheavesAndKSheaves
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Examples for the comparison of sheaves and `K`-sheaves

1. The presheaf `subsets X` which sends a compact or open subset to itself takes values in the
   subsets of `X` with reverse inclusion. It satisfies both conditions of HTT Theorem 7.3.4.9 if
   `X` is locally compact and Hausdorff.
2. The assumption on filtered colimits is needed for the implication from sheaves to `K`-sheaves.
   Let `C` be the partially ordered set of open subsets of the real line, with reverse inclusion.
   This is a complete lattice. The presheaf which sends `S` to its interior is a sheaf on open
   subsets, and a left Kan extension of this sheaf. On compact subsets it is not a `K`-sheaf: the
   point `1` lies in the interior of `[0, 1] ∪ [1, 2]`, but not in the union of the interiors. So
   filtered colimits in `C` are not left exact.
3. The theorem applies to presheaves of spaces. The constant presheaf with value a point satisfies
   both conditions.
-/

open CategoryTheory Opposite SSet TopologicalSpace
open HigherToposTheory HigherToposTheory.KSheafLocality HigherToposTheory.CompactOrOpen
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.FunctorFilteredColimits
open Examples.CompactOpenNeighborhoods
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace Examples.SheavesAndKSheaves

noncomputable section

/-! ### Subsets with reverse inclusion -/

/-- The implication from `K`-sheaves to sheaves, for a target in which nothing about colimits is
assumed. -/
example (X : Type u) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] :
    IsSheaf (iU X ≫ subsets X) ∧
      IsPointwiseLeftKan (posetObjProp fun S : CompactOrOpen X ↦ IsOpen S.1) (subsets X) :=
  isSheaf_and_isPointwiseLeftKan_of_isKSheaf isKSheaf_subsets isPointwiseRightKan_subsets

/-! ### Interiors: the assumption on filtered colimits cannot be omitted -/

variable (X : Type u) [TopologicalSpace X]

/-- The interior of a compact or open subset, as an element of the set of open subsets with reverse
inclusion. -/
def interiorFunctor : (CompactOrOpen X)ᵒᵖ ⥤ (Opens X)ᵒᵈ where
  obj S := OrderDual.toDual ⟨interior S.unop.1, isOpen_interior⟩
  map f := homOfLE (show interior _ ⊆ interior _ from interior_mono (leOfHom f.unop))

/-- The presheaf that sends a compact or open subset to its interior. -/
def interiors : nerve (CompactOrOpen X)ᵒᵖ ⟶ nerve (Opens X)ᵒᵈ := nerveMap (interiorFunctor X)

variable {X}

theorem isSheaf_interiors : IsSheaf (iU X ≫ interiors X) := by
  intro U S hS
  refine (isLimitDiagram_iff (fromOpen.monotone.functor.op ⋙ interiorFunctor X) _ _).2
    ⟨?_, fun A hA x hx ↦ ?_⟩
  · rintro _ ⟨V, hV, _, rfl⟩
    exact interior_mono hV
  · obtain ⟨V, hV, hxV⟩ := Set.mem_iUnion₂.1 (hS.2.2 (interior_subset hx))
    have hx' : x ∈ interior (V : Set X) := V.2.interior_eq.symm ▸ hxV
    exact hA ⟨V, hS.2.1 V hV, hV, rfl⟩ hx'

theorem isPointwiseLeftKan_interiors [T1Space X] :
    IsPointwiseLeftKan (posetObjProp fun S : CompactOrOpen X ↦ IsOpen S.1) (interiors X) := by
  refine (isPointwiseLeftKan_posetObjProp_iff _ _).2 fun S _ ↦
    (isColimitDiagram_iff (interiorFunctor X) _ _).2 ⟨?_, fun A hA ↦ ?_⟩
  · rintro _ ⟨T, hT, _, rfl⟩
    exact interior_mono hT
  · -- An open set contained in all open neighbourhoods of `S` is contained in `S`.
    refine interior_maximal (fun x hx ↦ by_contra fun hxS ↦ ?_) (OrderDual.ofDual A).2
    have h : x ∈ interior ({x}ᶜ : Set X) := hA ⟨⟨{x}ᶜ, .inr isOpen_compl_singleton⟩,
      Set.subset_compl_singleton_iff.2 hxS, isOpen_compl_singleton, rfl⟩ hx
    exact interior_subset h rfl

/-- On the real line, the presheaf of interiors does not restrict to a `K`-sheaf. -/
theorem not_isKSheaf_interiors : ¬ IsKSheaf (iK ℝ ≫ interiors ℝ) := by
  intro h
  let K : CompactSubsets ℝ := ⟨Set.Icc 0 1, isCompact_Icc⟩
  let K' : CompactSubsets ℝ := ⟨Set.Icc 1 2, isCompact_Icc⟩
  have hlim := (isLimitDiagram_posetCone_union_iff_isPullbackSquare
    (fun S ↦ S ≤ fromCompact K ∨ S ≤ fromCompact K') _ _ _ _ _
    (fun _ h h' ↦ Set.subset_inter h h') fun _ _ ↦ Iff.rfl).2
      (((isKSheaf_iK_comp_iff _).1 h).2.1 K K')
  -- The interior of `[0, 2]` would be contained in the union of the interiors.
  let V : Opens ℝ := ⟨Set.Ioo 0 1 ∪ Set.Ioo 1 2, isOpen_Ioo.union isOpen_Ioo⟩
  have hV : OrderDual.toDual V ∈ lowerBounds {x | ∃ S ≤ fromCompact (unionCompact K K'),
      (S ≤ fromCompact K ∨ S ≤ fromCompact K') ∧ (interiorFunctor ℝ).obj (op S) = x} := by
    rintro _ ⟨S, _, hS | hS, rfl⟩
    · exact ((interior_mono hS).trans interior_Icc.subset).trans Set.subset_union_left
    · exact ((interior_mono hS).trans interior_Icc.subset).trans Set.subset_union_right
  have hsub : interior (Set.Icc 0 1 ∪ Set.Icc 1 2 : Set ℝ) ⊆ Set.Ioo 0 1 ∪ Set.Ioo 1 2 :=
    ((isLimitDiagram_iff (interiorFunctor ℝ) _ _).1 hlim).2 hV
  have h1 : (1 : ℝ) ∈ interior (Set.Icc 0 1 ∪ Set.Icc 1 2 : Set ℝ) := by
    rw [Set.Icc_union_Icc_eq_Icc zero_le_one one_le_two, interior_Icc]
    norm_num
  simpa using hsub h1

/-- Filtered colimits in the open subsets of the real line with reverse inclusion are not left
exact, because the conclusion of HTT Theorem 7.3.4.9 fails for the presheaf of interiors. -/
example : ¬ HasLeftExactFilteredColimits.{0, 0} (nerve (Opens ℝ)ᵒᵈ) := fun hC ↦
  not_isKSheaf_interiors ((isKSheaf_and_isPointwiseRightKan_iff ℝ hC _).2
    ⟨isSheaf_interiors, isPointwiseLeftKan_interiors⟩).1

/-! ### Presheaves of spaces -/

/-- The constant presheaf of spaces with value a point is a `K`-sheaf on compact subsets. This uses
that filtered colimits of spaces are left exact. -/
example (X : Type (u + 1)) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [Small.{u} X] :
    IsKSheaf (iK X ≫ (SSet.const (spaces.ofKan onePointSpace.{u}) :
      nerve (CompactOrOpen X)ᵒᵖ ⟶ spaces.{u})) := by
  let F : nerve (CompactOrOpen X)ᵒᵖ ⟶ spaces.{u} := SSet.const (spaces.ofKan onePointSpace.{u})
  have hvalue {K : SSet.{u + 1}} (f : K ⟶ nerve (CompactOrOpen X)ᵒᵖ) (z : K _⦋0⦌) :
      IsFinal spaces.{u} ((f ≫ F).app (op ⦋0⦌) z) := by
    rw [SSet.comp_const]
    simpa using isFinal_onePointSpace.{u}
  refine ((isKSheaf_and_isPointwiseRightKan_iff X hasLeftExactFilteredColimits_spaces F).2
    ⟨fun U S _ ↦ ?_, (isPointwiseLeftKan_posetObjProp_iff _ F).2 fun S _ ↦ ?_⟩).1
  · rw [← Category.assoc]
    exact isLimitDiagram_of_forall_isFinal _ (hvalue _)
  · -- The open neighbourhoods of a set are closed under intersections.
    rw [show posetCocone _ S ≫ F = SSet.const (spaces.ofKan onePointSpace.{u}) from
      SSet.comp_const _ _]
    refine isColimitDiagram_const_of_isWeaklyContractible
      (isFiltered_nerve_op_posetSubAbove ?_ ?_).isWeaklyContractible _
    · exact ⟨fromOpen ⊤, Set.subset_univ _, isOpen_univ⟩
    · exact fun A hA B hB ↦ ⟨⟨A.1 ∩ B.1, .inr (hA.2.inter hB.2)⟩,
        ⟨Set.subset_inter hA.1 hB.1, hA.2.inter hB.2⟩, Set.inter_subset_left,
        Set.inter_subset_right⟩

end

end Examples.SheavesAndKSheaves
