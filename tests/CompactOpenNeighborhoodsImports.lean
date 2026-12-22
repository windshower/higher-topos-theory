module

import HigherToposTheory.Chapter7.CompactOpenNeighborhoods

/-!
A `module` import of `HigherToposTheory.Chapter7.CompactOpenNeighborhoods` exposes the partially
ordered set of compact and open subsets, the axioms for `K`-sheaves in its terms, and the comparison
of compact and open neighbourhoods.
-/

open CategoryTheory HigherToposTheory SSet TopologicalSpace
open HigherToposTheory.CompactOrOpen HigherToposTheory.KSheafLocality
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)

universe u

variable {X : Type u} [TopologicalSpace X] {C : SSet.{u}} [C.Quasicategory]
  (F : nerve (CompactOrOpen X)ᵒᵖ ⟶ C)

example : List Lean.Name :=
  [``isKSheaf_iff_posetCocone, ``isKSheaf_iK_comp_iff, ``compactSquare_eq_posetSquare,
    ``isColimitDiagram_wayAboveCocone_iff, ``isLimitDiagram_posetCone_iU_iff,
    ``isLimitDiagram_posetCone_compact_iff_relativelyCompact,
    ``isPointwiseRightKan_isCompact_iff]

-- The definitions of the inclusions unfold.
example (K : CompactSubsets X) (U : Opens X) : fromCompact K ≤ fromOpen U ↔ K.1 ⊆ U := Iff.rfl

-- In HTT Theorem 7.3.4.9, the third axiom of a `K`-sheaf gives the left Kan extension.
example [T2Space X] [LocallyCompactSpace X] (hF : IsKSheaf (iK X ≫ F)) :
    IsPointwiseLeftKan (posetObjProp fun S : CompactOrOpen X ↦ IsOpen S.1) F :=
  (isPointwiseLeftKan_isOpen_iff F).2 ((isKSheaf_iK_comp_iff F).1 hF).2.2

-- The local form of HTT Lemma 7.3.4.8 for the family of all relatively compact open sets.
example [T2Space X] [LocallyCompactSpace X] (hF : IsKSheaf (iK X ≫ F)) (K : CompactSubsets X) :
    IsLimitDiagram (posetCone (fun S : CompactOrOpen X ↦ IsCompact S.1 ∧
      ∃ U ∈ {U : Set X | IsOpen U ∧ IsCompact (closure U)}, S.1 ⊆ U) (fromCompact K) ≫ F) :=
  isLimitDiagram_posetCone_compact_of_subset_sUnion hF
      (W := {U : Set X | IsOpen U ∧ IsCompact (closure U)}) (fun _ h ↦ h.1) fun x _ ↦ by
    obtain ⟨L, hL, hx⟩ := exists_compact_mem_nhds x
    exact ⟨interior L, ⟨isOpen_interior, hL.of_isClosed_subset isClosed_closure
      (closure_minimal interior_subset hL.isClosed)⟩, mem_interior_iff_mem_nhds.2 hx⟩
