module

import HigherToposTheory.Chapter7.SheavesAndKSheaves

/-!
A `module` import of `HigherToposTheory.Chapter7.SheavesAndKSheaves` exposes HTT Theorem 7.3.4.9,
its two implications, and the tools on limits and squares in partially ordered sets.
-/

open CategoryTheory HigherToposTheory SSet TopologicalSpace
open HigherToposTheory.CompactOrOpen HigherToposTheory.KSheafLocality
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.FunctorFilteredColimits

universe u v

example : List Lean.Name :=
  [``isSheaf_and_isPointwiseLeftKan_of_isKSheaf, ``isPullbackSquare_compact,
    ``PosetSquareFamily.isPullbackSquare_of_isColimitDiagram, ``PosetSquareFamily.squares_vertex,
    ``isLimitDiagram_posetCone_iff_of_middle]

variable {X : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [Small.{v} X]
  {C : SSet.{u}} [C.Quasicategory] (F : nerve (CompactOrOpen X)ᵒᵖ ⟶ C)

-- For presheaves which are both Kan extensions, the restriction to compact subsets is a `K`-sheaf
-- if and only if the restriction to open subsets is a sheaf.
example (hC : HasLeftExactFilteredColimits.{u, v} C)
    (hK : IsPointwiseRightKan (posetObjProp fun S : CompactOrOpen X ↦ IsCompact S.1) F)
    (hU : IsPointwiseLeftKan (posetObjProp fun S : CompactOrOpen X ↦ IsOpen S.1) F) :
    IsKSheaf (iK X ≫ F) ↔ IsSheaf (iU X ≫ F) :=
  ⟨fun h ↦ ((isKSheaf_and_isPointwiseRightKan_iff X hC F).1 ⟨h, hK⟩).1,
    fun h ↦ ((isKSheaf_and_isPointwiseRightKan_iff X hC F).2 ⟨h, hU⟩).1⟩

-- The covering of `X` by its relatively compact open subsets computes the global sections.
omit [Small.{v} X] in
example (hK : IsKSheaf (iK X ≫ F))
    (hF : IsPointwiseRightKan (posetObjProp fun S : CompactOrOpen X ↦ IsCompact S.1) F) :
    IsLimitDiagram (posetCone (· ∈ {V : Opens X | IsCompact (closure (V : Set X))}) ⊤ ≫
      iU X ≫ F) := by
  refine isSheaf_of_isKSheaf hK hF ⊤ _
    ⟨fun V V' h hV ↦ hV.of_isClosed_subset isClosed_closure (closure_mono h), fun _ _ ↦ le_top,
      fun x _ ↦ ?_⟩
  obtain ⟨L, hL, hx⟩ := exists_compact_mem_nhds x
  exact Set.mem_iUnion₂.2 ⟨⟨interior L, isOpen_interior⟩, hL.of_isClosed_subset isClosed_closure
    (closure_minimal interior_subset hL.isClosed), mem_interior_iff_mem_nhds.2 hx⟩
