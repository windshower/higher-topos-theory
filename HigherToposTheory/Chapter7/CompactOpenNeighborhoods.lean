module

public import HigherToposTheory.Chapter7.CompactOrOpenSubsets
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Compact and open neighbourhoods

Let `X` be a locally compact Hausdorff space and `F` a presheaf on the compact and open subsets of
`X`, with values in an arbitrary quasicategory. Limits and colimits of `F` over compact sets can be
replaced by limits and colimits over open sets:

- For a compact set `K`, the value `F(K)` is the colimit of `F` over the compact neighbourhoods of
  `K` if and only if it is the colimit over the open neighbourhoods. Hence the third axiom for a
  `K`-sheaf says that `F` is a left Kan extension of its restriction to the open subsets.
- For an open set `U`, the value `F(U)` is the limit of `F` over the compact subsets of `U` if and
  only if it is the limit over the open sets `V` whose closure is compact and contained in `U`.
  This decides whether `F` is a right Kan extension of its restriction to the compact subsets.

These are the two cofinality arguments in the proof of
[HTT Theorem 7.3.4.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=789).

## Proof

Both sets of neighbourhoods of `K` are contained in their union. If `Y` is a compact or an open
neighbourhood of `K`, then the compact neighbourhoods of `K` inside `Y` are nonempty and closed
under union, because `X` is locally compact, and the same holds for the open ones. So both sets are
cofinal in the union, by `isColimitDiagram_posetCocone_iff_of_subset`. The argument for subsets of
`U` is the same, with sets between a given `Y` and `U`.

## Main results

- `CompactOrOpen.isColimitDiagram_posetCocone_compact_iff_open`.
- `CompactOrOpen.isPointwiseLeftKan_isOpen_iff`.
- `CompactOrOpen.isLimitDiagram_posetCone_compact_iff_relativelyCompact`.
- `CompactOrOpen.isPointwiseRightKan_isCompact_iff`.
-/

public section

open CategoryTheory Opposite SSet TopologicalSpace
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.KSheafLocality
open scoped Simplicial

universe u

namespace HigherToposTheory.CompactOrOpen

variable {X : Type u} [TopologicalSpace X] {C : SSet.{u}} [C.Quasicategory]

/-- A set of compact or open subsets which is closed under binary unions is directed. -/
private theorem directedOn_of_union {T : Set (CompactOrOpen X)}
    (h : ∀ A ∈ T, ∀ B ∈ T, ∃ D ∈ T, D.1 = A.1 ∪ B.1) : DirectedOn (· ≤ ·) T := fun A hA B hB ↦ by
  obtain ⟨D, hD, h⟩ := h A hA B hB
  exact ⟨D, hD, show A.1 ⊆ D.1 from h ▸ Set.subset_union_left,
    show B.1 ⊆ D.1 from h ▸ Set.subset_union_right⟩

private theorem wayBelow_union {K A B : Set X} (h : WayBelow K A) : WayBelow K (A ∪ B) :=
  h.imp fun _ hU ↦ ⟨hU.1, hU.2.1, hU.2.2.trans Set.subset_union_left⟩

/-! ### Neighbourhoods of a compact set -/

/-- **Compact and open neighbourhoods of a compact set.** Let `X` be locally compact, `K` a compact
subset and `F` a presheaf on the compact and open subsets of `X`. Then `F(K)` is the colimit of `F`
over the compact sets `K'` with `K ⋐ K'` if and only if it is the colimit of `F` over the open sets
that contain `K`. The space does not have to be Hausdorff. -/
theorem isColimitDiagram_posetCocone_compact_iff_open [LocallyCompactSpace X]
    (F : nerve (CompactOrOpen X)ᵒᵖ ⟶ C) (K : CompactSubsets X) :
    IsColimitDiagram (posetCocone
        (fun S : CompactOrOpen X ↦ IsCompact S.1 ∧ WayBelow K.1 S.1) (fromCompact K) ≫ F) ↔
      IsColimitDiagram (posetCocone
        (fun S : CompactOrOpen X ↦ IsOpen S.1) (fromCompact K) ≫ F) := by
  -- Both sets are cofinal in their union.
  let Q (S : CompactOrOpen X) : Prop := (IsCompact S.1 ∧ WayBelow K.1 S.1) ∨ IsOpen S.1
  refine (isColimitDiagram_posetCocone_iff_of_subset F (Q₁ := Q) (fun _ _ ↦ .inl)
    fun Y hKY hY ↦ ⟨?_, .inl (directedOn_of_union ?_)⟩).trans
    (isColimitDiagram_posetCocone_iff_of_subset F (Q₁ := Q) (fun _ _ ↦ .inr)
      fun Y hKY hY ↦ ⟨?_, .inl (directedOn_of_union ?_)⟩).symm
  · -- A compact neighbourhood of `K` inside `Y`.
    rcases hY with hY | hY
    · exact ⟨Y, hKY, hY, le_rfl⟩
    · obtain ⟨L, hL, hKL, hLY⟩ := exists_compact_between K.2 hY hKY
      exact ⟨⟨L, .inl hL⟩, hKL.trans interior_subset,
        ⟨hL, interior L, isOpen_interior, hKL, interior_subset⟩, hLY⟩
  · exact fun A ⟨hKA, ⟨hA, hA'⟩, hAY⟩ B ⟨_, ⟨hB, _⟩, hBY⟩ ↦
      ⟨⟨A.1 ∪ B.1, .inl (hA.union hB)⟩, ⟨hKA.trans Set.subset_union_left,
        ⟨hA.union hB, wayBelow_union hA'⟩, Set.union_subset hAY hBY⟩, rfl⟩
  · -- An open neighbourhood of `K` inside `Y`.
    rcases hY with ⟨_, U, hU, hKU, hUY⟩ | hY
    · exact ⟨⟨U, .inr hU⟩, hKU, hU, hUY⟩
    · exact ⟨Y, hKY, hY, le_rfl⟩
  · exact fun A ⟨hKA, hA, hAY⟩ B ⟨_, hB, hBY⟩ ↦
      ⟨⟨A.1 ∪ B.1, .inr (IsOpen.union hA hB)⟩, ⟨hKA.trans Set.subset_union_left,
        IsOpen.union hA hB, Set.union_subset hAY hBY⟩, rfl⟩

/-- Let `X` be locally compact. A presheaf `F` on the compact and open subsets of `X` is a left Kan
extension of its restriction to the open subsets if and only if `F(K)` is the colimit of the values
`F(K')` for the compact sets `K'` with `K ⋐ K'`, for every compact set `K`. If `X` is Hausdorff,
then the second condition is the third axiom for a `K`-sheaf, by `isKSheaf_iK_comp_iff`. -/
theorem isPointwiseLeftKan_isOpen_iff [LocallyCompactSpace X]
    (F : nerve (CompactOrOpen X)ᵒᵖ ⟶ C) :
    IsPointwiseLeftKan (posetObjProp fun S : CompactOrOpen X ↦ IsOpen S.1) F ↔
      ∀ K : CompactSubsets X, IsColimitDiagram (posetCocone
        (fun S : CompactOrOpen X ↦ IsCompact S.1 ∧ WayBelow K.1 S.1) (fromCompact K) ≫ F) := by
  simp only [isPointwiseLeftKan_posetObjProp_iff, isColimitDiagram_posetCocone_compact_iff_open]
  refine ⟨fun h K ↦ ?_, fun h S hS ↦ h ⟨S.1, S.2.resolve_right hS⟩⟩
  by_cases hK : IsOpen K.1
  · exact isColimitDiagram_posetCocone_of_prop F hK
  · exact h _ hK

/-! ### Subsets of an open set -/

/-- **Compact and relatively compact open subsets of an open set.** Let `X` be a locally compact
Hausdorff space, `U` an open subset and `F` a presheaf on the compact and open subsets of `X`. Then
`F(U)` is the limit of `F` over the compact subsets of `U` if and only if it is the limit of `F`
over the open sets whose closure is compact and contained in `U`. -/
theorem isLimitDiagram_posetCone_compact_iff_relativelyCompact [LocallyCompactSpace X] [T2Space X]
    (F : nerve (CompactOrOpen X)ᵒᵖ ⟶ C) (U : Opens X) :
    IsLimitDiagram (posetCone
        (fun S : CompactOrOpen X ↦ IsCompact S.1) (fromOpen U) ≫ F) ↔
      IsLimitDiagram (posetCone
        (fun V : Opens X ↦ IsCompact (closure (V : Set X)) ∧ closure (V : Set X) ⊆ U) U ≫
          iU X ≫ F) := by
  refine Iff.trans ?_ (isLimitDiagram_posetCone_iU_iff F
    (Q' := fun S ↦ IsOpen S.1 ∧ IsCompact (closure S.1) ∧ closure S.1 ⊆ U)
    (fun V _ ↦ (and_iff_right V.2).symm) fun _ h ↦ h.1).symm
  -- Both sets are cofinal in their union.
  let Q (S : CompactOrOpen X) : Prop :=
    IsCompact S.1 ∨ (IsOpen S.1 ∧ IsCompact (closure S.1) ∧ closure S.1 ⊆ U)
  refine (isLimitDiagram_posetCone_iff_of_subset F (Q₁ := Q) (fun _ _ ↦ .inl)
    fun Y hYU hY ↦ ⟨?_, .inl (directedOn_of_union ?_)⟩).trans
    (isLimitDiagram_posetCone_iff_of_subset F (Q₁ := Q) (fun _ _ ↦ .inr)
      fun Y hYU hY ↦ ⟨?_, .inl (directedOn_of_union ?_)⟩).symm
  · -- A compact set between `Y` and `U`.
    rcases hY with hY | ⟨_, hY, hYU'⟩
    · exact ⟨Y, hYU, hY, le_rfl⟩
    · exact ⟨⟨closure Y.1, .inl hY⟩, hYU', hY, subset_closure⟩
  · exact fun A ⟨hAU, hA, hYA⟩ B ⟨hBU, hB, _⟩ ↦
      ⟨⟨A.1 ∪ B.1, .inl (IsCompact.union hA hB)⟩, ⟨Set.union_subset hAU hBU,
        IsCompact.union hA hB, hYA.trans Set.subset_union_left⟩, rfl⟩
  · -- A relatively compact open set between `Y` and `U`.
    rcases hY with hY | hY
    · obtain ⟨L, hL, hYL, hLU⟩ := exists_compact_between hY U.2 hYU
      have hcl : closure (interior L) ⊆ L := closure_minimal interior_subset hL.isClosed
      exact ⟨⟨interior L, .inr isOpen_interior⟩, interior_subset.trans hLU,
        ⟨isOpen_interior, hL.of_isClosed_subset isClosed_closure hcl, hcl.trans hLU⟩, hYL⟩
    · exact ⟨Y, hYU, hY, le_rfl⟩
  · intro A ⟨hAU, ⟨hA, hA', hAU'⟩, hYA⟩ B ⟨hBU, ⟨hB, hB', hBU'⟩, _⟩
    refine ⟨⟨A.1 ∪ B.1, .inr (hA.union hB)⟩, ⟨Set.union_subset hAU hBU, ⟨hA.union hB, ?_⟩,
      hYA.trans Set.subset_union_left⟩, rfl⟩
    rw [closure_union]
    exact ⟨hA'.union hB', Set.union_subset hAU' hBU'⟩

/-- Let `X` be a locally compact Hausdorff space. A presheaf `F` on the compact and open subsets of
`X` is a right Kan extension of its restriction to the compact subsets if and only if, for every
open set `U`, the value `F(U)` is the limit of the values `F(V)` for the open sets `V` whose closure
is compact and contained in `U`. -/
theorem isPointwiseRightKan_isCompact_iff [LocallyCompactSpace X] [T2Space X]
    (F : nerve (CompactOrOpen X)ᵒᵖ ⟶ C) :
    IsPointwiseRightKan (posetObjProp fun S : CompactOrOpen X ↦ IsCompact S.1) F ↔
      ∀ U : Opens X, IsLimitDiagram (posetCone
        (fun V : Opens X ↦ IsCompact (closure (V : Set X)) ∧ closure (V : Set X) ⊆ U) U ≫
          iU X ≫ F) := by
  simp only [isPointwiseRightKan_posetObjProp_iff,
    ← isLimitDiagram_posetCone_compact_iff_relativelyCompact]
  refine ⟨fun h U ↦ ?_, fun h S hS ↦ h ⟨S.1, S.2.resolve_left hS⟩⟩
  by_cases hU : IsCompact (U : Set X)
  · exact isLimitDiagram_posetCone_of_prop F hU
  · exact h _ hU

end HigherToposTheory.CompactOrOpen
