module

import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import HigherToposTheory.Chapter7.CompactOpenNeighborhoods
import Mathlib.Topology.Instances.RatLemmas

/-!
# Examples for presheaves on the compact and open subsets of a space

We consider the presheaf `subsets X` on the compact and open subsets of `X` which sends a subset to
itself, with values in the nerve of the partially ordered set of all subsets of `X`, ordered by
reverse inclusion. There limits are unions and colimits are intersections.

1. If `X` is locally compact and Hausdorff, then `subsets X` is a left Kan extension of its
   restriction to the open subsets, a right Kan extension of its restriction to the compact subsets,
   and its restriction to the compact subsets is a `K`-sheaf. So all criteria of
   `CompactOpenNeighborhoods` hold for it. As an application of the local form of HTT Lemma 7.3.4.8,
   a compact set covered by open sets is the union of its compact subsets lying in one of them.
2. The space of rational numbers is not locally compact, and there the comparison of compact and
   open neighbourhoods fails for the point `0`. It has open neighbourhoods with intersection `{0}`,
   but no compact neighbourhood.
3. In a discrete space every finite subset is compact and open. It is one element of
   `CompactOrOpen X`.
-/

open CategoryTheory Opposite SSet TopologicalSpace
open HigherToposTheory HigherToposTheory.KSheafLocality HigherToposTheory.CompactOrOpen
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open scoped Simplicial

universe u

namespace Examples.CompactOpenNeighborhoods

noncomputable section

/-! ### Limits and colimits of diagrams of subsets -/

variable {P U : Type u} [PartialOrder P] [PartialOrder U]

private theorem isLimitDiagram_iff (φ : Pᵒᵖ ⥤ U) (Q : P → Prop) (u : P) :
    IsLimitDiagram (posetCone Q u ≫ nerveMap φ) ↔
      IsGLB {x | ∃ v ≤ u, Q v ∧ φ.obj (op v) = x} (φ.obj (op u)) := by
  rw [isLimitDiagram_nerve_iff, posetCone_inr_assoc]
  refine iff_of_eq (congrArg₂ IsGLB (Set.ext fun x ↦ ⟨?_, ?_⟩) ?_)
  · rintro ⟨y, rfl⟩
    exact ⟨_, (y.obj 0).unop.2.1, (y.obj 0).unop.2.2, rfl⟩
  · rintro ⟨v, hv, hQ, rfl⟩
    exact ⟨nerveVertex (op ⟨v, hv, hQ⟩), rfl⟩
  · exact congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ nerve U ↦
      posetNerveEval f (SSet.stdSimplex.obj₀Equiv.symm 0)) (posetCone_inl_assoc Q u (nerveMap φ))

private theorem isColimitDiagram_iff (φ : Pᵒᵖ ⥤ U) (Q : P → Prop) (u : P) :
    IsColimitDiagram (posetCocone Q u ≫ nerveMap φ) ↔
      IsLUB {x | ∃ v, u ≤ v ∧ Q v ∧ φ.obj (op v) = x} (φ.obj (op u)) := by
  rw [isColimitDiagram_nerve_iff, posetCocone_inl_assoc]
  refine iff_of_eq (congrArg₂ IsLUB (Set.ext fun x ↦ ⟨?_, ?_⟩) ?_)
  · rintro ⟨y, rfl⟩
    exact ⟨_, (y.obj 0).unop.2.1, (y.obj 0).unop.2.2, rfl⟩
  · rintro ⟨v, hv, hQ, rfl⟩
    exact ⟨nerveVertex (op ⟨v, hv, hQ⟩), rfl⟩
  · exact congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ nerve U ↦
      posetNerveEval f (SSet.stdSimplex.obj₀Equiv.symm 0)) (posetCocone_inr_assoc Q u (nerveMap φ))

/-! ### The presheaf that sends a subset to itself -/

variable (X : Type u) [TopologicalSpace X]

/-- A compact or open subset, as an element of the set of all subsets with reverse inclusion. -/
def subsetsFunctor : (CompactOrOpen X)ᵒᵖ ⥤ (Set X)ᵒᵈ where
  obj S := OrderDual.toDual S.unop.1
  map f := homOfLE (leOfHom f.unop)

/-- The presheaf on the compact and open subsets of `X` which sends a subset to itself. -/
def subsets : nerve (CompactOrOpen X)ᵒᵖ ⟶ nerve (Set X)ᵒᵈ := nerveMap (subsetsFunctor X)

variable {X}

private theorem isLimitDiagram_subsets {Q : CompactOrOpen X → Prop} {S : CompactOrOpen X}
    (h : ∀ x ∈ S.1, ∃ T ≤ S, Q T ∧ x ∈ T.1) : IsLimitDiagram (posetCone Q S ≫ subsets X) := by
  refine (isLimitDiagram_iff _ _ _).2 ⟨?_, fun A hA x hx ↦ ?_⟩
  · rintro _ ⟨T, hT, _, rfl⟩
    exact hT
  · obtain ⟨T, hT, hQ, hxT⟩ := h x hx
    exact hA ⟨T, hT, hQ, rfl⟩ hxT

private theorem isColimitDiagram_subsets {Q : CompactOrOpen X → Prop} {S : CompactOrOpen X}
    (h : ∀ x ∉ S.1, ∃ T, S ≤ T ∧ Q T ∧ x ∉ T.1) :
    IsColimitDiagram (posetCocone Q S ≫ subsets X) := by
  refine (isColimitDiagram_iff _ _ _).2 ⟨?_, fun A hA x hx ↦ by_contra fun hxS ↦ ?_⟩
  · rintro _ ⟨T, hT, _, rfl⟩
    exact hT
  · obtain ⟨T, hT, hQ, hxT⟩ := h x hxS
    exact hxT (hA ⟨T, hT, hQ, rfl⟩ hx)

/-- A compact set is the intersection of the open sets that contain it. -/
theorem isPointwiseLeftKan_subsets [T1Space X] :
    IsPointwiseLeftKan (posetObjProp fun S : CompactOrOpen X ↦ IsOpen S.1) (subsets X) :=
  (isPointwiseLeftKan_posetObjProp_iff _ _).2 fun _ _ ↦ isColimitDiagram_subsets fun x hx ↦
    ⟨⟨{x}ᶜ, .inr isOpen_compl_singleton⟩, Set.subset_compl_singleton_iff.2 hx,
      isOpen_compl_singleton, fun h ↦ h rfl⟩

/-- An open set is the union of its compact subsets. -/
theorem isPointwiseRightKan_subsets :
    IsPointwiseRightKan (posetObjProp fun S : CompactOrOpen X ↦ IsCompact S.1) (subsets X) :=
  (isPointwiseRightKan_posetObjProp_iff _ _).2 fun _ _ ↦ isLimitDiagram_subsets fun x hx ↦
    ⟨⟨{x}, .inl isCompact_singleton⟩, Set.singleton_subset_iff.2 hx, isCompact_singleton, rfl⟩

/-- By the comparison of limits, `subsets X` sends an open set `U` to the limit over the open sets
whose closure is compact and contained in `U`. -/
example [LocallyCompactSpace X] [T2Space X] (U : Opens X) : IsLimitDiagram (posetCone
    (fun V : Opens X ↦ IsCompact (closure (V : Set X)) ∧ closure (V : Set X) ⊆ U) U ≫
      iU X ≫ subsets X) :=
  (isPointwiseRightKan_isCompact_iff _).1 isPointwiseRightKan_subsets U

/-- On a locally compact Hausdorff space, the restriction of `subsets X` to the compact subsets is a
`K`-sheaf. The third axiom follows from the comparison of compact and open neighbourhoods. -/
theorem isKSheaf_subsets [LocallyCompactSpace X] [T2Space X] : IsKSheaf (iK X ≫ subsets X) := by
  refine (isKSheaf_iK_comp_iff _).2
    ⟨?_, fun K K' ↦ ?_, (isPointwiseLeftKan_isOpen_iff _).1 isPointwiseLeftKan_subsets⟩
  · have : IsEmpty (posetSubBelow (fun _ : CompactOrOpen X ↦ False) (fromCompact emptyCompact)) :=
      ⟨fun S ↦ S.2.2⟩
    exact (isFinal_iff_isLimitDiagram_posetCone_empty (fun _ ↦ False) _ _).2
      (isLimitDiagram_subsets fun _ h ↦ h.elim)
  · refine (isLimitDiagram_posetCone_union_iff_isPullbackSquare
      (fun S ↦ S ≤ fromCompact K ∨ S ≤ fromCompact K') _ _ _ _ _
      (fun _ h h' ↦ Set.subset_inter h h') fun _ _ ↦ Iff.rfl).1 (isLimitDiagram_subsets ?_)
    rintro x (hx | hx)
    · exact ⟨fromCompact K, le_unionCompact_left K K', .inl le_rfl, hx⟩
    · exact ⟨fromCompact K', le_unionCompact_right K K', .inr le_rfl, hx⟩

/-- The local form of HTT Lemma 7.3.4.8 for this `K`-sheaf: a compact set `K` which is covered by a
family `W` of open sets is the union of its compact subsets that lie in a member of `W`. The family
does not have to cover the space. -/
example [LocallyCompactSpace X] [T2Space X] (W : Set (Set X)) (hW : ∀ V ∈ W, IsOpen V)
    (K : CompactSubsets X) (hK : K.1 ⊆ ⋃₀ W) :
    K.1 = ⋃₀ {L | L ⊆ K.1 ∧ IsCompact L ∧ ∃ V ∈ W, L ⊆ V} := by
  have h := (isLimitDiagram_iff _ _ _).1
    (isLimitDiagram_posetCone_compact_of_subset_sUnion (F := subsets X) isKSheaf_subsets hW hK)
  refine Set.Subset.antisymm (h.2 (a := OrderDual.toDual _) ?_)
    (Set.sUnion_subset fun _ hL ↦ hL.1)
  rintro _ ⟨L, hL, hQ, rfl⟩
  exact Set.subset_sUnion_of_mem (t := L.1) ⟨hL, hQ⟩

/-! ### A space that is not locally compact -/

/-- In the space of rational numbers, `{0}` is the intersection of its open neighbourhoods, but it
has no compact neighbourhood. So local compactness cannot be omitted in
`isColimitDiagram_posetCocone_compact_iff_open`. -/
example : ¬ (IsColimitDiagram (posetCocone (fun S : CompactOrOpen ℚ ↦
        IsCompact S.1 ∧ WayBelow {0} S.1) (fromCompact ⟨{0}, isCompact_singleton⟩) ≫ subsets ℚ) ↔
      IsColimitDiagram (posetCocone (fun S : CompactOrOpen ℚ ↦
        IsOpen S.1) (fromCompact ⟨{0}, isCompact_singleton⟩) ≫ subsets ℚ)) := by
  intro h
  have hopen := isColimitDiagram_subsets (X := ℚ) (Q := fun S ↦ IsOpen S.1)
    (S := fromCompact ⟨{0}, isCompact_singleton⟩) fun x hx ↦
      ⟨⟨{x}ᶜ, .inr isOpen_compl_singleton⟩, Set.subset_compl_singleton_iff.2 hx,
        isOpen_compl_singleton, fun h ↦ h rfl⟩
  have hcolim := ((isColimitDiagram_iff _ _ _).1 (h.2 hopen)).2
  -- A colimit of the empty diagram would be the smallest element, the whole space.
  have huniv : (Set.univ : Set ℚ) ⊆ {0} := hcolim (a := OrderDual.toDual Set.univ) (by
    rintro _ ⟨S, _, ⟨hS, V, hV, h0, hVS⟩, _⟩
    have h1 : (0 : ℚ) ∈ interior S.1 := interior_maximal hVS hV (h0 rfl)
    rw [Rat.interior_compact_eq_empty hS] at h1
    exact h1.elim)
  exact one_ne_zero (huniv (Set.mem_univ (1 : ℚ)))

/-! ### Subsets that are compact and open -/

/-- In a discrete space, a finite set occurs once in `CompactOrOpen X`: its images from the compact
and from the open subsets are the same element. -/
example [DiscreteTopology X] (S : Set X) (hS : S.Finite) :
    fromCompact ⟨S, hS.isCompact⟩ = fromOpen ⟨S, isOpen_discrete S⟩ := rfl

/-- An infinite discrete space has open subsets which are not compact, so both kinds are needed. -/
example : ∃ U : Opens ℕ, ∀ K : CompactSubsets ℕ, fromCompact K ≠ fromOpen U :=
  ⟨⊤, fun K h ↦ noncompact_univ ℕ <| by
    have hK : K.1 = Set.univ := congrArg Subtype.val h
    exact hK ▸ K.2⟩

end

end Examples.CompactOpenNeighborhoods
