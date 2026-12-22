module

public import HigherToposTheory.Chapter7.CompactOpenNeighborhoods

import all HigherToposTheory.Chapter7.CoherentSpaceSheaves

/-!
# From `K`-sheaves to sheaves

Let `X` be a Hausdorff space and `F` a presheaf on the compact and open subsets of `X`, with values
in an arbitrary quasicategory. Suppose that the restriction of `F` to the compact subsets is a
`K`-sheaf and that `F` is a right Kan extension of it. We show that the restriction of `F` to the
open subsets is a sheaf and, if `X` is locally compact, that `F` is a left Kan extension of this
sheaf. This is the implication (1) ⇒ (2) of
[HTT Theorem 7.3.4.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=789). It does not use the
assumption that filtered colimits are left exact.

## Proof

The statement on left Kan extensions is the third axiom for a `K`-sheaf, by the comparison of
compact and open neighbourhoods. For the sheaf condition let `S` be a sieve which covers an open set
`U`, and let `K_S` be the set of all compact sets which are contained in a member of `S`.

1. By assumption `F(U)` is the limit of `F` over the compact subsets of `U`. By the local form of
   HTT Lemma 7.3.4.8, `F(K)` is the limit of `F` over the members of `K_S` below `K`, for each of
   these compact sets `K`. So `F(U)` is the limit of `F` over `K_S`.
2. If `V` belongs to `S`, then all compact subsets of `V` belong to `K_S`, so `F(V)` is the limit of
   `F` over the members of `K_S` below `V`. Hence `F(U)` is the limit of `F` over `S ∪ K_S`.
3. The members of `S` that contain a given compact set are closed under intersections. So `S` is
   cofinal in `S ∪ K_S`, and `F(U)` is the limit of `F` over `S`.

Steps 1 and 2 use the transitivity of Kan extensions, in the form of
`isLimitDiagram_posetCone_iff_of_middle`.

## Main results

- `isLimitDiagram_posetCone_iff_of_middle`: transitivity of limits over subsets of a partially
  ordered set.
- `CompactOrOpen.isSheaf_of_isKSheaf`: the sheaf condition.
- `CompactOrOpen.isSheaf_and_isPointwiseLeftKan_of_isKSheaf`: the implication (1) ⇒ (2).
-/

public section

open CategoryTheory Opposite SSet TopologicalSpace
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.KSheafLocality
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- **Transitivity of limits over subsets of a partially ordered set.** Let `Q₀` and `Q₁` be sets of
elements of `P` such that `Q₀` is contained in `Q₁` below `u`. Suppose that `F(a)` is the limit of
`F` over the elements of `Q₀` below `a`, for every `a ≤ u` in `Q₁`. Then `F(u)` is the limit of `F`
over the elements of `Q₁` below `u` if and only if it is the limit over those of `Q₀`. -/
theorem isLimitDiagram_posetCone_iff_of_middle {P : Type u} [PartialOrder P] {C : SSet.{u}}
    [C.Quasicategory] (F : nerve Pᵒᵖ ⟶ C) {Q₀ Q₁ : P → Prop} {u : P}
    (hQ : ∀ a ≤ u, Q₀ a → Q₁ a) (hmid : ∀ a ≤ u, Q₁ a → IsLimitDiagram (posetCone Q₀ a ≫ F)) :
    IsLimitDiagram (posetCone Q₁ u ≫ F) ↔ IsLimitDiagram (posetCone Q₀ u ≫ F) := by
  -- Restrict `F` to `u` and the elements of `Q₁` below `u`. There `u` is the only element at which
  -- one of the two conditions is not known.
  let R := { a : P // a ≤ u ∧ (Q₁ a ∨ a = u) }
  let f : R →o P := ⟨Subtype.val, fun _ _ h ↦ h⟩
  let G := nerveMap f.monotone.functor.op ≫ F
  have h₀ (a : R) : IsLimitDiagram (posetCone (fun b : R ↦ Q₀ b.1) a ≫ G) ↔
      IsLimitDiagram (posetCone Q₀ a.1 ≫ F) :=
    isLimitDiagram_posetCone_comp_iff_of_embedding f id F (fun _ _ ↦ Iff.rfl) fun b hb hb' ↦
      ⟨⟨b, hb.trans a.2.1, .inl (hQ b (hb.trans a.2.1) hb')⟩, rfl⟩
  have h₁ (a : R) : IsLimitDiagram (posetCone (fun b : R ↦ Q₁ b.1) a ≫ G) ↔
      IsLimitDiagram (posetCone Q₁ a.1 ≫ F) :=
    isLimitDiagram_posetCone_comp_iff_of_embedding f id F (fun _ _ ↦ Iff.rfl) fun b hb hb' ↦
      ⟨⟨b, hb.trans a.2.1, .inl hb'⟩, rfl⟩
  have h := isLimitDiagram_posetCone_of_middle (Q₀ := fun b : R ↦ Q₀ b.1)
    (Q₁ := fun b : R ↦ Q₁ b.1) (fun b ↦ hQ b.1 b.2.1) G fun b hb ↦ (h₀ b).2 (hmid b.1 b.2.1 hb)
  simp only [h₀, h₁] at h
  refine ⟨fun hu ↦ h.1 (fun a ↦ ?_) ⟨u, le_rfl, .inr rfl⟩,
    fun hu ↦ h.2 (fun a ↦ ?_) ⟨u, le_rfl, .inr rfl⟩⟩
  · obtain ⟨a, _, ha | rfl⟩ := a
    · exact isLimitDiagram_posetCone_of_prop F ha
    · exact hu
  · obtain ⟨a, hau, ha | rfl⟩ := a
    · exact hmid a hau ha
    · exact hu

namespace CompactOrOpen

variable {X : Type u} [TopologicalSpace X] {C : SSet.{u}} [C.Quasicategory]

/-- **Sheaves from `K`-sheaves.** Let `X` be a Hausdorff space and `F` a presheaf on the compact and
open subsets of `X`. If the restriction of `F` to the compact subsets is a `K`-sheaf and `F` is a
right Kan extension of this restriction, then the restriction of `F` to the open subsets is a
sheaf. -/
theorem isSheaf_of_isKSheaf [T2Space X] {F : nerve (CompactOrOpen X)ᵒᵖ ⟶ C}
    (hK : IsKSheaf (iK X ≫ F))
    (hF : IsPointwiseRightKan (posetObjProp fun S : CompactOrOpen X ↦ IsCompact S.1) F) :
    IsSheaf (iU X ≫ F) := by
  intro U S hS
  -- The value at an open set is the limit over its compact subsets.
  have hopen (V : Opens X) :
      IsLimitDiagram (posetCone (fun T : CompactOrOpen X ↦ IsCompact T.1) (fromOpen V) ≫ F) := by
    by_cases hV : IsCompact (V : Set X)
    · exact isLimitDiagram_posetCone_of_prop F hV
    · exact (isPointwiseRightKan_posetObjProp_iff _ F).1 hF _ hV
  -- The members of the sieve, and the compact sets which are contained in one of them.
  let W : Set (Set X) := (fun V : Opens X ↦ (V : Set X)) '' S
  let QS (T : CompactOrOpen X) : Prop := T.1 ∈ W
  let KS (T : CompactOrOpen X) : Prop := IsCompact T.1 ∧ ∃ V ∈ W, T.1 ⊆ V
  have hW : ∀ V ∈ W, IsOpen V := by
    rintro _ ⟨V, _, rfl⟩
    exact V.2
  have hUW : (U : Set X) ⊆ ⋃₀ W := by
    rw [Set.sUnion_image]
    exact hS.2.2
  -- Step 1: the limit over `K_S`.
  have h₁ : IsLimitDiagram (posetCone KS (fromOpen U) ≫ F) :=
    (isLimitDiagram_posetCone_iff_of_middle F (fun _ _ h ↦ h.1) fun K hKU hK' ↦
      isLimitDiagram_posetCone_compact_of_subset_sUnion hK hW (K := ⟨K.1, hK'⟩)
        (Set.Subset.trans hKU hUW)).1 (hopen U)
  -- Step 2: the limit over `S ∪ K_S`.
  have h₂ : IsLimitDiagram (posetCone (fun T ↦ QS T ∨ KS T) (fromOpen U) ≫ F) := by
    refine (isLimitDiagram_posetCone_iff_of_middle F (fun _ _ ↦ .inr) fun T _ hT ↦ ?_).2 h₁
    rcases hT with hT | hT
    · obtain ⟨V, hV, hVT⟩ := id hT
      obtain rfl : fromOpen V = T := Subtype.ext hVT
      exact (isLimitDiagram_posetCone_comp_iff_of_embedding OrderHom.id id F
        (fun L hL ↦ ⟨fun h ↦ ⟨h, V, hT, hL⟩, And.left⟩) fun L _ _ ↦ ⟨L, rfl⟩).1 (hopen V)
    · exact isLimitDiagram_posetCone_of_prop F hT
  -- Step 3: the limit over `S`.
  refine (isLimitDiagram_posetCone_iU_iff F (Q' := QS)
    (fun V _ ↦ ⟨fun h ↦ ⟨V, h, rfl⟩, fun ⟨V', h, hV⟩ ↦ Opens.ext hV ▸ h⟩) fun T hT ↦ hW _ hT).2
    ((isLimitDiagram_posetCone_iff_of_subset F (fun _ _ ↦ .inl) fun T _ hT ↦ ⟨?_, .inr ?_⟩).2 h₂)
  · obtain ⟨_, ⟨V, hV, rfl⟩, hTV⟩ : ∃ V ∈ W, T.1 ⊆ V :=
      hT.elim (fun h ↦ ⟨T.1, h, subset_rfl⟩) And.right
    exact ⟨fromOpen V, hS.2.1 V hV, ⟨V, hV, rfl⟩, hTV⟩
  · rintro A ⟨hAU, ⟨V, hV, hVA⟩, hTA⟩ B ⟨_, ⟨V', hV', hVB⟩, hTB⟩
    obtain rfl : fromOpen V = A := Subtype.ext hVA
    obtain rfl : fromOpen V' = B := Subtype.ext hVB
    exact ⟨fromOpen (V ⊓ V'), ⟨Set.inter_subset_left.trans hAU,
      ⟨V ⊓ V', hS.1 inf_le_left hV, rfl⟩, Set.subset_inter hTA hTB⟩,
      Set.inter_subset_left, Set.inter_subset_right⟩

/-- **HTT Theorem 7.3.4.9, (1) ⇒ (2).** Let `X` be a locally compact Hausdorff space and `F` a
presheaf on the compact and open subsets of `X` with values in a quasicategory. If the restriction
of `F` to the compact subsets is a `K`-sheaf and `F` is a right Kan extension of it, then the
restriction of `F` to the open subsets is a sheaf and `F` is a left Kan extension of it. -/
theorem isSheaf_and_isPointwiseLeftKan_of_isKSheaf [T2Space X] [LocallyCompactSpace X]
    {F : nerve (CompactOrOpen X)ᵒᵖ ⟶ C} (hK : IsKSheaf (iK X ≫ F))
    (hF : IsPointwiseRightKan (posetObjProp fun S : CompactOrOpen X ↦ IsCompact S.1) F) :
    IsSheaf (iU X ≫ F) ∧
      IsPointwiseLeftKan (posetObjProp fun S : CompactOrOpen X ↦ IsOpen S.1) F :=
  ⟨isSheaf_of_isKSheaf hK hF,
    (isPointwiseLeftKan_isOpen_iff F).2 ((isKSheaf_iK_comp_iff F).1 hK).2.2⟩

end CompactOrOpen

end HigherToposTheory
