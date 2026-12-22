module

public import HigherToposTheory.Chapter7.CompactOpenNeighborhoods
public import HigherToposTheory.Chapter7.PosetSquareFamilies

/-!
# From sheaves to `K`-sheaves

Let `X` be a locally compact Hausdorff space and `C` a quasicategory in which small filtered
colimits are left exact. Let `F` be a presheaf on the compact and open subsets of `X` with values in
`C`, whose restriction to the open subsets is a sheaf, and which is a left Kan extension of this
sheaf. We show that the restriction of `F` to the compact subsets is a `K`-sheaf and that `F` is a
right Kan extension of this `K`-sheaf. This is the implication (2) ⇒ (1) of
[HTT Theorem 7.3.4.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=790).

## Proof

- The empty sieve covers the empty set, so its value is final.
- For compact sets `K` and `K'` consider the pairs `(U, U')` of an open neighbourhood `U` of `K` and
  an open neighbourhood `U'` of `K'`. They are directed downwards. The squares of `U ∪ U'`, `U`,
  `U'` and `U ∩ U'` are pullback squares, because `F` is a sheaf on open subsets. The four objects
  of the square of `K ∪ K'`, `K`, `K'` and `K ∩ K'` are the colimits of the corresponding values,
  because the sets `U ∪ U'`, `U`, `U'` and `U ∩ U'` are cofinal among the open neighbourhoods of the
  compact set in question. For `K ∩ K'` this uses that `X` is Hausdorff: if `W` is an open
  neighbourhood of `K ∩ K'`, then the disjoint compact sets `K \ W` and `K' \ W` have disjoint open
  neighbourhoods `A` and `A'`, and the intersection of `A ∪ W` and `A' ∪ W` is `W`. A filtered
  colimit of pullback squares is a pullback square in `C`.
- The third axiom for a `K`-sheaf says that `F` is a left Kan extension from the open subsets.
- The open sets whose closure is compact and contained in an open set `U` form a covering sieve of
  `U`. So `F(U)` is the limit of `F` over them, and hence over the compact subsets of `U`.

Only the second step uses the assumption on `C`, and only for these pullback squares.

## Main results

- `CompactOrOpen.isPullbackSquare_compact`: the pullback squares for compact sets.
- `CompactOrOpen.isPointwiseRightKan_of_isSheaf`: the right Kan extension.
- `CompactOrOpen.isKSheaf_and_isPointwiseRightKan_of_isSheaf`: the implication (2) ⇒ (1).
-/

public section

open CategoryTheory Opposite SSet TopologicalSpace
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.FunctorFilteredColimits
open HigherToposTheory.KSheafLocality
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u v

namespace HigherToposTheory.CompactOrOpen

/-! ### Pairs of compact sets and pairs of open sets -/

section Pairs

variable (X : Type u) [TopologicalSpace X]

/-- The pairs of subsets of `X` that are both compact or both open. -/
private abbrev Pairs : Type u :=
  { p : Set X × Set X // (IsCompact p.1 ∧ IsCompact p.2) ∨ (IsOpen p.1 ∧ IsOpen p.2) }

private theorem small_pairs [Small.{v} X] : Small.{v} (Pairs X) := by
  have : Small.{v} (Set X) := small_of_injective (β := Set (Shrink.{v} X))
    (Set.image_injective.2 (equivShrink X).injective)
  infer_instance

/-- The square of `S ∪ S'`, `S`, `S'` and `S ∩ S'` for a pair `(S, S')`. -/
private def pairSquares [T2Space X] : PosetSquareFamily (Pairs X) (CompactOrOpen X) where
  w := ⟨fun p ↦ ⟨p.1.1 ∪ p.1.2, p.2.imp (fun h ↦ h.1.union h.2) fun h ↦ h.1.union h.2⟩,
    fun _ _ h ↦ Set.union_subset_union h.1 h.2⟩
  u := ⟨fun p ↦ ⟨p.1.1, p.2.imp And.left And.left⟩, fun _ _ h ↦ h.1⟩
  v := ⟨fun p ↦ ⟨p.1.2, p.2.imp And.right And.right⟩, fun _ _ h ↦ h.2⟩
  t := ⟨fun p ↦ ⟨p.1.1 ∩ p.1.2, p.2.imp (fun h ↦ h.1.inter h.2) fun h ↦ h.1.inter h.2⟩,
    fun _ _ h ↦ Set.inter_subset_inter h.1 h.2⟩
  hu _ := Set.subset_union_left
  hv _ := Set.subset_union_right
  htu _ := Set.inter_subset_left
  htv _ := Set.inter_subset_right

variable {X}

private def compactPair (K K' : CompactSubsets X) : Pairs X := ⟨(K.1, K'.1), .inl ⟨K.2, K'.2⟩⟩

private def openPair (U U' : Opens X) : Pairs X := ⟨(U, U'), .inr ⟨U.2, U'.2⟩⟩

private abbrev IsOpenPair (a : Pairs X) : Prop := IsOpen a.1.1 ∧ IsOpen a.1.2

/-- Let `W` be an open neighbourhood of one of the sets `K ∪ K'`, `K`, `K'` and `K ∩ K'`. There are
open neighbourhoods `U` of `K` and `U'` of `K'` such that the corresponding set among `U ∪ U'`, `U`,
`U'` and `U ∩ U'` is contained in `W`. -/
private theorem exists_openPair [T2Space X] (K K' : CompactSubsets X) (p : SquarePoset.{u})
    {W : CompactOrOpen X} (hKW : (pairSquares X).corner p (compactPair K K') ≤ W)
    (hW : IsOpen W.1) :
    ∃ a, compactPair K K' ≤ a ∧ IsOpenPair a ∧ (pairSquares X).corner p a ≤ W := by
  obtain ⟨⟨i, j⟩⟩ := p
  let W' : Opens X := ⟨W.1, hW⟩
  fin_cases i <;> fin_cases j
  · exact ⟨openPair W' W', ⟨fun _ h ↦ hKW (.inl h), fun _ h ↦ hKW (.inr h)⟩, ⟨hW, hW⟩,
      Set.union_subset le_rfl le_rfl⟩
  · exact ⟨openPair ⊤ W', ⟨Set.subset_univ _, hKW⟩, ⟨isOpen_univ, hW⟩, le_rfl⟩
  · exact ⟨openPair W' ⊤, ⟨hKW, Set.subset_univ _⟩, ⟨hW, isOpen_univ⟩, le_rfl⟩
  · -- Separate the complements of `W` in `K` and in `K'`.
    have hdisj : Disjoint (K.1 \ W.1) (K'.1 \ W.1) :=
      Set.disjoint_left.2 fun x hx hx' ↦ hx.2 (hKW ⟨hx.1, hx'.1⟩)
    obtain ⟨A, A', hA, hA', hKA, hKA', hAA'⟩ :=
      SeparatedNhds.of_isCompact_isCompact (K.2.diff hW) (K'.2.diff hW) hdisj
    refine ⟨openPair ⟨A ∪ W.1, hA.union hW⟩ ⟨A' ∪ W.1, hA'.union hW⟩,
      ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩, ⟨hA.union hW, hA'.union hW⟩, ?_⟩
    · exact (em (x ∈ W.1)).elim .inr fun h ↦ .inl (hKA ⟨hx, h⟩)
    · exact (em (x ∈ W.1)).elim .inr fun h ↦ .inl (hKA' ⟨hx, h⟩)
    · rintro x ⟨h | h, h' | h'⟩
      · exact (Set.disjoint_left.1 hAA' h h').elim
      all_goals assumption

/-- Pairs of open neighbourhoods are directed downwards, also below a given bound for a corner. -/
private theorem directedOn_openPair {r : Pairs X} {T : Pairs X → Prop}
    (hT : ∀ a b, a ≤ b → T b → T a) :
    DirectedOn (· ≥ ·) {a | r ≤ a ∧ IsOpenPair a ∧ T a} := by
  intro a ⟨ha, hao, haT⟩ b ⟨hb, hbo, _⟩
  let c : Pairs X := ⟨(a.1.1 ∩ b.1.1, a.1.2 ∩ b.1.2),
    .inr ⟨hao.1.inter hbo.1, hao.2.inter hbo.2⟩⟩
  have hca : c ≤ a := ⟨Set.inter_subset_left, Set.inter_subset_left⟩
  exact ⟨c, ⟨⟨Set.subset_inter ha.1 hb.1, Set.subset_inter ha.2 hb.2⟩,
    ⟨hao.1.inter hbo.1, hao.2.inter hbo.2⟩, hT c a hca haT⟩, hca,
    ⟨Set.inter_subset_right, Set.inter_subset_right⟩⟩

end Pairs

variable {X : Type u} [TopologicalSpace X] {C : SSet.{u}} [C.Quasicategory]
  {F : nerve (CompactOrOpen X)ᵒᵖ ⟶ C}

/-! ### The axioms for a `K`-sheaf -/

/-- The value of a sheaf at the empty set is final. -/
private theorem isFinal_empty_of_isSheaf (hU : IsSheaf (iU X ≫ F)) :
    IsFinal C (F.app (op ⦋0⦌) (posetOpVertex (fromCompact emptyCompact))) := by
  have hS : IsCoveringSieve (⊥ : Opens X) ∅ :=
    ⟨fun _ _ _ h ↦ h.elim, fun _ h ↦ h.elim, Set.empty_subset _⟩
  have : IsEmpty (posetSubBelow (· ∈ (∅ : Set (Opens X))) ⊥) := ⟨fun V ↦ V.2.2⟩
  have h := (isFinal_iff_isLimitDiagram_posetCone_empty _ _ _).2 (hU ⊥ ∅ hS)
  have hvertex : (iU X).app (op ⦋0⦌) (posetOpVertex ⊥) =
      posetOpVertex (fromCompact emptyCompact) := ComposableArrows.ext₀ rfl
  exact hvertex ▸ h

/-- A sheaf sends the square of `U ∪ U'`, `U`, `U'` and `U ∩ U'`, for open sets `U` and `U'`, to a
pullback square. -/
private theorem isPullbackSquare_open (hU : IsSheaf (iU X ≫ F)) (U U' : Opens X) :
    IsPullbackSquare (posetSquare (fromOpen.monotone (le_sup_left : U ≤ U ⊔ U'))
      (fromOpen.monotone (le_sup_right : U' ≤ U ⊔ U'))
      (fromOpen.monotone (inf_le_left : U ⊓ U' ≤ U))
      (fromOpen.monotone (inf_le_right : U ⊓ U' ≤ U')) ≫ F) := by
  let S : Set (Opens X) := {V | V ≤ U ∨ V ≤ U'}
  have hS : IsCoveringSieve (U ⊔ U') S := by
    refine ⟨fun V V' h ↦ Or.imp h.trans h.trans,
      fun V hV ↦ hV.elim le_sup_of_le_left le_sup_of_le_right, fun x hx ↦ ?_⟩
    rcases hx with hx | hx
    · exact Set.mem_iUnion₂.2 ⟨U, .inl le_rfl, hx⟩
    · exact Set.mem_iUnion₂.2 ⟨U', .inr le_rfl, hx⟩
  have h := (isLimitDiagram_posetCone_union_iff_isPullbackSquare (· ∈ S) (iU X ≫ F)
    (w := U ⊔ U') (u := U) (v := U') (t := U ⊓ U') le_sup_left le_sup_right
    inf_le_left inf_le_right (fun _ ↦ le_inf) fun _ _ ↦ Iff.rfl).1 (hU _ S hS)
  rwa [iU, ← Category.assoc, posetSquare_comp_nerveMap] at h

/-- **Pullback squares for compact sets.** Let `X` be a Hausdorff space and `C` a quasicategory in
which small filtered colimits are left exact. Let `F` be a presheaf on the compact and open subsets
of `X` whose restriction to the open subsets is a sheaf, and which is a left Kan extension of this
sheaf. Then `F` sends the square of `K ∪ K'`, `K`, `K'` and `K ∩ K'` to a pullback square, for all
compact sets `K` and `K'`. -/
theorem isPullbackSquare_compact [T2Space X] [Small.{v} X]
    (hC : HasLeftExactFilteredColimits.{u, v} C) (hU : IsSheaf (iU X ≫ F))
    (hF : IsPointwiseLeftKan (posetObjProp fun S : CompactOrOpen X ↦ IsOpen S.1) F)
    (K K' : CompactSubsets X) :
    IsPullbackSquare (posetSquare (fromCompact.monotone (le_unionCompact_left K K'))
      (fromCompact.monotone (le_unionCompact_right K K'))
      (fromCompact.monotone (interCompact_le_left K K'))
      (fromCompact.monotone (interCompact_le_right K K')) ≫ F) := by
  let r := compactPair K K'
  have : Small.{v} (Pairs X) := small_pairs X
  have := small_nerve_op_posetSubAbove.{u, v} (IsOpenPair (X := X)) r
  have hfilt : IsFiltered (nerve (posetSubAbove IsOpenPair r)ᵒᵖ) := by
    refine isFiltered_nerve_op_posetSubAbove
      ⟨openPair ⊤ ⊤, ⟨Set.subset_univ _, Set.subset_univ _⟩, isOpen_univ, isOpen_univ⟩ ?_
    simpa only [and_true] using directedOn_openPair (r := r) (T := fun _ ↦ True) fun _ _ _ ↦ id
  obtain ⟨L⟩ := hC _ hfilt
  refine (pairSquares X).isPullbackSquare_of_isColimitDiagram F (Q := IsOpenPair) (r := r) L
    (fun p ↦ ?_) fun a _ ha ↦ isPullbackSquare_open hU ⟨a.1.1, ha.1⟩ ⟨a.1.2, ha.2⟩
  -- Each corner is the colimit over all open neighbourhoods of the compact set in question.
  refine (isColimitDiagram_posetCocone_comp_iff ((pairSquares X).corner p) F
    (Q' := fun S ↦ IsOpen S.1) (fun a _ ha ↦ ?_) fun W hKW hW ↦
      ⟨exists_openPair K K' p hKW hW, .inr (directedOn_openPair fun a b hab hb ↦
        (((pairSquares X).corner p).monotone hab).trans hb)⟩).2 ?_
  · obtain ⟨⟨i, j⟩⟩ := p
    fin_cases i <;> fin_cases j
    exacts [ha.1.union ha.2, ha.2, ha.1, ha.1.inter ha.2]
  · by_cases h : IsOpen ((pairSquares X).corner p r).1
    · exact isColimitDiagram_posetCocone_of_prop F h
    · exact (isPointwiseLeftKan_posetObjProp_iff _ F).1 hF _ h

/-! ### The right Kan extension -/

/-- **Sheaves are limits over compact subsets.** Let `X` be a locally compact Hausdorff space and
`F` a presheaf on the compact and open subsets of `X` with values in a quasicategory. If the
restriction of `F` to the open subsets is a sheaf, then `F` is a right Kan extension of its
restriction to the compact subsets. -/
theorem isPointwiseRightKan_of_isSheaf [T2Space X] [LocallyCompactSpace X]
    (hU : IsSheaf (iU X ≫ F)) :
    IsPointwiseRightKan (posetObjProp fun S : CompactOrOpen X ↦ IsCompact S.1) F := by
  refine (isPointwiseRightKan_isCompact_iff F).2 fun U ↦
    hU U {V | IsCompact (closure (V : Set X)) ∧ closure (V : Set X) ⊆ U} ⟨?_, ?_, fun x hx ↦ ?_⟩
  · exact fun V V' h hV ↦ ⟨hV.1.of_isClosed_subset isClosed_closure (closure_mono h),
      (closure_mono h).trans hV.2⟩
  · exact fun V hV ↦ subset_closure.trans hV.2
  · obtain ⟨L, hL, hxL, hLU⟩ := exists_compact_subset U.2 hx
    have hcl : closure (interior L) ⊆ L := closure_minimal interior_subset hL.isClosed
    exact Set.mem_iUnion₂.2 ⟨⟨interior L, isOpen_interior⟩,
      ⟨hL.of_isClosed_subset isClosed_closure hcl, hcl.trans hLU⟩, hxL⟩

/-- **HTT Theorem 7.3.4.9, (2) ⇒ (1).** Let `X` be a locally compact Hausdorff space and `C` a
quasicategory in which small filtered colimits are left exact. Let `F` be a presheaf on the compact
and open subsets of `X` with values in `C`. If the restriction of `F` to the open subsets is a sheaf
and `F` is a left Kan extension of it, then the restriction of `F` to the compact subsets is a
`K`-sheaf and `F` is a right Kan extension of it. -/
theorem isKSheaf_and_isPointwiseRightKan_of_isSheaf [T2Space X] [LocallyCompactSpace X]
    [Small.{v} X] (hC : HasLeftExactFilteredColimits.{u, v} C) (hU : IsSheaf (iU X ≫ F))
    (hF : IsPointwiseLeftKan (posetObjProp fun S : CompactOrOpen X ↦ IsOpen S.1) F) :
    IsKSheaf (iK X ≫ F) ∧
      IsPointwiseRightKan (posetObjProp fun S : CompactOrOpen X ↦ IsCompact S.1) F :=
  ⟨(isKSheaf_iK_comp_iff F).2 ⟨isFinal_empty_of_isSheaf hU, isPullbackSquare_compact hC hU hF,
    (isPointwiseLeftKan_isOpen_iff F).1 hF⟩, isPointwiseRightKan_of_isSheaf hU⟩

end HigherToposTheory.CompactOrOpen
