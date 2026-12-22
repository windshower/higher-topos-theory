module

public import HigherToposTheory.Chapter7.KSheafLocality
public import HigherToposTheory.Chapter7.PosetConeCofinality

import HigherToposTheory.Chapter4.CofinalUndercategories
import all HigherToposTheory.Chapter7.CoherentSpaceSheaves
import all HigherToposTheory.Chapter7.KSheafLocality

/-!
# Presheaves on the compact and open subsets of a space

[HTT Theorem 7.3.4.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=789) compares sheaves and
`K`-sheaves on a locally compact Hausdorff space `X`. It uses presheaves on the partially ordered
set `K(X) ∪ U(X)` of all subsets of `X` that are compact or open, whose restrictions to compact and
to open subsets are the presheaves to be compared. We introduce this partially ordered set and
express the axioms for a `K`-sheaf by the cones and cocones over partially ordered sets from
`PosetConeCofinality`.

## Main definitions and results

- `CompactOrOpen X`, with the inclusions `CompactOrOpen.fromCompact` and `CompactOrOpen.fromOpen`
  of the compact and of the open subsets.
- `CompactOrOpen.iK X` and `CompactOrOpen.iU X`: the same inclusions on nerves. Composition with
  them restricts a presheaf to the compact and to the open subsets.
- `KSheafLocality.isKSheaf_iff_posetCocone`: the axioms for a `K`-sheaf in terms of `posetSquare`
  and `posetCocone`, and `CompactOrOpen.isKSheaf_iK_comp_iff` for restrictions to compact subsets.
- `KSheafLocality.IsKSheaf.isLimitDiagram_posetCone_of_subset_sUnion`: the local form of
  [HTT Lemma 7.3.4.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=788). If `F` is a
  `K`-sheaf and `W` is a family of open sets that covers a compact set `K`, then `F(K)` is the limit
  of the values `F(L)` for the compact sets `L ⊆ K` which are contained in a member of `W`.
-/

public section

open CategoryTheory Opposite SSet TopologicalSpace MonoidalCategory
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-! ### The partially ordered set of compact and open subsets -/

/-- The partially ordered set `K(X) ∪ U(X)` of all subsets of `X` which are compact or open, ordered
by inclusion. Both kinds of subsets have to lie in one partially ordered set, because the theorem
that compares sheaves with `K`-sheaves uses the inclusions between compact and open subsets, in both
directions. This is a set of subsets of `X` and not a disjoint union, so a subset which is both
compact and open occurs only once. -/
abbrev CompactOrOpen (X : Type u) [TopologicalSpace X] : Type u :=
  { S : Set X // IsCompact S ∨ IsOpen S }

namespace CompactOrOpen

open KSheafLocality

variable {X : Type u} [TopologicalSpace X]

/-- The inclusion of the compact subsets. -/
@[expose] def fromCompact : CompactSubsets X →o CompactOrOpen X where
  toFun K := ⟨K.1, .inl K.2⟩
  monotone' _ _ h := h

/-- The inclusion of the open subsets. -/
@[expose] def fromOpen : Opens X →o CompactOrOpen X where
  toFun U := ⟨U, .inr U.2⟩
  monotone' _ _ h := h

@[simp] theorem coe_fromCompact (K : CompactSubsets X) : (fromCompact K).1 = K.1 := rfl

@[simp] theorem coe_fromOpen (U : Opens X) : (fromOpen U).1 = U := rfl

variable (X)

/-- The map of nerves `N(K(X))ᵒᵖ ⟶ N((K(X) ∪ U(X))ᵒᵖ)` that restricts presheaves to the compact
subsets. Its source is the opposite of the nerve, as in the definition of `IsKSheaf`. -/
@[expose] def iK : (nerve (CompactSubsets X)).op ⟶ nerve (CompactOrOpen X)ᵒᵖ :=
  (nerveOpIso (CompactSubsets X)).inv ≫ nerveMap (fromCompact (X := X)).monotone.functor.op

/-- The map of nerves `N(U(X)ᵒᵖ) ⟶ N((K(X) ∪ U(X))ᵒᵖ)` that restricts presheaves to the open
subsets. Its source is the nerve of the opposite, as in the definition of `IsSheaf`. -/
@[expose] def iU : nerve (Opens X)ᵒᵖ ⟶ nerve (CompactOrOpen X)ᵒᵖ :=
  nerveMap (fromOpen (X := X)).monotone.functor.op

variable {X}

/-- The two descriptions of the restriction to compact subsets agree under the isomorphism between
the nerve of the opposite and the opposite of the nerve. -/
@[reassoc]
theorem nerveOpIso_hom_comp_iK : (nerveOpIso (CompactSubsets X)).hom ≫ iK X =
    nerveMap (fromCompact (X := X)).monotone.functor.op := by
  rw [iK, Iso.hom_inv_id_assoc]

/-- Limits over compact subsets of a compact set, computed in `K(X)` or in `K(X) ∪ U(X)`. -/
theorem isLimitDiagram_posetCone_iK_iff {C : SSet.{u}} [C.Quasicategory]
    (F : nerve (CompactOrOpen X)ᵒᵖ ⟶ C) {Q : CompactSubsets X → Prop}
    {Q' : CompactOrOpen X → Prop} {K : CompactSubsets X}
    (hQ : ∀ L ≤ K, (Q L ↔ Q' (fromCompact L))) (hQ' : ∀ S, Q' S → IsCompact S.1) :
    IsLimitDiagram (posetCone Q K ≫ (nerveOpIso _).hom ≫ iK X ≫ F) ↔
      IsLimitDiagram (posetCone Q' (fromCompact K) ≫ F) := by
  rw [nerveOpIso_hom_comp_iK_assoc]
  exact isLimitDiagram_posetCone_comp_iff_of_embedding fromCompact id F hQ
    fun S _ hS ↦ ⟨⟨S.1, hQ' S hS⟩, rfl⟩

/-- Colimits over compact sets that contain a compact set, computed in `K(X)` or in
`K(X) ∪ U(X)`. -/
theorem isColimitDiagram_posetCocone_iK_iff {C : SSet.{u}} [C.Quasicategory]
    (F : nerve (CompactOrOpen X)ᵒᵖ ⟶ C) {Q : CompactSubsets X → Prop}
    {Q' : CompactOrOpen X → Prop} {K : CompactSubsets X}
    (hQ : ∀ L, K ≤ L → (Q L ↔ Q' (fromCompact L))) (hQ' : ∀ S, Q' S → IsCompact S.1) :
    IsColimitDiagram (posetCocone Q K ≫ (nerveOpIso _).hom ≫ iK X ≫ F) ↔
      IsColimitDiagram (posetCocone Q' (fromCompact K) ≫ F) := by
  rw [nerveOpIso_hom_comp_iK_assoc]
  exact isColimitDiagram_posetCocone_comp_iff_of_embedding fromCompact id F hQ
    fun S _ hS ↦ ⟨⟨S.1, hQ' S hS⟩, rfl⟩

/-- Limits over open subsets of an open set, computed in `U(X)` or in `K(X) ∪ U(X)`. -/
theorem isLimitDiagram_posetCone_iU_iff {C : SSet.{u}} [C.Quasicategory]
    (F : nerve (CompactOrOpen X)ᵒᵖ ⟶ C) {Q : Opens X → Prop} {Q' : CompactOrOpen X → Prop}
    {U : Opens X} (hQ : ∀ V ≤ U, (Q V ↔ Q' (fromOpen V))) (hQ' : ∀ S, Q' S → IsOpen S.1) :
    IsLimitDiagram (posetCone Q U ≫ iU X ≫ F) ↔
      IsLimitDiagram (posetCone Q' (fromOpen U) ≫ F) :=
  isLimitDiagram_posetCone_comp_iff_of_embedding fromOpen id F hQ
    fun S _ hS ↦ ⟨⟨S.1, hQ' S hS⟩, rfl⟩

end CompactOrOpen

/-! ### The axioms for a `K`-sheaf -/

/-- The image of a square under a monotone map. -/
theorem posetSquare_comp_nerveMap {P P' : Type u} [PartialOrder P] [PartialOrder P'] (f : P →o P')
    {w u v t : P} (hu : u ≤ w) (hv : v ≤ w) (htu : t ≤ u) (htv : t ≤ v) :
    posetSquare hu hv htu htv ≫ nerveMap f.monotone.functor.op =
      posetSquare (f.monotone hu) (f.monotone hv) (f.monotone htu) (f.monotone htv) := by
  apply KSheafLocality.nerve_hom_ext_of_thin_apply
  intro y
  refine ComposableArrows.ext₀ ?_
  change op (f ((posetSquareFunctor hu hv htu htv).obj
      ((squareIsoNerve.hom.app _ y : ComposableArrows _ 0).obj 0)).unop) =
    (posetSquareFunctor (f.monotone hu) (f.monotone hv) (f.monotone htu) (f.monotone htv)).obj
      ((squareIsoNerve.hom.app _ y : ComposableArrows _ 0).obj 0)
  generalize (squareIsoNerve.hom.app _ y : ComposableArrows _ 0).obj 0 = q
  obtain ⟨⟨a, b⟩⟩ := q
  fin_cases a <;> fin_cases b <;> rfl

namespace KSheafLocality

variable {X : Type u} [TopologicalSpace X]

theorem le_unionCompact_left (K K' : CompactSubsets X) : K ≤ unionCompact K K' :=
  Set.subset_union_left

theorem le_unionCompact_right (K K' : CompactSubsets X) : K' ≤ unionCompact K K' :=
  Set.subset_union_right

theorem interCompact_le_left [T2Space X] (K K' : CompactSubsets X) : interCompact K K' ≤ K :=
  Set.inter_subset_left

theorem interCompact_le_right [T2Space X] (K K' : CompactSubsets X) : interCompact K K' ≤ K' :=
  Set.inter_subset_right

/-- The square of `K ∪ K'`, `K`, `K'` and `K ∩ K'` in the definition of a `K`-sheaf is the general
square in a partially ordered set. -/
theorem compactSquare_eq_posetSquare [T2Space X] (K K' : CompactSubsets X) :
    compactSquare K K' =
      posetSquare (le_unionCompact_left K K') (le_unionCompact_right K K')
        (interCompact_le_left K K') (interCompact_le_right K K') ≫ (nerveOpIso _).hom := by
  rw [compactSquare, posetSquare, Category.assoc]
  have h : compactSquareFunctor K K' =
      posetSquareFunctor (le_unionCompact_left K K') (le_unionCompact_right K K')
        (interCompact_le_left K K') (interCompact_le_right K K') := by
    refine CategoryTheory.Functor.ext (fun ⟨a, b⟩ ↦ ?_) fun _ _ _ ↦ Subsingleton.elim _ _
    fin_cases a <;> fin_cases b <;> rfl
  rw [h]

/-- The compact sets `K'` with `K ⋐ K'` are the elements above `K` with this property. -/
private def wayAboveIso (K : CompactSubsets X) :
    nerve (posetSubAbove (fun K' : CompactSubsets X ↦ WayBelow K.1 K'.1) K)ᵒᵖ ≅
      (nerve (WayAboveSubposet K)).op :=
  nerveOpIso _ ≪≫ SSet.opFunctor.mapIso (nerveOrderIso
    { toFun K' := ⟨K'.1, K'.2.2⟩
      invFun K' := ⟨K'.1, wayBelow_subset K'.2, K'.2⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_rel_iff' := Iff.rfl })

private theorem wayAboveIso_cocone (K : CompactSubsets X) :
    simplicialJoinBifunctor.map ((wayAboveIso K).hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ wayAboveCocone K =
      posetCocone (fun K' : CompactSubsets X ↦ WayBelow K.1 K'.1) K ≫ (nerveOpIso _).hom := by
  apply nerveOp_hom_ext_of_thin
  apply sset_hom_ext_simplicialJoin_app
  · rw [← Category.assoc, joinInl_map, Category.assoc, wayAboveCocone_inl, posetCocone_inl_assoc]
    have h := nerveMap_op_comp_nerveOpIso_hom
      (Monotone.functor (f := (Subtype.val : posetSubAbove
        (fun K' : CompactSubsets X ↦ WayBelow K.1 K'.1) K → CompactSubsets X)) fun _ _ h ↦ h)
    refine Eq.trans ?_ h.symm
    rw [wayAboveIso, Iso.trans_hom, Category.assoc, Functor.mapIso_hom, ← Functor.map_comp]
    rfl
  · rw [← Category.assoc, joinInr_map, Category.id_comp, wayAboveCocone_inr,
      posetCocone_inr_assoc, SSet.const_comp]
    exact congrArg SSet.const (nerveOpIso_hom_nerveVertex K).symm

/-- The third axiom for a `K`-sheaf at `K` says that `F(K)` is the colimit of `F` over the compact
sets `K'` with `K ⋐ K'`, expressed by `posetCocone`. -/
theorem isColimitDiagram_wayAboveCocone_iff {C : SSet.{u}} [C.Quasicategory]
    (F : (nerve (CompactSubsets X)).op ⟶ C) (K : CompactSubsets X) :
    IsColimitDiagram (wayAboveCocone K ≫ F) ↔
      IsColimitDiagram (posetCocone (fun K' : CompactSubsets X ↦ WayBelow K.1 K'.1) K ≫
        (nerveOpIso _).hom ≫ F) := by
  rw [isColimitDiagram_of_iso (wayAboveIso K), ← Category.assoc, wayAboveIso_cocone, Category.assoc]

/-- **The axioms for a `K`-sheaf** in terms of the general squares and cocones in partially ordered
sets. -/
theorem isKSheaf_iff_posetCocone [T2Space X] {C : SSet.{u}} [C.Quasicategory]
    (F : (nerve (CompactSubsets X)).op ⟶ C) :
    IsKSheaf F ↔ IsFinal C (F.app (op ⦋0⦌) (compactVertex emptyCompact)) ∧
      (∀ K K' : CompactSubsets X,
        IsPullbackSquare (posetSquare (le_unionCompact_left K K') (le_unionCompact_right K K')
          (interCompact_le_left K K') (interCompact_le_right K K') ≫ (nerveOpIso _).hom ≫ F)) ∧
      ∀ K : CompactSubsets X,
        IsColimitDiagram (posetCocone (fun K' : CompactSubsets X ↦ WayBelow K.1 K'.1) K ≫
          (nerveOpIso _).hom ≫ F) := by
  simp only [isKSheaf_iff, compactSquare_eq_posetSquare, isColimitDiagram_wayAboveCocone_iff,
    Category.assoc]

private theorem isLimitDiagram_posetDownLeftCone_iff {P : Type u} [PartialOrder P] {C : SSet.{u}}
    [C.Quasicategory] (p : P → Prop) (q : P) (F : (nerve P).op ⟶ C) :
    IsLimitDiagram (posetDownLeftCone p q ≫ F) ↔
      IsLimitDiagram (posetCone p q ≫ (nerveOpIso P).hom ≫ F) := by
  let e : nerve (posetSubBelow p q)ᵒᵖ ≅ (nerve (posetSubBelow p q)).op := nerveOpIso _
  have h : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ e.hom) ≫ posetDownLeftCone p q =
      posetCone p q ≫ (nerveOpIso P).hom := by
    apply nerveOp_hom_ext_of_thin
    apply sset_hom_ext_simplicialJoin_app
    · rw [← Category.assoc, joinInl_map, Category.id_comp, posetDownLeftCone_inl,
        posetCone_inl_assoc, SSet.const_comp]
      exact congrArg SSet.const (nerveOpIso_hom_nerveVertex q).symm
    · rw [← Category.assoc, joinInr_map, Category.assoc, posetDownLeftCone_inr,
        posetCone_inr_assoc, Iso.hom_inv_id_assoc]
      rfl
  rw [isLimitDiagram_of_iso e, ← Category.assoc, h, Category.assoc]

/-- **HTT Lemma 7.3.4.8, local form.** Let `X` be a Hausdorff space, `F` a `K`-sheaf with values in
a quasicategory, `K` a compact set and `W` a family of open sets which covers `K`. Then `F(K)` is
the limit of `F` over the compact sets `L ⊆ K` that are contained in a member of `W`. The family `W`
does not have to cover `X`. -/
theorem IsKSheaf.isLimitDiagram_posetCone_of_subset_sUnion [T2Space X] {C : SSet.{u}}
    [C.Quasicategory] {F : (nerve (CompactSubsets X)).op ⟶ C} (hF : IsKSheaf F)
    {W : Set (Set X)} (hW : ∀ U ∈ W, IsOpen U) {K : CompactSubsets X} (hK : K.1 ⊆ ⋃₀ W) :
    IsLimitDiagram (posetCone (fun L : CompactSubsets X ↦ ∃ U ∈ W, L.1 ⊆ U) K ≫
      (nerveOpIso _).hom ≫ F) := by
  rcases W.eq_empty_or_nonempty with rfl | ⟨U₀, hU₀⟩
  · -- An empty family covers only the empty set.
    obtain rfl : K = emptyCompact := Subtype.ext (Set.subset_empty_iff.1 (by simpa using hK))
    have : IsEmpty (posetSubBelow (fun L : CompactSubsets X ↦ ∃ U ∈ (∅ : Set (Set X)), L.1 ⊆ U)
        emptyCompact) := ⟨fun ⟨_, _, _, h, _⟩ ↦ h⟩
    refine (isFinal_iff_isLimitDiagram_posetCone_empty _ _ _).1 ?_
    have h := hF.1
    rwa [compactVertex, ← nerveOpIso_hom_nerveVertex] at h
  · -- Add the complement of `K` to `W`. The result covers `X`.
    have hcov : ⋃₀ insert K.1ᶜ W = Set.univ := by
      rw [Set.sUnion_insert, Set.eq_univ_iff_forall]
      exact fun x ↦ (em (x ∈ K.1)).elim (fun h ↦ .inr (hK h)) .inl
    have h := isPointwiseRightKan_of_isKSheaf (insert K.1ᶜ W)
      (Set.forall_mem_insert.2 ⟨K.2.isClosed.isOpen_compl, hW⟩) hcov F hF (compactVertex K)
    have h' := (isLimitDiagram_posetDownLeftCone_iff _ _ _).1
      ((isLimitDiagram_inducedRightCommaCone_poset_iff
        (fun L : CompactSubsets X ↦ ∃ U ∈ insert K.1ᶜ W, L.1 ⊆ U) K F).1 h)
    refine (isLimitDiagram_posetCone_comp_iff_of_embedding OrderHom.id id _
      (fun L hL ↦ ⟨?_, ?_⟩) fun L _ _ ↦ ⟨L, rfl⟩).1 h'
    · rintro ⟨U, rfl | hU, hLU⟩
      · -- A subset of `K` and of its complement is empty.
        exact ⟨U₀, hU₀, fun x hx ↦ (hLU hx (hL hx)).elim⟩
      · exact ⟨U, hU, hLU⟩
    · exact fun ⟨U, hU, hLU⟩ ↦ ⟨U, Or.inr hU, hLU⟩

end KSheafLocality

namespace CompactOrOpen

open KSheafLocality

variable {X : Type u} [TopologicalSpace X]

/-- **The axioms for a `K`-sheaf, for the restriction to compact subsets** of a presheaf `F` on the
compact and open subsets of `X`. All conditions are expressed in terms of `F`. -/
theorem isKSheaf_iK_comp_iff [T2Space X] {C : SSet.{u}} [C.Quasicategory]
    (F : nerve (CompactOrOpen X)ᵒᵖ ⟶ C) :
    IsKSheaf (iK X ≫ F) ↔
      IsFinal C (F.app (op ⦋0⦌) (posetOpVertex (fromCompact emptyCompact))) ∧
      (∀ K K' : CompactSubsets X,
        IsPullbackSquare (posetSquare (fromCompact.monotone (le_unionCompact_left K K'))
          (fromCompact.monotone (le_unionCompact_right K K'))
          (fromCompact.monotone (interCompact_le_left K K'))
          (fromCompact.monotone (interCompact_le_right K K')) ≫ F)) ∧
      ∀ K : CompactSubsets X,
        IsColimitDiagram (posetCocone
          (fun S : CompactOrOpen X ↦ IsCompact S.1 ∧ WayBelow K.1 S.1) (fromCompact K) ≫ F) := by
  have hvertex : (iK X).app (op ⦋0⦌) (compactVertex emptyCompact) =
      posetOpVertex (fromCompact emptyCompact) := by
    rw [compactVertex, ← nerveOpIso_hom_nerveVertex]
    exact (ConcreteCategory.congr_hom (congr_app nerveOpIso_hom_comp_iK (op ⦋0⦌)) _).trans
      (ComposableArrows.ext₀ rfl)
  rw [isKSheaf_iff_posetCocone]
  refine and_congr (iff_of_eq (congrArg (fun x ↦ IsFinal C (F.app (op ⦋0⦌) x)) hvertex))
    (and_congr (forall₂_congr fun K K' ↦ ?_) (forall_congr' fun K ↦ ?_))
  · rw [nerveOpIso_hom_comp_iK_assoc, ← Category.assoc, posetSquare_comp_nerveMap]
  · exact isColimitDiagram_posetCocone_iK_iff F (fun L _ ↦ (and_iff_right L.2).symm) fun _ h ↦ h.1

/-- **HTT Lemma 7.3.4.8, local form**, for a presheaf `F` on the compact and open subsets of a
Hausdorff space whose restriction to compact subsets is a `K`-sheaf: if `W` is a family of open sets
which covers a compact set `K`, then `F(K)` is the limit of `F` over the compact sets `L ⊆ K` that
are contained in a member of `W`. -/
theorem isLimitDiagram_posetCone_compact_of_subset_sUnion [T2Space X] {C : SSet.{u}}
    [C.Quasicategory] {F : nerve (CompactOrOpen X)ᵒᵖ ⟶ C} (hF : IsKSheaf (iK X ≫ F))
    {W : Set (Set X)} (hW : ∀ U ∈ W, IsOpen U) {K : CompactSubsets X} (hK : K.1 ⊆ ⋃₀ W) :
    IsLimitDiagram (posetCone
      (fun S : CompactOrOpen X ↦ IsCompact S.1 ∧ ∃ U ∈ W, S.1 ⊆ U) (fromCompact K) ≫ F) :=
  (isLimitDiagram_posetCone_iK_iff F (fun L _ ↦ (and_iff_right L.2).symm) fun _ h ↦ h.1).1
    (hF.isLimitDiagram_posetCone_of_subset_sUnion hW hK)

end CompactOrOpen

end

end HigherToposTheory
