/-
The forward direction of `isPosetFiltered_iff_isCardinalFiltered` adapts the cocone
construction of Mathlib's `isCardinalFiltered_preorder` from
`Mathlib/CategoryTheory/Presentable/IsCardinalFiltered.lean`, and the private lemma
`isCardinalPresentable_of_isColimit_uliftCoyoneda` adapts Mathlib's
`isCardinalPresentable_of_isColimit'` from `Mathlib/CategoryTheory/Presentable/Limits.lean`,
both at fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
Copyright (c) 2024 Joël Riou. All rights reserved.
Used under Apache 2.0, see LICENSES/Mathlib-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter1.OrdinaryPresentability
import all HigherToposTheory.Chapter1.OrdinaryPresentability
import Mathlib.CategoryTheory.Presentable.Limits

/-!
# Filtered posets, compact objects and small objects

[HTT, Definition A.1.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=806)
(April 9, 2017, printed p. 788).

The definition has three parts.

* The order condition is `IsPosetFiltered`: each subset of cardinality below `κ` has an upper
  bound. At a regular cardinal it is Mathlib's `IsCardinalFiltered` for the category of the
  preorder (`isPosetFiltered_iff_isCardinalFiltered`).
* The compactness test is `IsPosetCompact` from `OrdinaryPresentability`, contributed in
  Hub #2590 / Book #638. Its statement uses Mathlib's `IsCardinalFiltered` and the chosen colimit.
  `isPosetCompact_iff_forall_isColimit` restates it with the order condition above and an
  arbitrary colimit cocone, as in the source.
* An object is small, `IsPosetSmall`, when it is compact at some small regular cardinal. It is
  then compact at every larger regular cardinal (`IsPosetCompact.of_le`,
  `IsPosetSmall.exists_forall_isPosetCompact`), because a poset that is filtered at a larger
  cardinal is filtered at a smaller one.

The module also proves the remark in condition (3) of
[HTT, Definition A.1.1.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=806): when every
object is a small colimit of objects of a class `P`, every object is small as soon as every
object of `P` is (`forall_isPosetSmall_iff_of_colimitGenerators`).

## Set-theoretic scope

* The universe `w` of small sets carries the cardinals `κ : Cardinal.{w}` and the index posets
  `J : Type w`. The objects and morphisms of `C` live in the independent universes `u` and `v`.
  Hom sets are lifted to `Type (max w v)`, so the colimit of hom sets over `J` always exists.
* The source assumes that `C` has all small colimits. The compactness test needs no such
  hypothesis. It ranges over the diagrams that have a colimit, which under the source's
  hypothesis are all diagrams indexed by small posets.
* The order condition is stated for a preorder `J : Type u'` and a cardinal `κ : Cardinal.{w}` in
  arbitrary universes, with `HasCardinalLT` comparing the two after lifting. For `J : Type w` and
  `κ : Cardinal.{w}`, `HasCardinalLT S κ` is equivalent to `Cardinal.mk S < κ`
  (`hasCardinalLT_iff_cardinal_mk_lt`).
* The source lets `κ` be any regular cardinal, but only small `κ` matter. A regular cardinal that
  is not small, that is, at least `Cardinal.univ.{w}`, exceeds the cardinality of every small
  poset. In a small poset that is filtered at such a cardinal, the whole poset has an upper
  bound. That bound is a greatest element, so the test holds for every object. Restricting to
  `κ : Cardinal.{w}` loses only this trivial case.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u u'

namespace HigherToposTheory

/-- The order condition of HTT Definition A.1.1.1: a preorder `J` is `κ`-filtered when every
subset of cardinality less than `κ` has an upper bound in `J`. The source states it for
partially ordered sets, which are the case used by `IsPosetCompact`. -/
def IsPosetFiltered (J : Type u') [Preorder J] (κ : Cardinal.{w}) : Prop :=
  ∀ S : Set J, HasCardinalLT S κ → ∃ j : J, ∀ s ∈ S, s ≤ j

/-- At a regular cardinal, the order condition is Mathlib's `κ`-filteredness of the category of
the preorder. The forward direction follows the cocone construction of Mathlib's
`isCardinalFiltered_preorder`, without its requirement that `J` and `κ` share a universe. -/
theorem isPosetFiltered_iff_isCardinalFiltered (J : Type u') [Preorder J] (κ : Cardinal.{w})
    [Fact κ.IsRegular] : IsPosetFiltered J κ ↔ IsCardinalFiltered J κ := by
  constructor
  · intro h
    constructor
    intro A _ F hA
    obtain ⟨j, hj⟩ := h (Set.range F.obj)
      ((hasCardinalLT_of_hasCardinalLT_arrow hA).of_surjective (Set.rangeFactorization F.obj)
        Set.rangeFactorization_surjective)
    exact ⟨Cocone.mk j
      { app a := homOfLE (hj _ (Set.mem_range_self a))
        naturality _ _ _ := rfl }⟩
  · intro _ S hS
    exact ⟨IsCardinalFiltered.max (Subtype.val : S → J) hS,
      fun s hs ↦ leOfHom (IsCardinalFiltered.toMax (Subtype.val : S → J) hS ⟨s, hs⟩)⟩

variable {C : Type u} [Category.{v} C]

/-- The compactness test of HTT Definition A.1.1.1 in the form of the source. For every
`κ`-filtered poset `J`, every diagram `D` indexed by `J` and every colimit cocone `c` of `D`, the
comparison map from the colimit of the hom sets out of `X` into the values of `D` to the hom set
from `X` to the colimit point is bijective. Hom sets are lifted to `Type (max w v)`. -/
theorem isPosetCompact_iff_forall_isColimit (X : C) (κ : Cardinal.{w}) [Fact κ.IsRegular] :
    IsPosetCompact X κ ↔
      ∀ (J : Type w) [PartialOrder J], IsPosetFiltered J κ →
        ∀ (D : J ⥤ C) (c : Cocone D), IsColimit c →
          Function.Bijective (colimit.desc (D ⋙ uliftCoyoneda.{w}.obj (op X))
            ((uliftCoyoneda.{w}.obj (op X)).mapCocone c)) := by
  let H := uliftCoyoneda.{w}.obj (op X)
  constructor
  · intro h J _ hJ D c hc
    have := (isPosetFiltered_iff_isCardinalFiltered J κ).1 hJ
    have : HasColimit D := ⟨⟨c, hc⟩⟩
    have : IsIso (colimit.post D H) := (isIso_iff_bijective _).2 (h.bijective_colimit_post D)
    have hdesc : colimit.desc D c = (colimit.isoColimitCocone ⟨c, hc⟩).hom := by
      ext j
      simp
    rw [← colimit.post_desc, hdesc]
    exact (isIso_iff_bijective _).1 inferInstance
  · intro h J _ _ D _
    exact h J ((isPosetFiltered_iff_isCardinalFiltered J κ).2 inferInstance) D
      (colimit.cocone D) (colimit.isColimit D)

/-- The last sentence of HTT Definition A.1.1.1 for a single cardinal: an object that is
`κ`-compact is `τ`-compact for every regular `τ ≥ κ`. -/
theorem IsPosetCompact.of_le {X : C} {κ τ : Cardinal.{w}} [Fact κ.IsRegular]
    [Fact τ.IsRegular] (h : IsPosetCompact X κ) (hκτ : κ ≤ τ) : IsPosetCompact X τ := by
  intro J _ _ D _
  have := IsCardinalFiltered.of_le J hκτ
  exact h J D

/-- HTT Definition A.1.1.1: an object is small when it is `κ`-compact for some regular cardinal
`κ` of the universe `w` of small sets. This is a property of an object of `C`, not a size
condition on it, and it agrees with Mathlib's `IsPresentable.{w}`
(`isPosetSmall_iff_isPresentable`). -/
def IsPosetSmall (X : C) : Prop :=
  ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular), IsPosetCompact X κ

/-- The last sentence of HTT Definition A.1.1.1: a small object is compact at every regular
cardinal above some small cardinal. -/
theorem IsPosetSmall.exists_forall_isPosetCompact {X : C} (h : IsPosetSmall.{w} X) :
    ∃ κ : Cardinal.{w}, ∀ (τ : Cardinal.{w}) [Fact τ.IsRegular], κ ≤ τ → IsPosetCompact X τ := by
  obtain ⟨κ, _, hκ⟩ := h
  exact ⟨κ, fun _ _ hτ ↦ hκ.of_le hτ⟩

/-- Small objects in the sense of HTT are the presentable objects of Mathlib. -/
theorem isPosetSmall_iff_isPresentable (X : C) : IsPosetSmall.{w} X ↔ IsPresentable.{w} X := by
  constructor
  · rintro ⟨κ, _, h⟩
    exact ⟨κ, inferInstance, (isPosetCompact_iff_isCardinalPresentable X κ).1 h⟩
  · intro _
    obtain ⟨κ, _, hκ⟩ := Functor.IsAccessible.exists_cardinal.{w} (coyoneda.obj (op X))
    exact ⟨κ, inferInstance, (isPosetCompact_iff_isCardinalPresentable X κ).2 hκ⟩

/-- Condition (3) of HTT Definition A.1.1.2 says that each object is small in the sense of
Definition A.1.1.1. -/
theorem IsOrdinaryPresentable.isPosetSmall (h : IsOrdinaryPresentable.{w} C) (X : C) :
    IsPosetSmall.{w} X :=
  h.compactObjects X

/-- A small colimit of `κ`-presentable objects indexed by a category with fewer than `κ` arrows
is `κ`-presentable. Unlike Mathlib's `isCardinalPresentable_of_isColimit`, hom sets need not
be small: they are lifted to `Type (max w v)`. -/
private theorem isCardinalPresentable_of_isColimit_uliftCoyoneda {K : Type w} [SmallCategory K]
    {Y : K ⥤ C} (c : Cocone Y) (hc : IsColimit c) (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (hK : HasCardinalLT (Arrow K) κ) (hY : ∀ k, IsCardinalPresentable (Y.obj k) κ) :
    IsCardinalPresentable c.pt κ := by
  rw [isCardinalPresentable_iff_isCardinalAccessible_uliftCoyoneda_obj.{w}]
  have (k : Kᵒᵖ) : ((Y.op ⋙ uliftCoyoneda.{w}).obj k).IsCardinalAccessible κ := by
    have := hY k.unop
    dsimp
    infer_instance
  exact Functor.isCardinalAccessible_of_isLimit
    (uliftCoyoneda.{w}.mapCone c.op) (isLimitOfPreserves _ hc.op) κ (by simpa)

/-- The remark in condition (3) of HTT Definition A.1.1.2. Suppose that, as in condition (2),
each object of `C` has a colimit presentation by a small diagram with values satisfying `P`.
Then every object is small exactly when every object satisfying `P` is small. Neither the smallness of `P` nor any
colimit or hom-set hypothesis on `C` is needed. -/
theorem forall_isPosetSmall_iff_of_colimitGenerators (P : ObjectProperty C)
    (hP : ∀ X : C, ∃ (J : Type w) (_ : SmallCategory J), P.colimitsOfShape J X) :
    (∀ X : C, IsPosetSmall.{w} X) ↔ ∀ X : C, P X → IsPosetSmall.{w} X := by
  refine ⟨fun h X _ ↦ h X, fun h X ↦ ?_⟩
  obtain ⟨J, _, ⟨p⟩⟩ := hP X
  have hcompact (j : J) : ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular),
      IsCardinalPresentable (p.diag.obj j) κ := by
    obtain ⟨κ, _, hκ⟩ := h _ (p.prop_diag_obj j)
    exact ⟨κ, inferInstance, (isPosetCompact_iff_isCardinalPresentable _ κ).1 hκ⟩
  choose κ hregular hcompact using hcompact
  obtain ⟨τ, hτ, hbound⟩ := HasCardinalLT.exists_regular_cardinal_forall.{w}
    (fun i : Option J ↦ i.elim (Arrow J) (fun j ↦ (κ j).ord.ToType))
  let : Fact τ.IsRegular := ⟨hτ⟩
  refine ⟨τ, inferInstance, (isPosetCompact_iff_isCardinalPresentable X τ).2 ?_⟩
  refine isCardinalPresentable_of_isColimit_uliftCoyoneda (Cocone.mk _ p.ι) p.isColimit τ
    (hbound none) fun j ↦ ?_
  let := hregular j
  let := hcompact j
  have hj : HasCardinalLT (κ j).ord.ToType τ := hbound (some j)
  have hle : κ j ≤ τ := le_of_lt (by
    simpa only [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_toType, Cardinal.card_ord] using hj)
  exact isCardinalPresentable_of_le _ hle

end HigherToposTheory
