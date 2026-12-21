module

import HigherToposTheory.Chapter1.OrdinaryCompactness
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.Data.Set.Finite.Lattice

/-! Witnesses for HTT Definition A.1.1.1. The natural numbers are `ℵ₀`-filtered but not
`ℵ₁`-filtered as a poset. As a set they are small but not `ℵ₀`-compact: they become compact at
`ℵ₁`, and so at every larger regular cardinal. A finite set passes the source's compactness test
along every diagram of sets indexed by the natural numbers. Finite types generate all types under
small colimits, so the remark in HTT Definition A.1.1.2 (3) shows that every type is small. -/

open CategoryTheory CategoryTheory.Limits Opposite Cardinal HigherToposTheory

local instance : Fact Cardinal.aleph0.{0}.IsRegular := Cardinal.fact_isRegular_aleph0

local instance : Fact (ℵ₁ : Cardinal.{0}).IsRegular := ⟨Cardinal.isRegular_aleph_one⟩

local instance : Fact (Order.succ (ℵ₁ : Cardinal.{0})).IsRegular :=
  ⟨Cardinal.isRegular_succ (Cardinal.aleph0_lt_aleph_one.le)⟩

/-- Finite subsets of the natural numbers are bounded above. The whole set is countable and
has no upper bound. -/
private theorem nat_isPosetFiltered :
    IsPosetFiltered ℕ Cardinal.aleph0.{0} ∧ ¬IsPosetFiltered ℕ (ℵ₁ : Cardinal.{0}) := by
  constructor
  · intro S hS
    have : Finite S := (hasCardinalLT_aleph0_iff S).1 hS
    exact S.toFinite.bddAbove
  · intro h
    obtain ⟨b, hb⟩ := h Set.univ (by
      rw [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_univ, Cardinal.mk_nat]
      exact Cardinal.aleph0_lt_aleph_one)
    exact Nat.not_succ_le_self b (hb (b + 1) (Set.mem_univ _))

/-- In the category of types, the natural numbers are not `ℵ₀`-compact but are `ℵ₁`-compact. -/
private theorem nat_isPosetCompact :
    ¬IsPosetCompact ℕ Cardinal.aleph0.{0} ∧ IsPosetCompact ℕ (ℵ₁ : Cardinal.{0}) := by
  rw [isPosetCompact_iff_isCardinalPresentable, Types.isCardinalPresentable_iff,
    hasCardinalLT_aleph0_iff, isPosetCompact_iff_isCardinalPresentable,
    Types.isCardinalPresentable_iff, hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_nat]
  exact ⟨not_finite_iff_infinite.2 inferInstance, Cardinal.aleph0_lt_aleph_one⟩

/-- The natural numbers are small, and compactness passes from `ℵ₁` to its successor. -/
example : IsPosetSmall.{0} ℕ ∧ IsPosetCompact ℕ (Order.succ (ℵ₁ : Cardinal.{0})) :=
  ⟨⟨ℵ₁, inferInstance, nat_isPosetCompact.2⟩,
    nat_isPosetCompact.2.of_le (Order.le_succ ℵ₁)⟩

/-- The comparison map of the source is bijective for the finite set `Bool`, every diagram of
types indexed by the natural numbers and every colimit cocone of it. -/
example (D : ℕ ⥤ Type) (c : Cocone D) (hc : IsColimit c) :
    Function.Bijective (colimit.desc (D ⋙ uliftCoyoneda.{0}.obj (op Bool))
      ((uliftCoyoneda.{0}.obj (op Bool)).mapCocone c)) := by
  have hBool : IsPosetCompact Bool ℵ₀ := by
    rw [isPosetCompact_iff_isCardinalPresentable, Types.isCardinalPresentable_iff,
      hasCardinalLT_aleph0_iff]
    infer_instance
  exact (isPosetCompact_iff_forall_isColimit Bool ℵ₀).1 hBool ℕ nat_isPosetFiltered.1 D c hc

/-- Every type is the colimit of its finite subsets, and finite types are `ℵ₀`-compact. The
remark in condition (3) of HTT Definition A.1.1.2 then makes every type small. -/
example : ∀ X : Type, IsPosetSmall.{0} X := by
  refine (forall_isPosetSmall_iff_of_colimitGenerators (fun Y : Type ↦ Finite Y) fun X ↦
    ⟨HasCardinalLT.Set X Cardinal.aleph0.{0}, inferInstance,
      ⟨{ diag := HasCardinalLT.Set.functor X Cardinal.aleph0.{0}
         ι := (HasCardinalLT.Set.cocone X Cardinal.aleph0.{0}).ι
         isColimit := HasCardinalLT.Set.isColimitCocone X Cardinal.aleph0.{0} le_rfl
         prop_diag_obj A := (hasCardinalLT_aleph0_iff _).1 A.2 }⟩⟩).2 fun Y hY ↦ ?_
  refine ⟨Cardinal.aleph0.{0}, inferInstance, ?_⟩
  rw [isPosetCompact_iff_isCardinalPresentable, Types.isCardinalPresentable_iff,
    hasCardinalLT_aleph0_iff]
  exact hY
