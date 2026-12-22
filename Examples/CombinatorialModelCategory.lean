module

import HigherToposTheory.Chapter1.CombinatorialModelCategory
import HigherToposTheory.Chapter1.DiagramModelStructures
import HigherToposTheory.Chapter1.KanModelStructure
import HigherToposTheory.Chapter5.FilteredGeometricWeakEquivalences
import Mathlib.CategoryTheory.Limits.Preorder
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.Data.ENat.Lattice
import Mathlib.Order.SuccPred.Basic

/-!
# Combinatorial model categories and perfect morphism classes

The Kan–Quillen model category arises from a perfect class of weak equivalences.
The poset `ℕ ∪ {∞}` carries a combinatorial left proper model structure that does
not arise this way: all maps between finite elements are weak equivalences, but
their directed colimit `0 → ∞` is not. So stability under filtered colimits cannot
be omitted from HTT Remark A.2.6.16.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra HigherToposTheory

namespace HigherToposTheoryExamples

attribute [local instance] Cardinal.fact_isRegular_aleph0

section Kan

open scoped SSet.modelCategoryQuillen

universe u

private local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

private theorem kan_isCombinatorial : IsCombinatorialModelCategory.{u} SSet.{u} := by
  obtain ⟨_, _, _, hI, hJ⟩ := KanModelStructure.combinatorial.{u}
  exact .of_generators hI hJ

private theorem kan_filteredColimits :
    (weakEquivalences SSet.{u}).IsStableUnderFilteredColimits.{u, u} where
  isStableUnderColimitsOfShape _ _ _ := ⟨fun _ _ _ _ hX hY e he f hf ↦
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).2
      (isIso_toKanHomotopyCategory_map_of_filtered_isColimit e hX hY f hf fun j ↦
        (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 (he j))⟩

/-- The Kan–Quillen model category arises from the construction of A.2.6.15. -/
example : ArisesFromPerfectMorphismClass.{u} SSet.{u} :=
  arisesFromPerfectMorphismClass_iff.2
    ⟨kan_isCombinatorial, KanModelStructure.leftProper, kan_filteredColimits⟩

end Kan

/-- The generators provided by the predicate are the input of HTT A.2.8.2, and its output
gives the predicate for the injective model structure on small diagrams. -/
example (J : Type) [SmallCategory J] {A : Type 1} [LargeCategory A] [ModelCategory A]
    (h : IsCombinatorialModelCategory.{0} A) :
    ∃ M : ModelCategory (J ⥤ A), letI := M
      weakEquivalences (J ⥤ A) = diagramWeakEquivalences J A ∧
        IsCombinatorialModelCategory.{0} (J ⥤ A) := by
  have := h.isLocallyPresentable
  obtain ⟨I, G, _, _, -, -, hI, hG⟩ := h.exists_generators
  obtain ⟨M, K, L, _, _, -, hW, -, _, hK, hL⟩ :=
    exists_injectiveDiagramModelCategory J A I G hI hG
  exact ⟨M, hW, letI := M; .of_generators hK hL⟩

namespace ExtendedNat

private theorem finite_presentable (n : ℕ) : IsFinitelyPresentable.{0} (n : ℕ∞) := by
  refine isFinitelyPresentable_iff_preservesFilteredColimits.2 ⟨fun J _ _ ↦
    ⟨fun {D} ↦ ⟨fun {c} hc ↦ ⟨Types.FilteredColimit.isColimitOf' _ _ ?_ ?_⟩⟩⟩⟩
  · intro x
    have hx : (n : ℕ∞) ≤ c.pt := leOfHom x
    have hj : ∃ j, (n : ℕ∞) ≤ D.obj j := by
      cases n with
      | zero => exact ⟨Classical.choice IsFiltered.nonempty, zero_le⟩
      | succ m =>
        have hm : (m : ℕ∞) < c.pt := lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self m) hx
        obtain ⟨_, ⟨j, rfl⟩, hj⟩ := (lt_isLUB_iff (Preorder.isLUB_of_isColimit D hc)).1 hm
        exact ⟨j, by exact_mod_cast Order.add_one_le_of_lt hj⟩
    obtain ⟨j, hj⟩ := hj
    exact ⟨j, homOfLE hj, (Preorder.subsingleton_hom _ _).elim _ _⟩
  · intro j x y _
    exact ⟨j, 𝟙 j, (Preorder.subsingleton_hom _ _).elim _ _⟩

private noncomputable def truncation (X : ℕ∞) : ℕ ⥤ ℕ∞ :=
  Monotone.functor (f := fun k : ℕ ↦ min (k : ℕ∞) X)
    (fun _ _ h ↦ min_le_min_right X (by exact_mod_cast h))

private theorem truncation_isLUB (X : ℕ∞) : IsLUB (Set.range (truncation X).obj) X := by
  refine ⟨by rintro _ ⟨k, rfl⟩; exact min_le_right _ _, fun b hb ↦ ?_⟩
  by_contra h
  obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt (not_le.1 h))
  have h₁ : min ((m + 1 : ℕ) : ℕ∞) X ≤ m := hb ⟨m + 1, rfl⟩
  have h₂ : ((m + 1 : ℕ) : ℕ∞) ≤ X := by exact_mod_cast Order.add_one_le_of_lt (not_le.1 h)
  rw [min_eq_left h₂] at h₁
  exact absurd (by exact_mod_cast h₁ : m + 1 ≤ m) (Nat.not_succ_le_self m)

private theorem isLocallyPresentable : IsLocallyPresentable.{0} ℕ∞ := by
  let P : ObjectProperty ℕ∞ := .ofObj (fun n : ℕ ↦ (n : ℕ∞))
  have hP : P.IsCardinalFilteredGenerator (Cardinal.aleph0 : Cardinal.{0}) := by
    refine ⟨?_, fun X ↦ ⟨ℕ, inferInstance,
      (isCardinalFiltered_aleph0_iff ℕ).2 inferInstance, ⟨?_⟩⟩⟩
    · rintro _ ⟨n⟩
      exact finite_presentable n
    · refine
        { diag := truncation X
          ι := (Preorder.coconeOfUpperBound _ (truncation_isLUB X).1).ι
          isColimit := Preorder.isColimitOfIsLUB _ _ (truncation_isLUB X)
          prop_diag_obj k := ?_ }
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1
        (ne_top_of_le_ne_top (ENat.natCast_ne_top k) (min_le_left (k : ℕ∞) X))
      change P (min (k : ℕ∞) X)
      rw [← hm]
      exact ⟨m⟩
  have := hP.hasCardinalFilteredGenerator
  exact ⟨Cardinal.aleph0, inferInstance, {}⟩

/-- Weak equivalences: a map with target `∞` must have source `∞`. -/
private def weq : MorphismProperty ℕ∞ := fun a b _ ↦ b = ⊤ → a = ⊤

/-- Cofibrations: identities and maps with target `∞`. -/
private def cof : MorphismProperty ℕ∞ := fun a b _ ↦ a = b ∨ b = ⊤

private theorem weq_cof {a b : ℕ∞} {f : a ⟶ b} (hf : cof f) (hw : weq f) : a = b :=
  hf.elim id fun h ↦ (hw h).trans h.symm

/-- A retract of an arrow in a poset has the same endpoints. -/
private theorem retract_eq {a b x y : ℕ∞} {f : a ⟶ b} {g : x ⟶ y} (r : RetractArrow f g) :
    a = x ∧ b = y :=
  ⟨le_antisymm (leOfHom r.left.i) (leOfHom r.left.r),
    le_antisymm (leOfHom r.right.i) (leOfHom r.right.r)⟩

private instance : CategoryWithCofibrations ℕ∞ := ⟨cof⟩
private instance : CategoryWithWeakEquivalences ℕ∞ := ⟨weq⟩
private instance : CategoryWithFibrations ℕ∞ := ⟨⊤⟩

private instance : (weakEquivalences ℕ∞).HasTwoOutOfThreeProperty where
  comp_mem _ _ hf hg h := hf (hg h)
  of_postcomp _ g _ hfg h := hfg (top_le_iff.1 (h ▸ leOfHom g))
  of_precomp f _ _ hfg h := top_le_iff.1 (hfg h ▸ leOfHom f)

private instance : IsWeakFactorizationSystem (cofibrations ℕ∞) (trivialFibrations ℕ∞) := by
  have : (cofibrations ℕ∞).IsStableUnderRetracts := ⟨fun r h ↦ by
    obtain ⟨rfl, rfl⟩ := retract_eq r
    exact h⟩
  have : (trivialFibrations ℕ∞).IsStableUnderRetracts := ⟨fun r h ↦ by
    obtain ⟨rfl, rfl⟩ := retract_eq r
    exact ⟨trivial, h.2⟩⟩
  have : HasFactorization (cofibrations ℕ∞) (trivialFibrations ℕ∞) := ⟨fun {a b} f ↦ by
    by_cases hb : b = ⊤
    · exact ⟨⟨b, f, 𝟙 b, Category.comp_id f, .inr hb, trivial, id⟩⟩
    · exact ⟨⟨a, 𝟙 a, f, Category.id_comp f, .inl rfl, trivial, fun h ↦ (hb h).elim⟩⟩⟩
  refine .mk' _ _ fun {a b x y} i p hi hp ↦ ⟨fun {u v} _ ↦ ?_⟩
  have hbx : b ≤ x := by
    rcases hi with rfl | rfl
    · exact leOfHom u
    · exact (hp.2 (top_le_iff.1 (leOfHom v))).ge
  exact ⟨⟨⟨homOfLE hbx, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩⟩

private instance : IsWeakFactorizationSystem (trivialCofibrations ℕ∞) (fibrations ℕ∞) := by
  have : (trivialCofibrations ℕ∞).IsStableUnderRetracts := ⟨fun r h ↦ by
    obtain ⟨rfl, rfl⟩ := retract_eq r
    exact h⟩
  have : (fibrations ℕ∞).IsStableUnderRetracts := ⟨fun _ _ ↦ trivial⟩
  have : HasFactorization (trivialCofibrations ℕ∞) (fibrations ℕ∞) :=
    ⟨fun {a _} f ↦ ⟨⟨a, 𝟙 a, f, Category.id_comp f, ⟨.inl rfl, id⟩, trivial⟩⟩⟩
  refine .mk' _ _ fun {a b x y} i p hi _ ↦ ⟨fun {u v} _ ↦ ?_⟩
  have hab : a = b := weq_cof (f := i) hi.1 hi.2
  exact ⟨⟨⟨homOfLE (hab ▸ leOfHom u), Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩⟩

private noncomputable local instance : ModelCategory ℕ∞ := ModelCategory.mk' ℕ∞

private theorem isCombinatorial : IsCombinatorialModelCategory.{0} ℕ∞ := by
  have := isLocallyPresentable
  have (P : MorphismProperty ℕ∞) : IsSmall.{0} P := ⟨inferInstance⟩
  exact .of_rlp (I := cofibrations ℕ∞) (J := trivialCofibrations ℕ∞)
    (cofibrations_rlp ℕ∞) (trivialCofibrations_rlp ℕ∞)

private theorem isLeftProper : IsLeftProper ℕ∞ := by
  refine (isLeftProper_iff ℕ∞).2 fun {a b a' b'} i j j' i' sq hi hj ↦
    (weakEquivalence_iff j').2 fun hb' ↦ ?_
  rcases (cofibration_iff i).1 hi with rfl | hb
  · have h : b' = a' := le_antisymm
      (leOfHom (sq.desc j (𝟙 a') (Subsingleton.elim _ _))) (leOfHom i')
    exact (weakEquivalence_iff j).1 hj (h ▸ hb')
  · exact hb

/-- The directed colimit of the weak equivalences `0 → n` is `0 → ∞`. -/
private theorem not_filteredColimits :
    ¬ (weakEquivalences ℕ∞).IsStableUnderFilteredColimits.{0, 0} := by
  intro h
  let D := truncation ⊤
  let c := Preorder.coconeOfUpperBound D (truncation_isLUB ⊤).1
  let e : (Functor.const ℕ).obj (0 : ℕ∞) ⟶ D :=
    { app _ := homOfLE zero_le, naturality _ _ _ := Subsingleton.elim _ _ }
  have he : (weakEquivalences ℕ∞).functorCategory ℕ e := fun k hk ↦ by
    have hk' : min (k : ℕ∞) ⊤ = ⊤ := hk
    exact absurd (min_top_right (k : ℕ∞) ▸ hk') (ENat.natCast_ne_top k)
  have h0 : weakEquivalences ℕ∞ (homOfLE (zero_le : (0 : ℕ∞) ≤ ⊤)) :=
    IsStableUnderColimitsOfShape.condition _ _ _ _ (isColimitConstCocone ℕ (0 : ℕ∞))
      (Preorder.isColimitOfIsLUB D c (truncation_isLUB ⊤)) e he _
      (fun _ ↦ Subsingleton.elim _ _)
  exact absurd (h0 rfl) (ENat.zero_ne_top)

/-- A combinatorial left proper model category that does not arise from
the construction of A.2.6.15. -/
example : IsCombinatorialModelCategory.{0} ℕ∞ ∧ IsLeftProper ℕ∞ ∧
    ¬ ArisesFromPerfectMorphismClass.{0} ℕ∞ :=
  ⟨isCombinatorial, isLeftProper, fun h ↦
    not_filteredColimits (arisesFromPerfectMorphismClass_iff.1 h).2.2⟩

end ExtendedNat

end HigherToposTheoryExamples
