import FirstStage
import HigherToposTheory.Foundations.FundamentalGroupHomotopyCategory
import HigherToposTheory.Foundations.SimplicialHomotopyExactSequence
import HigherToposTheory.Foundations.SimplicialHomotopyGroupsSphereClasses
import HigherToposTheory.Chapter2.KanTruncationCharacterization
import LeanFormalizations.Quasicategories.HomotopyGroupoidCriterion
import Mathlib.Data.ZMod.Basic

/-!
# Simplicial Whitehead tower induction (Layer A)

Using the precompiled `FirstStage` lemmas (`WhiteheadHurewiczProbe`) and packaged `#4778`
(`AcyclicFiberHomology`), this file establishes the genuine simplicial Whitehead tower induction
on a simply-connected `ℤ[1/p]`-acyclic Kan complex:

1. **Unconditional homotopy-group computations** (no `hEM` premise):
   - `subsingleton_homotopyGroup_cochains`: `π_k(cochains A m, 0)` is trivial for all `m, k`.
   - `subsingleton_homotopyGroup_cocycles_of_ne`: `π_k(K(A, m), 0)` is trivial for all `k ≠ m`.
   - `cocycleHomotopyEval` / `bijective_cocycleHomotopyEval`: `π_m(K(A, m), 0) ≃ A` for `m ≥ 1`.
   - `bijective_map_classMap`: for every `(n + 1)`-reduced Kan complex `Y`,
     `EilenbergMacLaneComparison.classMap y hY` induces a bijection on `π_{n+2}`.
2. **Unconditional connected-cover properties of `whiteheadNext`** (no `hEM` premise):
   - `subsingleton_homotopyGroup_whiteheadNext_of_le`: `π_k(whiteheadNext y hY, e₀)` is trivial
     for all `k ≤ n + 2`.
   - `bijective_map_whiteheadProj_of_ge`: `whiteheadProj y hY` induces a bijection on `π_k` for
     all `k ≥ n + 3`.
   - `hasLiftingProperty_boundary_whiteheadNext`: `whiteheadNext y hY ⟶ Δ[0]` lifts against
     `(∂Δ[j]).ι` for all `j ≤ n + 3`, supplying the exact input of
     `hasSimplicialHomotopyInverse_eilenbergSubcomplex_ι`.
3. **Conditional all-degrees simplicial `p`-primary torsion theorem** (isolating only `hEM`):
   - `allDegrees_simplicial_pPowerTorsion`: from simply connectedness, `ℤ[1/p]`-acyclicity, and
     the isolated localized-EM acyclicity premise `hEM`, proves
     `∀ (m : ℕ) (γ : SimplicialHomotopyGroup X (m + 1) x₀), ∃ k : ℕ, γ ^ (p ^ k) = 1`.
4. **Unconditional concrete tests beyond the first nonvanishing degree**:
   - Two-stage connected cover on `K(ZMod 2, 2) ⊗ K(ZMod 2, 3)`: kills nontrivial `π₂` while
     preserving nontrivial `π₃` into `whiteheadNext` and its `2`-reduced `eilenbergSubcomplex 3`.
   - Non-acyclicity of `K(ℤ, 2)` with `ℤ[1/2]` coefficients (non-vacuity witness).
-/

open CategoryTheory Limits Opposite SSet Simplicial HomotopicalAlgebra
open MonoidalCategory CartesianMonoidalCategory
open HigherToposTheory HigherToposTheory.SimplicialHomotopyGroup
open HigherToposTheory.SimplicialEilenbergMacLane HigherToposTheory.EilenbergMacLaneComparison
open WhiteheadHurewiczProbe
open LeanFormalizations.Quasicategories
  (boundaryLastVertex simplicialHomotopyOfCylinder kanComplex_iff_quasicategory_and_isGroupoid
   exists_edge_of_homotopyCategory_hom)
open scoped SSet.modelCategoryQuillen

namespace WhiteheadAssembly

noncomputable section

/-! ## Section 1: Unconditional homotopy groups of `cochains`, `cocycles`, and `classMap` -/

section EilenbergMacLaneHomotopy

variable {A : Type 0} [AddCommGroup A]

/-- Every homotopy group (and `π₀`) of `cochains A m` is trivial. -/
theorem subsingleton_homotopyGroup_cochains (m k : ℕ) :
    Subsingleton (SimplicialHomotopyGroup (cochains A m) k (zeroVertex A m).1) := by
  refine ⟨fun a b ↦ ?_⟩
  suffices ∀ g : SimplicialHomotopyGroup (cochains A m) k (zeroVertex A m).1, g = 1 from
    (this a).trans (this b).symm
  intro g
  induction g using SimplicialHomotopyGroup.induction_on with | h p =>
  rw [one_def]
  rcases lt_trichotomy k m with hlt | rfl | hgt
  · congr 1
    ext : 1
    exact stdSimplex_hom_eq (subsingleton_cochains_obj hlt) _ _
  · classical
    let a0 : A := (SSet.yonedaEquiv p.map).1 (𝟙 ⦋k⦌)
    let cH : (⦋k⦌ ⟶ ⦋k + 1⦌) → A :=
      fun α ↦ if α = SimplexCategory.δ (Fin.last k).castSucc then a0 else 0
    have hcH : IsNormalized A cH := fun α hα ↦ by
      have hne : α ≠ SimplexCategory.δ (Fin.last k).castSucc := by
        rintro rfl; exact hα inferInstance
      simp [cH, hne]
    let H : (Δ[k + 1] : SSet.{0}) ⟶ cochains A k := SSet.yonedaEquiv.symm ⟨cH, hcH⟩
    have hδ_inj : ∀ i j : Fin (k + 2),
        SimplexCategory.δ i = SimplexCategory.δ j → i = j := by
      intro i j hij
      by_contra hne
      have h := congrArg (fun f : ⦋k⦌ ⟶ ⦋k + 1⦌ ↦ i ∈ Set.range f.toOrderHom) hij
      simp only [SimplexCategory.δ, SimplexCategory.mkHom, SimplexCategory.Hom.toOrderHom_mk] at h
      have h1 : i ∉ Set.range (Fin.succAbove i) := by
        rintro ⟨x, hx⟩; exact Fin.succAbove_ne i x hx
      have h2 : i ∈ Set.range (Fin.succAbove j) := by
        rw [Fin.range_succAbove]; exact hne
      exact h1 (h.mpr h2)
    have hface_const (j : Fin (k + 2)) (hj : j ≠ (Fin.last k).castSucc) :
        stdSimplex.δ j ≫ H = SSet.const (zeroVertex A k).1 := by
      apply SSet.yonedaEquiv.injective
      apply Subtype.ext; funext α
      rw [stdSimplex.yonedaEquiv_δ_comp]
      change cH (α ≫ SimplexCategory.δ j) = 0
      by_cases hα : Mono α
      · obtain rfl := SimplexCategory.eq_id_of_mono α
        rw [Category.id_comp]
        have hne : SimplexCategory.δ j ≠ SimplexCategory.δ (Fin.last k).castSucc :=
          fun h ↦ hj (hδ_inj _ _ h)
        simp [cH, hne]
      · exact hcH (α ≫ SimplexCategory.δ j) (fun hm ↦ hα (mono_of_mono α (SimplexCategory.δ j)))
    have hface_p : stdSimplex.δ (Fin.last k).castSucc ≫ H = p.map := by
      apply SSet.yonedaEquiv.injective
      apply Subtype.ext; funext α
      rw [stdSimplex.yonedaEquiv_δ_comp]
      change cH (α ≫ SimplexCategory.δ (Fin.last k).castSucc) = (SSet.yonedaEquiv p.map).1 α
      by_cases hα : Mono α
      · obtain rfl := SimplexCategory.eq_id_of_mono α
        simp [cH, a0]
      · rw [hcH _ (fun hm ↦ hα (mono_of_mono α (SimplexCategory.δ (Fin.last k).castSucc))),
          (SSet.yonedaEquiv p.map).2 α hα]
    exact mk_eq_mk_of_relStruct
      { map := H
        δ_castSucc_map := hface_p
        δ_succ_map := hface_const _ (by simp [Fin.ext_iff])
        δ_map_of_lt j hj := hface_const j (ne_of_lt hj)
        δ_map_of_gt j hj := hface_const j (ne_of_gt (lt_trans (Fin.castSucc_lt_succ) hj)) }
  · congr 1
    ext : 1
    exact eq_of_boundary_ι_comp_eq hgt p.map (SSet.const (zeroVertex A m).1) (by
      rw [p.comm, SSet.const_comp, SSet.comp_const]; rfl)

/-- For `k ≠ m`, every pointed `k`-simplex of `K(A, m)` is constant, so
`π_k(K(A, m), 0)` is trivial. -/
theorem subsingleton_homotopyGroup_cocycles_of_ne {m k : ℕ} (hkm : k ≠ m) :
    Subsingleton (SimplicialHomotopyGroup (cocycles A m : SSet.{0}) k (zeroVertex A m)) := by
  refine ⟨fun a b ↦ ?_⟩
  suffices ∀ g : SimplicialHomotopyGroup (cocycles A m : SSet.{0}) k (zeroVertex A m), g = 1 from
    (this a).trans (this b).symm
  intro g
  induction g using SimplicialHomotopyGroup.induction_on with | h p =>
  rw [one_def]
  congr 1
  ext : 1
  rcases lt_or_gt_of_ne hkm with hlt | hgt
  · exact stdSimplex_hom_eq (subsingleton_cocycles_obj hlt) _ _
  · exact eq_of_boundary_ι_comp_eq_cocycles hgt p.map (SSet.const (zeroVertex A m)) (by
      rw [p.comm, SSet.const_comp, SSet.comp_const]; rfl)

/-- Evaluate a pointed `m`-simplex of `K(A, m)` on `𝟙 ⦋m⦌`. -/
def cocyclePtSimplexEval {m : ℕ}
    (p : (cocycles A m : SSet.{0}).PtSimplex m (zeroVertex A m)) : A :=
  (SSet.yonedaEquiv p.map).1.1 (𝟙 ⦋m⦌)

/-- Construct the pointed `m`-simplex of `K(A, m)` (`m ≥ 1`) with value `a` on `𝟙 ⦋m⦌`. -/
def cocyclePtSimplexOf {m : ℕ} (hm : 1 ≤ m) (a : A) :
    (cocycles A m : SSet.{0}).PtSimplex m (zeroVertex A m) := by
  classical
  let c : (⦋m⦌ ⟶ ⦋m⦌) → A := fun α ↦ if α = 𝟙 ⦋m⦌ then a else 0
  have hcn : IsNormalized A c := fun α hα ↦ by
    have hne : α ≠ 𝟙 ⦋m⦌ := by rintro rfl; exact hα inferInstance
    simp [c, hne]
  have hcc : cobdry c = 0 := by
    funext β
    apply isNormalized_cobdry hcn β
    intro hmono
    have hle := SimplexCategory.len_le_of_mono β
    simp only at hle
    omega
  refine ⟨SSet.yonedaEquiv.symm ⟨⟨c, hcn⟩, hcc⟩, ?_⟩
  cases m with
  | zero => omega
  | succ m' =>
    refine boundary.hom_ext fun i ↦ ?_
    rw [boundary.ι_ι_assoc]
    exact stdSimplex_hom_eq (subsingleton_cocycles_obj (Nat.lt_succ_self m')) _ _

@[simp]
lemma cocyclePtSimplexEval_of {m : ℕ} (hm : 1 ≤ m) (a : A) :
    cocyclePtSimplexEval (cocyclePtSimplexOf hm a) = a := by
  simp [cocyclePtSimplexEval, cocyclePtSimplexOf]

lemma cocyclePtSimplexOf_eval {m : ℕ} (hm : 1 ≤ m)
    (p : (cocycles A m : SSet.{0}).PtSimplex m (zeroVertex A m)) :
    cocyclePtSimplexOf hm (cocyclePtSimplexEval p) = p := by
  ext : 1
  apply SSet.yonedaEquiv.injective
  apply Subtype.ext; apply Subtype.ext; funext α
  simp only [cocyclePtSimplexOf, cocyclePtSimplexEval, Equiv.apply_symm_apply]
  by_cases hα : Mono α
  · obtain rfl := SimplexCategory.eq_id_of_mono α
    simp
  · have hne : α ≠ 𝟙 ⦋m⦌ := by rintro rfl; exact hα inferInstance
    simp [hne, (SSet.yonedaEquiv p.map).1.2 α hα]

lemma cocyclePtSimplexEval_eq_of_relStruct {m : ℕ}
    {p q : (cocycles A m : SSet.{0}).PtSimplex m (zeroVertex A m)}
    (r : p.RelStruct q (Fin.last m)) :
    cocyclePtSimplexEval p = cocyclePtSimplexEval q := by
  have hcob := congrFun (SSet.yonedaEquiv r.map).2 (𝟙 ⦋m + 1⦌)
  simp only [cobdry, Category.comp_id, Pi.zero_apply] at hcob
  have hface (i : Fin (m + 2)) :
      (SSet.yonedaEquiv r.map).1.1 (SimplexCategory.δ i) =
        (SSet.yonedaEquiv (stdSimplex.δ i ≫ r.map)).1.1 (𝟙 ⦋m⦌) := by
    rw [stdSimplex.yonedaEquiv_δ_comp]
    change _ = ((cocycles A m : SSet.{0}).map (SimplexCategory.δ i).op (SSet.yonedaEquiv r.map)).1.1 (𝟙 _)
    simp [cochains_map_val]
  have hterm (i : Fin (m + 2)) (hi1 : i ≠ (Fin.last m).castSucc) (hi2 : i ≠ (Fin.last m).succ) :
      ((-1 : ℤ) ^ (i : ℕ)) • (SSet.yonedaEquiv r.map).1.1 (SimplexCategory.δ i) = 0 := by
    have hlt : i < (Fin.last m).castSucc := by
      rw [Fin.lt_def]
      have := i.isLt
      simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Fin.val_last] at hi1 hi2 ⊢
      omega
    rw [hface i, r.δ_map_of_lt i hlt]
    change ((-1 : ℤ) ^ (i : ℕ)) • (0 : A) = 0
    rw [smul_zero]
  rw [Fintype.sum_eq_add (Fin.last m).castSucc (Fin.last m).succ (by simp [Fin.ext_iff])
    (fun i ⟨hi1, hi2⟩ ↦ hterm i hi1 hi2)] at hcob
  rw [hface, r.δ_castSucc_map, hface, r.δ_succ_map] at hcob
  change ((-1 : ℤ) ^ m) • cocyclePtSimplexEval p +
      ((-1 : ℤ) ^ (m + 1)) • cocyclePtSimplexEval q = 0 at hcob
  have hsub : ((-1 : ℤ) ^ m) • (cocyclePtSimplexEval p - cocyclePtSimplexEval q) = 0 := by
    rw [smul_sub, ← hcob, pow_succ, mul_neg_one, neg_smul, sub_eq_add_neg]
  have hcancel := congrArg (fun a : A ↦ ((-1 : ℤ) ^ m) • a) hsub
  rw [smul_smul, ← pow_add, ← two_mul, pow_mul] at hcancel
  simp only [neg_one_sq, one_pow, one_smul, smul_zero, sub_eq_zero] at hcancel
  exact hcancel

/-- Evaluation `π_m(K(A, m), 0) → A`. -/
def cocycleHomotopyEval {m : ℕ} :
    SimplicialHomotopyGroup (cocycles A m : SSet.{0}) m (zeroVertex A m) → A :=
  Quot.lift cocyclePtSimplexEval (fun _ _ ⟨r⟩ ↦ cocyclePtSimplexEval_eq_of_relStruct r)

@[simp]
lemma cocycleHomotopyEval_mk {m : ℕ}
    (p : (cocycles A m : SSet.{0}).PtSimplex m (zeroVertex A m)) :
    cocycleHomotopyEval (mk p) = cocyclePtSimplexEval p := rfl

/-- For `m ≥ 1`, `cocycleHomotopyEval : π_m(K(A, m), 0) → A` is a bijection. -/
theorem bijective_cocycleHomotopyEval {m : ℕ} (hm : 1 ≤ m) :
    Function.Bijective (cocycleHomotopyEval (A := A) (m := m)) := by
  refine ⟨fun a b hab ↦ ?_, fun a ↦ ⟨mk (cocyclePtSimplexOf hm a), cocyclePtSimplexEval_of hm a⟩⟩
  induction a using SimplicialHomotopyGroup.induction_on with | h p =>
  induction b using SimplicialHomotopyGroup.induction_on with | h q =>
  rw [cocycleHomotopyEval_mk, cocycleHomotopyEval_mk] at hab
  rw [← cocyclePtSimplexOf_eval hm p, ← cocyclePtSimplexOf_eval hm q, hab]

/-- For `m + 1 ≥ 1`, `cocycleHomotopyEval` is a group homomorphism to `A` (i.e. sends `*` to `+`). -/
lemma cocycleHomotopyEval_mul {m : ℕ}
    (a b : SimplicialHomotopyGroup (cocycles A (m + 1) : SSet.{0}) (m + 1) (zeroVertex A (m + 1))) :
    cocycleHomotopyEval (a * b) = cocycleHomotopyEval a + cocycleHomotopyEval b := by
  induction a using SimplicialHomotopyGroup.induction_on with | h p =>
  induction b using SimplicialHomotopyGroup.induction_on with | h q =>
  let M := mulStruct p q (Fin.last m)
  rw [mk_mul_mk, cocycleHomotopyEval_mk, cocycleHomotopyEval_mk, cocycleHomotopyEval_mk]
  have hcob := congrFun (SSet.yonedaEquiv M.map).2 (𝟙 ⦋m + 2⦌)
  simp only [cobdry, Category.comp_id, Pi.zero_apply] at hcob
  have hface (i : Fin (m + 3)) :
      (SSet.yonedaEquiv M.map).1.1 (SimplexCategory.δ i) =
        (SSet.yonedaEquiv (stdSimplex.δ i ≫ M.map)).1.1 (𝟙 ⦋m + 1⦌) := by
    rw [stdSimplex.yonedaEquiv_δ_comp]
    change _ = ((cocycles A (m + 1) : SSet.{0}).map (SimplexCategory.δ i).op
      (SSet.yonedaEquiv M.map)).1.1 (𝟙 _)
    simp [cochains_map_val]
  let i0 : Fin (m + 3) := (Fin.last m).castSucc.castSucc
  let i1 : Fin (m + 3) := (Fin.last m).castSucc.succ
  let i2 : Fin (m + 3) := (Fin.last m).succ.succ
  have hterm (i : Fin (m + 3)) (h0 : i ≠ i0) (h1 : i ≠ i1) (h2 : i ≠ i2) :
      ((-1 : ℤ) ^ (i : ℕ)) • (SSet.yonedaEquiv M.map).1.1 (SimplexCategory.δ i) = 0 := by
    have hlt : i < i0 := by
      rw [Fin.lt_def]
      have := i.isLt
      simp only [i0, i1, i2, ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Fin.val_last] at h0 h1 h2 ⊢
      omega
    rw [hface i, M.δ_map_of_lt i hlt]
    change ((-1 : ℤ) ^ (i : ℕ)) • (0 : A) = 0
    rw [smul_zero]
  have hsum : ∑ i : Fin (m + 3),
      ((-1 : ℤ) ^ (i : ℕ)) • (SSet.yonedaEquiv M.map).1.1 (SimplexCategory.δ i) =
      ((-1 : ℤ) ^ (i0 : ℕ)) • (SSet.yonedaEquiv M.map).1.1 (SimplexCategory.δ i0) +
      ((-1 : ℤ) ^ (i1 : ℕ)) • (SSet.yonedaEquiv M.map).1.1 (SimplexCategory.δ i1) +
      ((-1 : ℤ) ^ (i2 : ℕ)) • (SSet.yonedaEquiv M.map).1.1 (SimplexCategory.δ i2) := by
    have h1 : i0 ∉ ({i1, i2} : Finset (Fin (m + 3))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, i0, i1, i2, Fin.ext_iff,
        Fin.val_castSucc, Fin.val_succ, Fin.val_last]
      omega
    have h2 : i1 ≠ i2 := by
      simp only [ne_eq, i1, i2, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Fin.val_last]
      omega
    rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1, i2} : Finset (Fin (m + 3))))]
    · rw [Finset.sum_insert h1, Finset.sum_pair h2]
      abel
    · intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      exact hterm i hi.1 hi.2.1 hi.2.2
  rw [hsum, hface i0, M.δ_castSucc_castSucc_map, hface i1, M.δ_succ_castSucc_map,
    hface i2, M.δ_succ_succ_map] at hcob
  have hval : ((-1 : ℤ) ^ m) •
      (cocyclePtSimplexEval q - cocyclePtSimplexEval (mulSimplex p q (Fin.last m)) +
        cocyclePtSimplexEval p) = 0 := by
    have hi0 : (i0 : ℕ) = m := by simp [i0]
    have hi1 : (i1 : ℕ) = m + 1 := by simp [i1]
    have hi2 : (i2 : ℕ) = m + 2 := by simp [i2]
    rw [hi0, hi1, hi2] at hcob
    change ((-1 : ℤ) ^ m) • cocyclePtSimplexEval q +
      ((-1 : ℤ) ^ (m + 1)) • cocyclePtSimplexEval (mulSimplex p q (Fin.last m)) +
      ((-1 : ℤ) ^ (m + 2)) • cocyclePtSimplexEval p = 0 at hcob
    rw [smul_add, smul_sub, ← hcob, pow_succ, mul_neg_one, neg_smul, pow_add,
      show (-1 : ℤ) ^ 2 = 1 by decide, mul_one, sub_eq_add_neg]
  have hcancel := congrArg (fun x : A ↦ ((-1 : ℤ) ^ m) • x) hval
  rw [smul_smul, ← pow_add, ← two_mul, pow_mul] at hcancel
  simp only [neg_one_sq, one_pow, one_smul, smul_zero] at hcancel
  have heq : cocyclePtSimplexEval (mulSimplex p q (Fin.last m)) =
      cocyclePtSimplexEval p + cocyclePtSimplexEval q := by
    have := eq_of_sub_eq_zero (show cocyclePtSimplexEval p + cocyclePtSimplexEval q -
        cocyclePtSimplexEval (mulSimplex p q (Fin.last m)) = 0 by
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hcancel)
    exact this.symm
  exact heq

/-- For `m ≥ 1`, `π_m(K(A, m), 0) ≃* Multiplicative A`. -/
def cocycleHomotopyMulEquiv (m : ℕ) :
    SimplicialHomotopyGroup (cocycles A (m + 1) : SSet.{0}) (m + 1) (zeroVertex A (m + 1)) ≃*
      Multiplicative A :=
  let φ : SimplicialHomotopyGroup (cocycles A (m + 1) : SSet.{0}) (m + 1)
      (zeroVertex A (m + 1)) →* Multiplicative A :=
    { toFun := fun g ↦ Multiplicative.ofAdd (cocycleHomotopyEval g)
      map_one' := by
        rw [one_def, cocycleHomotopyEval_mk]
        rfl
      map_mul' := fun a b ↦ by
        rw [cocycleHomotopyEval_mul]
        rfl }
  MulEquiv.ofBijective φ
    ((Multiplicative.ofAdd (α := A)).bijective.comp
      (bijective_cocycleHomotopyEval (A := A) (Nat.succ_pos m)))

/-- **Unconditional `classMap` isomorphism in degree `n + 2`.**
For any `(n + 1)`-reduced Kan complex `Y` with vertex `y`, the map
`EilenbergMacLaneComparison.classMap y hY : Y ⟶ K(π_{n+2}(Y, y), n + 2)` induces a bijection
on `π_{n+2}` (without any truncation hypothesis on `Y`). -/
theorem bijective_map_classMap {n : ℕ} {Y : SSet.{0}} [Y.KanComplex] (y : Y _⦋0⦌)
    (hY : ∀ d, d < n + 2 → Subsingleton (Y _⦋d⦌))
    (hpt : (classMap y hY).app (op ⦋0⦌) y =
      zeroVertex (Additive (SimplicialHomotopyGroup Y (n + 2) y)) (n + 2)) :
    Function.Bijective (SimplicialHomotopyGroup.map (n := n + 2) (x := y)
      (classMap y hY) (zeroVertex (Additive (SimplicialHomotopyGroup Y (n + 2) y)) (n + 2)) hpt) := by
  have hcomp :
      cocycleHomotopyEval ∘
        SimplicialHomotopyGroup.map (n := n + 2) (x := y) (classMap y hY) _ hpt =
      (Additive.ofMul : SimplicialHomotopyGroup Y (n + 2) y → _) := by
    funext g
    induction g using SimplicialHomotopyGroup.induction_on with | h q =>
    rw [Function.comp_apply, map_mk, cocycleHomotopyEval_mk, cocyclePtSimplexEval,
      PtSimplex.pushforward'_map, yonedaEquiv_comp, classMap_app_val]
    simp only [op_id, Y.map_id, ConcreteCategory.id_apply, classCochain, ptSimplexOf_yonedaEquiv]
  have hbijComp : Function.Bijective
      (cocycleHomotopyEval ∘
        SimplicialHomotopyGroup.map (n := n + 2) (x := y) (classMap y hY) _ hpt) := by
    rw [hcomp]
    exact Additive.ofMul.bijective
  exact (Function.Bijective.of_comp_iff' (bijective_cocycleHomotopyEval (by omega)) _).1 hbijComp

end EilenbergMacLaneHomotopy

/-! ## Section 2: Unconditional homotopy groups and connectivity of `whiteheadNext` -/

section WhiteheadConnectedCover

variable {n : ℕ} {Y : SSet.{0}} [Y.KanComplex] (y : Y _⦋0⦌)
variable (hY : ∀ d, d < n + 2 → Subsingleton (Y _⦋d⦌))

/-- The basepoint vertex of `whiteheadNext y hY` over `(y, 0)`. -/
def whiteheadBasepoint : (whiteheadNext y hY) _⦋0⦌ :=
  SSet.yonedaEquiv
    (pullback.lift (SSet.const y)
      (SSet.const (zeroVertex (Additive (SimplicialHomotopyGroup Y (n + 2) y)) (n + 1)).1)
      (stdSimplex_hom_eq (subsingleton_cocycles_obj (by omega)) _ _))

@[simp]
lemma whiteheadProj_app_basepoint :
    (whiteheadProj y hY).app (op ⦋0⦌) (whiteheadBasepoint y hY) = y := by
  have h := congrArg SSet.yonedaEquiv
    (pullback.lift_fst (f := classMap y hY)
      (g := coboundaryToCocycles (Additive (SimplicialHomotopyGroup Y (n + 2) y)) (n + 1))
      (SSet.const y)
      (SSet.const (zeroVertex (Additive (SimplicialHomotopyGroup Y (n + 2) y)) (n + 1)).1)
      (stdSimplex_hom_eq (d := 0)
        (subsingleton_cocycles_obj (A := Additive (SimplicialHomotopyGroup Y (n + 2) y))
          (Nat.zero_lt_succ _)) _ _))
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
  exact h

@[simp]
lemma whiteheadSnd_app_basepoint :
    (pullback.snd (classMap y hY)
      (coboundaryToCocycles (Additive (SimplicialHomotopyGroup Y (n + 2) y)) (n + 1))).app
      (op ⦋0⦌) (whiteheadBasepoint y hY) =
      (zeroVertex (Additive (SimplicialHomotopyGroup Y (n + 2) y)) (n + 1)).1 := by
  have h := congrArg SSet.yonedaEquiv
    (pullback.lift_snd (f := classMap y hY)
      (g := coboundaryToCocycles (Additive (SimplicialHomotopyGroup Y (n + 2) y)) (n + 1))
      (SSet.const y)
      (SSet.const (zeroVertex (Additive (SimplicialHomotopyGroup Y (n + 2) y)) (n + 1)).1)
      (stdSimplex_hom_eq (d := 0)
        (subsingleton_cocycles_obj (A := Additive (SimplicialHomotopyGroup Y (n + 2) y))
          (Nat.zero_lt_succ _)) _ _))
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
  exact h

/-- `whiteheadNext y hY` has a unique vertex. -/
instance subsingleton_whiteheadNext_obj_zero : Subsingleton ((whiteheadNext y hY) _⦋0⦌) := by
  refine ⟨fun u v ↦ ?_⟩
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · exact stdSimplex_hom_eq (hY 0 (by omega)) _ _
  · exact stdSimplex_hom_eq (subsingleton_cochains_obj (by omega)) _ _

/-- `whiteheadNext y hY` is a Kan complex. -/
instance kanComplex_whiteheadNext : (whiteheadNext y hY).KanComplex :=
  kanComplex_of_fibration (whiteheadProj y hY)

/-- The canonical isomorphism between the strict fiber of `whiteheadProj y hY` over `y` and the
strict fiber of `coboundaryToCocycles π (n + 1)` over `zeroVertex π (n + 2)`. -/
def whiteheadFiberIso :
    (fiber (whiteheadProj y hY) y : SSet.{0}) ≅
      (fiber (coboundaryToCocycles (Additive (SimplicialHomotopyGroup Y (n + 2) y)) (n + 1))
        (zeroVertex (Additive (SimplicialHomotopyGroup Y (n + 2) y)) (n + 2)) : SSet.{0}) := by
  let π := Additive (SimplicialHomotopyGroup Y (n + 2) y)
  let c := coboundaryToCocycles π (n + 1)
  let f := classMap y hY
  let z₂ := zeroVertex π (n + 2)
  have hf_const : ∀ Z : SSet.{0}, (SSet.const y : Z ⟶ Y) ≫ f = SSet.const z₂ := fun Z ↦ by
    rw [SSet.const_comp]
    congr 1
    exact (subsingleton_cocycles_obj (by omega)).elim _ _
  let toFun : (fiber (whiteheadProj y hY) y : SSet.{0}) ⟶ (fiber c z₂ : SSet.{0}) :=
    liftFiber c z₂ ((fiber (whiteheadProj y hY) y).ι ≫ pullback.snd f c) (by
      rw [Category.assoc, ← pullback.condition, ← Category.assoc, fiber_ι_comp]
      exact hf_const _)
  let invFun : (fiber c z₂ : SSet.{0}) ⟶ (fiber (whiteheadProj y hY) y : SSet.{0}) :=
    liftFiber (whiteheadProj y hY) y
      (pullback.lift (SSet.const y) (fiber c z₂).ι (by rw [hf_const, fiber_ι_comp])) (by
      rw [pullback.lift_fst])
  refine ⟨toFun, invFun, ?_, ?_⟩
  · apply (cancel_mono (fiber (whiteheadProj y hY) y).ι).1
    apply pullback.hom_ext
    · simp only [toFun, invFun, Category.id_comp, Category.assoc, fiber_ι_comp, SSet.comp_const]
    · simp only [toFun, invFun, Category.id_comp, Category.assoc, pullback.lift_snd, liftFiber_ι]
      rfl
  · apply (cancel_mono (fiber c z₂).ι).1
    simp only [toFun, invFun, Category.id_comp, Category.assoc, liftFiber_ι_assoc, liftFiber_ι]
    exact pullback.lift_snd _ _ _

lemma whiteheadFiberIso_hom_app_fiberPt :
    let π := Additive (SimplicialHomotopyGroup Y (n + 2) y)
    have hq : (whiteheadProj y hY).app (op ⦋0⦌) (whiteheadBasepoint y hY) = y :=
      whiteheadProj_app_basepoint y hY
    have hc : (coboundaryToCocycles π (n + 1)).app (op ⦋0⦌) (zeroVertex π (n + 1)).1 =
        zeroVertex π (n + 2) := (subsingleton_cocycles_obj (by omega)).elim _ _
    (whiteheadFiberIso y hY).hom.app (op ⦋0⦌) (fiberPt hq) = fiberPt hc := by
  apply Subtype.ext
  exact whiteheadSnd_app_basepoint y hY

/-- Naturality of `SimplicialHomotopyGroup.boundaryMap` along the pullback square defining
`whiteheadNext y hY`. -/
theorem boundaryMap_naturality_whitehead {k : ℕ} (g : SimplicialHomotopyGroup Y (k + 1) y) :
    let π := Additive (SimplicialHomotopyGroup Y (n + 2) y)
    let c := coboundaryToCocycles π (n + 1)
    let z₂ := zeroVertex π (n + 2)
    have hq : (whiteheadProj y hY).app (op ⦋0⦌) (whiteheadBasepoint y hY) = y :=
      whiteheadProj_app_basepoint y hY
    have hc : c.app (op ⦋0⦌) (zeroVertex π (n + 1)).1 = z₂ :=
      (subsingleton_cocycles_obj (by omega)).elim _ _
    have hf : (classMap y hY).app (op ⦋0⦌) y = z₂ :=
      (subsingleton_cocycles_obj (by omega)).elim _ _
    SimplicialHomotopyGroup.map (whiteheadFiberIso y hY).hom (fiberPt hc)
        (whiteheadFiberIso_hom_app_fiberPt y hY) (boundaryMap hq g) =
      boundaryMap hc (SimplicialHomotopyGroup.map (classMap y hY) z₂ hf g) := by
  intro π c z₂ hq hc hf
  induction g using SimplicialHomotopyGroup.induction_on with | h β =>
  obtain ⟨Φ⟩ := BoundaryLift.nonempty (p := whiteheadProj y hY) hq (e := whiteheadBasepoint y hY) β
  rw [boundaryMap_mk hq Φ, map_mk, map_mk]
  let sndMap := pullback.snd (classMap y hY) c
  let Ψ : BoundaryLift c (zeroVertex π (n + 1)).1 (β.pushforward' (classMap y hY) z₂ hf) :=
    { map := Φ.map ≫ sndMap
      comp := by
        rw [Category.assoc, ← pullback.condition, ← Category.assoc, Φ.comp]; rfl
      δ_map := fun j hj ↦ by
        rw [← Category.assoc, Φ.δ_map j hj, SSet.const_comp, whiteheadSnd_app_basepoint] }
  rw [boundaryMap_mk hc Ψ]
  congr 1

/-- The strict fiber `fiber (whiteheadProj y hY) y` has trivial `π_k` for all `k ≠ n + 1`. -/
lemma subsingleton_homotopyGroup_whiteheadFiber_of_ne {k : ℕ} (hk : k ≠ n + 1) :
    Subsingleton (SimplicialHomotopyGroup (fiber (whiteheadProj y hY) y : SSet.{0}) k
      (fiberPt (whiteheadProj_app_basepoint y hY))) := by
  let π := Additive (SimplicialHomotopyGroup Y (n + 2) y)
  let c := coboundaryToCocycles π (n + 1)
  let z₂ := zeroVertex π (n + 2)
  have hc : c.app (op ⦋0⦌) (zeroVertex π (n + 1)).1 = z₂ :=
    (subsingleton_cocycles_obj (by omega)).elim _ _
  let e1 := whiteheadFiberIso y hY
  let e2 : (fiber c z₂ : SSet.{0}) ≅ (cocycles π (n + 1) : SSet.{0}) :=
    Subcomplex.eqToIso (fiber_coboundaryToCocycles (n + 1))
  let e := e1 ≪≫ e2
  have he_pt : e.hom.app (op ⦋0⦌) (fiberPt (whiteheadProj_app_basepoint y hY)) =
      zeroVertex π (n + 1) :=
    (subsingleton_cocycles_obj (by omega)).elim _ _
  have hsub : Subsingleton (SimplicialHomotopyGroup (cocycles π (n + 1) : SSet.{0}) k
      (zeroVertex π (n + 1))) := subsingleton_homotopyGroup_cocycles_of_ne hk
  refine ⟨fun a b ↦ ?_⟩
  have hinv_pt : e.inv.app (op ⦋0⦌) (zeroVertex π (n + 1)) =
      fiberPt (whiteheadProj_app_basepoint y hY) := by
    rw [← he_pt]
    exact ConcreteCategory.congr_hom (congr_app e.hom_inv_id (op ⦋0⦌)) _
  have h1 : SimplicialHomotopyGroup.map e.hom _ he_pt a =
      SimplicialHomotopyGroup.map e.hom _ he_pt b := hsub.elim _ _
  have h2 := congrArg (SimplicialHomotopyGroup.map e.inv _ hinv_pt) h1
  rw [← map_comp, ← map_comp] at h2
  have hid : ∀ u : SimplicialHomotopyGroup (fiber (whiteheadProj y hY) y : SSet.{0}) k
      (fiberPt (whiteheadProj_app_basepoint y hY)),
      SimplicialHomotopyGroup.map (e.hom ≫ e.inv)
        (fiberPt (whiteheadProj_app_basepoint y hY)) (by simp) u = u := by
    intro u
    induction u using SimplicialHomotopyGroup.induction_on with | h p =>
    rw [map_mk]
    congr 1; ext : 1
    simp [PtSimplex.pushforward'_map]
  simpa [hid] using h2

/-- **Unconditional connectivity of `whiteheadNext y hY`:**
`π_k(whiteheadNext y hY, e₀)` is trivial for every `k ≤ n + 2`. -/
theorem subsingleton_homotopyGroup_whiteheadNext_of_le {k : ℕ} (hk : k ≤ n + 2) :
    Subsingleton (SimplicialHomotopyGroup (whiteheadNext y hY) k (whiteheadBasepoint y hY)) := by
  let π := Additive (SimplicialHomotopyGroup Y (n + 2) y)
  let c := coboundaryToCocycles π (n + 1)
  let z₂ := zeroVertex π (n + 2)
  have hq : (whiteheadProj y hY).app (op ⦋0⦌) (whiteheadBasepoint y hY) = y :=
    whiteheadProj_app_basepoint y hY
  have hc : c.app (op ⦋0⦌) (zeroVertex π (n + 1)).1 = z₂ :=
    (subsingleton_cocycles_obj (by omega)).elim _ _
  have hf : (classMap y hY).app (op ⦋0⦌) y = z₂ :=
    (subsingleton_cocycles_obj (by omega)).elim _ _
  refine ⟨fun a b ↦ ?_⟩
  suffices ∀ g : SimplicialHomotopyGroup (whiteheadNext y hY) k (whiteheadBasepoint y hY),
      g = 1 from (this a).trans (this b).symm
  intro g
  by_cases hkn2 : k = n + 2
  · subst hkn2
    have hbd_q : boundaryMap hq (SimplicialHomotopyGroup.map (whiteheadProj y hY) y hq g) = 1 :=
      (boundaryMap_eq_one_iff hq _).2 ⟨g, rfl⟩
    have hbd_c : boundaryMap hc (SimplicialHomotopyGroup.map (classMap y hY) z₂ hf
        (SimplicialHomotopyGroup.map (whiteheadProj y hY) y hq g)) = 1 := by
      rw [← boundaryMap_naturality_whitehead y hY, hbd_q, map_one]
    obtain ⟨u, hu⟩ := (boundaryMap_eq_one_iff hc _).1 hbd_c
    have hu1 : u = 1 := (subsingleton_homotopyGroup_cochains (n + 1) (n + 2)).elim _ _
    have hf_eq : SimplicialHomotopyGroup.map (classMap y hY) z₂ hf
        (SimplicialHomotopyGroup.map (whiteheadProj y hY) y hq g) =
        SimplicialHomotopyGroup.map (classMap y hY) z₂ hf 1 := by
      rw [← hu, hu1, map_one, map_one]
    have hqg1 : SimplicialHomotopyGroup.map (whiteheadProj y hY) y hq g = 1 :=
      (bijective_map_classMap y hY hf).1 hf_eq
    obtain ⟨s, rfl⟩ := (exists_map_fiber_iff' hq g).2 hqg1
    have hs1 : s = 1 := (subsingleton_homotopyGroup_whiteheadFiber_of_ne y hY (by omega)).elim _ _
    rw [hs1, map_one]
  · have hlt : k < n + 2 := by omega
    have hYsub : Subsingleton (SimplicialHomotopyGroup Y k y) := by
      refine ⟨fun u v ↦ ?_⟩
      induction u using SimplicialHomotopyGroup.induction_on with | h p =>
      induction v using SimplicialHomotopyGroup.induction_on with | h p' =>
      congr 1; ext : 1
      exact stdSimplex_hom_eq (hY k hlt) _ _
    have hqg1 : SimplicialHomotopyGroup.map (whiteheadProj y hY) y hq g = 1 := hYsub.elim _ _
    obtain ⟨s, rfl⟩ := (exists_map_fiber_iff' hq g).2 hqg1
    by_cases hkn1 : k = n + 1
    · subst hkn1
      let φ := (whiteheadFiberIso y hY).hom
      have hφ_pt : φ.app (op ⦋0⦌) (fiberPt hq) = fiberPt hc :=
        whiteheadFiberIso_hom_app_fiberPt y hY
      have hsc_triv : SimplicialHomotopyGroup.map (fiber c z₂).ι (zeroVertex π (n + 1)).1
          (fiber_ι_app_fiberPt hc) (SimplicialHomotopyGroup.map φ (fiberPt hc) hφ_pt s) = 1 :=
        (subsingleton_homotopyGroup_cochains (n + 1) (n + 1)).elim _ _
      obtain ⟨d, hd⟩ := (map_fiber_ι_eq_one_iff hc _).1 hsc_triv
      obtain ⟨dY, hdY⟩ := (bijective_map_classMap y hY hf).2 d
      have hbd_eq : SimplicialHomotopyGroup.map φ (fiberPt hc) hφ_pt (boundaryMap hq dY) =
          SimplicialHomotopyGroup.map φ (fiberPt hc) hφ_pt s := by
        rw [boundaryMap_naturality_whitehead y hY, hdY, hd]
      have hφ_inv_pt : (whiteheadFiberIso y hY).inv.app (op ⦋0⦌) (fiberPt hc) = fiberPt hq := by
        rw [← hφ_pt]
        exact ConcreteCategory.congr_hom
          (congr_app (whiteheadFiberIso y hY).hom_inv_id (op ⦋0⦌)) _
      have hs_eq : boundaryMap hq dY = s := by
        have h2 := congrArg (SimplicialHomotopyGroup.map (whiteheadFiberIso y hY).inv
          (fiberPt hq) hφ_inv_pt) hbd_eq
        rw [← map_comp, ← map_comp] at h2
        have hid : ∀ u : SimplicialHomotopyGroup (fiber (whiteheadProj y hY) y : SSet.{0})
            (n + 1) (fiberPt hq),
            SimplicialHomotopyGroup.map (φ ≫ (whiteheadFiberIso y hY).inv)
              (fiberPt hq) (by simp [hφ_pt, hφ_inv_pt]) u = u := by
          intro u
          induction u using SimplicialHomotopyGroup.induction_on with | h p =>
          rw [map_mk]; congr 1; ext : 1; simp [φ, PtSimplex.pushforward'_map]
        simpa [hid] using h2
      exact (map_fiber_ι_eq_one_iff hq s).2 ⟨dY, hs_eq⟩
    · have hs1 : s = 1 := (subsingleton_homotopyGroup_whiteheadFiber_of_ne y hY hkn1).elim _ _
      rw [hs1, SimplicialHomotopyGroup.map_one]

/-- **Unconditional isomorphism above degree `n + 2`:**
`whiteheadProj y hY : whiteheadNext y hY ⟶ Y` induces a bijection (hence group isomorphism) on
`π_k` for all `k ≥ n + 3`. -/
theorem bijective_map_whiteheadProj_of_ge {k : ℕ} (hk : n + 3 ≤ k) :
    Function.Bijective (SimplicialHomotopyGroup.map (n := k) (x := whiteheadBasepoint y hY)
      (whiteheadProj y hY) y (whiteheadProj_app_basepoint y hY)) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hq : (whiteheadProj y hY).app (op ⦋0⦌) (whiteheadBasepoint y hY) = y :=
    whiteheadProj_app_basepoint y hY
  refine ⟨?_, ?_⟩
  · refine (injective_iff_map_eq_one (mapMonoidHom (n := m) (whiteheadProj y hY) y hq)).2 fun g hg ↦ ?_
    obtain ⟨s, rfl⟩ := (exists_map_fiber_iff' hq g).2 hg
    have hs1 : s = 1 := (subsingleton_homotopyGroup_whiteheadFiber_of_ne y hY (by omega)).elim _ _
    rw [hs1, map_one]
  · intro g
    have hbd1 : boundaryMap hq g = 1 :=
      (subsingleton_homotopyGroup_whiteheadFiber_of_ne y hY (by omega)).elim _ _
    exact (boundaryMap_eq_one_iff hq g).1 hbd1

/-- **General boundary-lifting criterion from trivial simplicial homotopy groups.**
If `K` is a Kan complex with vertex `x₀` such that `π_k(K, v)` is trivial for every vertex `v`
and every `k < m`, then `K ⟶ Δ[0]` lifts against `(∂Δ[j]).ι` for all `j ≤ m`. -/
theorem hasLiftingProperty_boundary_of_subsingleton_homotopyGroups
    {K : SSet.{0}} [K.KanComplex] (x₀ : K _⦋0⦌) {m : ℕ}
    (hπ : ∀ (v : K _⦋0⦌) (k : ℕ), k < m → Subsingleton (SimplicialHomotopyGroup K k v))
    {j : ℕ} (hj : j ≤ m) :
    HasLiftingProperty (SSet.boundary.{0} j).ι (stdSimplex.isTerminalObj₀.from K) := by
  refine ⟨fun {a b} _ ↦ ?_⟩
  cases j with
  | zero =>
    have hi : IsInitial ((∂Δ[0] : (Δ[0] : SSet.{0}).Subcomplex) : SSet.{0}) :=
      SSet.boundary_zero.{0} ▸ SSet.Subcomplex.isInitialBot
    exact CommSq.HasLift.mk' ⟨SSet.const x₀, hi.hom_ext _ _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  | succ k =>
    let v := a.app (op ⦋0⦌) (boundaryLastVertex k)
    let F : (g : (∂Δ[k + 1] : SSet.{0}) ⟶ K) →
        g.app (op ⦋0⦌) (boundaryLastVertex k) = v → _ := fun g _ ↦ simplicialMapClass g
    let L := sphereClassLift (X := K) (n := k) (x := v) F (fun g g' _ _ H h₀ h₁ _ ↦
      (simplicialMapClass_eq_iff_homotopy g g').2 ⟨simplicialHomotopyOfCylinder H h₀ h₁⟩)
    have h : sphereClass a (x := v) rfl = sphereClass (SSet.const v) (by simp) :=
      (hπ v k (by omega)).elim _ _
    have hc : simplicialMapClass a = simplicialMapClass (SSet.const v) := by
      simpa only [L, sphereClassLift_sphereClass, F] using congrArg L h
    obtain ⟨l, hl⟩ := (exists_simplex_extension_iff_simplicialMapClass_eq_const a).2 ⟨v, hc⟩
    exact CommSq.HasLift.mk' ⟨l, hl, stdSimplex.isTerminalObj₀.hom_ext _ _⟩

/-- `whiteheadNext y hY ⟶ Δ[0]` lifts against `(∂Δ[j]).ι` for all `j ≤ n + 3`. -/
theorem hasLiftingProperty_boundary_whiteheadNext {j : ℕ} (hj : j ≤ n + 3) :
    HasLiftingProperty (SSet.boundary.{0} j).ι
      (stdSimplex.isTerminalObj₀.from (whiteheadNext y hY)) := by
  refine hasLiftingProperty_boundary_of_subsingleton_homotopyGroups (whiteheadBasepoint y hY)
    (fun v k hk ↦ ?_) hj
  have hv : v = whiteheadBasepoint y hY := Subsingleton.elim _ _
  subst hv
  exact subsingleton_homotopyGroup_whiteheadNext_of_le y hY (by omega)

end WhiteheadConnectedCover

/-! ## Section 2b: Simply connectedness implies boundary lifting for `j ≤ 2` -/

section SimplyConnectedBase

private lemma nonempty_homotopyCategory_hom_of_piZero_eq {K : SSet.{0}} [K.KanComplex]
    {a b : K _⦋0⦌} (h : π₀.mk a = π₀.mk b) :
    Nonempty (SSet.HomotopyCategory.mk a ⟶ SSet.HomotopyCategory.mk b) := by
  let : IsGroupoid K.HomotopyCategory :=
    ((kanComplex_iff_quasicategory_and_isGroupoid K).1 inferInstance).2
  have chain := (π₀.mk_eq_mk_iff a b).1 h
  clear h
  induction chain with
  | rel _ _ e => exact ⟨SSet.HomotopyCategory.homMk e.some⟩
  | refl => exact ⟨𝟙 _⟩
  | symm _ _ _ ih => exact ⟨inv ih.some⟩
  | trans _ _ _ _ _ ih₁ ih₂ => exact ⟨ih₁.some ≫ ih₂.some⟩

/-- In a connected Kan complex (`Subsingleton (π₀ K)`), `π_0(K, v)` is trivial at every vertex. -/
lemma subsingleton_homotopyGroup_zero_of_subsingleton_piZero
    {K : SSet.{0}} [K.KanComplex] [Subsingleton (π₀ K)] (v : K _⦋0⦌) :
    Subsingleton (SimplicialHomotopyGroup K 0 v) := by
  refine ⟨fun a b ↦ ?_⟩
  suffices ∀ g : SimplicialHomotopyGroup K 0 v, g = 1 from (this a).trans (this b).symm
  intro g
  induction g using SimplicialHomotopyGroup.induction_on with | h p =>
  let w : K _⦋0⦌ := SSet.yonedaEquiv p.map
  have hpw : p.map = SSet.const w := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hpath := nonempty_homotopyCategory_hom_of_piZero_eq (K := K) (a := w) (b := v)
    (Subsingleton.elim _ _)
  obtain ⟨e, _⟩ := exists_edge_of_homotopyCategory_hom hpath.some
  rw [one_def]
  symm
  refine mk_eq_mk_of_relStruct ((nonempty_relStruct₀_iff .const p).2 ?_).some
  refine ⟨SSet.yonedaEquiv.symm e.edge, fun t ↦ ?_⟩
  fin_cases t
  · change stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge = SSet.const v
    exact e.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero v)
  · change stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge = p.map
    rw [hpw]
    exact e.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero w)

/-- In a connected Kan complex, if `π₁(K, x₀)` is trivial then `π₁(K, v)` is trivial at every
vertex `v` (via `FundamentalGroupHomotopyCategory.bijective_loopHom` and the groupoid structure
of `K.HomotopyCategory`). -/
lemma subsingleton_homotopyGroup_one_of_subsingleton_base
    {K : SSet.{0}} [K.KanComplex] [Subsingleton (π₀ K)] (x₀ : K _⦋0⦌)
    [Subsingleton (SimplicialHomotopyGroup K 1 x₀)] (v : K _⦋0⦌) :
    Subsingleton (SimplicialHomotopyGroup K 1 v) := by
  let : IsGroupoid K.HomotopyCategory :=
    ((kanComplex_iff_quasicategory_and_isGroupoid K).1 inferInstance).2
  obtain ⟨φ⟩ := nonempty_homotopyCategory_hom_of_piZero_eq (K := K) (a := x₀) (b := v)
    (Subsingleton.elim _ _)
  have hEnd0 : Subsingleton (SSet.HomotopyCategory.mk x₀ ⟶ SSet.HomotopyCategory.mk x₀) := by
    refine ⟨fun u w ↦ ?_⟩
    obtain ⟨a, rfl⟩ := (bijective_loopHom (x := x₀)).2 u
    obtain ⟨b, rfl⟩ := (bijective_loopHom (x := x₀)).2 w
    exact congrArg loopHom (Subsingleton.elim a b)
  refine ⟨fun a b ↦ (bijective_loopHom (x := v)).1 ?_⟩
  have hconj : φ ≫ loopHom a ≫ inv φ = φ ≫ loopHom b ≫ inv φ := hEnd0.elim _ _
  have h1 := (cancel_epi φ).1 hconj
  exact (cancel_mono (inv φ)).1 h1

/-- A simply-connected Kan complex (`Subsingleton (π₀ K)` and `Subsingleton (π₁(K, x₀))`) lifts
against `(∂Δ[j]).ι` for all `j ≤ 2`. -/
theorem hasLiftingProperty_boundary_of_simplyConnected
    {K : SSet.{0}} [K.KanComplex] (x₀ : K _⦋0⦌) [Subsingleton (π₀ K)]
    [Subsingleton (SimplicialHomotopyGroup K 1 x₀)] {j : ℕ} (hj : j ≤ 2) :
    HasLiftingProperty (SSet.boundary.{0} j).ι (stdSimplex.isTerminalObj₀.from K) := by
  refine hasLiftingProperty_boundary_of_subsingleton_homotopyGroups x₀ (fun v k hk ↦ ?_) hj
  match k with
  | 0 => exact subsingleton_homotopyGroup_zero_of_subsingleton_piZero v
  | 1 => exact subsingleton_homotopyGroup_one_of_subsingleton_base x₀ v
  | k + 2 => omega

end SimplyConnectedBase

/-! ## Section 3: Full simplicial Whitehead tower induction (isolating only `hEM`) -/

section WhiteheadTowerInduction

/-- The `n`-th stage of the simplicial Whitehead tower of a simply-connected `ℤ[1/p]`-acyclic
Kan complex `(X, x₀)`: an `(n + 1)`-reduced, `ℤ[1/p]`-acyclic Kan complex `obj` mapping to `X`
by a pointed map `hom` that is bijective on `π_k` for all `k ≥ n + 2`. -/
structure WhiteheadStage (p n : ℕ) (X : SSet.{0}) [X.KanComplex] (x₀ : X _⦋0⦌) where
  obj : SSet.{0}
  kan : obj.KanComplex
  pt : obj _⦋0⦌
  reduced : ∀ d, d < n + 2 → Subsingleton (obj _⦋d⦌)
  acyclic : QuasiIso (SSet.chainComplexMap (stdSimplex.isTerminalObj₀.from obj) (coeffMod p))
  hom : obj ⟶ X
  hom_pt : hom.app (op ⦋0⦌) pt = x₀
  isoAbove : ∀ k, n + 2 ≤ k →
    Function.Bijective (SimplicialHomotopyGroup.map (n := k) (x := pt) hom x₀ hom_pt)

/-- **Base stage `n = 0` (unconditional on `hEM`):**
The `1`-reduced Eilenberg subcomplex `eilenbergSubcomplex 2 X x₀` of a simply-connected
`ℤ[1/p]`-acyclic Kan complex `(X, x₀)`. -/
def whiteheadStageZero {p : ℕ} {X : SSet.{0}} [X.KanComplex] (x₀ : X _⦋0⦌)
    (hLift : ∀ j : ℕ, j ≤ 2 →
      HasLiftingProperty (SSet.boundary.{0} j).ι (stdSimplex.isTerminalObj₀.from X))
    [QuasiIso (SSet.chainComplexMap (stdSimplex.isTerminalObj₀.from X) (coeffMod p))] :
    WhiteheadStage p 0 X x₀ := by
  let E := eilenbergSubcomplex 2 X x₀
  let e₀ := eilenbergBasepoint 2 X x₀
  have hInv : LeanFormalizations.Quasicategories.HasSimplicialHomotopyInverse E.ι :=
    hasSimplicialHomotopyInverse_eilenbergSubcomplex_ι (by omega) x₀ hLift
  have hQIE : QuasiIso (SSet.chainComplexMap E.ι (coeffMod p)) :=
    quasiIso_chainComplexMap_of_hasSimplicialHomotopyInverse (coeffMod p) hInv
  have hComp : E.ι ≫ stdSimplex.isTerminalObj₀.from X =
      stdSimplex.isTerminalObj₀.from (E : SSet.{0}) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have hAcy : QuasiIso (SSet.chainComplexMap (stdSimplex.isTerminalObj₀.from (E : SSet.{0}))
      (coeffMod p)) := by
    rw [← hComp]
    change QuasiIso (((SSet.chainComplexFunctor _).obj (coeffMod p)).map
      (E.ι ≫ stdSimplex.isTerminalObj₀.from X))
    rw [Functor.map_comp]
    exact quasiIso_comp (SSet.chainComplexMap E.ι (coeffMod p))
      (SSet.chainComplexMap (stdSimplex.isTerminalObj₀.from X) (coeffMod p))
  refine
    { obj := (E : SSet.{0})
      kan := inferInstance
      pt := e₀
      reduced := fun _ hd ↦ subsingleton_eilenbergSubcomplex_obj 2 X x₀ hd
      acyclic := hAcy
      hom := E.ι
      hom_pt := rfl
      isoAbove := fun k hk ↦ ?_ }
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact SimplicialHomotopyGroup.map_bijective_of_hasSimplicialHomotopyInverse (x := e₀) hInv x₀ rfl

/-- The isolated external localized Eilenberg–MacLane acyclicity assumption:
for every elementwise `p`-primary abelian group `A : Type 0` and every degree `m + 1 ≥ 1`,
`K(A, m + 1) ⟶ Δ[0]` induces a quasi-isomorphism on `SSet.chainComplexMap _ (coeffMod p)`. -/
abbrev LocalizedEMAcyclicity (p : ℕ) : Prop :=
  ∀ (A : Type 0) [AddCommGroup A],
    (∀ a : A, ∃ k : ℕ, (p ^ k) • a = 0) →
    ∀ m : ℕ,
      QuasiIso (SSet.chainComplexMap
        (stdSimplex.isTerminalObj₀.from (cocycles A (m + 1) : SSet.{0}))
        (coeffMod p))

/-- **Inductive Whitehead-tower step `n → n + 1`:**
Given stage `n` and the isolated `LocalizedEMAcyclicity p` premise, constructs stage `n + 1`
as `eilenbergSubcomplex (n + 3) (whiteheadNext S.pt S.reduced) e₀`, using:
- `FirstStage.quasiIso_whiteheadNext_of_localizedEM` (Hurewicz torsion + `hEM` + `#4778`),
- unconditional connectivity and `π_k` isomorphism of `whiteheadNext` (Section 2),
- `hasSimplicialHomotopyInverse_eilenbergSubcomplex_ι` and `#4778`. -/
def whiteheadStageSucc {p n : ℕ} {X : SSet.{0}} [X.KanComplex] {x₀ : X _⦋0⦌}
    (hEM : LocalizedEMAcyclicity p) (S : WhiteheadStage p n X x₀) :
    WhiteheadStage p (n + 1) X x₀ := by
  letI : S.obj.KanComplex := S.kan
  letI : QuasiIso (SSet.chainComplexMap (stdSimplex.isTerminalObj₀.from S.obj) (coeffMod p)) :=
    S.acyclic
  let W := whiteheadNext S.pt S.reduced
  let q := whiteheadProj S.pt S.reduced
  let w₀ := whiteheadBasepoint S.pt S.reduced
  have hW_acy : QuasiIso (SSet.chainComplexMap (stdSimplex.isTerminalObj₀.from W) (coeffMod p)) :=
    quasiIso_whiteheadNext_of_localizedEM S.pt S.reduced (fun hTor ↦ hEM
      (Additive (SimplicialHomotopyGroup S.obj (n + 2) S.pt))
      (fun a ↦ by
        obtain ⟨k, hk⟩ := hTor (Additive.toMul a)
        refine ⟨k, ?_⟩
        have h1 : Additive.ofMul ((Additive.toMul a) ^ (p ^ k)) = 0 := by
          rw [hk, ofMul_one]
        simpa [ofMul_pow] using h1) n)
  let E := eilenbergSubcomplex (n + 3) W w₀
  let e₀ := eilenbergBasepoint (n + 3) W w₀
  have hInv : LeanFormalizations.Quasicategories.HasSimplicialHomotopyInverse E.ι :=
    hasSimplicialHomotopyInverse_eilenbergSubcomplex_ι (by omega) w₀
      (fun _ hj ↦ hasLiftingProperty_boundary_whiteheadNext S.pt S.reduced hj)
  have hQIE : QuasiIso (SSet.chainComplexMap E.ι (coeffMod p)) :=
    quasiIso_chainComplexMap_of_hasSimplicialHomotopyInverse (coeffMod p) hInv
  have hComp : E.ι ≫ stdSimplex.isTerminalObj₀.from W =
      stdSimplex.isTerminalObj₀.from (E : SSet.{0}) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have hE_acy : QuasiIso (SSet.chainComplexMap (stdSimplex.isTerminalObj₀.from (E : SSet.{0}))
      (coeffMod p)) := by
    rw [← hComp]
    change QuasiIso (((SSet.chainComplexFunctor _).obj (coeffMod p)).map
      (E.ι ≫ stdSimplex.isTerminalObj₀.from W))
    rw [Functor.map_comp]
    exact quasiIso_comp (SSet.chainComplexMap E.ι (coeffMod p))
      (SSet.chainComplexMap (stdSimplex.isTerminalObj₀.from W) (coeffMod p))
  have hhom_pt : (E.ι ≫ q ≫ S.hom).app (op ⦋0⦌) e₀ = x₀ := by
    change S.hom.app (op ⦋0⦌) (q.app (op ⦋0⦌) (E.ι.app (op ⦋0⦌) e₀)) = x₀
    change S.hom.app (op ⦋0⦌) (q.app (op ⦋0⦌) w₀) = x₀
    rw [whiteheadProj_app_basepoint, S.hom_pt]
  refine
    { obj := (E : SSet.{0})
      kan := inferInstance
      pt := e₀
      reduced := fun _ hd ↦ subsingleton_eilenbergSubcomplex_obj (n + 3) W w₀ hd
      acyclic := hE_acy
      hom := E.ι ≫ q ≫ S.hom
      hom_pt := hhom_pt
      isoAbove := fun k hk ↦ ?_ }
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have h1 : Function.Bijective (SimplicialHomotopyGroup.map (n := m + 1) (x := e₀) E.ι w₀ rfl) :=
    SimplicialHomotopyGroup.map_bijective_of_hasSimplicialHomotopyInverse (x := e₀) hInv w₀ rfl
  have h2 : Function.Bijective (SimplicialHomotopyGroup.map (n := m + 1) (x := w₀)
      q S.pt (whiteheadProj_app_basepoint S.pt S.reduced)) :=
    bijective_map_whiteheadProj_of_ge S.pt S.reduced (by omega)
  have h3 : Function.Bijective (SimplicialHomotopyGroup.map (n := m + 1) (x := S.pt)
      S.hom x₀ S.hom_pt) :=
    S.isoAbove (m + 1) (by omega)
  have hcomp_eq :
      SimplicialHomotopyGroup.map (n := m + 1) (x := e₀) (E.ι ≫ q ≫ S.hom) x₀ hhom_pt =
      SimplicialHomotopyGroup.map (n := m + 1) (x := S.pt) S.hom x₀ S.hom_pt ∘
        (SimplicialHomotopyGroup.map (n := m + 1) (x := w₀) q S.pt
          (whiteheadProj_app_basepoint S.pt S.reduced) ∘
        SimplicialHomotopyGroup.map (n := m + 1) (x := e₀) E.ι w₀ rfl) := by
    funext a
    simp only [Function.comp_apply]
    rw [map_comp (f := E.ι) (g := q ≫ S.hom) (y := w₀) (z := x₀) rfl
      (by change S.hom.app (op ⦋0⦌) (q.app (op ⦋0⦌) w₀) = x₀
          rw [whiteheadProj_app_basepoint, S.hom_pt]),
      map_comp (f := q) (g := S.hom) (y := S.pt) (z := x₀)
        (whiteheadProj_app_basepoint S.pt S.reduced) S.hom_pt]
  rw [hcomp_eq]
  exact h3.comp (h2.comp h1)

/-- The full simplicial Whitehead tower indexed by `n : ℕ`. -/
def whiteheadStage {p : ℕ} {X : SSet.{0}} [X.KanComplex] (x₀ : X _⦋0⦌)
    (hLift : ∀ j : ℕ, j ≤ 2 →
      HasLiftingProperty (SSet.boundary.{0} j).ι (stdSimplex.isTerminalObj₀.from X))
    [QuasiIso (SSet.chainComplexMap (stdSimplex.isTerminalObj₀.from X) (coeffMod p))]
    (hEM : LocalizedEMAcyclicity p) (n : ℕ) : WhiteheadStage p n X x₀ :=
  match n with
  | 0 => whiteheadStageZero x₀ hLift
  | n + 1 => whiteheadStageSucc hEM (whiteheadStage x₀ hLift hEM n)

/-- **All-degrees simplicial `p`-primary torsion (degrees `n + 2 ≥ 2`) from boundary lifting
for `j ≤ 2`, `ℤ[1/p]`-acyclicity, and the isolated `LocalizedEMAcyclicity p` premise.** -/
theorem allDegrees_simplicial_pPowerTorsion_ge_two
    {p : ℕ} {X : SSet.{0}} [X.KanComplex] (x₀ : X _⦋0⦌)
    (hLift : ∀ j : ℕ, j ≤ 2 →
      HasLiftingProperty (SSet.boundary.{0} j).ι (stdSimplex.isTerminalObj₀.from X))
    [QuasiIso (SSet.chainComplexMap (stdSimplex.isTerminalObj₀.from X) (coeffMod p))]
    (hEM : LocalizedEMAcyclicity p) (n : ℕ) :
    ∀ γ : SimplicialHomotopyGroup X (n + 2) x₀, ∃ k : ℕ, γ ^ (p ^ k) = 1 := by
  let S := whiteheadStage (p := p) x₀ hLift hEM n
  let : S.obj.KanComplex := S.kan
  let : QuasiIso (SSet.chainComplexMap (stdSimplex.isTerminalObj₀.from S.obj) (coeffMod p)) :=
    S.acyclic
  have hTorS := firstNonvanishing_pPowerTorsion_of_quasiIso_chainComplexMap p S.pt S.reduced
  have hBij := S.isoAbove (n + 2) le_rfl
  intro γ
  obtain ⟨α, rfl⟩ := hBij.surjective γ
  obtain ⟨k, hk⟩ := hTorS α
  refine ⟨k, ?_⟩
  change (SimplicialHomotopyGroup.mapMonoidHom (n := n + 1) S.hom x₀ S.hom_pt α) ^ (p ^ k) = 1
  rw [← map_pow, hk]
  exact _root_.map_one _

/-- **Main Layer A Theorem — All-degrees simplicial `p`-primary torsion on a simply-connected
`ℤ[1/p]`-acyclic Kan complex.**
From simply connectedness (`Subsingleton (π₀ X)` and `Subsingleton (π₁(X, x₀))`), localized
augmentation (`QuasiIso (SSet.chainComplexMap (stdSimplex.isTerminalObj₀.from X) (coeffMod p))`),
and the isolated external localized-EM acyclicity premise `hEM`, every element of
`SimplicialHomotopyGroup X (m + 1) x₀` for every `m : ℕ` (`π₁, π₂, π₃, …`) has `p`-power order. -/
theorem allDegrees_simplicial_pPowerTorsion
    {p : ℕ} {X : SSet.{0}} [X.KanComplex] (x₀ : X _⦋0⦌)
    [Subsingleton (π₀ X)] [Subsingleton (SimplicialHomotopyGroup X 1 x₀)]
    [QuasiIso (SSet.chainComplexMap (stdSimplex.isTerminalObj₀.from X) (coeffMod p))]
    (hEM : LocalizedEMAcyclicity p) (m : ℕ) :
    ∀ γ : SimplicialHomotopyGroup X (m + 1) x₀, ∃ k : ℕ, γ ^ (p ^ k) = 1 := by
  cases m with
  | zero =>
    intro γ
    refine ⟨0, ?_⟩
    rw [pow_zero, pow_one]
    exact Subsingleton.elim γ 1
  | succ n =>
    exact allDegrees_simplicial_pPowerTorsion_ge_two x₀
      (fun _ hj ↦ hasLiftingProperty_boundary_of_simplyConnected x₀ hj) hEM n

end WhiteheadTowerInduction

/-! ## Section 4: Unconditional concrete tests beyond the first nonvanishing degree -/

section ConcreteTests

/-- Product of two Kan complexes is a Kan complex. -/
private instance kanComplex_tensor (A B : SSet.{0}) [A.KanComplex] [B.KanComplex] :
    (A ⊗ B).KanComplex := by
  rw [SSet.KanComplex.iff]
  intro m i f hf
  have hA : horn.IsCompatible (fun j hj ↦ f j hj ≫ fst A B) := by
    rcases m with _ | m
    · trivial
    · rw [horn.isCompatible_iff] at hf ⊢
      intro j k hj hk hjk
      rw [← Category.assoc, ← Category.assoc, hf j k hj hk hjk]
  have hB : horn.IsCompatible (fun j hj ↦ f j hj ≫ snd A B) := by
    rcases m with _ | m
    · trivial
    · rw [horn.isCompatible_iff] at hf ⊢
      intro j k hj hk hjk
      rw [← Category.assoc, ← Category.assoc, hf j k hj hk hjk]
  refine ⟨lift hA.liftOfKanComplex hB.liftOfKanComplex, fun j hj ↦ ?_⟩
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, hA.δ_liftOfKanComplex j hj]
  · rw [Category.assoc, lift_snd, hB.δ_liftOfKanComplex j hj]

/-- Product of `K(ZMod 2, 2)` and `K(ZMod 2, 3)`: a `1`-reduced Kan complex with nontrivial
homotopy groups in BOTH degree `2` and degree `3`. -/
abbrev testProduct : SSet.{0} :=
  (cocycles (ZMod 2) 2 : SSet.{0}) ⊗ (cocycles (ZMod 2) 3 : SSet.{0})

abbrev testProductBase : testProduct _⦋0⦌ :=
  (zeroVertex (ZMod 2) 2, zeroVertex (ZMod 2) 3)

lemma testProduct_reduced : ∀ d, d < 2 → Subsingleton (testProduct _⦋d⦌) := by
  intro d hd
  have h1 : Subsingleton ((cocycles (ZMod 2) 2 : SSet.{0}) _⦋d⦌) :=
    subsingleton_cocycles_obj hd
  have h2 : Subsingleton ((cocycles (ZMod 2) 3 : SSet.{0}) _⦋d⦌) :=
    subsingleton_cocycles_obj (by omega)
  change Subsingleton (((cocycles (ZMod 2) 2 : SSet.{0}) _⦋d⦌) ×
    ((cocycles (ZMod 2) 3 : SSet.{0}) _⦋d⦌))
  exact instSubsingletonProd

/-- `testProduct` has a nontrivial element in `π₂` (its first nonvanishing degree). -/
theorem testProduct_pi2_nontrivial :
    ∃ γ : SimplicialHomotopyGroup testProduct 2 testProductBase, γ ≠ 1 := by
  let p2 : (cocycles (ZMod 2) 2 : SSet.{0}).PtSimplex 2 (zeroVertex (ZMod 2) 2) :=
    cocyclePtSimplexOf (by omega) (1 : ZMod 2)
  let p : testProduct.PtSimplex 2 testProductBase :=
    { map := lift p2.map (SSet.const (zeroVertex (ZMod 2) 3))
      comm := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, lift_fst, p2.comm, SSet.const_comp]; rfl
        · rw [Category.assoc, lift_snd, SSet.comp_const]; rfl }
  have hfst_pt : (fst (cocycles (ZMod 2) 2 : SSet.{0}) (cocycles (ZMod 2) 3 : SSet.{0})).app
      (op ⦋0⦌) testProductBase = zeroVertex (ZMod 2) 2 :=
    (subsingleton_cocycles_obj (by omega)).elim _ _
  refine ⟨mk p, fun h ↦ ?_⟩
  have hfst := congrArg (fun g ↦ cocycleHomotopyEval (SimplicialHomotopyGroup.map
    (fst (cocycles (ZMod 2) 2 : SSet.{0}) (cocycles (ZMod 2) 3 : SSet.{0}))
    (zeroVertex (ZMod 2) 2) hfst_pt g)) h
  have h1 : cocycleHomotopyEval (SimplicialHomotopyGroup.map
      (fst (cocycles (ZMod 2) 2 : SSet.{0}) (cocycles (ZMod 2) 3 : SSet.{0}))
      (zeroVertex (ZMod 2) 2) hfst_pt (mk p)) = (1 : ZMod 2) := by
    rw [map_mk, cocycleHomotopyEval_mk, cocyclePtSimplexEval, PtSimplex.pushforward'_map]
    change (SSet.yonedaEquiv (lift p2.map (SSet.const (zeroVertex (ZMod 2) 3)) ≫ fst _ _)).1.1
      (𝟙 _) = 1
    rw [lift_fst]
    exact cocyclePtSimplexEval_of (by omega) (1 : ZMod 2)
  have h0 : cocycleHomotopyEval (SimplicialHomotopyGroup.map
      (fst (cocycles (ZMod 2) 2 : SSet.{0}) (cocycles (ZMod 2) 3 : SSet.{0}))
      (zeroVertex (ZMod 2) 2) hfst_pt
      (1 : SimplicialHomotopyGroup testProduct 2 testProductBase)) = (0 : ZMod 2) := by
    rw [SimplicialHomotopyGroup.map_one, one_def, cocycleHomotopyEval_mk]
    rfl
  rw [h1, h0] at hfst
  exact one_ne_zero hfst

/-- **Connected-cover test beyond the first nonvanishing degree (unconditional):**
For `Y = K(ZMod 2, 2) ⊗ K(ZMod 2, 3)`, its first Whitehead connected cover
`E₁ := whiteheadNext testProductBase testProduct_reduced` and its `2`-reduced Eilenberg
subcomplex `Y₂ := eilenbergSubcomplex 3 E₁ e₀` satisfy:
1. `E₁` kills `π₂` (all `π_k(E₁, e₀)` are trivial for `k ≤ 2`),
2. `E₁` preserves the nontrivial `π₃` (explicit witness `γ₃ ≠ 1` in `π₃(E₁, e₀)`),
3. `Y₂` is `2`-reduced and retains a nontrivial element in `π₃(Y₂, e₂)`. -/
theorem testProduct_connectedCover_kills_pi2_preserves_nontrivial_pi3 :
    let E₁ := whiteheadNext testProductBase testProduct_reduced
    let e₀ := whiteheadBasepoint testProductBase testProduct_reduced
    let Y₂ := (eilenbergSubcomplex 3 E₁ e₀ : SSet.{0})
    let e₂ := eilenbergBasepoint 3 E₁ e₀
    (∀ k ≤ 2, Subsingleton (SimplicialHomotopyGroup E₁ k e₀)) ∧
    (∃ γ : SimplicialHomotopyGroup E₁ 3 e₀, γ ≠ 1) ∧
    (∀ d < 3, Subsingleton (Y₂ _⦋d⦌)) ∧
    (∃ δ : SimplicialHomotopyGroup Y₂ 3 e₂, δ ≠ 1) := by
  intro E₁ e₀ Y₂ e₂
  let p3 : (cocycles (ZMod 2) 3 : SSet.{0}).PtSimplex 3 (zeroVertex (ZMod 2) 3) :=
    cocyclePtSimplexOf (by omega) (1 : ZMod 2)
  let pY : testProduct.PtSimplex 3 testProductBase :=
    { map := lift (SSet.const (zeroVertex (ZMod 2) 2)) p3.map
      comm := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, lift_fst, SSet.comp_const]; rfl
        · rw [Category.assoc, lift_snd, p3.comm, SSet.const_comp]; rfl }
  have hsnd_pt : (snd (cocycles (ZMod 2) 2 : SSet.{0}) (cocycles (ZMod 2) 3 : SSet.{0})).app
      (op ⦋0⦌) testProductBase = zeroVertex (ZMod 2) 3 :=
    (subsingleton_cocycles_obj (by omega)).elim _ _
  have hpY_ne : (mk pY : SimplicialHomotopyGroup testProduct 3 testProductBase) ≠ 1 := by
    intro h
    have hsnd := congrArg (fun g ↦ cocycleHomotopyEval (SimplicialHomotopyGroup.map
      (snd (cocycles (ZMod 2) 2 : SSet.{0}) (cocycles (ZMod 2) 3 : SSet.{0}))
      (zeroVertex (ZMod 2) 3) hsnd_pt g)) h
    have h1 : cocycleHomotopyEval (SimplicialHomotopyGroup.map
        (snd (cocycles (ZMod 2) 2 : SSet.{0}) (cocycles (ZMod 2) 3 : SSet.{0}))
        (zeroVertex (ZMod 2) 3) hsnd_pt (mk pY)) = (1 : ZMod 2) := by
      rw [map_mk, cocycleHomotopyEval_mk, cocyclePtSimplexEval, PtSimplex.pushforward'_map]
      change (SSet.yonedaEquiv (lift (SSet.const (zeroVertex (ZMod 2) 2)) p3.map ≫ snd _ _)).1.1
        (𝟙 _) = 1
      rw [lift_snd]
      exact cocyclePtSimplexEval_of (by omega) (1 : ZMod 2)
    have h0 : cocycleHomotopyEval (SimplicialHomotopyGroup.map
        (snd (cocycles (ZMod 2) 2 : SSet.{0}) (cocycles (ZMod 2) 3 : SSet.{0}))
        (zeroVertex (ZMod 2) 3) hsnd_pt
        (1 : SimplicialHomotopyGroup testProduct 3 testProductBase)) = (0 : ZMod 2) := by
      rw [SimplicialHomotopyGroup.map_one, one_def, cocycleHomotopyEval_mk]; rfl
    rw [h1, h0] at hsnd
    exact one_ne_zero hsnd
  obtain ⟨γ, hγ⟩ := (bijective_map_whiteheadProj_of_ge testProductBase testProduct_reduced
    (k := 3) le_rfl).2 (mk pY)
  have hγ_ne : γ ≠ 1 := fun h ↦ hpY_ne (by rw [← hγ, h, SimplicialHomotopyGroup.map_one])
  have hInv : LeanFormalizations.Quasicategories.HasSimplicialHomotopyInverse
      (eilenbergSubcomplex 3 E₁ e₀).ι :=
    hasSimplicialHomotopyInverse_eilenbergSubcomplex_ι (by omega) e₀
      (fun _ hj ↦ hasLiftingProperty_boundary_whiteheadNext testProductBase testProduct_reduced hj)
  have he₂ : (eilenbergSubcomplex 3 E₁ e₀).ι.app (op ⦋0⦌) e₂ = e₀ := rfl
  obtain ⟨δ, hδ⟩ := (SimplicialHomotopyGroup.map_bijective_of_hasSimplicialHomotopyInverse
    (n := 2) (x := e₂) hInv e₀ he₂).2 γ
  have hδ_ne : δ ≠ 1 := fun h ↦ by
    have h1 := congrArg (SimplicialHomotopyGroup.map (n := 3) (x := e₂)
      (eilenbergSubcomplex 3 E₁ e₀).ι e₀ he₂) h
    rw [hδ, SimplicialHomotopyGroup.map_one] at h1
    exact hγ_ne h1
  exact ⟨fun _ hk ↦ subsingleton_homotopyGroup_whiteheadNext_of_le _ _ hk,
    ⟨γ, hγ_ne⟩,
    fun _ hd ↦ subsingleton_eilenbergSubcomplex_obj 3 E₁ e₀ hd,
    ⟨δ, hδ_ne⟩⟩

/-- **Non-vacuity / contrapositive witness (unconditional):**
`K(ℤ, 2)` is NOT `ℤ[1/2]`-acyclic, proved directly from `FirstStage`'s
`firstNonvanishing_pPowerTorsion_of_quasiIso_chainComplexMap` and `cocycleHomotopyMulEquiv`. -/
theorem not_quasiIso_cocycles_int_two_away2 :
    ¬ QuasiIso (SSet.chainComplexMap
      (stdSimplex.isTerminalObj₀.from (cocycles ℤ 2 : SSet.{0})) (coeffMod 2)) := by
  intro hQI
  have hTor := firstNonvanishing_pPowerTorsion_of_quasiIso_chainComplexMap (n := 0) 2
    (zeroVertex ℤ 2) (fun _ hd ↦ subsingleton_cocycles_obj hd)
  let γ : SimplicialHomotopyGroup (cocycles ℤ 2 : SSet.{0}) 2 (zeroVertex ℤ 2) :=
    mk (cocyclePtSimplexOf (by omega : 1 ≤ 2) (1 : ℤ))
  obtain ⟨k, hk⟩ := hTor γ
  have hpow := congrArg (fun g ↦ Multiplicative.toAdd (cocycleHomotopyMulEquiv (A := ℤ) 1 g)) hk
  rw [map_pow, _root_.map_one, toAdd_pow, toAdd_one] at hpow
  have hγ1 : Multiplicative.toAdd (cocycleHomotopyMulEquiv (A := ℤ) 1 γ) = (1 : ℤ) := by
    change cocyclePtSimplexEval (cocyclePtSimplexOf (by omega : 1 ≤ 2) (1 : ℤ)) = 1
    exact cocyclePtSimplexEval_of (by omega : 1 ≤ 2) (1 : ℤ)
  rw [hγ1, nsmul_eq_mul, mul_one] at hpow
  exact (Nat.cast_ne_zero.mpr (pow_ne_zero k (by decide : 2 ≠ 0))) hpow

end ConcreteTests

end

end WhiteheadAssembly

