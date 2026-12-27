import SimplicialSteenrodSquares
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.CategoryTheory.SingleObj
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.Finite

/-!
# Exact Mod-2 Steenrod Action on `B(ℤ/2)` and All-Dimension Bounded-Cohomology Vanishing

This module builds directly on Book `main` and `SimplicialSteenrodSquares` (with zero fork or
private scratch dependencies) to compute the exact mod-2 cohomology ring and full Steenrod
algebra action on the classifying simplicial set `B2 := nerve (SingleObj (Multiplicative (ZMod 2)))`,
and to establish the all-dimension, all-degree primary Steenrod vanishing theorem for bounded
cohomology targets.

## Main Results

1. **Exact cocycle rigidity & cohomology of `B(ℤ/2)`:**
   - `barCocycle2 n : B2 ⟶ K(ℤ/2, n)`: the canonical normalized bar cocycle.
   - `cocycle_eq_smul_barCocycle2`: every normalized `n`-cocycle on `B2` equals
     `(evalAlt c) • barCocycle2 n` **strictly on the nose**.
   - `evalAlt_eq_of_homotopy`: `evalAlt` is invariant under `SSet.Homotopy`, giving the additive
     equivalence `mod2CohomologyB2Equiv n : Mod2Cohomology B2 n ≃+ ZMod 2` and strict cup ring
     `barCocycle2_cup0 : cupKCocycles (barCocycle2 p) (barCocycle2 q) = barCocycle2 (p + q)`.
2. **Exact binomial formula for ALL Steenrod squares on `B(ℤ/2)`:**
   - `barCocycle2_comp_steenrodSq`:
     `barCocycle2 n ≫ steenrodSq i n = smulCocycle (Nat.choose n i : ZMod 2) (barCocycle2 (n + i))`
     **strictly on the nose** for all `i n : ℕ`, proved via an explicit bijection from odd-gap
     overlap subsets to gap compositions together with Lucas's theorem mod 2.
   - `suspBarCocycle2_comp_steenrodSq`: strict suspended binomial formula on `B2 ⊗ Δ[m]`.
3. **Cartan formula and full Adem relations on `H*(B(ℤ/2); ℤ/2)`:**
   - `cartan_B2` for all `k p q : ℕ`.
   - `adem_binomial_zmod2` and `adem_B2` for all `0 < a < 2b` and all `n : ℕ` via an elementary
     polynomial Bullett–MacDonald proof in `Polynomial (Polynomial (ZMod 2))`.
4. **Lowest-set-bit rigidity & all-dimension, all-degree primary Steenrod vanishing:**
   - `exists_twoPow_choose_zmod2_eq_one`: for every `r ≥ 1`, `∃ v, 2^v ≤ r ∧ C(r, 2^v) ≡ 1 (mod 2)`.
   - `bounded_cohomology_B2_map_zero`: for EVERY `D : ℕ`, EVERY `X : SSet.{0}` with
     `∀ k > D, Subsingleton (Mod2Cohomology X k)`, EVERY `f : B2 ⟶ X`, and EVERY `n ≥ 1`,
     `mod2CohomologyMap f n = 0` (and `f ≫ c = zeroCocycle B2 n` strictly on the nose).
   - `evalSuspAlt`, `evalSuspAlt_suspBarCocycle2`, `evalSuspAlt_eq_of_relHomotopy`, and
     `bounded_cohomology_susp_not_relHomotopic`: `(r, m, 1)`-shuffle relative homotopy invariant
     proving that `suspCocycle m r (barCocycle2 r)` is genuinely non-nullhomotopic rel `B2 ⊗ ∂Δ[m]`
     for all `m r : ℕ`, yet CANNOT be pulled back from ANY bounded-cohomology target `X` for ANY
     `m : ℕ` and `r ≥ 1`.
   - `subsingleton_mod2Cohomology_of_finite`: every finite simplicial set `M` (`M.Finite`) has
     bounded mod-2 cohomology (`∃ D, ∀ k > D, Subsingleton (Mod2Cohomology M k)`).
   - `UnstableA2Module.hom_bounded_to_susp_HZ2_eq_zero`: algebraic unstable `A₂`-module vanishing
     `Hom_U(M, Σ^m H̃*(Bℤ/2; ℤ/2)) = 0` for every bounded unstable `A₂`-module `M` and every `m : ℕ`.
-/

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory.SimplicialEilenbergMacLane
open HigherToposTheory.SimplicialSteenrod
open scoped Simplicial

namespace HigherToposTheory.ClassifyingSteenrod

noncomputable section

private lemma dite_pos' {P : Prop} [Decidable P] {α : Sort*} {t : P → α} {e : ¬ P → α} (h : P) :
    (if h' : P then t h' else e h') = t h := by simp [h]

private lemma dite_neg' {P : Prop} [Decidable P] {α : Sort*} {t : P → α} {e : ¬ P → α} (h : ¬ P) :
    (if h' : P then t h' else e h') = e h := by simp [h]

private lemma ite_pos' {P : Prop} [Decidable P] {α : Sort*} {t e : α} (h : P) :
    (if P then t else e) = t := by simp [h]

private lemma ite_neg' {P : Prop} [Decidable P] {α : Sort*} {t e : α} (h : ¬ P) :
    (if P then t else e) = e := by simp [h]

private lemma delta_val {n : ℕ} (j : Fin (n + 2)) (x : Fin (n + 1)) :
    ((SimplexCategory.δ j).toOrderHom x).1 = if x.1 < j.1 then x.1 else x.1 + 1 := by
  change (j.succAbove x).1 = _
  by_cases h : x.1 < j.1
  · rw [ite_pos' h, Fin.succAbove_of_castSucc_lt j x h]; rfl
  · rw [ite_neg' h, Fin.succAbove_of_le_castSucc j x (not_lt.1 h)]; rfl

private lemma sigma_val {n : ℕ} (j : Fin (n + 1)) (x : Fin (n + 2)) :
    ((SimplexCategory.σ j).toOrderHom x).1 = if x.1 ≤ j.1 then x.1 else x.1 - 1 := by
  change (j.predAbove x).1 = _
  by_cases h : x.1 ≤ j.1
  · rw [ite_pos' h, Fin.predAbove_of_le_castSucc j x h]; rfl
  · rw [ite_neg' h, Fin.predAbove_of_castSucc_lt j x (not_le.1 h)]; rfl

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma cobdry_zmod2 {m : ℕ} {n : SimplexCategory} (c : (⦋m⦌ ⟶ n) → ZMod 2)
    (β : ⦋m + 1⦌ ⟶ n) :
    cobdry c β = ∑ i : Fin (m + 2), c (SimplexCategory.δ i ≫ β) := by
  unfold cobdry
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : ∀ k : ℕ, ((-1 : ℤ) ^ k) • c (SimplexCategory.δ i ≫ β) = c (SimplexCategory.δ i ≫ β) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, mul_comm, mul_zsmul, ih, neg_one_zsmul]
      rcases zmod2_eq_zero_or_one (c (SimplexCategory.δ i ≫ β)) with h0 | h1
      · rw [h0]; decide
      · rw [h1]; decide
  exact h1 i.1

private lemma sset_map_comp {X : SSet.{0}} {a b c : SimplexCategoryᵒᵖ}
    (f : a ⟶ b) (g : b ⟶ c) (x : X.obj a) :
    X.map g (X.map f x) = X.map (f ≫ g) x := by
  rw [X.map_comp]; rfl

private lemma sset_map_id {X : SSet.{0}} {a : SimplexCategoryᵒᵖ} (x : X.obj a) :
    X.map (𝟙 a) x = x := by
  rw [X.map_id]; rfl

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide

private lemma zmod2_mul_self (a : ZMod 2) : a * a = a := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide

private lemma zmod2_eq_iff_add_eq_zero (a b : ZMod 2) : a = b ↔ a + b = 0 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

/-! ### Section 1: `B2`, `altSimplex`, `barCocycle2`, and Exact Rigidity on `B2` -/

/-- The classifying simplicial set `B(ℤ/2)` of `ℤ/2`, matching the Book's `B 2`. -/
abbrev B2 : SSet.{0} := nerve (SingleObj (Multiplicative (ZMod 2)))

/-- The canonical basepoint vertex of `B2`. -/
abbrev b2 : B2 _⦋0⦌ := ComposableArrows.mk₀ (SingleObj.star (Multiplicative (ZMod 2)))

/-- Scalar multiplication of a mod-2 cocycle by `a : ZMod 2`. -/
def smulCocycle {X : SSet.{0}} {n : ℕ} (a : ZMod 2) (c : X ⟶ (cocycles (ZMod 2) n : SSet.{0})) :
    X ⟶ (cocycles (ZMod 2) n : SSet.{0}) :=
  if a = 1 then c else zeroCocycle X n

lemma smulCocycle_app_val {X : SSet.{0}} {n : ℕ} (a : ZMod 2)
    (c : X ⟶ (cocycles (ZMod 2) n : SSet.{0})) {k : SimplexCategory}
    (x : X.obj (op k)) (α : ⦋n⦌ ⟶ k) :
    ((smulCocycle a c).app (op k) x).1.1 α = a * (c.app (op k) x).1.1 α := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl
  · have h01 : (0 : ZMod 2) ≠ 1 := by decide
    simp only [smulCocycle, ite_neg' h01, zero_mul]; rfl
  · simp only [smulCocycle, ↓reduceIte, one_mul]

lemma smulCocycle_zero {X : SSet.{0}} {n : ℕ} (c : X ⟶ (cocycles (ZMod 2) n : SSet.{0})) :
    smulCocycle 0 c = zeroCocycle X n := by
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  simp [smulCocycle, h01]

lemma smulCocycle_one {X : SSet.{0}} {n : ℕ} (c : X ⟶ (cocycles (ZMod 2) n : SSet.{0})) :
    smulCocycle 1 c = c := by
  simp [smulCocycle]

lemma comp_smulCocycle {X Y : SSet.{0}} {n : ℕ} (f : X ⟶ Y) (a : ZMod 2)
    (c : Y ⟶ (cocycles (ZMod 2) n : SSet.{0})) :
    f ≫ smulCocycle a c = smulCocycle a (f ≫ c) := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl
  · rw [smulCocycle_zero, smulCocycle_zero]
    refine NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    apply Subtype.ext; apply Subtype.ext; rfl
  · rw [smulCocycle_one, smulCocycle_one]

lemma smulCocycle_comp_steenrodSq {X : SSet.{0}} {n : ℕ} (a : ZMod 2) (i : ℕ)
    (c : X ⟶ (cocycles (ZMod 2) n : SSet.{0})) :
    smulCocycle a c ≫ steenrodSq i n = smulCocycle a (c ≫ steenrodSq i n) := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl
  · rw [smulCocycle_zero, smulCocycle_zero]
    refine NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    obtain ⟨k⟩ := k
    apply Subtype.ext; apply Subtype.ext; funext β
    change steenrodSqFun i n 0 β = 0
    unfold steenrodSqFun
    split_ifs with h
    · unfold cupKFun
      refine Finset.sum_eq_zero fun I _ ↦ ?_
      split_ifs <;> simp
    · rfl
  · rw [smulCocycle_one, smulCocycle_one]

/-- The `i`-th consecutive edge label in `ZMod 2` of an `m`-simplex of `B2`. -/
def edgeLabel {m : ℕ} (x : B2 _⦋m⦌) (i : Fin m) : ZMod 2 :=
  Multiplicative.toAdd (x.map (homOfLE (Fin.castSucc_le_succ i)))

lemma singleObj_comp_toAdd {u v w : SingleObj (Multiplicative (ZMod 2))} (g : u ⟶ v) (h : v ⟶ w) :
    Multiplicative.toAdd (g ≫ h) = Multiplicative.toAdd g + Multiplicative.toAdd h := by
  cases u; cases v; cases w
  let g' : Multiplicative (ZMod 2) := g
  let h' : Multiplicative (ZMod 2) := h
  change Multiplicative.toAdd (h' * g') = Multiplicative.toAdd g' + Multiplicative.toAdd h'
  rw [toAdd_mul, add_comm]

lemma singleObj_id_toAdd {u : SingleObj (Multiplicative (ZMod 2))} :
    Multiplicative.toAdd (𝟙 u) = (0 : ZMod 2) := by
  cases u; rfl

lemma b2_map_eq_sum_edgeLabel {m : ℕ} (x : B2 _⦋m⦌) {a b : Fin (m + 1)} (hab : a ≤ b) :
    Multiplicative.toAdd (x.map (homOfLE hab)) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ a.1 ≤ i.1 ∧ i.1 < b.1), edgeLabel x i := by
  obtain ⟨d, hd⟩ : ∃ d, b.1 = a.1 + d := ⟨b.1 - a.1, by omega⟩
  induction d generalizing b with
  | zero =>
    have heq : a = b := Fin.ext (by omega)
    subst heq
    have hEmpty : Finset.univ.filter (fun i : Fin m ↦ a.1 ≤ i.1 ∧ i.1 < a.1) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; omega
    rw [hEmpty, Finset.sum_empty]
    have h1 : homOfLE hab = 𝟙 a := rfl
    rw [h1, x.map_id]; exact singleObj_id_toAdd
  | succ d ih =>
    let b' : Fin (m + 1) := ⟨a.1 + d, by omega⟩
    have hab' : a ≤ b' := by change a.1 ≤ a.1 + d; omega
    have hb'b : b' ≤ b := by change a.1 + d ≤ b.1; omega
    have hcomp : homOfLE hab = homOfLE hab' ≫ homOfLE hb'b := rfl
    rw [hcomp, x.map_comp]
    have hCompAdd := singleObj_comp_toAdd (x.map (homOfLE hab')) (x.map (homOfLE hb'b))
    erw [hCompAdd, ih hab' rfl]
    let lastIdx : Fin m := ⟨a.1 + d, by omega⟩
    have hlast : homOfLE hb'b =
        eqToHom (Fin.ext (by rfl) : b' = lastIdx.castSucc) ≫
        homOfLE (Fin.castSucc_le_succ lastIdx) ≫
        eqToHom (Fin.ext (by dsimp [lastIdx]; omega) : lastIdx.succ = b) := Subsingleton.elim _ _
    have hEdge : Multiplicative.toAdd (x.map (homOfLE hb'b)) = edgeLabel x lastIdx := by
      have h1 : b' = lastIdx.castSucc := Fin.ext rfl
      have h2 : lastIdx.succ = b := Fin.ext (by dsimp [lastIdx]; omega)
      subst h1; subst h2; rfl
    rw [hEdge]
    have hSplit :
        Finset.univ.filter (fun i : Fin m ↦ a.1 ≤ i.1 ∧ i.1 < b.1) =
        insert lastIdx (Finset.univ.filter (fun i : Fin m ↦ a.1 ≤ i.1 ∧ i.1 < b'.1)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, lastIdx, b']
      omega
    have hNotMem : lastIdx ∉ Finset.univ.filter (fun i : Fin m ↦ a.1 ≤ i.1 ∧ i.1 < b'.1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, lastIdx, b']; omega
    rw [hSplit, Finset.sum_insert hNotMem, add_comm]

lemma b2_ext {m : ℕ} {x y : B2 _⦋m⦌} (h : ∀ i : Fin m, edgeLabel x i = edgeLabel y i) :
    x = y := by
  refine CategoryTheory.Functor.ext (fun _ ↦ Subsingleton.elim _ _) (fun a b f ↦ ?_)
  have hab : a ≤ b := leOfHom f
  have hf : f = homOfLE hab := Subsingleton.elim _ _
  subst hf
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  apply Multiplicative.toAdd.injective
  rw [b2_map_eq_sum_edgeLabel x hab, b2_map_eq_sum_edgeLabel y hab]
  exact Finset.sum_congr rfl fun i _ ↦ h i

lemma b2_map_map_toAdd {n m : ℕ} (α : ⦋n⦌ ⟶ ⦋m⦌) (x : B2 _⦋m⦌)
    {a b : Fin (n + 1)} (hab : a ≤ b) :
    Multiplicative.toAdd ((B2.map α.op x).map (homOfLE hab)) =
      Multiplicative.toAdd (x.map (homOfLE (α.toOrderHom.monotone hab))) := rfl

lemma b2_map_edgeLabel {n m : ℕ} (α : ⦋n⦌ ⟶ ⦋m⦌) (x : B2 _⦋m⦌) (i : Fin n) :
    edgeLabel (B2.map α.op x) i =
      Multiplicative.toAdd (x.map (homOfLE (α.toOrderHom.monotone (Fin.castSucc_le_succ i)))) := rfl

/-- The unique nondegenerate `n`-simplex of `B2`: all consecutive edges carry `1 ∈ ℤ/2`. -/
def altSimplex (n : ℕ) : B2 _⦋n⦌ where
  obj _ := SingleObj.star (Multiplicative (ZMod 2))
  map {a b} _ := Multiplicative.ofAdd (((b.1 - a.1 : ℕ) : ZMod 2))
  map_id a := by rw [SingleObj.id_as_one]; simp
  map_comp {a b c} f g := by
    have hab : a.1 ≤ b.1 := leOfHom f
    have hbc : b.1 ≤ c.1 := leOfHom g
    change Multiplicative.ofAdd (((c.1 - a.1 : ℕ) : ZMod 2)) =
      Multiplicative.ofAdd (((c.1 - b.1 : ℕ) : ZMod 2)) *
        Multiplicative.ofAdd (((b.1 - a.1 : ℕ) : ZMod 2))
    rw [← ofAdd_add, ← Nat.cast_add, show c.1 - b.1 + (b.1 - a.1) = c.1 - a.1 by omega]

lemma altSimplex_map_toAdd (n : ℕ) {a b : Fin (n + 1)} (hab : a ≤ b) :
    Multiplicative.toAdd ((altSimplex n).map (homOfLE hab)) = ((b.1 - a.1 : ℕ) : ZMod 2) := rfl

lemma altSimplex_edgeLabel (n : ℕ) (i : Fin n) : edgeLabel (altSimplex n) i = 1 := by
  change (((i.succ.1 - i.castSucc.1 : ℕ) : ZMod 2)) = 1
  simp

lemma eq_altSimplex_of_edgeLabel_eq_one {n : ℕ} (y : B2 _⦋n⦌)
    (h : ∀ i : Fin n, edgeLabel y i = 1) : y = altSimplex n :=
  b2_ext fun i ↦ (h i).trans (altSimplex_edgeLabel n i).symm

/-- Any `n`-simplex of `B2` with a zero edge at `i : Fin n` is degenerate along `σ i`. -/
lemma b2_degenerate_of_edgeLabel_zero {n : ℕ} (y : B2 _⦋n + 1⦌) (i : Fin (n + 1))
    (hi : edgeLabel y i = 0) :
    B2.map (SimplexCategory.σ i).op (B2.map (SimplexCategory.δ i.succ).op y) = y := by
  refine b2_ext fun j ↦ ?_
  rw [sset_map_comp, ← op_comp, b2_map_edgeLabel]
  let g : ⦋n + 1⦌ ⟶ ⦋n + 1⦌ := SimplexCategory.σ i ≫ SimplexCategory.δ i.succ
  have hg : ∀ v : Fin (n + 2),
      g.toOrderHom v = if v.1 = i.1 + 1 then i.castSucc else v := by
    intro v
    apply Fin.ext
    change ((SimplexCategory.δ i.succ).toOrderHom ((SimplexCategory.σ i).toOrderHom v)).1 = _
    rw [delta_val, sigma_val]
    split_ifs <;> first | rfl | (dsimp only [Fin.val_castSucc, Fin.val_succ] at *; omega)
  by_cases hj : j = i
  · subst hj
    have h0 : g.toOrderHom j.castSucc = j.castSucc := by
      rw [hg]; rw [ite_neg' (by dsimp only [Fin.val_castSucc]; omega)]
    have h1 : g.toOrderHom j.succ = j.castSucc := by
      rw [hg]; rw [ite_pos' (by dsimp only [Fin.val_succ])]
    have hId : ∀ {u v : Fin (n + 2)} (huv : u ≤ v), u = v →
        Multiplicative.toAdd (y.map (homOfLE huv)) = 0 := by
      intro u v huv heq; subst heq
      have : homOfLE huv = 𝟙 u := rfl
      rw [this, y.map_id]; exact singleObj_id_toAdd
    change Multiplicative.toAdd (y.map (homOfLE (g.toOrderHom.monotone (Fin.castSucc_le_succ j)))) =
      edgeLabel y j
    rw [hId _ (h0.trans h1.symm), hi]
  · by_cases hj' : j.1 = i.1 + 1
    · have h0 : g.toOrderHom j.castSucc = i.castSucc := by
        rw [hg]; rw [ite_pos' (by dsimp only [Fin.val_castSucc]; exact hj')]
      have h1 : g.toOrderHom j.succ = j.succ := by
        rw [hg]; rw [ite_neg' (by dsimp only [Fin.val_succ]; omega)]
      change Multiplicative.toAdd (y.map (homOfLE (g.toOrderHom.monotone (Fin.castSucc_le_succ j)))) =
        edgeLabel y j
      rw [b2_map_eq_sum_edgeLabel y]
      have hSet :
          Finset.univ.filter (fun k : Fin (n + 1) ↦
            (g.toOrderHom j.castSucc).1 ≤ k.1 ∧ k.1 < (g.toOrderHom j.succ).1) = {i, j} := by
        rw [h0, h1]
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]
        change i.1 ≤ k.1 ∧ k.1 < j.1 + 1 ↔ k.1 = i.1 ∨ k.1 = j.1
        omega
      rw [hSet, Finset.sum_pair (Ne.symm hj), hi, zero_add]
    · have h0 : g.toOrderHom j.castSucc = j.castSucc := by
        rw [hg]; rw [ite_neg' (by dsimp only [Fin.val_castSucc]; exact hj')]
      have h1 : g.toOrderHom j.succ = j.succ := by
        rw [hg]; rw [ite_neg' (by dsimp only [Fin.val_succ]; intro h; exact hj (Fin.ext (by omega)))]
      change Multiplicative.toAdd (y.map (homOfLE (g.toOrderHom.monotone (Fin.castSucc_le_succ j)))) =
        edgeLabel y j
      rw [b2_map_eq_sum_edgeLabel y]
      have hSet :
          Finset.univ.filter (fun k : Fin (n + 1) ↦
            (g.toOrderHom j.castSucc).1 ≤ k.1 ∧ k.1 < (g.toOrderHom j.succ).1) = {j} := by
        rw [h0, h1]
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        change j.1 ≤ k.1 ∧ k.1 < j.1 + 1 ↔ k.1 = j.1
        omega
      rw [hSet, Finset.sum_singleton]

/-- Product of all consecutive edge labels of an `n`-simplex of `B2` (equals `1` iff it is
`altSimplex n`). -/
def barEval {n : ℕ} (y : B2 _⦋n⦌) : ZMod 2 :=
  ∏ i : Fin n, edgeLabel y i

lemma barEval_altSimplex (n : ℕ) : barEval (altSimplex n) = 1 := by
  unfold barEval
  simp [altSimplex_edgeLabel]

lemma barEval_eq_zero_of_edgeLabel_zero {n : ℕ} (y : B2 _⦋n⦌) {i : Fin n}
    (hi : edgeLabel y i = 0) : barEval y = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ i) hi

lemma barEval_eq_one_iff {n : ℕ} (y : B2 _⦋n⦌) : barEval y = 1 ↔ y = altSimplex n := by
  constructor
  · intro h
    refine eq_altSimplex_of_edgeLabel_eq_one y fun i ↦ ?_
    rcases zmod2_eq_zero_or_one (edgeLabel y i) with h0 | h1
    · rw [barEval_eq_zero_of_edgeLabel_zero y h0] at h
      exact absurd h (by decide)
    · exact h1
  · rintro rfl; exact barEval_altSimplex n

lemma barEval_face_δ {n : ℕ} (y : B2 _⦋n + 1⦌) (j : Fin (n + 2)) :
    barEval (B2.map (SimplexCategory.δ j).op y) =
      if h0 : j.1 = 0 then
        ∏ i ∈ Finset.univ.erase (0 : Fin (n + 1)), edgeLabel y i
      else if hl : j.1 = n + 1 then
        ∏ i ∈ Finset.univ.erase (Fin.last n), edgeLabel y i
      else
        (∏ i ∈ Finset.univ.erase ⟨j.1, by omega⟩, edgeLabel y i) +
        (∏ i ∈ Finset.univ.erase ⟨j.1 - 1, by omega⟩, edgeLabel y i) := by
  unfold barEval
  by_cases h0 : j.1 = 0
  · rw [dite_pos' h0]
    have hj : j = 0 := Fin.ext h0
    subst hj
    refine Finset.prod_bij (fun i _ ↦ i.succ)
      (fun i _ ↦ Finset.mem_erase.2 ⟨Fin.succ_ne_zero i, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Fin.succ_injective _ h)
      (fun k hk ↦ by
        have hk0 : k ≠ 0 := (Finset.mem_erase.1 hk).1
        exact ⟨k.pred hk0, Finset.mem_univ _, Fin.succ_pred k hk0⟩)
      (fun i _ ↦ by
        rw [b2_map_edgeLabel]
        have h1 : (SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom i.castSucc = i.succ.castSucc :=
          Fin.ext (by simp [SimplexCategory.δ, Fin.succAbove])
        have h2 : (SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom i.succ = i.succ.succ :=
          Fin.ext (by simp [SimplexCategory.δ, Fin.succAbove])
        rw [b2_map_eq_sum_edgeLabel y]
        have hSet :
            Finset.univ.filter (fun k : Fin (n + 1) ↦
              ((SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom i.castSucc).1 ≤ k.1 ∧
              k.1 < ((SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom i.succ).1) = {i.succ} := by
          rw [h1, h2]
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
          change i.1 + 1 ≤ k.1 ∧ k.1 < i.1 + 2 ↔ k.1 = i.1 + 1
          omega
        rw [hSet, Finset.sum_singleton])
  · rw [dite_neg' h0]
    by_cases hl : j.1 = n + 1
    · rw [dite_pos' hl]
      have hj : j = Fin.last (n + 1) := Fin.ext hl
      subst hj
      refine Finset.prod_bij (fun i _ ↦ i.castSucc)
        (fun i _ ↦ Finset.mem_erase.2 ⟨Fin.castSucc_ne_last i, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)
        (fun k hk ↦ by
          have hkl : k ≠ Fin.last n := (Finset.mem_erase.1 hk).1
          exact ⟨k.castPred hkl, Finset.mem_univ _, Fin.castSucc_castPred k hkl⟩)
        (fun i _ ↦ by
          rw [b2_map_edgeLabel]
          have h1 : (SimplexCategory.δ (Fin.last (n + 1))).toOrderHom i.castSucc =
              i.castSucc.castSucc :=
            Fin.ext (by simp [SimplexCategory.δ, Fin.succAbove, Fin.lt_last_iff_ne_last])
          have h2 : (SimplexCategory.δ (Fin.last (n + 1))).toOrderHom i.succ =
              i.castSucc.succ :=
            Fin.ext (by simp [SimplexCategory.δ, Fin.succAbove, Fin.lt_last_iff_ne_last])
          rw [b2_map_eq_sum_edgeLabel y]
          have hSet :
              Finset.univ.filter (fun k : Fin (n + 1) ↦
                ((SimplexCategory.δ (Fin.last (n + 1))).toOrderHom i.castSucc).1 ≤ k.1 ∧
                k.1 < ((SimplexCategory.δ (Fin.last (n + 1))).toOrderHom i.succ).1) =
              {i.castSucc} := by
            rw [h1, h2]
            ext k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff]
            change i.1 ≤ k.1 ∧ k.1 < i.1 + 1 ↔ k.1 = i.1
            omega
          rw [hSet, Finset.sum_singleton])
    · rw [dite_neg' hl]
      let p : Fin n := ⟨j.1 - 1, by omega⟩
      let e₁ : Fin (n + 1) := ⟨j.1 - 1, by omega⟩
      let e₂ : Fin (n + 1) := ⟨j.1, by omega⟩
      have he12 : e₁ ≠ e₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [e₁, e₂] at this; omega
      have hpVal : edgeLabel (B2.map (SimplexCategory.δ j).op y) p =
          edgeLabel y e₁ + edgeLabel y e₂ := by
        rw [b2_map_edgeLabel, b2_map_eq_sum_edgeLabel y]
        have h1 : ((SimplexCategory.δ j).toOrderHom p.castSucc).1 = j.1 - 1 := by
          rw [delta_val]; dsimp [p]; rw [ite_pos' (by omega)]
        have h2 : ((SimplexCategory.δ j).toOrderHom p.succ).1 = j.1 + 1 := by
          rw [delta_val]; dsimp [p]; rw [ite_neg' (by omega)]; omega
        have hSet :
            Finset.univ.filter (fun k : Fin (n + 1) ↦
              ((SimplexCategory.δ j).toOrderHom p.castSucc).1 ≤ k.1 ∧
              k.1 < ((SimplexCategory.δ j).toOrderHom p.succ).1) = {e₁, e₂} := by
          rw [h1, h2]
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff, e₁, e₂]
          omega
        rw [hSet, Finset.sum_pair he12]
      have hRest :
          ∏ i ∈ Finset.univ.erase p, edgeLabel (B2.map (SimplexCategory.δ j).op y) i =
          ∏ k ∈ (Finset.univ.erase e₁).erase e₂, edgeLabel y k := by
        have hp_val : p.1 = j.1 - 1 := rfl
        have he1_val : e₁.1 = j.1 - 1 := rfl
        have he2_val : e₂.1 = j.1 := rfl
        refine Finset.prod_bij
          (fun i _ ↦ if i.1 < p.1 then i.castSucc else i.succ)
          (fun i hi ↦ by
            have hne : i ≠ p := (Finset.mem_erase.1 hi).1
            simp only [Finset.mem_erase, Finset.mem_univ, and_true]
            split_ifs with hlt
            · constructor <;> (intro h; have := congrArg Fin.val h; dsimp at this; omega)
            · have : i.1 ≠ j.1 - 1 := fun h ↦ hne (Fin.ext h)
              constructor <;> (intro h; have := congrArg Fin.val h; dsimp at this; omega))
          (fun i₁ hi₁ i₂ hi₂ hEq ↦ by
            have h1 := (Finset.mem_erase.1 hi₁).1
            have h2 := (Finset.mem_erase.1 hi₂).1
            have hv := congrArg Fin.val hEq
            split_ifs at hv with hlt1 hlt2 hlt2
            · exact Fin.ext hv
            · exfalso; dsimp at hv; omega
            · exfalso; dsimp at hv; omega
            · exact Fin.ext (by dsimp at hv; omega))
          (fun k hk ↦ by
            have hk2 : k ≠ e₂ := (Finset.mem_erase.1 hk).1
            have hk1 : k ≠ e₁ := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
            by_cases hlt : k.1 < p.1
            · refine ⟨⟨k.1, by omega⟩, Finset.mem_erase.2 ⟨fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩, ?_⟩
              simp [hlt]
            · have hkgt : j.1 < k.1 := by
                have hne1 : k.1 ≠ j.1 - 1 := fun h ↦ hk1 (Fin.ext h)
                have hne2 : k.1 ≠ j.1 := fun h ↦ hk2 (Fin.ext h)
                omega
              refine ⟨⟨k.1 - 1, by omega⟩, Finset.mem_erase.2 ⟨fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩, ?_⟩
              have hnot : ¬ (k.1 - 1 < p.1) := by omega
              simp only [hnot, ↓reduceIte]
              exact Fin.ext (by dsimp; omega))
          (fun i hi ↦ by
            have hne : i ≠ p := (Finset.mem_erase.1 hi).1
            rw [b2_map_edgeLabel, b2_map_eq_sum_edgeLabel y]
            by_cases hlt : i.1 < p.1
            · rw [ite_pos' hlt]
              have h1 : ((SimplexCategory.δ j).toOrderHom i.castSucc).1 = i.1 := by
                rw [delta_val]; dsimp; rw [ite_pos' (by omega)]
              have h2 : ((SimplexCategory.δ j).toOrderHom i.succ).1 = i.1 + 1 := by
                rw [delta_val]; dsimp; rw [ite_pos' (by omega)]
              have hSet :
                  Finset.univ.filter (fun k : Fin (n + 1) ↦
                    ((SimplexCategory.δ j).toOrderHom i.castSucc).1 ≤ k.1 ∧
                    k.1 < ((SimplexCategory.δ j).toOrderHom i.succ).1) = {i.castSucc} := by
                rw [h1, h2]; ext k
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                  Fin.ext_iff]
                change i.1 ≤ k.1 ∧ k.1 < i.1 + 1 ↔ k.1 = i.1; omega
              rw [hSet, Finset.sum_singleton]
            · rw [ite_neg' hlt]
              have hgt : j.1 - 1 < i.1 := by
                have : i.1 ≠ j.1 - 1 := fun h ↦ hne (Fin.ext h)
                omega
              have h1 : ((SimplexCategory.δ j).toOrderHom i.castSucc).1 = i.1 + 1 := by
                rw [delta_val]; dsimp; rw [ite_neg' (by omega)]
              have h2 : ((SimplexCategory.δ j).toOrderHom i.succ).1 = i.1 + 2 := by
                rw [delta_val]; dsimp; rw [ite_neg' (by omega)]
              have hSet :
                  Finset.univ.filter (fun k : Fin (n + 1) ↦
                    ((SimplexCategory.δ j).toOrderHom i.castSucc).1 ≤ k.1 ∧
                    k.1 < ((SimplexCategory.δ j).toOrderHom i.succ).1) = {i.succ} := by
                rw [h1, h2]; ext k
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                  Fin.ext_iff]
                change i.1 + 1 ≤ k.1 ∧ k.1 < i.1 + 2 ↔ k.1 = i.1 + 1; omega
              rw [hSet, Finset.sum_singleton])
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p), hpVal, hRest, add_mul]
      have hA : edgeLabel y e₁ * ∏ k ∈ (Finset.univ.erase e₁).erase e₂, edgeLabel y k =
          ∏ k ∈ Finset.univ.erase e₂, edgeLabel y k := by
        rw [Finset.erase_right_comm]
        exact Finset.mul_prod_erase (Finset.univ.erase e₂) (edgeLabel y)
          (Finset.mem_erase.2 ⟨he12, Finset.mem_univ _⟩)
      have hB : edgeLabel y e₂ * ∏ k ∈ (Finset.univ.erase e₁).erase e₂, edgeLabel y k =
          ∏ k ∈ Finset.univ.erase e₁, edgeLabel y k :=
        Finset.mul_prod_erase (Finset.univ.erase e₁) (edgeLabel y)
          (Finset.mem_erase.2 ⟨he12.symm, Finset.mem_univ _⟩)
      rw [hA, hB]

/-- The canonical mod-2 `n`-cocycle `τ_n : B2 ⟶ K(ℤ/2, n)`, evaluating to `1` on `altSimplex n`
and `0` on all degenerate `n`-simplices. -/
def barCocycle2 (n : ℕ) : B2 ⟶ (cocycles (ZMod 2) n : SSet.{0}) where
  app k := TypeCat.ofHom fun x ↦
    ⟨⟨fun α ↦ barEval (B2.map α.op x), by
      intro α hα
      have hNotInj : ¬ Function.Injective α.toOrderHom := fun hInj ↦
        hα (SimplexCategory.mono_iff_injective.2 hInj)
      have hAdj : ∃ i : Fin n, α.toOrderHom i.castSucc = α.toOrderHom i.succ := by
        by_contra hNo; push Not at hNo
        apply hNotInj
        intro a b hab
        by_contra hne
        have ha : a.1 < n + 1 := a.2
        have hb : b.1 < n + 1 := b.2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · let i : Fin n := ⟨a.1, by change a.1 < b.1 at hlt; omega⟩
          have h1 := α.toOrderHom.monotone (show a ≤ i.succ from by change a.1 ≤ a.1 + 1; omega)
          have h2 := α.toOrderHom.monotone (show i.succ ≤ b from by change a.1 + 1 ≤ b.1; change a.1 < b.1 at hlt; omega)
          exact hNo i (le_antisymm h1 (hab ▸ h2))
        · let i : Fin n := ⟨b.1, by change b.1 < a.1 at hgt; omega⟩
          have h1 := α.toOrderHom.monotone (show b ≤ i.succ from by change b.1 ≤ b.1 + 1; omega)
          have h2 := α.toOrderHom.monotone (show i.succ ≤ a from by change b.1 + 1 ≤ a.1; change b.1 < a.1 at hgt; omega)
          exact hNo i (le_antisymm h1 (hab.symm ▸ h2))
      obtain ⟨i, hi⟩ := hAdj
      refine barEval_eq_zero_of_edgeLabel_zero (B2.map α.op x) (i := i) ?_
      rw [b2_map_edgeLabel]
      have hId : ∀ {u v : Fin (k.unop.len + 1)} (huv : u ≤ v), u = v →
          Multiplicative.toAdd (x.map (homOfLE huv)) = 0 := by
        intro u v huv heq; subst heq
        have : homOfLE huv = 𝟙 u := rfl
        rw [this, x.map_id]; exact singleObj_id_toAdd
      exact hId _ hi⟩, by
      funext β
      rw [cobdry_zmod2]
      let y : B2 _⦋n + 1⦌ := B2.map β.op x
      have hStep : ∀ j : Fin (n + 2),
          barEval (B2.map (SimplexCategory.δ j ≫ β).op x) =
            barEval (B2.map (SimplexCategory.δ j).op y) := fun j ↦ by
        rw [op_comp, ← sset_map_comp]
      simp_rw [hStep, barEval_face_δ y]
      -- Telescoping sum in `ZMod 2`: every `P_k := ∏_{i ≠ k} edgeLabel y i` appears twice!
      let P : Fin (n + 1) → ZMod 2 := fun k ↦ ∏ i ∈ Finset.univ.erase k, edgeLabel y i
      have hSum :
          (∑ j : Fin (n + 2),
            if h0 : j.1 = 0 then P 0
            else if hl : j.1 = n + 1 then P (Fin.last n)
            else P ⟨j.1, by omega⟩ + P ⟨j.1 - 1, by omega⟩) =
          (∑ k : Fin (n + 1), P k) + (∑ k : Fin (n + 1), P k) := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, ↓reduceDIte]
        have hTail :
            (∑ j : Fin (n + 1),
              if h0 : j.succ.1 = 0 then P 0
              else if hl : j.succ.1 = n + 1 then P (Fin.last n)
              else P ⟨j.succ.1, by omega⟩ + P ⟨j.succ.1 - 1, by omega⟩) =
            P (Fin.last n) + ∑ j : Fin n, (P j.succ + P j.castSucc) := by
          rw [Fin.sum_univ_castSucc]
          have hLast : (if h0 : (Fin.last (n + 1)).1 = 0 then P 0
            else if hl : (Fin.last (n + 1)).1 = n + 1 then P (Fin.last n)
            else P ⟨(Fin.last (n + 1)).1, by omega⟩ + P ⟨(Fin.last (n + 1)).1 - 1, by omega⟩) =
            P (Fin.last n) := by
            simp
          have hInit :
              (∑ j : Fin n,
                if h0 : j.castSucc.succ.1 = 0 then P 0
                else if hl : j.castSucc.succ.1 = n + 1 then P (Fin.last n)
                else P ⟨j.castSucc.succ.1, by omega⟩ + P ⟨j.castSucc.succ.1 - 1, by omega⟩) =
              ∑ j : Fin n, (P j.succ + P j.castSucc) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hne0 : j.castSucc.succ.1 ≠ 0 := by change j.1 + 1 ≠ 0; omega
            have hnel : j.castSucc.succ.1 ≠ n + 1 := by change j.1 + 1 ≠ n + 1; omega
            rw [dite_neg' hne0, dite_neg' hnel]
            rfl
          change (∑ j : Fin n, _) + (if h0 : (Fin.last (n + 1)).1 = 0 then P 0
            else if hl : (Fin.last (n + 1)).1 = n + 1 then P (Fin.last n)
            else P ⟨(Fin.last (n + 1)).1, by omega⟩ + P ⟨(Fin.last (n + 1)).1 - 1, by omega⟩) = _
          rw [hInit, hLast, add_comm]
        rw [hTail, Finset.sum_add_distrib]
        have h1 : P 0 + ∑ j : Fin n, P j.succ = ∑ k : Fin (n + 1), P k :=
          (Fin.sum_univ_succ P).symm
        have h2 : (∑ j : Fin n, P j.castSucc) + P (Fin.last n) = ∑ k : Fin (n + 1), P k :=
          (Fin.sum_univ_castSucc P).symm
        calc P 0 + (P (Fin.last n) + (∑ j : Fin n, P j.succ + ∑ j : Fin n, P j.castSucc))
            = (P 0 + ∑ j : Fin n, P j.succ) + ((∑ j : Fin n, P j.castSucc) + P (Fin.last n)) := by ring
          _ = (∑ k : Fin (n + 1), P k) + (∑ k : Fin (n + 1), P k) := by rw [h1, h2]
      change (∑ j : Fin (n + 2),
        if h0 : j.1 = 0 then P 0
        else if hl : j.1 = n + 1 then P (Fin.last n)
        else P ⟨j.1, by omega⟩ + P ⟨j.1 - 1, by omega⟩) = 0
      rw [hSum, zmod2_add_self]⟩
  naturality _ _ f := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    apply Subtype.ext; apply Subtype.ext; funext α
    change barEval (B2.map α.op (B2.map f x)) = barEval (B2.map (α ≫ f.unop).op x)
    rw [op_comp, ← sset_map_comp]; rfl

lemma barCocycle2_app_val (n : ℕ) {k : SimplexCategory} (x : B2.obj (op k)) (α : ⦋n⦌ ⟶ k) :
    ((barCocycle2 n).app (op k) x).1.1 α = barEval (B2.map α.op x) := rfl

/-- Evaluate an `n`-cocycle on `B2` on the unique nondegenerate `n`-simplex `altSimplex n`. -/
def evalAlt {n : ℕ} (c : B2 ⟶ (cocycles (ZMod 2) n : SSet.{0})) : ZMod 2 :=
  (c.app (op ⦋n⦌) (altSimplex n)).1.1 (𝟙 ⦋n⦌)

lemma evalAlt_barCocycle2 (n : ℕ) : evalAlt (barCocycle2 n) = 1 := by
  unfold evalAlt
  rw [barCocycle2_app_val, op_id, sset_map_id, barEval_altSimplex]

lemma evalAlt_zeroCocycle (n : ℕ) : evalAlt (zeroCocycle B2 n) = 0 := rfl

lemma evalAlt_addCocycles {n : ℕ} (c₁ c₂ : B2 ⟶ (cocycles (ZMod 2) n : SSet.{0})) :
    evalAlt (addCocycles c₁ c₂) = evalAlt c₁ + evalAlt c₂ := rfl

lemma evalAlt_smulCocycle {n : ℕ} (a : ZMod 2) (c : B2 ⟶ (cocycles (ZMod 2) n : SSet.{0})) :
    evalAlt (smulCocycle a c) = a * evalAlt c :=
  smulCocycle_app_val a c (altSimplex n) (𝟙 ⦋n⦌)

/-- **Strict Cocycle Rigidity on `B2`:** Every normalized `n`-cocycle `c : B2 ⟶ K(ℤ/2, n)` equals
`smulCocycle (evalAlt c) (barCocycle2 n)` **strictly on the nose**. -/
theorem cocycle_eq_smul_barCocycle2 {n : ℕ} (c : B2 ⟶ (cocycles (ZMod 2) n : SSet.{0})) :
    c = smulCocycle (evalAlt c) (barCocycle2 n) := by
  refine NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  obtain ⟨k⟩ := k
  apply Subtype.ext; apply Subtype.ext; funext α
  rw [smulCocycle_app_val, barCocycle2_app_val]
  have hnat := congrArg (fun z ↦ z.1.1 (𝟙 ⦋n⦌))
    (ConcreteCategory.congr_hom (c.naturality α.op) x)
  simp only [ConcreteCategory.comp_apply] at hnat
  have hL : (c.app (op k) x).1.1 α = (c.app (op ⦋n⦌) (B2.map α.op x)).1.1 (𝟙 ⦋n⦌) := by
    have h1 : ((cocycles (ZMod 2) n : SSet.{0}).map α.op (c.app (op k) x)).1.1 (𝟙 ⦋n⦌) =
        (c.app (op k) x).1.1 α := by
      change (c.app (op k) x).1.1 (𝟙 ⦋n⦌ ≫ α) = _; rw [Category.id_comp]
    exact h1.symm.trans hnat.symm
  rw [hL]
  set y : B2 _⦋n⦌ := B2.map α.op x
  by_cases hAll : ∀ i : Fin n, edgeLabel y i = 1
  · have hy : y = altSimplex n := eq_altSimplex_of_edgeLabel_eq_one y hAll
    rw [hy, barEval_altSimplex, mul_one]; rfl
  · push Not at hAll
    obtain ⟨i, hi⟩ := hAll
    have hi0 : edgeLabel y i = 0 := by
      rcases zmod2_eq_zero_or_one (edgeLabel y i) with h0 | h1
      · exact h0
      · exact absurd h1 hi
    rw [barEval_eq_zero_of_edgeLabel_zero y hi0, mul_zero]
    cases n with
    | zero => exact Fin.elim0 i
    | succ m =>
      have hdeg := b2_degenerate_of_edgeLabel_zero y i hi0
      change (c.app (op ⦋m + 1⦌) y).1.1 (𝟙 ⦋m + 1⦌) = 0
      rw [← hdeg]
      have hnat2 := congrArg (fun z ↦ z.1.1 (𝟙 ⦋m + 1⦌))
        (ConcreteCategory.congr_hom (c.naturality (SimplexCategory.σ i).op)
          (B2.map (SimplexCategory.δ i.succ).op y))
      simp only [ConcreteCategory.comp_apply] at hnat2
      rw [hnat2]
      change (c.app (op ⦋m⦌) _).1.1 (𝟙 ⦋m + 1⦌ ≫ SimplexCategory.σ i) = 0
      rw [Category.id_comp]
      exact (c.app (op ⦋m⦌) _).1.2 (SimplexCategory.σ i) fun hm ↦ by
        have := SimplexCategory.len_le_of_mono (SimplexCategory.σ i)
        change m + 1 ≤ m at this; omega

/-- Strict cup-0 ring structure on `B2`: `τ_p ⌣₀ τ_q = τ_{p + q}` strictly on the nose. -/
theorem barCocycle2_cup0 (p q : ℕ) :
    cupKCocycles (barCocycle2 p) (barCocycle2 q) = barCocycle2 (p + q) := by
  have heval : evalAlt (cupKCocycles (barCocycle2 p) (barCocycle2 q)) = 1 := by
    unfold evalAlt cupKCocycles
    change cupKFun (p := p) (q := q) (k := 0) (N := p + q) rfl _ _ (𝟙 ⦋p + q⦌) = 1
    rw [cupKFun_zero_eq_awCup, Category.comp_id, Category.comp_id,
      barCocycle2_app_val, barCocycle2_app_val]
    have hF : B2.map (frontFace p q).op (altSimplex (p + q)) = altSimplex p := by
      refine eq_altSimplex_of_edgeLabel_eq_one _ fun i ↦ ?_
      rw [b2_map_edgeLabel, altSimplex_map_toAdd]
      change (((i.1 + 1) - i.1 : ℕ) : ZMod 2) = 1; simp
    have hB : B2.map (backFace p q).op (altSimplex (p + q)) = altSimplex q := by
      refine eq_altSimplex_of_edgeLabel_eq_one _ fun i ↦ ?_
      rw [b2_map_edgeLabel, altSimplex_map_toAdd]
      change (((p + (i.1 + 1)) - (p + i.1) : ℕ) : ZMod 2) = 1
      rw [show p + (i.1 + 1) - (p + i.1) = 1 by omega]; simp
    rw [hF, hB, barEval_altSimplex, barEval_altSimplex, mul_one]
  rw [cocycle_eq_smul_barCocycle2 (cupKCocycles (barCocycle2 p) (barCocycle2 q)), heval,
    smulCocycle_one]

/-- The step morphism `⦋n + 1⦌ ⟶ ⦋1⦌` sending `v ≤ k` to `0` and `v > k` to `1`. -/
private def stepHom (n : ℕ) (k : Fin (n + 1)) : ⦋n + 1⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨fun v ↦ if v.1 ≤ k.1 then 0 else 1, fun a b hab ↦ by
    change a.1 ≤ b.1 at hab
    dsimp only
    split_ifs with h1 h2 h3
    · exact le_rfl
    · exact Fin.zero_le _
    · exfalso; omega
    · exact le_rfl⟩

/-- **Homotopy Invariance of `evalAlt`:** Any `SSet.Homotopy` between two `n`-cocycles on `B2`
preserves `evalAlt`. -/
theorem evalAlt_eq_of_homotopy {n : ℕ} {c₁ c₂ : B2 ⟶ (cocycles (ZMod 2) n : SSet.{0})}
    (H : SSet.Homotopy c₁ c₂) : evalAlt c₁ = evalAlt c₂ := by
  let h : B2 ⊗ (Δ[1] : SSet.{0}) ⟶ (cocycles (ZMod 2) n : SSet.{0}) := H.h
  let T : Fin (n + 1) → (B2 ⊗ (Δ[1] : SSet.{0})).obj (op ⦋n + 1⦌) :=
    fun k ↦ (B2.map (SimplexCategory.σ k).op (altSimplex n),
      stdSimplex.objEquiv.symm (stepHom n k))
  -- For each `k`, `cobdry (h (T k)) (𝟙) = 0`.
  have hCoc : ∀ k : Fin (n + 1),
      ∑ j : Fin (n + 2),
        (h.app (op ⦋n⦌) ((B2 ⊗ (Δ[1] : SSet.{0})).map (SimplexCategory.δ j).op (T k))).1.1
          (𝟙 ⦋n⦌) = 0 := by
    intro k
    have h0 := congrFun (h.app (op ⦋n + 1⦌) (T k)).2 (𝟙 ⦋n + 1⦌)
    rw [cobdry_zmod2] at h0
    convert h0 using 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hnat := congrArg (fun z ↦ z.1.1 (𝟙 ⦋n⦌))
      (ConcreteCategory.congr_hom (h.naturality (SimplexCategory.δ j).op) (T k))
    simp only [ConcreteCategory.comp_apply] at hnat
    rw [hnat]
    change (h.app (op ⦋n + 1⦌) (T k)).1.1 (𝟙 ⦋n⦌ ≫ SimplexCategory.δ j) =
      (h.app (op ⦋n + 1⦌) (T k)).1.1 (SimplexCategory.δ j ≫ 𝟙 ⦋n + 1⦌)
    rw [Category.id_comp, Category.comp_id]
  -- Evaluate faces `δ j (T k)`.
  let F : Fin (n + 1) → Fin (n + 2) → ZMod 2 := fun k j ↦
    (h.app (op ⦋n⦌) ((B2 ⊗ (Δ[1] : SSet.{0})).map (SimplexCategory.δ j).op (T k))).1.1 (𝟙 ⦋n⦌)
  -- Interior faces `1 ≤ j ≤ n` with `j ≠ k` and `j ≠ k + 1` vanish by degeneracy!
  have hInteriorZero : ∀ (k : Fin (n + 1)) (j : Fin (n + 2)),
      1 ≤ j.1 → j.1 ≤ n → j.1 ≠ k.1 → j.1 ≠ k.1 + 1 → F k j = 0 := by
    intro k j hj1 hjn hne1 hne2
    cases n with
    | zero => omega
    | succ m =>
      let idx : Fin (m + 1) := ⟨j.1 - 1, by omega⟩
      let face : (B2 ⊗ (Δ[1] : SSet.{0})).obj (op ⦋m + 1⦌) :=
        (B2 ⊗ (Δ[1] : SSet.{0})).map (SimplexCategory.δ j).op (T k)
      have hdeg1 : edgeLabel face.1 idx = 0 := by
        change edgeLabel (B2.map (SimplexCategory.δ j).op
          (B2.map (SimplexCategory.σ k).op (altSimplex (m + 1)))) idx = 0
        rw [sset_map_comp, ← op_comp, b2_map_edgeLabel, altSimplex_map_toAdd]
        have hlo : ((SimplexCategory.δ j ≫ SimplexCategory.σ k).toOrderHom idx.castSucc).1 =
            if j.1 - 1 ≤ k.1 then j.1 - 1 else j.1 - 2 := by
          have hd : ((SimplexCategory.δ j).toOrderHom idx.castSucc).1 = j.1 - 1 := by
            rw [delta_val]; dsimp [idx]; rw [ite_pos' (by omega)]
          change ((SimplexCategory.σ k).toOrderHom ((SimplexCategory.δ j).toOrderHom idx.castSucc)).1 = _
          rw [sigma_val, hd]
          split_ifs <;> omega
        have hhi : ((SimplexCategory.δ j ≫ SimplexCategory.σ k).toOrderHom idx.succ).1 =
            if j.1 - 1 ≤ k.1 then j.1 + 1 else j.1 := by
          have hd : ((SimplexCategory.δ j).toOrderHom idx.succ).1 = j.1 + 1 := by
            rw [delta_val]; dsimp [idx]; rw [ite_neg' (by omega)]; omega
          change ((SimplexCategory.σ k).toOrderHom ((SimplexCategory.δ j).toOrderHom idx.succ)).1 = _
          rw [sigma_val, hd]
          split_ifs <;> omega
        change ((((SimplexCategory.δ j ≫ SimplexCategory.σ k).toOrderHom idx.succ).1 -
          ((SimplexCategory.δ j ≫ SimplexCategory.σ k).toOrderHom idx.castSucc).1 : ℕ) : ZMod 2) = 0
        rw [hlo, hhi]
        split_ifs with hle
        · rw [show j.1 + 1 - (j.1 - 1) = 2 by omega]; decide
        · rw [show j.1 - (j.1 - 2) = 2 by omega]; decide
      have hdeg2 : (SimplexCategory.δ j ≫ stepHom (m + 1) k).toOrderHom idx.castSucc =
          (SimplexCategory.δ j ≫ stepHom (m + 1) k).toOrderHom idx.succ := by
        have h1 : ((SimplexCategory.δ j).toOrderHom idx.castSucc).1 = j.1 - 1 := by
          rw [delta_val]; dsimp [idx]; rw [ite_pos' (by omega)]
        have h2 : ((SimplexCategory.δ j).toOrderHom idx.succ).1 = j.1 + 1 := by
          rw [delta_val]; dsimp [idx]; rw [ite_neg' (by omega)]; omega
        change (if ((SimplexCategory.δ j).toOrderHom idx.castSucc).1 ≤ k.1 then 0 else 1) =
          (if ((SimplexCategory.δ j).toOrderHom idx.succ).1 ≤ k.1 then 0 else 1)
        rw [h1, h2]
        by_cases hlt : j.1 + 1 ≤ k.1
        · rw [ite_pos' (by omega), ite_pos' hlt]
        · rw [ite_neg' (by omega), ite_neg' hlt]
      have hFaceEq : (B2 ⊗ (Δ[1] : SSet.{0})).map (SimplexCategory.σ idx).op
          ((B2 ⊗ (Δ[1] : SSet.{0})).map (SimplexCategory.δ idx.succ).op face) = face := by
        refine Prod.ext (b2_degenerate_of_edgeLabel_zero face.1 idx hdeg1) ?_
        apply stdSimplex.objEquiv.injective
        ext v
        change (((SimplexCategory.σ idx ≫ SimplexCategory.δ idx.succ) ≫
          (SimplexCategory.δ j ≫ stepHom (m + 1) k)).toOrderHom v).1 =
          ((SimplexCategory.δ j ≫ stepHom (m + 1) k).toOrderHom v).1
        let g : ⦋m + 1⦌ ⟶ ⦋m + 1⦌ := SimplexCategory.σ idx ≫ SimplexCategory.δ idx.succ
        have hg : g.toOrderHom v = if v.1 = idx.1 + 1 then idx.castSucc else v := by
          apply Fin.ext
          change ((SimplexCategory.δ idx.succ).toOrderHom ((SimplexCategory.σ idx).toOrderHom v)).1 = _
          rw [delta_val, sigma_val]
          split_ifs <;> first | rfl | (dsimp only [Fin.val_castSucc, Fin.val_succ] at *; omega)
        change ((SimplexCategory.δ j ≫ stepHom (m + 1) k).toOrderHom (g.toOrderHom v)).1 = _
        rw [hg]
        split_ifs with hv
        · have hv' : v = idx.succ := Fin.ext hv
          rw [hv', hdeg2]
        · rfl
      change (h.app (op ⦋m + 1⦌) face).1.1 (𝟙 ⦋m + 1⦌) = 0
      rw [← hFaceEq]
      have hnat := congrArg (fun z ↦ z.1.1 (𝟙 ⦋m + 1⦌))
        (ConcreteCategory.congr_hom (h.naturality (SimplexCategory.σ idx).op)
          ((B2 ⊗ (Δ[1] : SSet.{0})).map (SimplexCategory.δ idx.succ).op face))
      simp only [ConcreteCategory.comp_apply] at hnat
      rw [hnat]
      change (h.app (op ⦋m⦌) _).1.1 (𝟙 ⦋m + 1⦌ ≫ SimplexCategory.σ idx) = 0
      rw [Category.id_comp]
      exact (h.app (op ⦋m⦌) _).1.2 (SimplexCategory.σ idx) fun hm ↦ by
        have := SimplexCategory.len_le_of_mono (SimplexCategory.σ idx)
        change m + 1 ≤ m at this; omega
  -- Boundary cancellations: `F (k + 1) 0 = F k (n + 1)` and `F k (k + 1) = F (k + 1) (k + 1)`.
  have hMatchMid : ∀ k : Fin n, F k.castSucc k.castSucc.succ = F k.succ k.succ.castSucc := by
    intro k
    refine congrArg (fun u ↦ (h.app (op ⦋n⦌) u).1.1 (𝟙 ⦋n⦌)) (Prod.ext ?_ ?_)
    · change B2.map (SimplexCategory.δ k.castSucc.succ).op
          (B2.map (SimplexCategory.σ k.castSucc).op (altSimplex n)) =
        B2.map (SimplexCategory.δ k.succ.castSucc).op
          (B2.map (SimplexCategory.σ k.succ).op (altSimplex n))
      rw [sset_map_comp, sset_map_comp, ← op_comp, ← op_comp,
        SimplexCategory.δ_comp_σ_succ, SimplexCategory.δ_comp_σ_self]
    · apply stdSimplex.objEquiv.injective
      ext v
      change (if ((SimplexCategory.δ k.castSucc.succ).toOrderHom v).1 ≤ k.1 then (0 : Fin 2) else 1).1 =
        (if ((SimplexCategory.δ k.succ.castSucc).toOrderHom v).1 ≤ k.1 + 1 then (0 : Fin 2) else 1).1
      rw [delta_val, delta_val]
      change (if (if v.1 < k.1 + 1 then v.1 else v.1 + 1) ≤ k.1 then (0 : Fin 2) else 1).1 =
        (if (if v.1 < k.1 + 1 then v.1 else v.1 + 1) ≤ k.1 + 1 then (0 : Fin 2) else 1).1
      split_ifs <;> first | rfl | omega
  have hMatchEnd : ∀ k : Fin n, F k.succ 0 = F k.castSucc (Fin.last (n + 1)) := by
    intro k
    cases n with
    | zero => exact Fin.elim0 k
    | succ m =>
      refine congrArg (fun u ↦ (h.app (op ⦋m + 1⦌) u).1.1 (𝟙 ⦋m + 1⦌)) (Prod.ext ?_ ?_)
      · change B2.map (SimplexCategory.δ 0).op
            (B2.map (SimplexCategory.σ k.succ).op (altSimplex (m + 1))) =
          B2.map (SimplexCategory.δ (Fin.last (m + 2))).op
            (B2.map (SimplexCategory.σ k.castSucc).op (altSimplex (m + 1)))
        rw [sset_map_comp, sset_map_comp, ← op_comp, ← op_comp]
        refine b2_ext fun i ↦ ?_
        rw [b2_map_edgeLabel, b2_map_edgeLabel, altSimplex_map_toAdd, altSimplex_map_toAdd]
        have hL : ∀ v : Fin (m + 2),
            ((SimplexCategory.δ 0 ≫ SimplexCategory.σ k.succ).toOrderHom v).1 =
              if v.1 ≤ k.1 then v.1 + 1 else v.1 := by
          intro v
          have hdv : ((SimplexCategory.δ (0 : Fin (m + 3))).toOrderHom v).1 = v.1 + 1 := by
            rw [delta_val]; dsimp; rw [ite_neg' (by omega)]
          change ((SimplexCategory.σ k.succ).toOrderHom ((SimplexCategory.δ 0).toOrderHom v)).1 = _
          rw [sigma_val, hdv]; dsimp only [Fin.val_succ]
          by_cases hle : v.1 ≤ k.1
          · rw [ite_pos' (by omega), ite_pos' hle]
          · rw [ite_neg' (by omega), ite_neg' hle]; omega
        have hR : ∀ v : Fin (m + 2),
            ((SimplexCategory.δ (Fin.last (m + 2)) ≫ SimplexCategory.σ k.castSucc).toOrderHom v).1 =
              if v.1 ≤ k.1 then v.1 else v.1 - 1 := by
          intro v
          have hdv : ((SimplexCategory.δ (Fin.last (m + 2))).toOrderHom v).1 = v.1 := by
            rw [delta_val]; dsimp; rw [ite_pos' v.2]
          change ((SimplexCategory.σ k.castSucc).toOrderHom
            ((SimplexCategory.δ (Fin.last (m + 2))).toOrderHom v)).1 = _
          rw [sigma_val, hdv]
        change ((((SimplexCategory.δ 0 ≫ SimplexCategory.σ k.succ).toOrderHom i.succ).1 -
          ((SimplexCategory.δ 0 ≫ SimplexCategory.σ k.succ).toOrderHom i.castSucc).1 : ℕ) : ZMod 2) =
          ((((SimplexCategory.δ (Fin.last (m + 2)) ≫ SimplexCategory.σ k.castSucc).toOrderHom i.succ).1 -
            ((SimplexCategory.δ (Fin.last (m + 2)) ≫ SimplexCategory.σ k.castSucc).toOrderHom i.castSucc).1 : ℕ) : ZMod 2)
        rw [hL, hL, hR, hR]
        change ((((if i.1 + 1 ≤ k.1 then i.1 + 2 else i.1 + 1) -
          (if i.1 ≤ k.1 then i.1 + 1 else i.1) : ℕ) : ZMod 2)) =
          ((((if i.1 + 1 ≤ k.1 then i.1 + 1 else i.1) -
            (if i.1 ≤ k.1 then i.1 else i.1 - 1) : ℕ) : ZMod 2))
        split_ifs <;> congr 1 <;> omega
      · apply stdSimplex.objEquiv.injective
        ext v
        change (if ((SimplexCategory.δ (0 : Fin (m + 3))).toOrderHom v).1 ≤ k.1 + 1 then (0 : Fin 2) else 1).1 =
          (if ((SimplexCategory.δ (Fin.last (m + 2))).toOrderHom v).1 ≤ k.1 then (0 : Fin 2) else 1).1
        rw [delta_val, delta_val]
        change (if (if v.1 < 0 then v.1 else v.1 + 1) ≤ k.1 + 1 then (0 : Fin 2) else 1).1 =
          (if (if v.1 < m + 2 then v.1 else v.1 + 1) ≤ k.1 then (0 : Fin 2) else 1).1
        split_ifs <;> first | rfl | omega
  have hF00 : F 0 0 = evalAlt c₂ := by
    have heq : (B2 ⊗ (Δ[1] : SSet.{0})).map (SimplexCategory.δ 0).op (T 0) =
        (SSet.ι₁ (X := B2)).app (op ⦋n⦌) (altSimplex n) := by
      refine Prod.ext ?_ ?_
      · change B2.map (SimplexCategory.δ 0).op (B2.map (SimplexCategory.σ 0).op (altSimplex n)) =
          altSimplex n
        have h0c : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
        rw [sset_map_comp, ← op_comp, h0c, SimplexCategory.δ_comp_σ_self, op_id, sset_map_id]
      · apply stdSimplex.objEquiv.injective
        ext v
        have hdv : ((SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom v).1 = v.1 + 1 := by
          rw [delta_val]; dsimp; rw [ite_neg' (by omega)]
        change (if ((SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom v).1 ≤ 0 then (0 : Fin 2) else 1).1 = (1 : Fin 2).1
        rw [hdv, ite_neg' (by omega)]
    dsimp only [F]; rw [heq]
    have hcomp := congrArg (fun z ↦ z.1.1 (𝟙 ⦋n⦌))
      (ConcreteCategory.congr_hom (NatTrans.congr_app H.h₁ (op ⦋n⦌)) (altSimplex n))
    exact hcomp
  have hFll : F (Fin.last n) (Fin.last (n + 1)) = evalAlt c₁ := by
    have heq : (B2 ⊗ (Δ[1] : SSet.{0})).map (SimplexCategory.δ (Fin.last (n + 1))).op
        (T (Fin.last n)) = (SSet.ι₀ (X := B2)).app (op ⦋n⦌) (altSimplex n) := by
      refine Prod.ext ?_ ?_
      · change B2.map (SimplexCategory.δ (Fin.last (n + 1))).op
          (B2.map (SimplexCategory.σ (Fin.last n)).op (altSimplex n)) = altSimplex n
        rw [sset_map_comp, ← op_comp]
        have h1 : Fin.last (n + 1) = (Fin.last n).succ := Fin.ext rfl
        rw [h1, SimplexCategory.δ_comp_σ_succ, op_id, sset_map_id]
      · apply stdSimplex.objEquiv.injective
        ext v
        have hdv : ((SimplexCategory.δ (Fin.last (n + 1))).toOrderHom v).1 = v.1 := by
          rw [delta_val]; dsimp; rw [ite_pos' v.2]
        change (if ((SimplexCategory.δ (Fin.last (n + 1))).toOrderHom v).1 ≤ n then (0 : Fin 2) else 1).1 = (0 : Fin 2).1
        rw [hdv]
        have hle : v.1 ≤ n := Nat.le_of_lt_succ v.2
        rw [ite_pos' hle]
    dsimp only [F]; rw [heq]
    have hcomp := congrArg (fun z ↦ z.1.1 (𝟙 ⦋n⦌))
      (ConcreteCategory.congr_hom (NatTrans.congr_app H.h₀ (op ⦋n⦌)) (altSimplex n))
    exact hcomp
  -- Sum `hCoc k` over all `k : Fin (n + 1)`.
  have hTot : ∑ k : Fin (n + 1), ∑ j : Fin (n + 2), F k j = 0 :=
    Finset.sum_eq_zero fun k _ ↦ hCoc k
  -- Simplify each inner sum to only `{0, last, k.castSucc, k.succ}`.
  have hRow : ∀ k : Fin (n + 1),
      ∑ j : Fin (n + 2), F k j =
        (if k.1 = 0 then 0 else F k 0) +
        (if k.1 = n then 0 else F k (Fin.last (n + 1))) +
        F k k.castSucc + F k k.succ := by
    intro k
    have hSub :
        ∑ j : Fin (n + 2), F k j =
        ∑ j ∈ ({0, Fin.last (n + 1), k.castSucc, k.succ} : Finset (Fin (n + 2))), F k j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hNot ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at hNot
      exact hInteriorZero k j (by have := hNot.1; change j.1 ≠ 0 at this; omega)
        (by have := hNot.2.1; change j.1 ≠ n + 1 at this; have := j.2; omega)
        hNot.2.2.1 hNot.2.2.2
    rw [hSub]
    by_cases hk0 : k.1 = 0
    · have hk : k = 0 := Fin.ext hk0; subst hk
      by_cases hn0 : n = 0
      · subst hn0
        have hSet : ({0, Fin.last 1, (0 : Fin 1).castSucc, (0 : Fin 1).succ} : Finset (Fin 2)) =
            {0, 1} := by decide
        rw [hSet, Finset.sum_pair (by decide)]
        simp
      · have hSet : ({0, Fin.last (n + 1), (0 : Fin (n + 1)).castSucc, (0 : Fin (n + 1)).succ} :
            Finset (Fin (n + 2))) = {0, (0 : Fin (n + 1)).succ, Fin.last (n + 1)} := by
          ext x
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          change _ ↔ x.1 = 0 ∨ x.1 = 1 ∨ x.1 = n + 1
          change (x.1 = 0 ∨ x.1 = n + 1 ∨ x.1 = 0 ∨ x.1 = 1) ↔ _
          omega
        have h0Not : (0 : Fin (n + 2)) ∉ ({(0 : Fin (n + 1)).succ, Fin.last (n + 1)} : Finset _) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          change ¬ (0 = 1 ∨ 0 = n + 1); omega
        have h1Ne : (0 : Fin (n + 1)).succ ≠ Fin.last (n + 1) := by
          intro h; have := congrArg Fin.val h; change 1 = n + 1 at this; omega
        rw [hSet, Finset.sum_insert h0Not, Finset.sum_pair h1Ne]
        have h0n : (0 : Fin (n + 1)).1 ≠ n := by change 0 ≠ n; omega
        rw [ite_pos' (Fin.val_zero _), zero_add, ite_neg' h0n]
        have : (0 : Fin (n + 1)).castSucc = 0 := rfl
        rw [this]; ring
    · by_cases hkn : k.1 = n
      · have hk : k = Fin.last n := Fin.ext hkn; subst hk
        have hSet : ({0, Fin.last (n + 1), (Fin.last n).castSucc, (Fin.last n).succ} :
            Finset (Fin (n + 2))) = {0, (Fin.last n).castSucc, Fin.last (n + 1)} := by
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          change (x.1 = 0 ∨ x.1 = n + 1 ∨ x.1 = n ∨ x.1 = n + 1) ↔ x.1 = 0 ∨ x.1 = n ∨ x.1 = n + 1
          omega
        have h0Not : (0 : Fin (n + 2)) ∉ ({(Fin.last n).castSucc, Fin.last (n + 1)} : Finset _) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          change ¬ (0 = n ∨ 0 = n + 1); omega
        have hNe : (Fin.last n).castSucc ≠ Fin.last (n + 1) := by
          intro h; have := congrArg Fin.val h; change n = n + 1 at this; omega
        rw [hSet, Finset.sum_insert h0Not, Finset.sum_pair hNe]
        simp only [Fin.val_last, ↓reduceIte, add_zero]
        rw [ite_neg' (by simpa using hk0)]
        have : (Fin.last n).succ = Fin.last (n + 1) := Fin.ext rfl
        rw [this]; ring
      · have h1 : (0 : Fin (n + 2)) ∉ ({Fin.last (n + 1), k.castSucc, k.succ} : Finset _) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          change ¬ (0 = n + 1 ∨ 0 = k.1 ∨ 0 = k.1 + 1); omega
        have h2 : Fin.last (n + 1) ∉ ({k.castSucc, k.succ} : Finset _) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          change ¬ (n + 1 = k.1 ∨ n + 1 = k.1 + 1); omega
        have h3 : k.castSucc ≠ k.succ := ne_of_lt Fin.castSucc_lt_succ
        rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_pair h3,
          ite_neg' hk0, ite_neg' hkn]; ring
  simp_rw [hRow, Finset.sum_add_distrib] at hTot
  -- Compute the four sums!
  have hS1 : (∑ k : Fin (n + 1), if k.1 = 0 then 0 else F k 0) =
      ∑ k : Fin n, F k.succ 0 := by
    rw [Fin.sum_univ_succ]; simp
  have hS2 : (∑ k : Fin (n + 1), if k.1 = n then 0 else F k (Fin.last (n + 1))) =
      ∑ k : Fin n, F k.castSucc (Fin.last (n + 1)) := by
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_last, ↓reduceIte, add_zero]
    exact Finset.sum_congr rfl fun k _ ↦ ite_neg' (ne_of_lt k.2)
  have hS12 : (∑ k : Fin (n + 1), if k.1 = 0 then 0 else F k 0) +
      (∑ k : Fin (n + 1), if k.1 = n then 0 else F k (Fin.last (n + 1))) = 0 := by
    rw [hS1, hS2, Finset.sum_congr rfl fun k _ ↦ hMatchEnd k, zmod2_add_self]
  have hS3 : (∑ k : Fin (n + 1), F k k.castSucc) =
      F 0 0 + ∑ k : Fin n, F k.succ k.succ.castSucc := Fin.sum_univ_succ _
  have hS4 : (∑ k : Fin (n + 1), F k k.succ) =
      (∑ k : Fin n, F k.castSucc k.castSucc.succ) + F (Fin.last n) (Fin.last (n + 1)) := by
    rw [Fin.sum_univ_castSucc]
    have : (Fin.last n).succ = Fin.last (n + 1) := Fin.ext rfl
    rw [this]
  rw [hS12, zero_add, hS3, hS4, Finset.sum_congr rfl fun k _ ↦ hMatchMid k] at hTot
  have hTot' : F 0 0 + F (Fin.last n) (Fin.last (n + 1)) +
      ((∑ k : Fin n, F k.succ k.succ.castSucc) + (∑ k : Fin n, F k.succ k.succ.castSucc)) = 0 := by
    rw [← hTot]; ring
  rw [zmod2_add_self, add_zero, hF00, hFll] at hTot'
  exact ((zmod2_eq_iff_add_eq_zero _ _).2 (by rw [add_comm]; exact hTot'))

/-- Exact additive isomorphism `H^n(B(ℤ/2); ℤ/2) ≃+ ℤ/2` for all `n : ℕ`. -/
def mod2CohomologyB2Equiv (n : ℕ) : Mod2Cohomology B2 n ≃+ ZMod 2 where
  toFun := Quotient.lift evalAlt fun _ _ ⟨H⟩ ↦ evalAlt_eq_of_homotopy H
  invFun a := Quotient.mk _ (smulCocycle a (barCocycle2 n))
  left_inv x := by
    refine Quotient.inductionOn x fun c ↦ ?_
    change Quotient.mk _ (smulCocycle (evalAlt c) (barCocycle2 n)) = Quotient.mk _ c
    rw [← cocycle_eq_smul_barCocycle2 c]
  right_inv a := by
    change evalAlt (smulCocycle a (barCocycle2 n)) = a
    rw [evalAlt_smulCocycle, evalAlt_barCocycle2, mul_one]
  map_add' x y := by
    refine Quotient.inductionOn₂ x y fun c₁ c₂ ↦ ?_
    exact evalAlt_addCocycles c₁ c₂

lemma mod2CohomologyB2Equiv_mk (n : ℕ) (c : B2 ⟶ (cocycles (ZMod 2) n : SSet.{0})) :
    mod2CohomologyB2Equiv n (Quotient.mk _ c) = evalAlt c := rfl

lemma mod2CohomologyB2Equiv_barCocycle2 (n : ℕ) :
    mod2CohomologyB2Equiv n (Quotient.mk _ (barCocycle2 n)) = 1 :=
  evalAlt_barCocycle2 n

lemma barCocycle2_class_ne_zero (n : ℕ) :
    (Quotient.mk _ (barCocycle2 n) : Mod2Cohomology B2 n) ≠ (0 : Mod2Cohomology B2 n) := by
  intro h
  have h1 := congrArg (mod2CohomologyB2Equiv n) h
  rw [mod2CohomologyB2Equiv_barCocycle2, map_zero] at h1
  exact absurd h1 (by decide)

/-! ### Section 2: Exact Binomial Action `Sq^i(τ_n) = C(n, i) · τ_{n + i}` -/

/-- `(b + 1)`-tuples of natural numbers summing to `a`. -/
private def tuplesWithSum (b a : ℕ) : Finset (Fin (b + 1) → ℕ) :=
  ((Finset.univ : Finset (Fin (b + 1) → Fin (a + 1))).filter
    (fun f ↦ ∑ j : Fin (b + 1), (f j).1 = a)).image (fun f j ↦ (f j).1)

private lemma mem_tuplesWithSum {b a : ℕ} {g : Fin (b + 1) → ℕ} :
    g ∈ tuplesWithSum b a ↔ ∑ j : Fin (b + 1), g j = a := by
  simp only [tuplesWithSum, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, hf, rfl⟩; exact hf
  · intro hg
    have hle : ∀ j, g j < a + 1 := fun j ↦ by
      have := Finset.single_le_sum (f := g) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      omega
    exact ⟨fun j ↦ ⟨g j, hle j⟩, hg, rfl⟩

private lemma card_tuplesWithSum (b a : ℕ) : (tuplesWithSum b a).card = Nat.choose (a + b) b := by
  induction b generalizing a with
  | zero =>
    have hEq : tuplesWithSum 0 a = {fun _ ↦ a} := by
      ext g
      rw [mem_tuplesWithSum, Finset.mem_singleton, Fin.sum_univ_one]
      exact ⟨fun h ↦ funext fun j ↦ by fin_cases j; exact h, fun h ↦ by rw [h]⟩
    rw [hEq, Finset.card_singleton, Nat.choose_zero_right]
  | succ b ih =>
    have hPart : (tuplesWithSum (b + 1) a).card =
        ∑ x ∈ Finset.range (a + 1), (tuplesWithSum b (a - x)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij
        (fun g hg ↦ ⟨g (Fin.last (b + 1)), fun j : Fin (b + 1) ↦ g j.castSucc⟩)
        (fun g hg ↦ by
          have hsum := mem_tuplesWithSum.1 hg
          rw [Fin.sum_univ_castSucc] at hsum
          refine Finset.mem_sigma.2 ⟨Finset.mem_range.2 (by dsimp only; omega),
            mem_tuplesWithSum.2 (by dsimp only; omega)⟩)
        (fun g₁ _ g₂ _ hEq ↦ by
          have hlast : g₁ (Fin.last (b + 1)) = g₂ (Fin.last (b + 1)) :=
            congrArg Sigma.fst hEq
          have hinit : (fun j : Fin (b + 1) ↦ g₁ j.castSucc) = (fun j : Fin (b + 1) ↦ g₂ j.castSucc) := by
            have := eq_of_heq (Sigma.mk.inj_iff.1 hEq).2
            exact this
          funext j
          refine Fin.lastCases hlast (fun i ↦ congrFun hinit i) j)
        (fun ⟨x, g'⟩ hp ↦ by
          obtain ⟨hx, hg'⟩ := Finset.mem_sigma.1 hp
          have hxle : x ≤ a := Nat.lt_succ_iff.1 (Finset.mem_range.1 hx)
          have hsum' := mem_tuplesWithSum.1 hg'
          refine ⟨Fin.snoc g' x, mem_tuplesWithSum.2 ?_, ?_⟩
          · rw [Fin.sum_univ_castSucc]
            simp only [Fin.snoc_castSucc, Fin.snoc_last]; dsimp only at hsum'; omega
          · refine Sigma.ext (by simp [Fin.snoc_last]) (heq_of_eq ?_)
            funext j; simp [Fin.snoc_castSucc])
    rw [hPart]
    simp_rw [ih]
    have hRev : ∑ x ∈ Finset.range (a + 1), Nat.choose (a - x + b) b =
        ∑ y ∈ Finset.range (a + 1), Nat.choose (y + b) b := by
      refine Finset.sum_bij (fun x _ ↦ a - x)
        (fun x hx ↦ Finset.mem_range.2 (by have := Finset.mem_range.1 hx; omega))
        (fun x₁ hx₁ x₂ hx₂ h ↦ by
          have := Finset.mem_range.1 hx₁; have := Finset.mem_range.1 hx₂; omega)
        (fun y hy ↦ ⟨a - y, Finset.mem_range.2 (by have := Finset.mem_range.1 hy; omega),
          by have := Finset.mem_range.1 hy; omega⟩)
        (fun _ _ ↦ rfl)
    rw [hRev]
    have hHockey : ∀ m : ℕ, ∑ y ∈ Finset.range (m + 1), Nat.choose (y + b) b =
        Nat.choose (m + (b + 1)) (b + 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, ihm, add_comm (Nat.choose (m + (b + 1)) (b + 1)),
          show m + 1 + (b + 1) = (m + (b + 1)) + 1 by omega,
          show m + 1 + b = m + (b + 1) by omega, Nat.choose_succ_succ]
    exact hHockey a

/-- A subset `S ⊆ Fin (N + 1)` of size `n + 1` has `barEval (faceOfFinset S ≫ altSimplex N) = 1`
iff every consecutive gap in `S` is odd. -/
private lemma barEval_faceOfFinset_altSimplex_iff {N n : ℕ}
    (S : Finset (Fin (N + 1))) (hS : S.card = n + 1) :
    barEval (B2.map (faceOfFinset S hS).op (altSimplex N)) = 1 ↔
      ∀ j : Fin n, Odd ((S.orderEmbOfFin hS j.succ).1 - (S.orderEmbOfFin hS j.castSucc).1) := by
  rw [barEval_eq_one_iff]
  constructor
  · intro hEq j
    have hj := congrArg (fun x : B2 _⦋n⦌ ↦ edgeLabel x j) hEq
    rw [b2_map_edgeLabel, altSimplex_map_toAdd, altSimplex_edgeLabel] at hj
    change ((((S.orderEmbOfFin hS j.succ).1 - (S.orderEmbOfFin hS j.castSucc).1 : ℕ) : ZMod 2)) = 1 at hj
    rw [← Nat.not_even_iff_odd]
    intro hEv
    rcases hEv with ⟨t, ht⟩
    rw [ht] at hj
    have : ((t + t : ℕ) : ZMod 2) = 0 := by push_cast; exact zmod2_add_self _
    exact absurd (this.symm.trans hj) (by decide)
  · intro hOdd
    refine eq_altSimplex_of_edgeLabel_eq_one _ fun j ↦ ?_
    rw [b2_map_edgeLabel, altSimplex_map_toAdd]
    change ((((S.orderEmbOfFin hS j.succ).1 - (S.orderEmbOfFin hS j.castSucc).1 : ℕ) : ZMod 2)) = 1
    rcases hOdd j with ⟨t, ht⟩
    rw [ht]; push_cast
    have : (2 : ZMod 2) = 0 := by decide
    simp [this]

/-- Helper: given `I ⊆ Fin (N + 1)` of size `k + 1` with sorted elements `a 0 < ... < a k`,
its `k + 2` gap lengths `(g 0, ..., g (k + 1))`. -/
private def gapOfFinset {N k : ℕ} (I : Finset (Fin (N + 1))) (hI : I.card = k + 1)
    (r : Fin (k + 2)) : ℕ :=
  if h0 : r.1 = 0 then
    (I.orderEmbOfFin hI ⟨0, by omega⟩).1
  else if hl : r.1 = k + 1 then
    N - (I.orderEmbOfFin hI ⟨k, by omega⟩).1
  else
    (I.orderEmbOfFin hI ⟨r.1, by omega⟩).1 - (I.orderEmbOfFin hI ⟨r.1 - 1, by omega⟩).1 - 1

/-- Reconstruct `I ⊆ Fin (N + 1)` of size `k + 1` from a `(k + 2)`-tuple `g` summing to `N - k`. -/
private def finsetOfGap {N k : ℕ} (g : Fin (k + 2) → ℕ)
    (hsum : ∑ r : Fin (k + 2), g r = N - k) (hk : k ≤ N) :
    Finset (Fin (N + 1)) :=
  (Finset.univ : Finset (Fin (k + 1))).image fun j ↦
    ⟨j.1 + ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ r.1 ≤ j.1), g r, by
      have hle : ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ r.1 ≤ j.1), g r ≤
          ∑ r : Fin (k + 2), g r :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      omega⟩

private lemma finsetOfGap_orderEmb {N k : ℕ} (g : Fin (k + 2) → ℕ)
    (hsum : ∑ r : Fin (k + 2), g r = N - k) (hk : k ≤ N) :
    let pos : Fin (k + 1) → Fin (N + 1) := fun j ↦
      ⟨j.1 + ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ r.1 ≤ j.1), g r, by
        have hle := Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.filter (fun r : Fin (k + 2) ↦ r.1 ≤ j.1))
          (f := g) fun _ ↦ Nat.zero_le _
        omega⟩
    StrictMono pos ∧ (finsetOfGap g hsum hk).card = k + 1 := by
  intro pos
  have hMono : StrictMono pos := by
    intro a b hab
    change a.1 + ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ r.1 ≤ a.1), g r <
      b.1 + ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ r.1 ≤ b.1), g r
    have hSub : Finset.univ.filter (fun r : Fin (k + 2) ↦ r.1 ≤ a.1) ⊆
        Finset.univ.filter (fun r : Fin (k + 2) ↦ r.1 ≤ b.1) := fun r hr ↦
      Finset.mem_filter.2 ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.1 hr).2 (le_of_lt hab)⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := g) hSub fun _ _ _ ↦ Nat.zero_le _
    change a.1 < b.1 at hab
    omega
  refine ⟨hMono, ?_⟩
  change (Finset.univ.image pos).card = k + 1
  rw [Finset.card_image_of_injective _ hMono.injective, Finset.card_univ, Fintype.card_fin]

private lemma gapOfFinset_sum {N k : ℕ} (I : Finset (Fin (N + 1))) (hI : I.card = k + 1) :
    ∑ r : Fin (k + 2), gapOfFinset I hI r = N - k := by
  let a := fun j : Fin (k + 1) ↦ (I.orderEmbOfFin hI j).1
  have haMono : ∀ j : Fin k, a j.castSucc + 1 ≤ a j.succ := fun j ↦
    (I.orderEmbOfFin hI).strictMono Fin.castSucc_lt_succ
  have hltSelf : ∀ j : Fin (k + 1), j.1 ≤ a j := fun j ↦ by
    obtain ⟨j, hj⟩ := j
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ihj =>
      have hstep : a ⟨j, by omega⟩ + 1 ≤ a ⟨j + 1, hj⟩ := haMono ⟨j, by omega⟩
      have hprev := ihj (by omega)
      dsimp only at hprev ⊢; omega
  have hPart : ∀ m : ℕ, (hm : m ≤ k) →
      ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ r.1 ≤ m), gapOfFinset I hI r =
        a ⟨m, by omega⟩ - m := by
    intro m hm
    induction m with
    | zero =>
      have hEq : Finset.univ.filter (fun r : Fin (k + 2) ↦ r.1 ≤ 0) = {0} := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]; change r.1 ≤ 0 ↔ r.1 = 0; omega
      rw [hEq, Finset.sum_singleton]; unfold gapOfFinset; rw [dite_pos' (Fin.val_zero _)]; simp [a]
    | succ m ihm =>
      let r1 : Fin (k + 2) := ⟨m + 1, by omega⟩
      have hSplit : Finset.univ.filter (fun r : Fin (k + 2) ↦ r.1 ≤ m + 1) =
          insert r1 (Finset.univ.filter (fun r : Fin (k + 2) ↦ r.1 ≤ m)) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, r1]; omega
      have hNotMem : r1 ∉ Finset.univ.filter (fun r : Fin (k + 2) ↦ r.1 ≤ m) := by
        simp [r1]
      rw [hSplit, Finset.sum_insert hNotMem, ihm (by omega)]
      have hg : gapOfFinset I hI r1 = a ⟨m + 1, by omega⟩ - a ⟨m, by omega⟩ - 1 := by
        unfold gapOfFinset
        rw [dite_neg' (by dsimp [r1]; omega), dite_neg' (by dsimp [r1]; omega)]
        rfl
      rw [hg]
      have hstep : a ⟨m, by omega⟩ + 1 ≤ a ⟨m + 1, by omega⟩ := haMono ⟨m, by omega⟩
      have hbase : m ≤ a ⟨m, by omega⟩ := hltSelf ⟨m, by omega⟩
      omega
  rw [Fin.sum_univ_castSucc]
  have hInit : ∑ r : Fin (k + 1), gapOfFinset I hI r.castSucc =
      ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ r.1 ≤ k), gapOfFinset I hI r := by
    refine Finset.sum_bij (fun r _ ↦ r.castSucc)
      (fun r _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.le_of_lt_succ r.2⟩)
      (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)
      (fun r hr ↦ ⟨⟨r.1, by have := (Finset.mem_filter.1 hr).2; omega⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hInit, hPart k le_rfl]
  have hLast : gapOfFinset I hI (Fin.last (k + 1)) = N - a ⟨k, by omega⟩ := by
    unfold gapOfFinset
    rw [dite_neg' (by simp), dite_pos' (by simp)]
  rw [hLast]
  have haLe : a ⟨k, by omega⟩ ≤ N := Nat.le_of_lt_succ (I.orderEmbOfFin hI _).2
  have haGe : k ≤ a ⟨k, by omega⟩ := hltSelf ⟨k, by omega⟩
  omega

/-- The gap length `gapOfFinset I hI r` equals the cardinality of the `r`-th gap block
`{v ∉ I | rankBefore I v = r}`. -/
private lemma card_gapBlock {N k : ℕ} (I : Finset (Fin (N + 1))) (hI : I.card = k + 1)
    (r : Fin (k + 2)) :
    (Finset.univ.filter fun v : Fin (N + 1) ↦ v ∉ I ∧ rankBefore I v = r.1).card =
      gapOfFinset I hI r := by
  let a := fun j : Fin (k + 1) ↦ I.orderEmbOfFin hI j
  have hMemI : ∀ v : Fin (N + 1), v ∈ I ↔ ∃ j : Fin (k + 1), a j = v := fun v ↦ by
    have h := Finset.range_orderEmbOfFin I hI
    change v ∈ (I : Set _) ↔ _
    rw [← h]; rfl
  have hRank : ∀ v : Fin (N + 1),
      rankBefore I v = (Finset.univ.filter fun j : Fin (k + 1) ↦ a j < v).card := by
    intro v
    unfold rankBefore
    refine Finset.card_bij (fun x hx ↦ Classical.choose ((hMemI x).1 (Finset.mem_filter.1 hx).1))
      (fun x hx ↦ by
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        rw [Classical.choose_spec ((hMemI x).1 (Finset.mem_filter.1 hx).1)]
        exact (Finset.mem_filter.1 hx).2)
      (fun x₁ hx₁ x₂ hx₂ hEq ↦ by
        rw [← Classical.choose_spec ((hMemI x₁).1 (Finset.mem_filter.1 hx₁).1),
          ← Classical.choose_spec ((hMemI x₂).1 (Finset.mem_filter.1 hx₂).1), hEq])
      (fun j hj ↦ ⟨a j, Finset.mem_filter.2 ⟨Finset.orderEmbOfFin_mem I hI j,
        (Finset.mem_filter.1 hj).2⟩,
        (I.orderEmbOfFin hI).injective (Classical.choose_spec ((hMemI (a j)).1
          (Finset.orderEmbOfFin_mem I hI j)))⟩)
  have hBlockIff : ∀ v : Fin (N + 1),
      (v ∉ I ∧ rankBefore I v = r.1) ↔
        if h0 : r.1 = 0 then v.1 < (a ⟨0, by omega⟩).1
        else if hl : r.1 = k + 1 then (a ⟨k, by omega⟩).1 < v.1
        else (a ⟨r.1 - 1, by omega⟩).1 < v.1 ∧ v.1 < (a ⟨r.1, by omega⟩).1 := by
    intro v
    rw [hRank]
    have hCount : ∀ (t : ℕ) (ht : t ≤ k + 1),
        (Finset.univ.filter fun j : Fin (k + 1) ↦ a j < v).card = t ↔
          (∀ j : Fin (k + 1), j.1 < t → a j < v) ∧ (∀ j : Fin (k + 1), t ≤ j.1 → v ≤ a j) := by
      intro t ht
      constructor
      · intro hc
        have hEq : Finset.univ.filter (fun j : Fin (k + 1) ↦ a j < v) =
            Finset.univ.filter (fun j : Fin (k + 1) ↦ j.1 < t) := by
          have hCardT : (Finset.univ.filter fun j : Fin (k + 1) ↦ j.1 < t).card = t := by
            have h1 : Finset.univ.filter (fun j : Fin (k + 1) ↦ j.1 < t) =
                (Finset.range t).attach.image fun x ↦ ⟨x.1, by have := Finset.mem_range.1 x.2; omega⟩ := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach, Subtype.exists, Finset.mem_range]
              exact ⟨fun h ↦ ⟨j.1, h, Fin.ext rfl⟩, fun ⟨x, hx, hEq⟩ ↦ by rw [← hEq]; exact hx⟩
            rw [h1, Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (congrArg Fin.val h))]
            simp
          by_contra hne
          have hSub : ∀ S₁ S₂ : Finset (Fin (k + 1)),
              (∀ j₁ ∈ S₁, ∀ j₂ : Fin (k + 1), j₂ < j₁ → j₂ ∈ S₁) →
              (∀ j₁ ∈ S₂, ∀ j₂ : Fin (k + 1), j₂ < j₁ → j₂ ∈ S₂) →
              S₁.card = S₂.card → S₁ = S₂ := by
            intro S₁ S₂ hD1 hD2 hC
            by_cases h12 : S₁ ⊆ S₂
            · exact Finset.eq_of_subset_of_card_le h12 (le_of_eq hC.symm)
            · rw [Finset.not_subset] at h12
              obtain ⟨x, hx1, hx2⟩ := h12
              have h21 : S₂ ⊆ S₁ := fun y hy2 ↦ by
                by_contra hy1
                rcases lt_or_ge y x with hlt | hge
                · exact hy1 (hD1 x hx1 y hlt)
                · rcases eq_or_lt_of_le hge with rfl | hgt
                  · exact hx2 hy2
                  · exact hx2 (hD2 y hy2 x hgt)
              exact (Finset.eq_of_subset_of_card_le h21 (le_of_eq hC)).symm
          exact hne (hSub _ _
            (fun j₁ hj₁ j₂ hlt ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _,
              lt_trans ((I.orderEmbOfFin hI).strictMono hlt) (Finset.mem_filter.1 hj₁).2⟩)
            (fun j₁ hj₁ j₂ hlt ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _,
              lt_trans hlt (Finset.mem_filter.1 hj₁).2⟩)
            (hc.trans hCardT.symm))
        constructor
        · intro j hj
          have := Finset.ext_iff.1 hEq j
          exact (Finset.mem_filter.1 (this.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩))).2
        · intro j hj
          by_contra hlt; push Not at hlt
          have := Finset.ext_iff.1 hEq j
          have := (Finset.mem_filter.1 (this.1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩))).2
          omega
      · rintro ⟨h1, h2⟩
        have hEq : Finset.univ.filter (fun j : Fin (k + 1) ↦ a j < v) =
            Finset.univ.filter (fun j : Fin (k + 1) ↦ j.1 < t) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun hlt ↦ by by_contra hge; exact not_le_of_gt hlt (h2 j (not_lt.1 hge)), h1 j⟩
        rw [hEq]
        have h1' : Finset.univ.filter (fun j : Fin (k + 1) ↦ j.1 < t) =
            (Finset.range t).attach.image fun x ↦ ⟨x.1, by have := Finset.mem_range.1 x.2; omega⟩ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          exact ⟨fun h ↦ ⟨j.1, h, Fin.ext rfl⟩, fun ⟨x, hx, hEq⟩ ↦ by rw [← hEq]; exact hx⟩
        rw [h1', Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (congrArg Fin.val h))]
        simp
    rw [hCount r.1 (Nat.le_of_lt_succ r.2)]
    by_cases h0 : r.1 = 0
    · rw [dite_pos' h0]
      constructor
      · rintro ⟨hvI, _, h2⟩
        have hle := h2 ⟨0, by omega⟩ (by omega)
        exact lt_of_le_of_ne hle fun hEq ↦ hvI (Fin.ext hEq ▸ Finset.orderEmbOfFin_mem I hI _)
      · intro hlt
        refine ⟨fun hvI ↦ ?_, fun j hj ↦ by omega, fun j _ ↦ le_of_lt (lt_of_lt_of_le hlt
          ((I.orderEmbOfFin hI).monotone (by change 0 ≤ j.1; omega)))⟩
        obtain ⟨j, rfl⟩ := (hMemI v).1 hvI
        have := (I.orderEmbOfFin hI).monotone (show (⟨0, by omega⟩ : Fin (k + 1)) ≤ j from Nat.zero_le _)
        change (a ⟨0, by omega⟩).1 ≤ (a j).1 at this; omega
    · rw [dite_neg' h0]
      by_cases hl : r.1 = k + 1
      · rw [dite_pos' hl]
        constructor
        · rintro ⟨_, h1, _⟩; exact h1 ⟨k, by omega⟩ (by omega)
        · intro hgt
          refine ⟨fun hvI ↦ ?_, fun j _ ↦ lt_of_le_of_lt
            ((I.orderEmbOfFin hI).monotone (by change j.1 ≤ k; omega)) hgt,
            fun j hj ↦ by have := j.2; omega⟩
          obtain ⟨j, rfl⟩ := (hMemI v).1 hvI
          have := (I.orderEmbOfFin hI).monotone (show j ≤ ⟨k, by omega⟩ from Nat.le_of_lt_succ j.2)
          change (a j).1 ≤ (a ⟨k, by omega⟩).1 at this; omega
      · rw [dite_neg' hl]
        constructor
        · rintro ⟨hvI, h1, h2⟩
          refine ⟨h1 ⟨r.1 - 1, by omega⟩ (by dsimp only; omega), ?_⟩
          have hle := h2 ⟨r.1, by omega⟩ (by dsimp only; omega)
          exact lt_of_le_of_ne hle fun hEq ↦ hvI (Fin.ext hEq ▸ Finset.orderEmbOfFin_mem I hI _)
        · rintro ⟨hlo, hhi⟩
          refine ⟨fun hvI ↦ ?_, fun j hj ↦ lt_of_le_of_lt ((I.orderEmbOfFin hI).monotone
              (by change j.1 ≤ r.1 - 1; omega)) hlo,
            fun j hj ↦ le_of_lt (lt_of_lt_of_le hhi ((I.orderEmbOfFin hI).monotone
              (by change r.1 ≤ j.1; omega)))⟩
          obtain ⟨j, rfl⟩ := (hMemI v).1 hvI
          by_cases hj : j.1 < r.1
          · have := (I.orderEmbOfFin hI).monotone (show j ≤ ⟨r.1 - 1, by omega⟩ from by change j.1 ≤ r.1 - 1; omega)
            change (a j).1 ≤ (a ⟨r.1 - 1, by omega⟩).1 at this; omega
          · have := (I.orderEmbOfFin hI).monotone (show ⟨r.1, by omega⟩ ≤ j from by change r.1 ≤ j.1; omega)
            change (a ⟨r.1, by omega⟩).1 ≤ (a j).1 at this; omega
  have hFiltEq :
      (Finset.univ.filter fun v : Fin (N + 1) ↦ v ∉ I ∧ rankBefore I v = r.1) =
      if h0 : r.1 = 0 then
        (Finset.range (a ⟨0, by omega⟩).1).attach.image fun x ↦ ⟨x.1, by have := Finset.mem_range.1 x.2; have := (a ⟨0, by omega⟩).2; omega⟩
      else if hl : r.1 = k + 1 then
        (Finset.range (N - (a ⟨k, by omega⟩).1)).attach.image fun x ↦
          ⟨(a ⟨k, by omega⟩).1 + 1 + x.1, by have := Finset.mem_range.1 x.2; omega⟩
      else
        (Finset.range ((a ⟨r.1, by omega⟩).1 - (a ⟨r.1 - 1, by omega⟩).1 - 1)).attach.image fun x ↦
          ⟨(a ⟨r.1 - 1, by omega⟩).1 + 1 + x.1, by
            have := Finset.mem_range.1 x.2; have := (a ⟨r.1, by omega⟩).2; omega⟩ := by
    ext v
    rw [Finset.mem_filter, hBlockIff v]
    by_cases h0 : r.1 = 0
    · rw [dite_pos' h0, dite_pos' h0]
      simp only [Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
        Subtype.exists, Finset.mem_range]
      exact ⟨fun h ↦ ⟨v.1, h, Fin.ext rfl⟩, fun ⟨x, hx, hEq⟩ ↦ by rw [← hEq]; exact hx⟩
    · rw [dite_neg' h0, dite_neg' h0]
      by_cases hl : r.1 = k + 1
      · rw [dite_pos' hl, dite_pos' hl]
        simp only [Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
          Subtype.exists, Finset.mem_range]
        exact ⟨fun h ↦ ⟨v.1 - (a ⟨k, by omega⟩).1 - 1, by have := v.2; omega,
          Fin.ext (by dsimp; omega)⟩, fun ⟨x, _, hEq⟩ ↦ by rw [← hEq]; dsimp; omega⟩
      · rw [dite_neg' hl, dite_neg' hl]
        simp only [Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
          Subtype.exists, Finset.mem_range]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨v.1 - (a ⟨r.1 - 1, by omega⟩).1 - 1, by omega,
          Fin.ext (by dsimp; omega)⟩, fun ⟨x, hx, hEq⟩ ↦ by rw [← hEq]; dsimp; omega⟩
  rw [hFiltEq]
  unfold gapOfFinset
  by_cases h0 : r.1 = 0
  · rw [dite_pos' h0, dite_pos' h0, Finset.card_image_of_injective _ (fun _ _ h ↦
      Subtype.ext (congrArg Fin.val h))]; simp [a]
  · rw [dite_neg' h0, dite_neg' h0]
    by_cases hl : r.1 = k + 1
    · rw [dite_pos' hl, dite_pos' hl, Finset.card_image_of_injective _ (fun _ _ h ↦
        Subtype.ext (by have := congrArg Fin.val h; dsimp at this; omega))]; simp [a]
    · rw [dite_neg' hl, dite_neg' hl, Finset.card_image_of_injective _ (fun _ _ h ↦
        Subtype.ext (by have := congrArg Fin.val h; dsimp at this; omega))]; simp [a]

/-- `(evenFaceSet I).card = (k + 1) + ∑_{r even} gapOfFinset I hI r`. -/
private lemma card_evenFaceSet_eq_sum_even_gaps {N k : ℕ} (I : Finset (Fin (N + 1)))
    (hI : I.card = k + 1) :
    (evenFaceSet I).card =
      (k + 1) + ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ Even r.1), gapOfFinset I hI r := by
  have hSplit : evenFaceSet I =
      I ∪ (Finset.univ.filter fun v : Fin (N + 1) ↦ v ∉ I ∧ Even (rankBefore I v)) := by
    ext v; simp only [mem_evenFaceSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]; tauto
  have hDisj : Disjoint I (Finset.univ.filter fun v : Fin (N + 1) ↦ v ∉ I ∧ Even (rankBefore I v)) :=
    Finset.disjoint_left.2 fun v hv1 hv2 ↦ (Finset.mem_filter.1 hv2).2.1 hv1
  rw [hSplit, Finset.card_union_of_disjoint hDisj, hI]
  congr 1
  have hBiUnion :
      (Finset.univ.filter fun v : Fin (N + 1) ↦ v ∉ I ∧ Even (rankBefore I v)) =
      (Finset.univ.filter fun r : Fin (k + 2) ↦ Even r.1).biUnion
        (fun r ↦ Finset.univ.filter fun v : Fin (N + 1) ↦ v ∉ I ∧ rankBefore I v = r.1) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · rintro ⟨hv, hEv⟩
      have hle : rankBefore I v ≤ k + 1 := by
        rw [← hI]; exact Finset.card_le_card (Finset.filter_subset _ _)
      exact ⟨⟨rankBefore I v, by omega⟩, hEv, hv, rfl⟩
    · rintro ⟨r, hEv, hv, hEq⟩
      exact ⟨hv, hEq ▸ hEv⟩
  rw [hBiUnion, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun r _ ↦ card_gapBlock I hI r
  · intro r₁ _ r₂ _ hne
    exact Finset.disjoint_left.2 fun v hv1 hv2 ↦
      hne (Fin.ext ((Finset.mem_filter.1 hv1).2.2.symm.trans (Finset.mem_filter.1 hv2).2.2))

/-- Both `evenFaceSet I` and `oddFaceSet I` have all-odd consecutive gaps iff every interior gap
`gapOfFinset I hI r` (`1 ≤ r ≤ k`) is even! -/
private lemma both_odd_gaps_iff_interior_even {N k p q : ℕ} (I : Finset (Fin (N + 1)))
    (hI : I.card = k + 1) (hE : (evenFaceSet I).card = p + 1) (hO : (oddFaceSet I).card = q + 1) :
    (barEval (B2.map (faceOfFinset (evenFaceSet I) hE).op (altSimplex N)) = 1 ∧
     barEval (B2.map (faceOfFinset (oddFaceSet I) hO).op (altSimplex N)) = 1) ↔
      ∀ r : Fin (k + 2), 1 ≤ r.1 → r.1 ≤ k → Even (gapOfFinset I hI r) := by
  rw [barEval_faceOfFinset_altSimplex_iff, barEval_faceOfFinset_altSimplex_iff]
  have hAdjGap : ∀ (d : ℕ) (S : Finset (Fin (N + 1))) (hS : S.card = d + 1),
      (∀ j : Fin d, Odd ((S.orderEmbOfFin hS j.succ).1 - (S.orderEmbOfFin hS j.castSucc).1)) ↔
      (∀ u ∈ S, ∀ v ∈ S, u < v → (∀ w : Fin (N + 1), u < w → w < v → w ∉ S) →
        Odd (v.1 - u.1)) := by
    intro d S hS
    constructor
    · intro hOdd u hu v hv huv hBetween
      have hu' : u ∈ (S : Set _) := hu
      have hv' : v ∈ (S : Set _) := hv
      rw [← Finset.range_orderEmbOfFin S hS] at hu' hv'
      obtain ⟨iu, rfl⟩ := hu'
      obtain ⟨iv, rfl⟩ := hv'
      have hlt : iu < iv := (S.orderEmbOfFin hS).lt_iff_lt.1 huv
      have hsucc : iv.1 = iu.1 + 1 := by
        by_contra hne
        have hmid : iu.1 + 1 < iv.1 := by omega
        let im : Fin (d + 1) := ⟨iu.1 + 1, by have := iv.2; omega⟩
        exact hBetween (S.orderEmbOfFin hS im)
          ((S.orderEmbOfFin hS).strictMono (by change iu.1 < iu.1 + 1; omega))
          ((S.orderEmbOfFin hS).strictMono (by change iu.1 + 1 < iv.1; omega))
          (Finset.orderEmbOfFin_mem S hS im)
      let j : Fin d := ⟨iu.1, by have := iv.2; omega⟩
      have h1 : j.castSucc = iu := Fin.ext rfl
      have h2 : j.succ = iv := Fin.ext hsucc.symm
      rw [← h1, ← h2]; exact hOdd j
    · intro hAll j
      refine hAll _ (Finset.orderEmbOfFin_mem S hS j.castSucc) _
        (Finset.orderEmbOfFin_mem S hS j.succ)
        ((S.orderEmbOfFin hS).strictMono Fin.castSucc_lt_succ) fun w hw1 hw2 hwS ↦ ?_
      have hw' : w ∈ (S : Set _) := hwS
      rw [← Finset.range_orderEmbOfFin S hS] at hw'
      obtain ⟨iw, rfl⟩ := hw'
      have h1 := (S.orderEmbOfFin hS).lt_iff_lt.1 hw1
      have h2 := (S.orderEmbOfFin hS).lt_iff_lt.1 hw2
      change j.1 < iw.1 at h1; change iw.1 < j.1 + 1 at h2; omega
  rw [hAdjGap p (evenFaceSet I) hE, hAdjGap q (oddFaceSet I) hO]
  let a := fun j : Fin (k + 1) ↦ I.orderEmbOfFin hI j
  have hRankBetween : ∀ (r : Fin (k + 2)) (hr1 : 1 ≤ r.1) (hrk : r.1 ≤ k) (w : Fin (N + 1)),
      a ⟨r.1 - 1, by omega⟩ < w → w < a ⟨r.1, by omega⟩ → w ∉ I ∧ rankBefore I w = r.1 := by
    intro r hr1 hrk w hw1 hw2
    have hwNotI : w ∉ I := by
      intro hwI
      have hw' : w ∈ (I : Set _) := hwI
      rw [← Finset.range_orderEmbOfFin I hI] at hw'
      obtain ⟨jw, rfl⟩ := hw'
      have h1 := (I.orderEmbOfFin hI).lt_iff_lt.1 hw1
      have h2 := (I.orderEmbOfFin hI).lt_iff_lt.1 hw2
      change r.1 - 1 < jw.1 at h1; change jw.1 < r.1 at h2; omega
    refine ⟨hwNotI, ?_⟩
    unfold rankBefore
    have hEq : I.filter (· < w) =
        (Finset.univ.filter fun j : Fin (k + 1) ↦ j.1 < r.1).image a := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hxI, hxw⟩
        have hx' : x ∈ (I : Set _) := hxI
        rw [← Finset.range_orderEmbOfFin I hI] at hx'
        obtain ⟨jx, rfl⟩ := hx'
        refine ⟨jx, ?_, rfl⟩
        by_contra hge; push Not at hge
        have := (I.orderEmbOfFin hI).monotone (show (⟨r.1, by omega⟩ : Fin (k + 1)) ≤ jx from hge)
        exact not_lt_of_ge this (lt_trans hxw hw2)
      · rintro ⟨j, hj, rfl⟩
        exact ⟨Finset.orderEmbOfFin_mem I hI j, lt_of_le_of_lt
          ((I.orderEmbOfFin hI).monotone (by change j.1 ≤ r.1 - 1; omega)) hw1⟩
    rw [hEq, Finset.card_image_of_injective _ (I.orderEmbOfFin hI).injective]
    have hCard : (Finset.univ.filter fun j : Fin (k + 1) ↦ j.1 < r.1) =
        (Finset.range r.1).attach.image fun x ↦ ⟨x.1, by have := Finset.mem_range.1 x.2; omega⟩ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      exact ⟨fun h ↦ ⟨j.1, h, Fin.ext rfl⟩, fun ⟨x, hx, hEq⟩ ↦ by rw [← hEq]; exact hx⟩
    rw [hCard, Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (congrArg Fin.val h))]
    simp
  constructor
  · rintro ⟨hEvOdd, hOdOdd⟩ r hr1 hrk
    let u := a ⟨r.1 - 1, by omega⟩
    let v := a ⟨r.1, by omega⟩
    have huv : u < v := (I.orderEmbOfFin hI).strictMono (by change r.1 - 1 < r.1; omega)
    have hgap : gapOfFinset I hI r = v.1 - u.1 - 1 := by
      unfold gapOfFinset
      rw [dite_neg' (by omega), dite_neg' (by omega)]
    have hOddDiff : Odd (v.1 - u.1) := by
      rcases Nat.even_or_odd r.1 with hrE | hrO
      · refine hOdOdd u (mem_oddFaceSet.2 (Or.inl (Finset.orderEmbOfFin_mem I hI _)))
          v (mem_oddFaceSet.2 (Or.inl (Finset.orderEmbOfFin_mem I hI _))) huv fun w hw1 hw2 hwO ↦ ?_
        obtain ⟨hwNotI, hwRank⟩ := hRankBetween r hr1 hrk w hw1 hw2
        rcases mem_oddFaceSet.1 hwO with hI' | hOd
        · exact hwNotI hI'
        · rw [hwRank] at hOd; exact Nat.not_odd_iff_even.2 hrE hOd
      · refine hEvOdd u (mem_evenFaceSet.2 (Or.inl (Finset.orderEmbOfFin_mem I hI _)))
          v (mem_evenFaceSet.2 (Or.inl (Finset.orderEmbOfFin_mem I hI _))) huv fun w hw1 hw2 hwE ↦ ?_
        obtain ⟨hwNotI, hwRank⟩ := hRankBetween r hr1 hrk w hw1 hw2
        rcases mem_evenFaceSet.1 hwE with hI' | hEv
        · exact hwNotI hI'
        · rw [hwRank] at hEv; exact Nat.not_even_iff_odd.2 hrO hEv
    rw [hgap]
    rcases hOddDiff with ⟨t, ht⟩
    exact ⟨t, by omega⟩
  · intro hIntEven
    have hBoth : ∀ (isEv : Bool) (u v : Fin (N + 1)),
        (if isEv then u ∈ evenFaceSet I else u ∈ oddFaceSet I) →
        (if isEv then v ∈ evenFaceSet I else v ∈ oddFaceSet I) →
        u < v →
        (∀ w : Fin (N + 1), u < w → w < v → ¬ (if isEv then w ∈ evenFaceSet I else w ∈ oddFaceSet I)) →
        Odd (v.1 - u.1) := by
      intro isEv u v hu hv huv hNoBetween
      by_cases hAdj : v.1 = u.1 + 1
      · rw [hAdj, Nat.add_sub_cancel_left]; exact ⟨0, rfl⟩
      · -- There is a witness `w` strictly between `u` and `v`; it cannot be in `I` (since `I ⊆ S`)!
        have hNotEmpty : ∃ w : Fin (N + 1), u < w ∧ w < v :=
          ⟨⟨u.1 + 1, by have := v.2; omega⟩, by change u.1 < u.1 + 1; omega, by change u.1 + 1 < v.1; omega⟩
        obtain ⟨w₀, hw0u, hw0v⟩ := hNotEmpty
        have hwNotI : ∀ w : Fin (N + 1), u < w → w < v → w ∉ I := fun w hw1 hw2 hwI ↦ by
          apply hNoBetween w hw1 hw2
          cases isEv
          · exact mem_oddFaceSet.2 (Or.inl hwI)
          · exact mem_evenFaceSet.2 (Or.inl hwI)
        -- `w₀ ∉ I` and `w₀ ∉ S`, so `u` and `v` must be consecutive elements of `I`!
        have huI : u ∈ I := by
          by_contra huNotI
          have hRankEq : rankBefore I w₀ = rankBefore I u := by
            unfold rankBefore
            congr 1; ext x
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hxI, hxw⟩
              refine ⟨hxI, lt_of_le_of_ne ?_ (fun hEq ↦ huNotI (hEq ▸ hxI))⟩
              by_contra hgt; push Not at hgt
              exact hwNotI x hgt (lt_trans hxw hw0v) hxI
            · rintro ⟨hxI, hxu⟩; exact ⟨hxI, lt_trans hxu hw0u⟩
          apply hNoBetween w₀ hw0u hw0v
          cases isEv
          · simp only [Bool.false_eq_true, ↓reduceIte] at hu ⊢
            rcases mem_oddFaceSet.1 hu with h | h
            · exact absurd h huNotI
            · exact mem_oddFaceSet.2 (Or.inr (hRankEq ▸ h))
          · simp only [↓reduceIte] at hu ⊢
            rcases mem_evenFaceSet.1 hu with h | h
            · exact absurd h huNotI
            · exact mem_evenFaceSet.2 (Or.inr (hRankEq ▸ h))
        have hvI : v ∈ I := by
          by_contra hvNotI
          have hRankEq : rankBefore I w₀ = rankBefore I v := by
            unfold rankBefore
            congr 1; ext x
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hxI, hxw⟩; exact ⟨hxI, lt_trans hxw hw0v⟩
            · rintro ⟨hxI, hxv⟩
              refine ⟨hxI, ?_⟩
              by_contra hge; push Not at hge
              rcases eq_or_lt_of_le hge with rfl | hgt
              · exact hwNotI w₀ hw0u hw0v hxI
              · exact hwNotI x (lt_trans hw0u hgt) hxv hxI
          apply hNoBetween w₀ hw0u hw0v
          cases isEv
          · simp only [Bool.false_eq_true, ↓reduceIte] at hv ⊢
            rcases mem_oddFaceSet.1 hv with h | h
            · exact absurd h hvNotI
            · exact mem_oddFaceSet.2 (Or.inr (hRankEq ▸ h))
          · simp only [↓reduceIte] at hv ⊢
            rcases mem_evenFaceSet.1 hv with h | h
            · exact absurd h hvNotI
            · exact mem_evenFaceSet.2 (Or.inr (hRankEq ▸ h))
        have hu' : u ∈ (I : Set _) := huI
        have hv' : v ∈ (I : Set _) := hvI
        rw [← Finset.range_orderEmbOfFin I hI] at hu' hv'
        obtain ⟨iu, rfl⟩ := hu'
        obtain ⟨iv, rfl⟩ := hv'
        have hlt : iu < iv := (I.orderEmbOfFin hI).lt_iff_lt.1 huv
        have hsucc : iv.1 = iu.1 + 1 := by
          by_contra hne
          let im : Fin (k + 1) := ⟨iu.1 + 1, by have := iv.2; omega⟩
          exact hwNotI (a im) ((I.orderEmbOfFin hI).strictMono (by change iu.1 < iu.1 + 1; omega))
            ((I.orderEmbOfFin hI).strictMono (by change iu.1 + 1 < iv.1; omega))
            (Finset.orderEmbOfFin_mem I hI im)
        let r : Fin (k + 2) := ⟨iv.1, by have := iv.2; omega⟩
        have hEvGap := hIntEven r (by dsimp [r]; omega) (by dsimp [r]; have := iv.2; omega)
        have hgapEq : gapOfFinset I hI r = (a iv).1 - (a iu).1 - 1 := by
          unfold gapOfFinset
          have hr1 : r.1 = iv.1 := rfl
          rw [dite_neg' (by omega), dite_neg' (by have := iv.2; omega)]
          have h1 : (⟨r.1, by omega⟩ : Fin (k + 1)) = iv := Fin.ext rfl
          have h2 : (⟨r.1 - 1, by omega⟩ : Fin (k + 1)) = iu := Fin.ext (by change iv.1 - 1 = iu.1; omega)
          rw [h1, h2]
        rw [hgapEq] at hEvGap
        rcases hEvGap with ⟨t, ht⟩
        have hlt' : (a iu).1 < (a iv).1 := huv
        dsimp only [a] at hlt' ht
        exact ⟨t, by omega⟩
    exact ⟨fun u hu v hv huv hB ↦ hBoth true u v hu hv huv hB,
      fun u hu v hv huv hB ↦ hBoth false u v hu hv huv hB⟩

/-- Lucas mod-2 congruence in `ZMod 2`: `C(n, i) = C(n % 2, i % 2) * C(n / 2, i / 2)`. -/
private lemma choose_zmod2_lucas (n i : ℕ) :
    (Nat.choose n i : ZMod 2) =
      ((Nat.choose (n % 2) (i % 2) : ZMod 2) * (Nat.choose (n / 2) (i / 2) : ZMod 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := n) (k := i)
  rw [← ZMod.natCast_eq_natCast_iff] at h
  push_cast at h
  exact h

/-- **Exact Binomial Action of ALL Steenrod Squares on `B(ℤ/2)`**:
`barCocycle2 n ≫ steenrodSq i n = smulCocycle (Nat.choose n i : ZMod 2) (barCocycle2 (n + i))`
**strictly on the nose** for EVERY `i, n : ℕ`! -/
theorem barCocycle2_comp_steenrodSq (i n : ℕ) :
    barCocycle2 n ≫ steenrodSq i n =
      smulCocycle (Nat.choose n i : ZMod 2) (barCocycle2 (n + i)) := by
  classical
  rw [cocycle_eq_smul_barCocycle2 (barCocycle2 n ≫ steenrodSq i n)]
  congr 1
  unfold evalAlt
  change steenrodSqFun i n ((barCocycle2 n).app (op ⦋n + i⦌) (altSimplex (n + i))).1.1
    (𝟙 ⦋n + i⦌) = (Nat.choose n i : ZMod 2)
  by_cases hir : i ≤ n
  · unfold steenrodSqFun
    rw [dite_pos' hir]
    unfold cupKFun
    set k := n - i
    have hnk : n = k + i := by omega
    have hNi : n + i = k + 2 * i := by omega
    -- Filter to subsets `I` where the term is `1`.
    let goodI : Finset (Finset (Fin (n + i + 1))) :=
      Finset.univ.filter fun I ↦
        ∃ hI : I.card = k + 1 ∧ (evenFaceSet I).card = n + 1,
          let hO := card_oddFaceSet_of_card_evenFaceSet (p := n) (q := n) (k := k) (N := n + i)
            (by omega) hI.1 hI.2
          barEval (B2.map (faceOfFinset (evenFaceSet I) hI.2).op (altSimplex (n + i))) = 1 ∧
          barEval (B2.map (faceOfFinset (oddFaceSet I) hO).op (altSimplex (n + i))) = 1
    have hSumCard :
        (∑ I : Finset (Fin (n + i + 1)),
          if h : I.card = k + 1 ∧ (evenFaceSet I).card = n + 1 then
            ((barCocycle2 n).app (op ⦋n + i⦌) (altSimplex (n + i))).1.1
              (faceOfFinset (evenFaceSet I) h.2 ≫ 𝟙 ⦋n + i⦌) *
            ((barCocycle2 n).app (op ⦋n + i⦌) (altSimplex (n + i))).1.1
              (faceOfFinset (oddFaceSet I)
                (card_oddFaceSet_of_card_evenFaceSet (by omega) h.1 h.2) ≫ 𝟙 ⦋n + i⦌)
          else 0) = (goodI.card : ZMod 2) := by
      have hTerm : ∀ I : Finset (Fin (n + i + 1)),
          (if h : I.card = k + 1 ∧ (evenFaceSet I).card = n + 1 then
            ((barCocycle2 n).app (op ⦋n + i⦌) (altSimplex (n + i))).1.1
              (faceOfFinset (evenFaceSet I) h.2 ≫ 𝟙 ⦋n + i⦌) *
            ((barCocycle2 n).app (op ⦋n + i⦌) (altSimplex (n + i))).1.1
              (faceOfFinset (oddFaceSet I)
                (card_oddFaceSet_of_card_evenFaceSet (by omega) h.1 h.2) ≫ 𝟙 ⦋n + i⦌)
          else 0) = if I ∈ goodI then (1 : ZMod 2) else 0 := by
        intro I
        by_cases h : I.card = k + 1 ∧ (evenFaceSet I).card = n + 1
        · rw [dite_pos' h, Category.comp_id, Category.comp_id, barCocycle2_app_val,
            barCocycle2_app_val]
          have hO := card_oddFaceSet_of_card_evenFaceSet (p := n) (q := n) (k := k) (N := n + i)
            (by omega) h.1 h.2
          have hMem : I ∈ goodI ↔
              barEval (B2.map (faceOfFinset (evenFaceSet I) h.2).op (altSimplex (n + i))) = 1 ∧
              barEval (B2.map (faceOfFinset (oddFaceSet I) hO).op (altSimplex (n + i))) = 1 := by
            simp [goodI, h]
          rcases zmod2_eq_zero_or_one
              (barEval (B2.map (faceOfFinset (evenFaceSet I) h.2).op (altSimplex (n + i)))) with hE0 | hE1 <;>
          rcases zmod2_eq_zero_or_one
              (barEval (B2.map (faceOfFinset (oddFaceSet I) hO).op (altSimplex (n + i)))) with hO0 | hO1
          · rw [hE0, hO0, mul_zero, ite_neg' (by rw [hMem]; simp [hE0])]
          · rw [hE0, hO1, zero_mul, ite_neg' (by rw [hMem]; simp [hE0])]
          · rw [hE1, hO0, mul_zero, ite_neg' (by rw [hMem]; simp [hO0])]
          · rw [hE1, hO1, mul_one, ite_pos' (hMem.2 ⟨hE1, hO1⟩)]
        · rw [dite_neg' h, ite_neg' (by simp [goodI, h])]
      rw [Finset.sum_congr rfl fun I _ ↦ hTerm I, Finset.sum_boole, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
    rw [hSumCard]
    -- Biject `goodI` with the set `goodGaps` of `(k + 2)`-tuples `g` summing to `2i` with
    -- even-indexed sum `i` and all interior `g_1, ..., g_k` even.
    let goodGaps : Finset (Fin (k + 2) → ℕ) :=
      (tuplesWithSum (k + 1) (2 * i)).filter fun g ↦
        (∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ Even r.1), g r = i) ∧
        (∀ r : Fin (k + 2), 1 ≤ r.1 → r.1 ≤ k → Even (g r))
    have hBijGaps : goodI.card = goodGaps.card := by
      refine Finset.card_bij
        (fun I hI ↦ gapOfFinset I (Classical.choose (Finset.mem_filter.1 hI).2).1)
        (fun I hI ↦ by
          have hCond := Classical.choose (Finset.mem_filter.1 hI).2
          have hBoth := Classical.choose_spec (Finset.mem_filter.1 hI).2
          have hSum := gapOfFinset_sum I hCond.1
          have hEv := card_evenFaceSet_eq_sum_even_gaps I hCond.1
          have hO := card_oddFaceSet_of_card_evenFaceSet (p := n) (q := n) (k := k) (N := n + i)
            (by omega) hCond.1 hCond.2
          have hInt := (both_odd_gaps_iff_interior_even I hCond.1 hCond.2 hO).1 hBoth
          have hCardEv : (evenFaceSet I).card = n + 1 := hCond.2
          have hEvEqI : ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ Even r.1),
              gapOfFinset I hCond.1 r = i := by omega
          refine Finset.mem_filter.2 ⟨mem_tuplesWithSum.2 (by omega), hEvEqI, hInt⟩)
        (fun I₁ hI₁ I₂ hI₂ hEq ↦ by
          have h1 := (Classical.choose (Finset.mem_filter.1 hI₁).2).1
          have h2 := (Classical.choose (Finset.mem_filter.1 hI₂).2).1
          -- Two subsets of the same cardinality with identical gaps are identical!
          have hEmbEq : ∀ j : Fin (k + 1), (I₁.orderEmbOfFin h1 j).1 = (I₂.orderEmbOfFin h2 j).1 := by
            intro j
            obtain ⟨j, hj⟩ := j
            induction j with
            | zero =>
              have hg0 := congrFun hEq ⟨0, by omega⟩
              simp only [gapOfFinset, ↓reduceDIte] at hg0; exact hg0
            | succ j ihj =>
              have hgp := congrFun hEq ⟨j + 1, by omega⟩
              simp only [gapOfFinset, show j + 1 ≠ 0 by omega, show j + 1 ≠ k + 1 by omega,
                ↓reduceDIte] at hgp
              have hprev := ihj (by omega)
              have hm1 := (I₁.orderEmbOfFin h1).strictMono (show (⟨j, by omega⟩ : Fin (k + 1)) < ⟨j + 1, by omega⟩ from Nat.lt_succ_self j)
              have hm2 := (I₂.orderEmbOfFin h2).strictMono (show (⟨j, by omega⟩ : Fin (k + 1)) < ⟨j + 1, by omega⟩ from Nat.lt_succ_self j)
              change (I₁.orderEmbOfFin h1 ⟨j, by omega⟩).1 < (I₁.orderEmbOfFin h1 ⟨j + 1, by omega⟩).1 at hm1
              change (I₂.orderEmbOfFin h2 ⟨j, by omega⟩).1 < (I₂.orderEmbOfFin h2 ⟨j + 1, by omega⟩).1 at hm2
              dsimp at hgp; omega
          have hEmb : I₁.orderEmbOfFin h1 = I₂.orderEmbOfFin h2 :=
            RelEmbedding.ext fun j ↦ Fin.ext (hEmbEq j)
          have hR1 := Finset.range_orderEmbOfFin I₁ h1
          have hR2 := Finset.range_orderEmbOfFin I₂ h2
          rw [hEmb, hR2] at hR1
          exact Finset.coe_injective hR1.symm)
        (fun g hg ↦ by
          obtain ⟨hgSum, hgEv, hgInt⟩ := Finset.mem_filter.1 hg
          have hsum' : ∑ r : Fin (k + 2), g r = (n + i) - k := by
            rw [mem_tuplesWithSum.1 hgSum]; omega
          let I := finsetOfGap g hsum' (by omega)
          have ⟨hMono, hCardI⟩ := finsetOfGap_orderEmb g hsum' (by omega)
          let pos : Fin (k + 1) → Fin (n + i + 1) := fun j ↦
            ⟨j.1 + ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ r.1 ≤ j.1), g r, by
              have hle := Finset.sum_le_univ_sum_of_nonneg
                (s := Finset.univ.filter (fun r : Fin (k + 2) ↦ r.1 ≤ j.1))
                (f := g) fun _ ↦ Nat.zero_le _
              omega⟩
          have hEmb : I.orderEmbOfFin hCardI = OrderEmbedding.ofStrictMono pos hMono := by
            symm; refine Finset.orderEmbOfFin_unique' hCardI fun j ↦ ?_
            exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩
          have hGapEq : gapOfFinset I hCardI = g := by
            funext r
            unfold gapOfFinset
            by_cases h0 : r.1 = 0
            · rw [dite_pos' h0]
              have hv := congrArg (fun e : Fin (k + 1) ↪o Fin (n + i + 1) ↦ (e ⟨0, by omega⟩).1) hEmb
              rw [hv]; dsimp [pos]
              have hF0 : Finset.univ.filter (fun s : Fin (k + 2) ↦ s.1 ≤ 0) = {0} := by
                ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                  Fin.ext_iff]; change s.1 ≤ 0 ↔ s.1 = 0; omega
              change 0 + ∑ s ∈ Finset.univ.filter (fun s : Fin (k + 2) ↦ s.1 ≤ 0), g s = g r
              rw [hF0, Finset.sum_singleton, zero_add]; congr 1; exact Fin.ext h0.symm
            · rw [dite_neg' h0]
              by_cases hl : r.1 = k + 1
              · rw [dite_pos' hl]
                have hv := congrArg (fun e : Fin (k + 1) ↪o Fin (n + i + 1) ↦ (e ⟨k, by omega⟩).1) hEmb
                rw [hv]; dsimp [pos]
                have hPart : (∑ s ∈ Finset.univ.filter (fun s : Fin (k + 2) ↦ s.1 ≤ k), g s) +
                    g (Fin.last (k + 1)) = ∑ s : Fin (k + 2), g s := by
                  rw [Fin.sum_univ_castSucc]; congr 1
                  refine Finset.sum_bij (fun s hs ↦ ⟨s.1, by have := (Finset.mem_filter.1 hs).2; omega⟩)
                    (fun _ _ ↦ Finset.mem_univ _)
                    (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; exact this))
                    (fun s _ ↦ ⟨s.castSucc, Finset.mem_filter.2 ⟨Finset.mem_univ _,
                      Nat.le_of_lt_succ s.2⟩, rfl⟩)
                    (fun _ _ ↦ rfl)
                have hrl : r = Fin.last (k + 1) := Fin.ext hl
                rw [hrl]; omega
              · rw [dite_neg' hl]
                have hv1 := congrArg (fun e : Fin (k + 1) ↪o Fin (n + i + 1) ↦ (e ⟨r.1, by omega⟩).1) hEmb
                have hv0 := congrArg (fun e : Fin (k + 1) ↪o Fin (n + i + 1) ↦ (e ⟨r.1 - 1, by omega⟩).1) hEmb
                rw [hv1, hv0]; dsimp [pos]
                have hSplit : Finset.univ.filter (fun s : Fin (k + 2) ↦ s.1 ≤ r.1) =
                    insert r (Finset.univ.filter (fun s : Fin (k + 2) ↦ s.1 ≤ r.1 - 1)) := by
                  ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                    Fin.ext_iff]; omega
                have hNotMem : r ∉ Finset.univ.filter (fun s : Fin (k + 2) ↦ s.1 ≤ r.1 - 1) := by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
                rw [hSplit, Finset.sum_insert hNotMem]; omega
          have hECard : (evenFaceSet I).card = n + 1 := by
            rw [card_evenFaceSet_eq_sum_even_gaps I hCardI, hGapEq, hgEv]; omega
          have hOCard := card_oddFaceSet_of_card_evenFaceSet (p := n) (q := n) (k := k) (N := n + i)
            (by omega) hCardI hECard
          have hBoth := (both_odd_gaps_iff_interior_even I hCardI hECard hOCard).2 (by
            rw [hGapEq]; exact hgInt)
          refine ⟨I, Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨hCardI, hECard⟩, hBoth⟩, ?_⟩
          exact hGapEq)
    rw [hBijGaps]
    -- Now compute `(goodGaps.card : ZMod 2)` by parity of `k` and compare via Lucas's theorem!
    have hSumEO : ∀ g : Fin (k + 2) → ℕ,
        (∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ Even r.1), g r) +
        (∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ Odd r.1), g r) =
        ∑ r : Fin (k + 2), g r := fun g ↦ by
      rw [← Finset.sum_union (Finset.disjoint_left.2 fun r h1 h2 ↦
        Nat.not_even_iff_odd.2 (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2)]
      congr 1; ext s
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Nat.even_or_odd s.1
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · -- Case A: `k = 2 * m` is even!
      have hk2m : k = 2 * m := by omega
      have hEvEq : ∀ g : Fin (k + 2) → ℕ,
          ∑ j : Fin (m + 1), g ⟨2 * j.1, by omega⟩ =
            ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ Even r.1), g r := fun g ↦
        Finset.sum_bij (fun j _ ↦ ⟨2 * j.1, by omega⟩)
          (fun j _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨j.1, by dsimp; omega⟩⟩)
          (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun r hr ↦ by obtain ⟨t, ht⟩ := (Finset.mem_filter.1 hr).2
                         exact ⟨⟨t, by have := r.2; omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
          (fun _ _ ↦ rfl)
      have hOdEq : ∀ g : Fin (k + 2) → ℕ,
          ∑ j : Fin (m + 1), g ⟨2 * j.1 + 1, by omega⟩ =
            ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ Odd r.1), g r := fun g ↦
        Finset.sum_bij (fun j _ ↦ ⟨2 * j.1 + 1, by omega⟩)
          (fun j _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨j.1, rfl⟩⟩)
          (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun r hr ↦ by obtain ⟨t, ht⟩ := (Finset.mem_filter.1 hr).2
                         exact ⟨⟨t, by have := r.2; omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
          (fun _ _ ↦ rfl)
      have hCardA : goodGaps.card = (tuplesWithSum m (i / 2)).card * (tuplesWithSum m (i / 2)).card := by
        rw [← Finset.card_product]
        refine Finset.card_bij
          (fun g _ ↦ (fun j : Fin (m + 1) ↦ g ⟨2 * j.1, by omega⟩ / 2,
                      fun j : Fin (m + 1) ↦ g ⟨2 * j.1 + 1, by omega⟩ / 2))
          (fun g hg ↦ by
            obtain ⟨hgSum, hgEv, hgInt⟩ := Finset.mem_filter.1 hg
            have hTot := mem_tuplesWithSum.1 hgSum
            have hEvSum : ∑ j : Fin (m + 1), g ⟨2 * j.1, by omega⟩ = i := (hEvEq g).trans hgEv
            have hOdSum : ∑ j : Fin (m + 1), g ⟨2 * j.1 + 1, by omega⟩ = i := by
              have hEO := hSumEO g; rw [hTot, hgEv] at hEO; rw [hOdEq g]; omega
            have hEvenTail : ∀ j : Fin m, 2 * (g ⟨2 * j.succ.1, by omega⟩ / 2) =
                g ⟨2 * j.succ.1, by omega⟩ := fun j ↦ by
              obtain ⟨t, ht⟩ := hgInt ⟨2 * j.succ.1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
              omega
            have hOddInit : ∀ j : Fin m, 2 * (g ⟨2 * j.castSucc.1 + 1, by omega⟩ / 2) =
                g ⟨2 * j.castSucc.1 + 1, by omega⟩ := fun j ↦ by
              obtain ⟨t, ht⟩ := hgInt ⟨2 * j.castSucc.1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
              omega
            refine Finset.mem_product.2 ⟨mem_tuplesWithSum.2 ?_, mem_tuplesWithSum.2 ?_⟩
            · dsimp only
              rw [Fin.sum_univ_succ] at hEvSum ⊢
              have hSum2 : 2 * ∑ j : Fin m, g ⟨2 * j.succ.1, by omega⟩ / 2 =
                  ∑ j : Fin m, g ⟨2 * j.succ.1, by omega⟩ := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ hEvenTail j
              omega
            · dsimp only
              rw [Fin.sum_univ_castSucc] at hOdSum ⊢
              have hSum2 : 2 * ∑ j : Fin m, g ⟨2 * j.castSucc.1 + 1, by omega⟩ / 2 =
                  ∑ j : Fin m, g ⟨2 * j.castSucc.1 + 1, by omega⟩ := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ hOddInit j
              omega)
          (fun g₁ hg₁ g₂ hg₂ hEq ↦ by
            have h1 := (Finset.mem_filter.1 hg₁).2
            have h2 := (Finset.mem_filter.1 hg₂).2
            have hSum1 := mem_tuplesWithSum.1 (Finset.mem_filter.1 hg₁).1
            have hSum2 := mem_tuplesWithSum.1 (Finset.mem_filter.1 hg₂).1
            have hE := congrArg Prod.fst hEq
            have hO := congrArg Prod.snd hEq
            have hMod0 : ∀ g ∈ goodGaps, g ⟨0, by omega⟩ % 2 = i % 2 := fun g hg ↦ by
              obtain ⟨_, hgEv, hgInt⟩ := Finset.mem_filter.1 hg
              have hEv : ∑ j : Fin (m + 1), g ⟨2 * j.1, by omega⟩ = i := (hEvEq g).trans hgEv
              rw [Fin.sum_univ_succ] at hEv
              have h2d : 2 ∣ ∑ j : Fin m, g ⟨2 * j.succ.1, by omega⟩ :=
                Finset.dvd_sum fun j _ ↦ even_iff_two_dvd.1 (hgInt _ (by dsimp; omega) (by dsimp; omega))
              obtain ⟨t, ht⟩ := h2d
              have h0Eq : (⟨2 * (0 : Fin (m + 1)).1, by omega⟩ : Fin (k + 2)) = ⟨0, by omega⟩ :=
                Fin.ext rfl
              rw [h0Eq] at hEv; omega
            have hModL : ∀ g ∈ goodGaps, g ⟨2 * m + 1, by omega⟩ % 2 = i % 2 := fun g hg ↦ by
              obtain ⟨hgSum, hgEv, hgInt⟩ := Finset.mem_filter.1 hg
              have hTot := mem_tuplesWithSum.1 hgSum
              have hEO := hSumEO g
              rw [hTot, hgEv] at hEO
              have hOd : ∑ j : Fin (m + 1), g ⟨2 * j.1 + 1, by omega⟩ = i := by
                rw [hOdEq g]; omega
              rw [Fin.sum_univ_castSucc] at hOd
              have h2d : 2 ∣ ∑ j : Fin m, g ⟨2 * j.castSucc.1 + 1, by omega⟩ :=
                Finset.dvd_sum fun j _ ↦ even_iff_two_dvd.1 (hgInt _ (by dsimp; omega) (by dsimp; omega))
              obtain ⟨t, ht⟩ := h2d
              have hLEq : (⟨2 * (Fin.last m).1 + 1, by omega⟩ : Fin (k + 2)) = ⟨2 * m + 1, by omega⟩ :=
                Fin.ext rfl
              rw [hLEq] at hOd; omega
            have hMod1 := hMod0 g₁ hg₁
            have hMod2 := hMod0 g₂ hg₂
            have hModL1 := hModL g₁ hg₁
            have hModL2 := hModL g₂ hg₂
            funext r
            rcases Nat.even_or_odd r.1 with ⟨t, ht⟩ | ⟨t, ht⟩
            · have hrEq : r = ⟨2 * t, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hrEq]
              have hdiv := congrFun hE ⟨t, by have := r.2; omega⟩
              dsimp only at hdiv
              by_cases ht0 : t = 0
              · subst ht0
                have h0Eq : (⟨2 * 0, by omega⟩ : Fin (k + 2)) = ⟨0, by omega⟩ := Fin.ext rfl
                rw [h0Eq] at hdiv ⊢; omega
              · obtain ⟨a, ha⟩ := h1.2 ⟨2 * t, by omega⟩ (by dsimp; omega) (by dsimp; have := r.2; omega)
                obtain ⟨b, hb⟩ := h2.2 ⟨2 * t, by omega⟩ (by dsimp; omega) (by dsimp; have := r.2; omega)
                omega
            · have hrEq : r = ⟨2 * t + 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hrEq]
              have hdiv := congrFun hO ⟨t, by have := r.2; omega⟩
              dsimp only at hdiv
              by_cases htm : t = m
              · have htEq : (⟨2 * t + 1, by omega⟩ : Fin (k + 2)) = ⟨2 * m + 1, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [htEq] at hdiv ⊢; omega
              · obtain ⟨a, ha⟩ := h1.2 ⟨2 * t + 1, by omega⟩ (by dsimp; omega) (by dsimp; have := r.2; omega)
                obtain ⟨b, hb⟩ := h2.2 ⟨2 * t + 1, by omega⟩ (by dsimp; omega) (by dsimp; have := r.2; omega)
                omega)
          (fun ⟨hE, hO⟩ hp ↦ by
            obtain ⟨hESum, hOSum⟩ := Finset.mem_product.1 hp
            have hES := mem_tuplesWithSum.1 hESum
            have hOS := mem_tuplesWithSum.1 hOSum
            dsimp only at hES hOS
            let g : Fin (k + 2) → ℕ := fun r ↦
              if r.1 = 0 then 2 * hE ⟨0, by omega⟩ + i % 2
              else if r.1 = k + 1 then 2 * hO ⟨m, by omega⟩ + i % 2
              else if Even r.1 then 2 * hE ⟨r.1 / 2, by have := r.2; omega⟩
              else 2 * hO ⟨r.1 / 2, by have := r.2; omega⟩
            have hEvS : ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ Even r.1), g r = i := by
              rw [← hEvEq g, Fin.sum_univ_succ]
              have h0 : g ⟨2 * (0 : Fin (m + 1)).1, by omega⟩ = 2 * hE ⟨0, by omega⟩ + i % 2 := by
                simp [g]
              have hRest : ∑ j : Fin m, g ⟨2 * j.succ.1, by omega⟩ =
                  2 * ∑ j : Fin m, hE j.succ := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
                simp only [g, show 2 * j.succ.1 ≠ 0 by simp, show 2 * j.succ.1 ≠ k + 1 by omega,
                  ↓reduceIte, show Even (2 * j.succ.1) from ⟨j.succ.1, by omega⟩]
                congr 2; exact Fin.ext (by dsimp; omega)
              rw [h0, hRest]; rw [Fin.sum_univ_succ] at hES
              have h00 : hE ⟨0, by omega⟩ = hE 0 := rfl
              rw [h00]; omega
            have hOdS : ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ Odd r.1), g r = i := by
              rw [← hOdEq g, Fin.sum_univ_castSucc]
              have hL : g ⟨2 * (Fin.last m).1 + 1, by omega⟩ = 2 * hO ⟨m, by omega⟩ + i % 2 := by
                dsimp only [g, Fin.val_last]
                rw [ite_neg' (by omega), ite_pos' (by omega)]
              have hRest : ∑ j : Fin m, g ⟨2 * j.castSucc.1 + 1, by omega⟩ =
                  2 * ∑ j : Fin m, hO j.castSucc := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
                have hNotEv : ¬ Even (2 * j.castSucc.1 + 1) :=
                  Nat.not_even_iff_odd.2 ⟨j.castSucc.1, rfl⟩
                have hneL : 2 * j.castSucc.1 + 1 ≠ k + 1 := by
                  dsimp only [Fin.val_castSucc]; omega
                simp only [g, show 2 * j.castSucc.1 + 1 ≠ 0 by omega, hneL, hNotEv, ↓reduceIte]
                congr 2; exact Fin.ext (by dsimp; omega)
              rw [hL, hRest]; rw [Fin.sum_univ_castSucc] at hOS
              have hLL : hO ⟨m, by omega⟩ = hO (Fin.last m) := rfl
              rw [hLL]; omega
            have hTotS : ∑ r : Fin (k + 2), g r = 2 * i := by
              have hEO := hSumEO g; omega
            refine ⟨g, Finset.mem_filter.2 ⟨mem_tuplesWithSum.2 hTotS, hEvS, fun r hr1 hrk ↦ ?_⟩, ?_⟩
            · simp only [g, show r.1 ≠ 0 by omega, show r.1 ≠ k + 1 by omega, ↓reduceIte]
              split_ifs <;> exact even_two_mul _
            · refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
              · by_cases hj0 : j.1 = 0
                · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [hj]; simp [g]; omega
                · simp only [g, show 2 * j.1 ≠ 0 by omega, show 2 * j.1 ≠ k + 1 by omega,
                    show Even (2 * j.1) from ⟨j.1, by omega⟩, ↓reduceIte]
                  have : (⟨2 * j.1 / 2, by omega⟩ : Fin (m + 1)) = j := Fin.ext (by dsimp; omega)
                  rw [this]; omega
              · by_cases hjm : j.1 = m
                · have hj : j = ⟨m, by omega⟩ := Fin.ext hjm; rw [hj]
                  dsimp only [g]; rw [ite_neg' (by omega), ite_pos' (by omega)]; omega
                · have hNotEv : ¬ Even (2 * j.1 + 1) := Nat.not_even_iff_odd.2 ⟨j.1, rfl⟩
                  simp only [g, show 2 * j.1 + 1 ≠ 0 by omega, show 2 * j.1 + 1 ≠ k + 1 by omega,
                    hNotEv, ↓reduceIte]
                  have : (⟨(2 * j.1 + 1) / 2, by omega⟩ : Fin (m + 1)) = j := Fin.ext (by dsimp; omega)
                  rw [this]; omega)
      rw [hCardA, card_tuplesWithSum, Nat.cast_mul, zmod2_mul_self, choose_zmod2_lucas n i]
      have hModEq : n % 2 = i % 2 := by omega
      have hDivEq : n / 2 = i / 2 + m := by omega
      rw [hModEq, hDivEq]
      have hC1 : Nat.choose (i % 2) (i % 2) = 1 := Nat.choose_self _
      rw [hC1, Nat.cast_one, one_mul, Nat.choose_symm_add]
    · -- Case B: `k = 2 * m + 1` is odd!
      have hEvEqB : ∀ g : Fin (k + 2) → ℕ,
          ∑ j : Fin (m + 2), g ⟨2 * j.1, by omega⟩ =
            ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ Even r.1), g r := fun g ↦
        Finset.sum_bij (fun j _ ↦ ⟨2 * j.1, by omega⟩)
          (fun j _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨j.1, by dsimp; omega⟩⟩)
          (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun r hr ↦ by obtain ⟨u, hu⟩ := (Finset.mem_filter.1 hr).2
                         exact ⟨⟨u, by have := r.2; omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
          (fun _ _ ↦ rfl)
      have hOdEqB : ∀ g : Fin (k + 2) → ℕ,
          ∑ j : Fin (m + 1), g ⟨2 * j.1 + 1, by omega⟩ =
            ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ Odd r.1), g r := fun g ↦
        Finset.sum_bij (fun j _ ↦ ⟨2 * j.1 + 1, by omega⟩)
          (fun j _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨j.1, rfl⟩⟩)
          (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun r hr ↦ by obtain ⟨u, hu⟩ := (Finset.mem_filter.1 hr).2
                         exact ⟨⟨u, by have := r.2; omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
          (fun _ _ ↦ rfl)
      rcases Nat.even_or_odd i with ⟨t, ht⟩ | ⟨t, ht⟩
      · -- Subcase B2: `i = 2 * t` is even!
        have hi2t : i = 2 * t := by omega
        have hCardB :
            goodGaps.card =
              (tuplesWithSum m t).card *
                ((tuplesWithSum (m + 1) t).card +
                  if t = 0 then 0 else (tuplesWithSum (m + 1) (t - 1)).card) := by
          let goodEven0 := goodGaps.filter fun g ↦ Even (g ⟨0, by omega⟩)
          let goodOdd0 := goodGaps.filter fun g ↦ Odd (g ⟨0, by omega⟩)
          have hSplit : goodGaps = goodEven0 ∪ goodOdd0 := by
            ext g; simp only [goodEven0, goodOdd0, Finset.mem_union, Finset.mem_filter]
            exact ⟨fun h ↦ (Nat.even_or_odd _).imp (fun e ↦ ⟨h, e⟩) (fun o ↦ ⟨h, o⟩),
              fun h ↦ h.elim And.left And.left⟩
          have hDisj : Disjoint goodEven0 goodOdd0 :=
            Finset.disjoint_left.2 fun g h1 h2 ↦
              Nat.not_even_iff_odd.2 (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2
          rw [hSplit, Finset.card_union_of_disjoint hDisj, mul_add]
          congr 1
          · -- `goodEven0` bijects with `tuplesWithSum m t ×ˢ tuplesWithSum (m + 1) t`
            rw [← Finset.card_product]
            refine Finset.card_bij
              (fun g _ ↦ (fun j : Fin (m + 1) ↦ g ⟨2 * j.1 + 1, by omega⟩ / 2,
                          fun j : Fin (m + 2) ↦ g ⟨2 * j.1, by omega⟩ / 2))
              (fun g hg ↦ by
                have ⟨hgG, hg0E⟩ := Finset.mem_filter.1 hg
                obtain ⟨hgSum, hgEv, hgInt⟩ := Finset.mem_filter.1 hgG
                have hTot := mem_tuplesWithSum.1 hgSum
                have hEvMap : ∑ j : Fin (m + 2), g ⟨2 * j.1, by omega⟩ = i := (hEvEqB g).trans hgEv
                have hOdMap : ∑ j : Fin (m + 1), g ⟨2 * j.1 + 1, by omega⟩ = i := by
                  have hEO := hSumEO g; rw [hTot, hgEv] at hEO; rw [hOdEqB g]; omega
                have hOd2 : 2 * ∑ j : Fin (m + 1), g ⟨2 * j.1 + 1, by omega⟩ / 2 = i := by
                  calc 2 * ∑ j : Fin (m + 1), g ⟨2 * j.1 + 1, by omega⟩ / 2
                      = ∑ j : Fin (m + 1), 2 * (g ⟨2 * j.1 + 1, by omega⟩ / 2) := Finset.mul_sum _ _ _
                    _ = ∑ j : Fin (m + 1), g ⟨2 * j.1 + 1, by omega⟩ :=
                        Finset.sum_congr rfl fun j _ ↦ by
                          obtain ⟨u, hu⟩ := hgInt ⟨2 * j.1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
                          omega
                    _ = i := hOdMap
                have hEvLast : Even (g ⟨2 * (m + 1), by omega⟩) := by
                  rw [Fin.sum_univ_castSucc] at hEvMap
                  have h2d : 2 ∣ ∑ j : Fin (m + 1), g ⟨2 * j.castSucc.1, by omega⟩ :=
                    Finset.dvd_sum fun j _ ↦ by
                      by_cases hj0 : j.1 = 0
                      · have : (⟨2 * j.castSucc.1, by omega⟩ : Fin (k + 2)) = ⟨0, by omega⟩ :=
                          Fin.ext (by dsimp; omega)
                        rw [this]; exact even_iff_two_dvd.1 hg0E
                      · exact even_iff_two_dvd.1 (hgInt _ (by dsimp; omega) (by dsimp; omega))
                  obtain ⟨u, hu⟩ := h2d
                  have hLEq : (⟨2 * (Fin.last (m + 1)).1, by omega⟩ : Fin (k + 2)) = ⟨2 * (m + 1), by omega⟩ :=
                    Fin.ext rfl
                  rw [hLEq] at hEvMap
                  exact ⟨t - u, by omega⟩
                have hEv2 : 2 * ∑ j : Fin (m + 2), g ⟨2 * j.1, by omega⟩ / 2 = i := by
                  calc 2 * ∑ j : Fin (m + 2), g ⟨2 * j.1, by omega⟩ / 2
                      = ∑ j : Fin (m + 2), 2 * (g ⟨2 * j.1, by omega⟩ / 2) := Finset.mul_sum _ _ _
                    _ = ∑ j : Fin (m + 2), g ⟨2 * j.1, by omega⟩ :=
                        Finset.sum_congr rfl fun j _ ↦ by
                          by_cases hj0 : j.1 = 0
                          · have : (⟨2 * j.1, by omega⟩ : Fin (k + 2)) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
                            rw [this]; obtain ⟨u, hu⟩ := hg0E; omega
                          · by_cases hjl : j.1 = m + 1
                            · have : (⟨2 * j.1, by omega⟩ : Fin (k + 2)) = ⟨2 * (m + 1), by omega⟩ :=
                                Fin.ext (by dsimp; omega)
                              rw [this]; obtain ⟨u, hu⟩ := hEvLast; omega
                            · obtain ⟨u, hu⟩ := hgInt ⟨2 * j.1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
                              omega
                    _ = i := hEvMap
                exact Finset.mem_product.2 ⟨mem_tuplesWithSum.2 (by dsimp only; exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (hOd2.trans hi2t)),
                  mem_tuplesWithSum.2 (by dsimp only; exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (hEv2.trans hi2t))⟩)
              (fun g₁ hg₁ g₂ hg₂ hEq ↦ by
                have hAllEven : ∀ g ∈ goodEven0, ∀ r : Fin (k + 2), Even (g r) := by
                  intro g hg r
                  have ⟨hgG, hg0E⟩ := Finset.mem_filter.1 hg
                  obtain ⟨_, hgEv, hgInt⟩ := Finset.mem_filter.1 hgG
                  by_cases hr0 : r.1 = 0
                  · exact (Fin.ext hr0 : r = ⟨0, by omega⟩) ▸ hg0E
                  · by_cases hrl : r.1 = k + 1
                    · have hEvMap : ∑ j : Fin (m + 2), g ⟨2 * j.1, by omega⟩ = i := (hEvEqB g).trans hgEv
                      rw [Fin.sum_univ_castSucc] at hEvMap
                      have h2d : 2 ∣ ∑ j : Fin (m + 1), g ⟨2 * j.castSucc.1, by omega⟩ :=
                        Finset.dvd_sum fun j _ ↦ by
                          by_cases hj0 : j.1 = 0
                          · have : (⟨2 * j.castSucc.1, by omega⟩ : Fin (k + 2)) = ⟨0, by omega⟩ :=
                              Fin.ext (by dsimp; omega)
                            rw [this]; exact even_iff_two_dvd.1 hg0E
                          · exact even_iff_two_dvd.1 (hgInt _ (by dsimp; omega) (by dsimp; omega))
                      obtain ⟨u, hu⟩ := h2d
                      have hrEq : r = ⟨2 * (Fin.last (m + 1)).1, by omega⟩ := Fin.ext (by dsimp; omega)
                      rw [hrEq]; exact ⟨t - u, by omega⟩
                    · exact hgInt r (by omega) (by have := r.2; omega)
                funext r
                obtain ⟨a, ha⟩ := hAllEven g₁ hg₁ r
                obtain ⟨b, hb⟩ := hAllEven g₂ hg₂ r
                rcases Nat.even_or_odd r.1 with ⟨u, hu⟩ | ⟨u, hu⟩
                · have hdiv := congrFun (congrArg Prod.snd hEq) ⟨u, by have := r.2; omega⟩
                  have hrEq : r = ⟨2 * u, by omega⟩ := Fin.ext (by dsimp; omega)
                  dsimp only at hdiv; rw [← hrEq] at hdiv; omega
                · have hdiv := congrFun (congrArg Prod.fst hEq) ⟨u, by have := r.2; omega⟩
                  have hrEq : r = ⟨2 * u + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                  dsimp only at hdiv; rw [← hrEq] at hdiv; omega)
              (fun ⟨hO, hE⟩ hp ↦ by
                obtain ⟨hOS, hES⟩ := Finset.mem_product.1 hp
                have hOsum := mem_tuplesWithSum.1 hOS
                have hEsum := mem_tuplesWithSum.1 hES
                dsimp only at hOsum hEsum
                let g : Fin (k + 2) → ℕ := fun r ↦
                  if hEr : Even r.1 then 2 * hE ⟨r.1 / 2, by have := r.2; omega⟩
                  else 2 * hO ⟨r.1 / 2, by
                    have hOd : Odd r.1 := Nat.not_even_iff_odd.1 hEr
                    rcases hOd with ⟨u, hu⟩; have := r.2; omega⟩
                have hEvS : ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ Even r.1), g r = i := by
                  rw [← hEvEqB g]
                  have hM : ∑ j : Fin (m + 2), g ⟨2 * j.1, by omega⟩ = 2 * ∑ j : Fin (m + 2), hE j := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
                    simp only [g, show Even (2 * j.1) from ⟨j.1, by omega⟩, ↓reduceDIte]
                    congr 2; exact Fin.ext (by dsimp; omega)
                  rw [hM, hEsum]; omega
                have hOdS : ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ Odd r.1), g r = i := by
                  rw [← hOdEqB g]
                  have hM : ∑ j : Fin (m + 1), g ⟨2 * j.1 + 1, by omega⟩ = 2 * ∑ j : Fin (m + 1), hO j := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
                    have hNE : ¬ Even (2 * j.1 + 1) := Nat.not_even_iff_odd.2 ⟨j.1, rfl⟩
                    simp only [g, hNE, ↓reduceDIte]
                    congr 2; exact Fin.ext (by dsimp; omega)
                  rw [hM, hOsum]; omega
                have hTotS : ∑ r : Fin (k + 2), g r = 2 * i := by
                  have hEO := hSumEO g; omega
                refine ⟨g, Finset.mem_filter.2 ⟨Finset.mem_filter.2
                  ⟨mem_tuplesWithSum.2 hTotS, hEvS, fun r _ _ ↦ by
                    dsimp [g]; split_ifs <;> exact even_two_mul _⟩,
                  by simp only [g, Even.zero, ↓reduceDIte]; exact even_two_mul _⟩,
                  Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)⟩
                · have hNE : ¬ Even (2 * j.1 + 1) := Nat.not_even_iff_odd.2 ⟨j.1, rfl⟩
                  simp only [g, hNE, ↓reduceDIte]
                  have : (⟨(2 * j.1 + 1) / 2, by omega⟩ : Fin (m + 1)) = j := Fin.ext (by dsimp; omega)
                  rw [this]; omega
                · simp only [g, show Even (2 * j.1) from ⟨j.1, by omega⟩, ↓reduceDIte]
                  have : (⟨2 * j.1 / 2, by omega⟩ : Fin (m + 2)) = j := Fin.ext (by dsimp; omega)
                  rw [this]; omega)
          · -- `goodOdd0`
            by_cases ht0 : t = 0
            · rw [ite_pos' ht0, mul_zero]
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro g hg hOdd0
              have hgEv := (Finset.mem_filter.1 hg).2.1
              have hle : g ⟨0, by omega⟩ ≤ i := by
                calc g ⟨0, by omega⟩
                    ≤ ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ Even r.1), g r :=
                      Finset.single_le_sum (f := g) (fun _ _ ↦ Nat.zero_le _)
                        (Finset.mem_filter.2 ⟨Finset.mem_univ _, Even.zero⟩)
                  _ = i := hgEv
              rcases hOdd0 with ⟨u, hu⟩; omega
            · rw [ite_neg' ht0, ← Finset.card_product]
              refine Finset.card_bij
                (fun g _ ↦ (fun j : Fin (m + 1) ↦ g ⟨2 * j.1 + 1, by omega⟩ / 2,
                            fun j : Fin (m + 2) ↦ g ⟨2 * j.1, by omega⟩ / 2))
                (fun g hg ↦ by
                  have ⟨hgG, hg0O⟩ := Finset.mem_filter.1 hg
                  obtain ⟨hgSum, hgEv, hgInt⟩ := Finset.mem_filter.1 hgG
                  have hTot := mem_tuplesWithSum.1 hgSum
                  have hEvMap : ∑ j : Fin (m + 2), g ⟨2 * j.1, by omega⟩ = i := (hEvEqB g).trans hgEv
                  have hOdMap : ∑ j : Fin (m + 1), g ⟨2 * j.1 + 1, by omega⟩ = i := by
                    have hEO := hSumEO g; rw [hTot, hgEv] at hEO; rw [hOdEqB g]; omega
                  have hOd2 : 2 * ∑ j : Fin (m + 1), g ⟨2 * j.1 + 1, by omega⟩ / 2 = i := by
                    calc 2 * ∑ j : Fin (m + 1), g ⟨2 * j.1 + 1, by omega⟩ / 2
                        = ∑ j : Fin (m + 1), 2 * (g ⟨2 * j.1 + 1, by omega⟩ / 2) := Finset.mul_sum _ _ _
                      _ = ∑ j : Fin (m + 1), g ⟨2 * j.1 + 1, by omega⟩ :=
                          Finset.sum_congr rfl fun j _ ↦ by
                            obtain ⟨u, hu⟩ := hgInt ⟨2 * j.1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
                            omega
                      _ = i := hOdMap
                  have hEvLast : Odd (g ⟨2 * (m + 1), by omega⟩) := by
                    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ] at hEvMap
                    have h2d : 2 ∣ ∑ j : Fin m, g ⟨2 * j.succ.castSucc.1, by omega⟩ :=
                      Finset.dvd_sum fun j _ ↦
                        even_iff_two_dvd.1 (hgInt _ (by dsimp; omega) (by dsimp; omega))
                    obtain ⟨u, hu⟩ := h2d
                    obtain ⟨v, hv⟩ := hg0O
                    have h0Eq : (⟨2 * (0 : Fin (m + 1)).castSucc.1, by omega⟩ : Fin (k + 2)) = ⟨0, by omega⟩ :=
                      Fin.ext rfl
                    have hLEq : (⟨2 * (Fin.last (m + 1)).1, by omega⟩ : Fin (k + 2)) = ⟨2 * (m + 1), by omega⟩ :=
                      Fin.ext rfl
                    rw [h0Eq, hLEq] at hEvMap
                    exact ⟨t - u - v - 1, by omega⟩
                  have hEv2 : 2 * (∑ j : Fin (m + 2), g ⟨2 * j.1, by omega⟩ / 2) + 2 = i := by
                    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ] at hEvMap ⊢
                    have hMid : 2 * ∑ j : Fin m, g ⟨2 * j.succ.castSucc.1, by omega⟩ / 2 =
                        ∑ j : Fin m, g ⟨2 * j.succ.castSucc.1, by omega⟩ := by
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
                      obtain ⟨u, hu⟩ := hgInt ⟨2 * j.succ.castSucc.1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
                      omega
                    have h0Eq : (⟨2 * (0 : Fin (m + 1)).castSucc.1, by omega⟩ : Fin (k + 2)) = ⟨0, by omega⟩ :=
                      Fin.ext rfl
                    have hLEq : (⟨2 * (Fin.last (m + 1)).1, by omega⟩ : Fin (k + 2)) = ⟨2 * (m + 1), by omega⟩ :=
                      Fin.ext rfl
                    rw [h0Eq, hLEq] at hEvMap ⊢
                    obtain ⟨v1, hv1⟩ := hg0O
                    obtain ⟨v2, hv2⟩ := hEvLast
                    omega
                  have hEvHalf : 2 * (∑ j : Fin (m + 2), g ⟨2 * j.1, by omega⟩ / 2) = 2 * (t - 1) := by
                    have := hEv2; omega
                  exact Finset.mem_product.2 ⟨mem_tuplesWithSum.2 (by dsimp only; exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (hOd2.trans hi2t)),
                    mem_tuplesWithSum.2 (by dsimp only; exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hEvHalf)⟩)
                (fun g₁ hg₁ g₂ hg₂ hEq ↦ by
                  have hPar : ∀ g ∈ goodOdd0, ∀ r : Fin (k + 2),
                      g r % 2 = if r.1 = 0 ∨ r.1 = k + 1 then 1 else 0 := by
                    intro g hg r
                    have ⟨hgG, hg0O⟩ := Finset.mem_filter.1 hg
                    obtain ⟨_, hgEv, hgInt⟩ := Finset.mem_filter.1 hgG
                    by_cases hr0 : r.1 = 0
                    · rw [ite_pos' (Or.inl hr0)]
                      have h0 : r = ⟨0, by omega⟩ := Fin.ext hr0
                      rw [h0]; obtain ⟨u, hu⟩ := hg0O; omega
                    · by_cases hrl : r.1 = k + 1
                      · rw [ite_pos' (Or.inr hrl)]
                        have hEvMap : ∑ j : Fin (m + 2), g ⟨2 * j.1, by omega⟩ = i := (hEvEqB g).trans hgEv
                        rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ] at hEvMap
                        have h2d : 2 ∣ ∑ j : Fin m, g ⟨2 * j.succ.castSucc.1, by omega⟩ :=
                          Finset.dvd_sum fun j _ ↦
                            even_iff_two_dvd.1 (hgInt _ (by dsimp; omega) (by dsimp; omega))
                        obtain ⟨u, hu⟩ := h2d; obtain ⟨v, hv⟩ := hg0O
                        have h0Eq : (⟨2 * (0 : Fin (m + 1)).castSucc.1, by omega⟩ : Fin (k + 2)) = ⟨0, by omega⟩ :=
                          Fin.ext rfl
                        have hrEq : r = ⟨2 * (Fin.last (m + 1)).1, by omega⟩ := Fin.ext (by dsimp; omega)
                        rw [h0Eq] at hEvMap; rw [hrEq]; omega
                      · rw [ite_neg' (by tauto)]
                        obtain ⟨u, hu⟩ := hgInt r (by omega) (by have := r.2; omega); omega
                  funext r
                  have hp1 := hPar g₁ hg₁ r
                  have hp2 := hPar g₂ hg₂ r
                  rcases Nat.even_or_odd r.1 with ⟨u, hu⟩ | ⟨u, hu⟩
                  · have hdiv := congrFun (congrArg Prod.snd hEq) ⟨u, by have := r.2; omega⟩
                    have hrEq : r = ⟨2 * u, by omega⟩ := Fin.ext (by dsimp; omega)
                    dsimp only at hdiv; rw [← hrEq] at hdiv; omega
                  · have hdiv := congrFun (congrArg Prod.fst hEq) ⟨u, by have := r.2; omega⟩
                    have hrEq : r = ⟨2 * u + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                    dsimp only at hdiv; rw [← hrEq] at hdiv; omega)
                (fun ⟨hO, hE⟩ hp ↦ by
                  obtain ⟨hOS, hES⟩ := Finset.mem_product.1 hp
                  have hOsum := mem_tuplesWithSum.1 hOS
                  have hEsum := mem_tuplesWithSum.1 hES
                  dsimp only at hOsum hEsum
                  let g : Fin (k + 2) → ℕ := fun r ↦
                    if r.1 = 0 then 2 * hE ⟨0, by omega⟩ + 1
                    else if r.1 = k + 1 then 2 * hE ⟨m + 1, by omega⟩ + 1
                    else if hEr : Even r.1 then 2 * hE ⟨r.1 / 2, by have := r.2; omega⟩
                    else 2 * hO ⟨r.1 / 2, by
                      have hOd : Odd r.1 := Nat.not_even_iff_odd.1 hEr
                      rcases hOd with ⟨u, hu⟩; have := r.2; omega⟩
                  have hEvS : ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ Even r.1), g r = i := by
                    rw [← hEvEqB g, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
                    have h0 : g ⟨2 * (0 : Fin (m + 1)).castSucc.1, by omega⟩ = 2 * hE ⟨0, by omega⟩ + 1 := by
                      simp [g]
                    have hL : g ⟨2 * (Fin.last (m + 1)).1, by omega⟩ = 2 * hE ⟨m + 1, by omega⟩ + 1 := by
                      dsimp only [g, Fin.val_last]
                      rw [ite_neg' (by omega), ite_pos' (by omega)]
                    have hMid : ∑ j : Fin m, g ⟨2 * j.succ.castSucc.1, by omega⟩ =
                        2 * ∑ j : Fin m, hE j.succ.castSucc := by
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
                      simp only [g, show 2 * j.succ.castSucc.1 ≠ 0 by simp,
                        show 2 * j.succ.castSucc.1 ≠ k + 1 by dsimp; omega,
                        show Even (2 * j.succ.castSucc.1) from ⟨j.succ.castSucc.1, by omega⟩,
                        ↓reduceIte, ↓reduceDIte]
                      congr 2; exact Fin.ext (by dsimp; omega)
                    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ] at hEsum
                    rw [h0, hMid, hL]
                    have h00 : hE ⟨0, by omega⟩ = hE (0 : Fin (m + 1)).castSucc := rfl
                    have hLL : hE ⟨m + 1, by omega⟩ = hE (Fin.last (m + 1)) := rfl
                    rw [h00, hLL]; omega
                  have hOdS : ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ Odd r.1), g r = i := by
                    rw [← hOdEqB g]
                    have hM : ∑ j : Fin (m + 1), g ⟨2 * j.1 + 1, by omega⟩ = 2 * ∑ j : Fin (m + 1), hO j := by
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
                      have hNE : ¬ Even (2 * j.1 + 1) := Nat.not_even_iff_odd.2 ⟨j.1, rfl⟩
                      simp only [g, show 2 * j.1 + 1 ≠ 0 by omega,
                        show 2 * j.1 + 1 ≠ k + 1 by omega, hNE, ↓reduceIte, ↓reduceDIte]
                      congr 2; exact Fin.ext (by dsimp; omega)
                    rw [hM, hOsum]; omega
                  have hTotS : ∑ r : Fin (k + 2), g r = 2 * i := by
                    have hEO := hSumEO g; omega
                  refine ⟨g, Finset.mem_filter.2 ⟨Finset.mem_filter.2
                    ⟨mem_tuplesWithSum.2 hTotS, hEvS, fun r hr1 hrk ↦ by
                      simp only [g, show r.1 ≠ 0 by omega, show r.1 ≠ k + 1 by omega, ↓reduceIte]
                      split_ifs <;> exact even_two_mul _⟩,
                    by simp only [g, ↓reduceIte]; exact ⟨hE ⟨0, by omega⟩, rfl⟩⟩,
                    Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)⟩
                  · have hNE : ¬ Even (2 * j.1 + 1) := Nat.not_even_iff_odd.2 ⟨j.1, rfl⟩
                    simp only [g, show 2 * j.1 + 1 ≠ 0 by omega, show 2 * j.1 + 1 ≠ k + 1 by omega,
                      hNE, ↓reduceIte, ↓reduceDIte]
                    have : (⟨(2 * j.1 + 1) / 2, by omega⟩ : Fin (m + 1)) = j := Fin.ext (by dsimp; omega)
                    rw [this]; omega
                  · by_cases hj0 : j.1 = 0
                    · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [hj]; simp [g]; omega
                    · by_cases hjl : j.1 = m + 1
                      · have hj : j = ⟨m + 1, by omega⟩ := Fin.ext hjl; rw [hj]
                        dsimp only [g]; rw [ite_neg' (by omega), ite_pos' (by omega)]; omega
                      · simp only [g, show 2 * j.1 ≠ 0 by omega, show 2 * j.1 ≠ k + 1 by omega,
                          show Even (2 * j.1) from ⟨j.1, by omega⟩, ↓reduceIte, ↓reduceDIte]
                        have : (⟨2 * j.1 / 2, by omega⟩ : Fin (m + 2)) = j := Fin.ext (by dsimp; omega)
                        rw [this]; omega)
        rw [hCardB]
        by_cases ht0 : t = 0
        · subst ht0
          simp only [↓reduceIte, add_zero, card_tuplesWithSum, Nat.zero_add, Nat.choose_self,
            mul_one, Nat.cast_one]
          have hi0 : i = 0 := by omega
          rw [hi0, Nat.choose_zero_right, Nat.cast_one]
        · rw [ite_neg' ht0, card_tuplesWithSum, card_tuplesWithSum, card_tuplesWithSum]
          have hPascal : Nat.choose (t + (m + 1)) (m + 1) =
              Nat.choose (t - 1 + (m + 1)) m + Nat.choose (t - 1 + (m + 1)) (m + 1) := by
            rw [show t + (m + 1) = (t - 1 + (m + 1)) + 1 by omega, Nat.choose_succ_succ]
          rw [hPascal]
          push_cast
          rw [add_assoc, zmod2_add_self, add_zero, show t - 1 + (m + 1) = t + m by omega,
            zmod2_mul_self, choose_zmod2_lucas n i]
          have hModN : n % 2 = 1 := by omega
          have hModI : i % 2 = 0 := by omega
          have hDivN : n / 2 = t + m := by omega
          have hDivI : i / 2 = t := by omega
          rw [hModN, hModI, hDivN, hDivI, Nat.choose_zero_right, Nat.cast_one, one_mul,
            Nat.choose_symm_add]
      · -- Subcase B1: `k = 2 * m + 1` odd and `i = 2 * t + 1` odd → `goodGaps = ∅` and `C(n, i) = 0 (mod 2)`!
        have hEmpty : goodGaps = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro g hg
          obtain ⟨hgSum, hgEv, hgInt⟩ := Finset.mem_filter.1 hg
          have hTot := mem_tuplesWithSum.1 hgSum
          have hEO : (∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ Even r.1), g r) +
              (∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ Odd r.1), g r) = 2 * i := by
            rw [← Finset.sum_union (Finset.disjoint_left.2 fun r h1 h2 ↦
              Nat.not_even_iff_odd.2 (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2)]
            convert hTot using 1; congr 1; ext s
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            exact Nat.even_or_odd s.1
          have hOdSum : ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ Odd r.1), g r = i := by omega
          have h2d : 2 ∣ ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ Odd r.1), g r :=
            Finset.dvd_sum fun r hr ↦ by
              have hOd := (Finset.mem_filter.1 hr).2
              have hr1 : 1 ≤ r.1 := by rcases hOd with ⟨u, hu⟩; omega
              have hrk : r.1 ≤ k := by rcases hOd with ⟨u, hu⟩; have := r.2; omega
              exact even_iff_two_dvd.1 (hgInt r hr1 hrk)
          rw [hOdSum] at h2d; obtain ⟨u, hu⟩ := h2d; omega
        rw [hEmpty, Finset.card_empty, Nat.cast_zero, choose_zmod2_lucas n i]
        have hModN : n % 2 = 0 := by omega
        have hModI : i % 2 = 1 := by omega
        rw [hModN, hModI, Nat.choose_zero_succ, Nat.cast_zero, zero_mul]
  · unfold steenrodSqFun
    rw [dite_neg' hir, Nat.choose_eq_zero_of_lt (not_le.1 hir), Nat.cast_zero]; rfl

/-- On `H*(B2; ℤ/2) ≃+ ℤ/2`, `Sq^i` acts as multiplication by `(Nat.choose n i : ZMod 2)`. -/
theorem mod2CohomologySq_B2 (i n : ℕ) (x : Mod2Cohomology B2 n) :
    mod2CohomologyB2Equiv (n + i) (mod2CohomologySq B2 i n x) =
      (Nat.choose n i : ZMod 2) * mod2CohomologyB2Equiv n x := by
  refine Quotient.inductionOn x fun c ↦ ?_
  rw [cocycle_eq_smul_barCocycle2 c]
  change evalAlt (smulCocycle (evalAlt c) (barCocycle2 n) ≫ steenrodSq i n) =
    (Nat.choose n i : ZMod 2) * evalAlt (smulCocycle (evalAlt c) (barCocycle2 n))
  rw [smulCocycle_comp_steenrodSq, barCocycle2_comp_steenrodSq, evalAlt_smulCocycle,
    evalAlt_smulCocycle, evalAlt_smulCocycle, evalAlt_barCocycle2, evalAlt_barCocycle2,
    mul_one, mul_one, mul_comm]

/-- **Strict Suspended Binomial Action on `B2 ⊗ Δ[m]`**:
For EVERY `m, r, i : ℕ`, `Sq^i(σ^m(τ_r)) = C(r, i) · σ^m(τ_{r + i})` **strictly on the nose**. -/
theorem suspBarCocycle2_comp_steenrodSq (m r i : ℕ) :
    suspCocycle m r (barCocycle2 r) ≫ steenrodSq i (r + m) =
      smulCocycle (Nat.choose r i : ZMod 2) (suspCocycle m (r + i) (barCocycle2 (r + i))) ≫
        (eqToHom (by rw [show r + i + m = r + m + i by omega]) :
          (cocycles (ZMod 2) (r + i + m) : SSet.{0}) ⟶
          (cocycles (ZMod 2) (r + m + i) : SSet.{0})) := by
  rw [suspCocycle_comp_steenrodSq, barCocycle2_comp_steenrodSq]
  congr 1
  rcases zmod2_eq_zero_or_one (Nat.choose r i : ZMod 2) with h0 | h1
  · rw [h0, smulCocycle_zero, smulCocycle_zero]
    refine NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)
    obtain ⟨k⟩ := k
    apply Subtype.ext; apply Subtype.ext; funext β
    rw [suspCocycle_app_val]; change 0 * _ = 0; rw [zero_mul]
  · rw [h1, smulCocycle_one, smulCocycle_one]

/-! ### Section 3: Cartan Formula and Full Adem Relations on `H*(B2; ℤ/2)` -/

/-- **Cartan Formula on `H*(B2; ℤ/2)`** for all `k, p, q : ℕ`. -/
theorem cartan_B2 (k p q : ℕ) :
    (Nat.choose (p + q) k : ZMod 2) =
      ∑ ij ∈ Finset.antidiagonal k,
        (Nat.choose p ij.1 : ZMod 2) * (Nat.choose q ij.2 : ZMod 2) := by
  have h := Nat.add_choose_eq p q k
  have hZ := congrArg (Nat.cast (R := ZMod 2)) h
  push_cast at hZ
  exact hZ

private lemma choose_pow_two_sub_one_sub_zmod2 {L m : ℕ} (hm1 : 1 ≤ m) (hmL : m < 2 ^ L) :
    (Nat.choose (2 ^ L - 1 - m) m : ZMod 2) = 0 := by
  induction L generalizing m with
  | zero => omega
  | succ L ih =>
    rw [choose_zmod2_lucas]
    by_cases hOdd : m % 2 = 1
    · have hTop : (2 ^ (L + 1) - 1 - m) % 2 = 0 := by
        have hpos : 1 ≤ 2 ^ L := Nat.one_le_two_pow; rw [pow_succ]; omega
      rw [hTop, hOdd, Nat.choose_zero_succ, Nat.cast_zero, zero_mul]
    · have hDiv : (2 ^ (L + 1) - 1 - m) / 2 = 2 ^ L - 1 - m / 2 := by
        have hpos : 1 ≤ 2 ^ L := Nat.one_le_two_pow; rw [pow_succ]; omega
      rw [hDiv, ih (by omega) (by rw [pow_succ] at hmL; omega), mul_zero]

private lemma finset_sum_coeff {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma polynomial_one_add_X_pow_two_pow (L : ℕ) :
    ((1 + Polynomial.X : Polynomial (ZMod 2)) ^ (2 ^ L)) = 1 + Polynomial.X ^ (2 ^ L) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [pow_succ, pow_mul, ih, sq]
    have h2 : (2 : Polynomial (ZMod 2)) = 0 := by
      rw [(map_ofNat Polynomial.C 2).symm, show (2 : ZMod 2) = 0 by decide, map_zero]
    calc (1 + Polynomial.X ^ 2 ^ L) * (1 + Polynomial.X ^ 2 ^ L)
        = 1 + 2 * Polynomial.X ^ 2 ^ L + Polynomial.X ^ (2 ^ L * 2) := by ring
      _ = 1 + Polynomial.X ^ (2 ^ L * 2) := by rw [h2, zero_mul, add_zero]

private lemma commRing_factor_helper {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (x y : R) :
    1 + x + y + x ^ 2 * y = (1 + x) + y * (1 + x) ^ 2 := by
  symm
  calc (1 + x) + y * (1 + x) ^ 2
      = 1 + x + y + 2 * (x * y) + x ^ 2 * y := by ring
    _ = 1 + x + y + x ^ 2 * y := by rw [h2, zero_mul, add_zero]

private lemma commRing_sq_mul_cube {R : Type*} [CommRing R] (s a b : R) :
    (s * a) ^ 2 * (s * b) = s ^ 3 * (a ^ 2 * b) := by ring

private lemma commRing_rearrange1 {R : Type*} [CommRing R] (u v w c : R) :
    u * (v * w) * c = c * (v * (u * w)) := by ring

private lemma commRing_rearrange2 {R : Type*} [CommRing R] (a b c d : R) :
    a * (b * c * d) = b * (a * c * d) := by ring

private lemma commRing_rearrange3 {R : Type*} [CommRing R] (a b c : R) :
    a * b * c = a * (c * b) := by ring

/-- **Full Adem Binomial Identity Mod 2** for all `n : ℕ` and all `0 < a < 2b`, proved by the
Bullett–MacDonald polynomial symmetry in `Polynomial (Polynomial (ZMod 2))`. -/
theorem adem_binomial_zmod2 (n a b : ℕ) (ha : 0 < a) (hab : a < 2 * b) :
    (Nat.choose n b : ZMod 2) * (Nat.choose (n + b) a : ZMod 2) =
      ∑ c ∈ Finset.range (a / 2 + 1),
        (Nat.choose (b - c - 1) (a - 2 * c) : ZMod 2) *
          (Nat.choose n c : ZMod 2) * (Nat.choose (n + c) (a + b - c) : ZMod 2) := by
  -- Work in `R = Polynomial (ZMod 2)` (variable `t = Polynomial.X`) and `R[s]`.
  let t : Polynomial (ZMod 2) := Polynomial.X
  let s : Polynomial (Polynomial (ZMod 2)) := Polynomial.X
  let C := Polynomial.C (R := Polynomial (ZMod 2))
  -- General expansion of `(1 + s*A + s*B + s^3*A^2*B)^n` = `∑_{p, q} C(n, q) C(n + q, p) s^{p+q} A^p B^q`.
  have hExpand : ∀ (A B : Polynomial (ZMod 2)) (M : ℕ),
      ((1 + s * C A + s * C B + s ^ 3 * C (A ^ 2 * B)) ^ n).coeff M =
        ∑ q ∈ Finset.range (M + 1),
          ((Nat.choose n q : ZMod 2) * (Nat.choose (n + q) (M - q) : ZMod 2)) •
            (A ^ (M - q) * B ^ q) := by
    intro A B M
    have hFactor :
        1 + s * C A + s * C B + s ^ 3 * C (A ^ 2 * B) =
          (1 + s * C A) + s * C B * (1 + s * C A) ^ 2 := by
      have h2R : (2 : Polynomial (ZMod 2)) = 0 := by
        rw [(map_ofNat Polynomial.C 2).symm, show (2 : ZMod 2) = 0 by decide, map_zero]
      have h2 : (2 : Polynomial (Polynomial (ZMod 2))) = 0 := by
        rw [(map_ofNat Polynomial.C 2).symm, h2R, map_zero]
      have h3 : (s * C A) ^ 2 * (s * C B) = s ^ 3 * C (A ^ 2 * B) := by
        rw [map_mul, map_pow]; exact commRing_sq_mul_cube s (C A) (C B)
      rw [← h3]
      exact commRing_factor_helper h2 (s * C A) (s * C B)
    rw [hFactor, add_pow]
    have hTerm : ∀ q ∈ Finset.range (n + 1),
        (1 + s * C A) ^ q * (s * C B * (1 + s * C A) ^ 2) ^ (n - q) * ↑(n.choose q) =
          (Nat.choose n q : Polynomial (Polynomial (ZMod 2))) *
            (s ^ (n - q) * C (B ^ (n - q)) * (1 + s * C A) ^ (2 * n - q)) := by
      intro q hq
      have hqle : q ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hq)
      rw [mul_pow, mul_pow, ← pow_mul, ← map_pow]
      have hExp : q + 2 * (n - q) = 2 * n - q := by omega
      calc (1 + s * C A) ^ q * (s ^ (n - q) * C (B ^ (n - q)) * (1 + s * C A) ^ (2 * (n - q))) * ↑(n.choose q)
          = ↑(n.choose q) * (s ^ (n - q) * C (B ^ (n - q)) * ((1 + s * C A) ^ q * (1 + s * C A) ^ (2 * (n - q)))) :=
            commRing_rearrange1 _ _ _ _
        _ = ↑(n.choose q) * (s ^ (n - q) * C (B ^ (n - q)) * (1 + s * C A) ^ (2 * n - q)) := by
            rw [← pow_add, hExp]
    rw [Finset.sum_congr rfl hTerm, finset_sum_coeff]
    -- Re-index `q' = n - q`.
    have hReindex :
        (∑ q ∈ Finset.range (n + 1),
          ((n.choose q : Polynomial (Polynomial (ZMod 2))) *
            (s ^ (n - q) * C (B ^ (n - q)) * (1 + s * C A) ^ (2 * n - q))).coeff M) =
        ∑ q ∈ Finset.range (n + 1),
          ((n.choose q : Polynomial (Polynomial (ZMod 2))) *
            (s ^ q * C (B ^ q) * (1 + s * C A) ^ (n + q))).coeff M := by
      refine Finset.sum_bij (fun q _ ↦ n - q)
        (fun q hq ↦ Finset.mem_range.2 (by have := Finset.mem_range.1 hq; omega))
        (fun q₁ hq₁ q₂ hq₂ h ↦ by
          have := Finset.mem_range.1 hq₁; have := Finset.mem_range.1 hq₂; omega)
        (fun q hq ↦ ⟨n - q, Finset.mem_range.2 (by have := Finset.mem_range.1 hq; omega),
          by have := Finset.mem_range.1 hq; omega⟩)
        (fun q hq ↦ by
          have hqle : q ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hq)
          rw [Nat.choose_symm hqle, show 2 * n - (n - q) = n + q by omega])
    rw [hReindex]
    have hCoeff : ∀ q : ℕ,
        ((n.choose q : Polynomial (Polynomial (ZMod 2))) *
          (s ^ q * C (B ^ q) * (1 + s * C A) ^ (n + q))).coeff M =
        if q ≤ M then
          ((Nat.choose n q : ZMod 2) * (Nat.choose (n + q) (M - q) : ZMod 2)) •
            (A ^ (M - q) * B ^ q)
        else 0 := by
      intro q
      rw [show (n.choose q : Polynomial (Polynomial (ZMod 2))) = C (Polynomial.C (n.choose q : ZMod 2))
        by simp [C]]
      rw [show C (Polynomial.C (n.choose q : ZMod 2)) * (s ^ q * C (B ^ q) * (1 + s * C A) ^ (n + q)) =
          s ^ q * (C (Polynomial.C (n.choose q : ZMod 2) * B ^ q) * (1 + s * C A) ^ (n + q)) by
        rw [map_mul, ← mul_assoc]; exact commRing_rearrange2 _ _ _ _]
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs with hqM
      · rw [Polynomial.coeff_C_mul]
        have hBinom : ((1 + s * C A) ^ (n + q)).coeff (M - q) =
            Polynomial.C (Nat.choose (n + q) (M - q) : ZMod 2) * A ^ (M - q) := by
          rw [add_pow, finset_sum_coeff]
          have hT : ∀ j : ℕ, ((1 : Polynomial (Polynomial (ZMod 2))) ^ j * (s * C A) ^ (n + q - j) *
              ↑((n + q).choose j)).coeff (M - q) =
              if n + q - j = M - q then
                Polynomial.C ((n + q).choose j : ZMod 2) * A ^ (n + q - j)
              else 0 := by
            intro j
            rw [one_pow, one_mul, mul_pow, ← map_pow,
              show ((n + q).choose j : Polynomial (Polynomial (ZMod 2))) =
                C (Polynomial.C ((n + q).choose j : ZMod 2)) by simp [C],
              show s ^ (n + q - j) * C (A ^ (n + q - j)) * C (Polynomial.C ((n + q).choose j : ZMod 2)) =
                s ^ (n + q - j) * C (Polynomial.C ((n + q).choose j : ZMod 2) * A ^ (n + q - j)) by
                  rw [map_mul]; exact commRing_rearrange3 _ _ _,
              Polynomial.coeff_X_pow_mul']
            split_ifs with h1 h2
            · subst h2; simp [C]
            · exfalso; omega
            · exfalso; omega
            · rfl
          simp_rw [hT]
          by_cases hle : M - q ≤ n + q
          · rw [Finset.sum_eq_single (n + q - (M - q))]
            · rw [ite_pos' (by omega), show n + q - (n + q - (M - q)) = M - q by omega,
                Nat.choose_symm hle]
            · intro j hj hne
              have hjle := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
              rw [ite_neg' (by omega)]
            · intro hNot; exfalso; exact hNot (Finset.mem_range.2 (by omega))
          · rw [Nat.choose_eq_zero_of_lt (not_le.1 hle), Nat.cast_zero, map_zero, zero_mul]
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
            rw [ite_neg' (by omega)]
        rw [hBinom, Polynomial.smul_eq_C_mul, map_mul]; ring
      · rfl
    simp_rw [hCoeff]
    -- Both `range (n + 1)` and `range (M + 1)` give the same sum (since `choose n q = 0` for `q > n`).
    let K := max n M
    have h1 : (∑ q ∈ Finset.range (n + 1), if q ≤ M then
        ((Nat.choose n q : ZMod 2) * (Nat.choose (n + q) (M - q) : ZMod 2)) • (A ^ (M - q) * B ^ q)
        else 0) =
      ∑ q ∈ Finset.range (K + 1), if q ≤ M then
        ((Nat.choose n q : ZMod 2) * (Nat.choose (n + q) (M - q) : ZMod 2)) • (A ^ (M - q) * B ^ q)
        else 0 := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun q _ hNot ↦ ?_
      have hgt : n < q := by simp only [Finset.mem_range] at hNot; omega
      simp [Nat.choose_eq_zero_of_lt hgt]
    have h2 : (∑ q ∈ Finset.range (M + 1),
        ((Nat.choose n q : ZMod 2) * (Nat.choose (n + q) (M - q) : ZMod 2)) • (A ^ (M - q) * B ^ q)) =
      ∑ q ∈ Finset.range (K + 1), if q ≤ M then
        ((Nat.choose n q : ZMod 2) * (Nat.choose (n + q) (M - q) : ZMod 2)) • (A ^ (M - q) * B ^ q)
        else 0 := by
      rw [← Finset.sum_subset (Finset.range_mono (show M + 1 ≤ K + 1 by omega))]
      · exact Finset.sum_congr rfl fun q hq ↦ by
          rw [ite_pos' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hq))]
      · intro q _ hNot
        have hgt : ¬ q ≤ M := by simp only [Finset.mem_range] at hNot; omega
        rw [ite_neg' hgt]
    rw [h1, h2]
  -- **Bullett–MacDonald Symmetry** in `R[s]`:
  -- `(A₁, B₁) = (t(1+t), 1)` and `(A₂, B₂) = (1+t, t²)` satisfy `A₁ + B₁ = A₂ + B₂` and `A₁² B₁ = A₂² B₂`!
  let A₁ : Polynomial (ZMod 2) := t * (1 + t)
  let B₁ : Polynomial (ZMod 2) := 1
  let A₂ : Polynomial (ZMod 2) := 1 + t
  let B₂ : Polynomial (ZMod 2) := t ^ 2
  have hSym :
      (1 + s * C A₁ + s * C B₁ + s ^ 3 * C (A₁ ^ 2 * B₁)) ^ n =
        (1 + s * C A₂ + s * C B₂ + s ^ 3 * C (A₂ ^ 2 * B₂)) ^ n := by
    congr 1
    have hSumAB : A₁ + B₁ = A₂ + B₂ := by dsimp [A₁, B₁, A₂, B₂]; ring
    have hProdAB : A₁ ^ 2 * B₁ = A₂ ^ 2 * B₂ := by dsimp [A₁, B₁, A₂, B₂]; ring
    calc 1 + s * C A₁ + s * C B₁ + s ^ 3 * C (A₁ ^ 2 * B₁)
        = 1 + s * C (A₁ + B₁) + s ^ 3 * C (A₁ ^ 2 * B₁) := by rw [map_add, mul_add, ← add_assoc]
      _ = 1 + s * C (A₂ + B₂) + s ^ 3 * C (A₂ ^ 2 * B₂) := by rw [hSumAB, hProdAB]
      _ = 1 + s * C A₂ + s * C B₂ + s ^ 3 * C (A₂ ^ 2 * B₂) := by rw [map_add, mul_add, ← add_assoc]
  -- Extract coefficient of `s^{a + b}`, multiply by `(1 + t)^{2^{a+1} - a - 1}`, and take `t^a`!
  have hPoly := congrArg (fun P : Polynomial (Polynomial (ZMod 2)) ↦ P.coeff (a + b)) hSym
  rw [hExpand A₁ B₁ (a + b), hExpand A₂ B₂ (a + b)] at hPoly
  let N : ℕ := 2 ^ (a + 1)
  have hNgt : a + 1 ≤ N := by
    have := Nat.lt_two_pow_self (n := a + 1); omega
  let K : ℕ := N - a - 1
  have hPolyK := congrArg (fun P : Polynomial (ZMod 2) ↦ (P * (1 + t) ^ K).coeff a) hPoly
  simp only [Finset.sum_mul, finset_sum_coeff, smul_mul_assoc, Polynomial.coeff_smul,
    smul_eq_mul] at hPolyK
  -- Compute LHS of `hPolyK`: ONLY `q = b` (i.e. `p = a + b - q = a`) survives!
  have hLHS :
      (∑ q ∈ Finset.range (a + b + 1),
        (Nat.choose n q : ZMod 2) * (Nat.choose (n + q) (a + b - q) : ZMod 2) *
          (A₁ ^ (a + b - q) * B₁ ^ q * (1 + t) ^ K).coeff a) =
      (Nat.choose n b : ZMod 2) * (Nat.choose (n + b) a : ZMod 2) := by
    rw [Finset.sum_eq_single b]
    · have hEq : A₁ ^ (a + b - b) * B₁ ^ b * (1 + t) ^ K = t ^ a * (1 + t) ^ (a + K) := by
        dsimp [A₁, B₁]; rw [Nat.add_sub_cancel, one_pow, mul_one, mul_pow, mul_assoc, ← pow_add]
      rw [hEq, Polynomial.coeff_X_pow_mul', ite_pos' le_rfl, Nat.sub_self]
      have h0 : ((1 + t) ^ (a + K)).coeff 0 = 1 := by
        rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_one, Polynomial.eval_X, add_zero, one_pow]
      rw [h0, mul_one, Nat.add_sub_cancel]
    · intro q hq hne
      have hqle : q ≤ a + b := Nat.lt_succ_iff.1 (Finset.mem_range.1 hq)
      set p := a + b - q
      have hEq : A₁ ^ p * B₁ ^ q * (1 + t) ^ K = t ^ p * (1 + t) ^ (p + K) := by
        dsimp [A₁, B₁]; rw [one_pow, mul_one, mul_pow, mul_assoc, ← pow_add]
      rw [hEq, Polynomial.coeff_X_pow_mul']
      split_ifs with hpa
      · have hm1 : 1 ≤ a - p := by omega
        have hmN : a - p < 2 ^ (a + 1) := by omega
        have hBin : ((1 + t) ^ (p + K)).coeff (a - p) = (Nat.choose (p + K) (a - p) : ZMod 2) := by
          rw [add_comm 1 t, add_pow, finset_sum_coeff]
          simp only [one_pow, mul_one, Polynomial.coeff_mul_natCast, Polynomial.coeff_X_pow]
          rw [Finset.sum_ite_eq']
          split_ifs with hmem
          · rw [one_mul]
          · simp only [Finset.mem_range] at hmem
            rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
        rw [hBin, show p + K = 2 ^ (a + 1) - 1 - (a - p) by omega,
          choose_pow_two_sub_one_sub_zmod2 hm1 hmN, mul_zero]
      · rw [mul_zero]
    · intro hNot; exfalso; exact hNot (Finset.mem_range.2 (by omega))
  -- Compute RHS of `hPolyK`: ONLY `q ≤ a / 2` survive, with coefficient `C(b - q - 1, a - 2q)`!
  have hRHS :
      (∑ q ∈ Finset.range (a + b + 1),
        (Nat.choose n q : ZMod 2) * (Nat.choose (n + q) (a + b - q) : ZMod 2) *
          (A₂ ^ (a + b - q) * B₂ ^ q * (1 + t) ^ K).coeff a) =
      ∑ c ∈ Finset.range (a / 2 + 1),
        (Nat.choose (b - c - 1) (a - 2 * c) : ZMod 2) *
          (Nat.choose n c : ZMod 2) * (Nat.choose (n + c) (a + b - c) : ZMod 2) := by
    rw [← Finset.sum_subset (Finset.range_mono (show a / 2 + 1 ≤ a + b + 1 by omega))]
    · refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hc2 : 2 * c ≤ a := by have := Finset.mem_range.1 hc; omega
      have hEq : A₂ ^ (a + b - c) * B₂ ^ c * (1 + t) ^ K =
          t ^ (2 * c) * ((1 + t) ^ (b - c - 1) * (1 + t) ^ (2 ^ (a + 1))) := by
        dsimp [A₂, B₂]
        rw [← pow_mul, show a + b - c = (b - c - 1) + (a + 1) by omega]
        have hExp : a + 1 + K = 2 ^ (a + 1) := by omega
        calc (1 + t) ^ (b - c - 1 + (a + 1)) * t ^ (2 * c) * (1 + t) ^ K
            = t ^ (2 * c) * ((1 + t) ^ (b - c - 1) * ((1 + t) ^ (a + 1) * (1 + t) ^ K)) := by
              rw [pow_add]; ring
          _ = t ^ (2 * c) * ((1 + t) ^ (b - c - 1) * (1 + t) ^ (2 ^ (a + 1))) := by
              rw [← pow_add, hExp]
      rw [hEq, polynomial_one_add_X_pow_two_pow, Polynomial.coeff_X_pow_mul', ite_pos' hc2,
        mul_add, mul_one, Polynomial.coeff_add,
        mul_comm ((1 + t) ^ (b - c - 1)) (t ^ (2 ^ (a + 1))),
        Polynomial.coeff_X_pow_mul', ite_neg' (by omega), add_zero]
      have hBin : ((1 + t) ^ (b - c - 1)).coeff (a - 2 * c) =
          (Nat.choose (b - c - 1) (a - 2 * c) : ZMod 2) := by
        rw [add_comm 1 t, add_pow, finset_sum_coeff]
        simp only [one_pow, mul_one, Polynomial.coeff_mul_natCast, Polynomial.coeff_X_pow]
        rw [Finset.sum_ite_eq']
        split_ifs with hmem
        · rw [one_mul]
        · simp only [Finset.mem_range] at hmem
          rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      rw [hBin]; ring
    · intro q _ hNot
      have hgt : a < 2 * q := by simp only [Finset.mem_range] at hNot; omega
      have hEq : A₂ ^ (a + b - q) * B₂ ^ q * (1 + t) ^ K =
          t ^ (2 * q) * ((1 + t) ^ (a + b - q) * (1 + t) ^ K) := by
        dsimp [A₂, B₂]; rw [← pow_mul]; ring
      rw [hEq, Polynomial.coeff_X_pow_mul', ite_neg' (not_le.2 hgt), mul_zero]
  rw [← hLHS, ← hRHS]
  exact hPolyK

/-- **Full Adem Relations on `H*(B(ℤ/2); ℤ/2)`** for ALL `0 < a < 2b` and ALL `n : ℕ`. -/
theorem adem_B2 (n a b : ℕ) (ha : 0 < a) (hab : a < 2 * b) (x : Mod2Cohomology B2 n) :
    mod2CohomologyB2Equiv (n + b + a)
        (mod2CohomologySq B2 a (n + b) (mod2CohomologySq B2 b n x)) =
      ∑ c ∈ Finset.range (a / 2 + 1),
        (Nat.choose (b - c - 1) (a - 2 * c) : ZMod 2) *
          mod2CohomologyB2Equiv (n + c + (a + b - c))
            (mod2CohomologySq B2 (a + b - c) (n + c) (mod2CohomologySq B2 c n x)) := by
  simp_rw [mod2CohomologySq_B2]
  have h1 : (Nat.choose (n + b) a : ZMod 2) * ((Nat.choose n b : ZMod 2) * mod2CohomologyB2Equiv n x) =
      ((Nat.choose n b : ZMod 2) * (Nat.choose (n + b) a : ZMod 2)) * mod2CohomologyB2Equiv n x := by
    ring
  rw [h1, adem_binomial_zmod2 n a b ha hab, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ ↦ by ring

/-! ### Section 4: Lowest-Set-Bit Rigidity & All-Dimension, All-Degree Bounded-Cohomology Vanishing -/

/-- **Binary Lowest-Set-Bit Rigidity:** For every `r ≥ 1`, letting `2^v` be the largest power of 2
dividing `r`, we have `1 ≤ 2^v ≤ r` and `(Nat.choose r (2^v) : ZMod 2) = 1`. -/
theorem exists_twoPow_choose_zmod2_eq_one {r : ℕ} (hr : 1 ≤ r) :
    ∃ v : ℕ, 2 ^ v ≤ r ∧ (Nat.choose r (2 ^ v) : ZMod 2) = 1 := by
  have hFactor : ∀ m : ℕ, 1 ≤ m → ∃ v u : ℕ, m = 2 ^ v * (2 * u + 1) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨u, hu⟩
      · obtain ⟨v, u, hvu⟩ := ih k (by omega) (by omega)
        exact ⟨v + 1, u, by rw [pow_succ', mul_assoc, ← hvu]; omega⟩
      · exact ⟨0, u, by simp [hu]⟩
  obtain ⟨v, u, hvu⟩ := hFactor r hr
  refine ⟨v, ?_, ?_⟩
  · have : 1 ≤ 2 * u + 1 := by omega
    calc 2 ^ v = 2 ^ v * 1 := (mul_one _).symm
      _ ≤ 2 ^ v * (2 * u + 1) := Nat.mul_le_mul_left _ this
      _ = r := hvu.symm
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hMod := Choose.choose_pow_mul_pow_mul_modEq_choose_nat (p := 2) (k := v) (a := 2 * u + 1) (b := 1)
    rw [mul_one, ← hvu, Nat.choose_one_right] at hMod
    rw [← ZMod.natCast_eq_natCast_iff] at hMod
    rw [hMod]
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]

/-- **All-Dimension Bounded-Cohomology Primary Steenrod Vanishing (`m = 0`)**:
For EVERY dimension bound `D : ℕ`, EVERY simplicial set `X : SSet.{0}` satisfying
`∀ k > D, Subsingleton (Mod2Cohomology X k)`, EVERY morphism `f : B2 ⟶ X`, and EVERY `n ≥ 1`,
the induced map `mod2CohomologyMap f n : Mod2Cohomology X n →+ Mod2Cohomology B2 n` is ZERO
(and every pullback cocycle `f ≫ c` equals `zeroCocycle B2 n` strictly on the nose). -/
theorem bounded_cohomology_B2_map_zero {X : SSet.{0}} (D : ℕ)
    (hBound : ∀ k : ℕ, D < k → Subsingleton (Mod2Cohomology X k))
    (f : B2 ⟶ X) {n : ℕ} (hn : 1 ≤ n) :
    mod2CohomologyMap f n = 0 := by
  have hStep : ∀ d : ℕ, ∀ r : ℕ, 1 ≤ r → D + 1 - r ≤ d →
      ∀ x : Mod2Cohomology X r, mod2CohomologyMap f r x = 0 := by
    intro d
    induction d with
    | zero =>
      intro r _ hle x
      have hSub := hBound r (by omega)
      have hx0 : x = 0 := Subsingleton.elim x 0
      rw [hx0, map_zero]
    | succ d ih =>
      intro r hr hle x
      by_cases hgt : D < r
      · have hSub := hBound r hgt
        rw [Subsingleton.elim x 0, map_zero]
      · obtain ⟨v, _, hChoose⟩ := exists_twoPow_choose_zmod2_eq_one hr
        have hpos : 1 ≤ 2 ^ v := Nat.one_le_two_pow
        have hNext := ih (r + 2 ^ v) (by omega) (by omega) (mod2CohomologySq X (2 ^ v) r x)
        rw [mod2CohomologySq_natural] at hNext
        have hEq := congrArg (mod2CohomologyB2Equiv (r + 2 ^ v)) hNext
        rw [mod2CohomologySq_B2, hChoose, one_mul, map_zero] at hEq
        exact (mod2CohomologyB2Equiv r).injective (hEq.trans (map_zero _).symm)
  ext x
  exact hStep (D + 1) n hn (by omega) x

/-- Strict cocycle corollary of `bounded_cohomology_B2_map_zero`: for any bounded-cohomology target
`X`, any `f : B2 ⟶ X`, any `n ≥ 1`, and any cocycle `c : X ⟶ K(ℤ/2, n)`, `f ≫ c = zeroCocycle B2 n`
strictly on the nose! -/
theorem bounded_cohomology_B2_cocycle_eq_zero {X : SSet.{0}} (D : ℕ)
    (hBound : ∀ k : ℕ, D < k → Subsingleton (Mod2Cohomology X k))
    (f : B2 ⟶ X) {n : ℕ} (hn : 1 ≤ n) (c : X ⟶ (cocycles (ZMod 2) n : SSet.{0})) :
    f ≫ c = zeroCocycle B2 n := by
  have h0 : mod2CohomologyMap f n (Quotient.mk _ c) = 0 := by
    rw [bounded_cohomology_B2_map_zero D hBound f hn]; rfl
  have hev := congrArg (mod2CohomologyB2Equiv n) h0
  change evalAlt (f ≫ c) = (mod2CohomologyB2Equiv n) 0 at hev
  rw [map_zero] at hev
  rw [cocycle_eq_smul_barCocycle2 (f ≫ c), hev, smulCocycle_zero]

/-! ### Section 5: Finite Simplicial Sets Have Bounded Mod-2 Cohomology -/

/-- Any simplicial set of dimension `< d` has trivial mod-2 cohomology in every degree `k ≥ d`. -/
theorem subsingleton_mod2Cohomology_of_hasDimensionLT (M : SSet.{0}) (d : ℕ)
    [M.HasDimensionLT d] {k : ℕ} (hk : d ≤ k) :
    Subsingleton (Mod2Cohomology M k) := by
  refine ⟨fun x y ↦ ?_⟩
  refine Quotient.inductionOn₂ x y fun c₁ c₂ ↦ ?_
  have hZero : ∀ c : M ⟶ (cocycles (ZMod 2) k : SSet.{0}), c = zeroCocycle M k := by
    intro c
    refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun u ↦ ?_)
    obtain ⟨m⟩ := m
    apply Subtype.ext; apply Subtype.ext; funext α
    have hnat := congrArg (fun z ↦ z.1.1 (𝟙 ⦋k⦌))
      (ConcreteCategory.congr_hom (c.naturality α.op) u)
    simp only [ConcreteCategory.comp_apply] at hnat
    have hL : (c.app (op m) u).1.1 α = (c.app (op ⦋k⦌) (M.map α.op u)).1.1 (𝟙 ⦋k⦌) := by
      have h1 : ((cocycles (ZMod 2) k : SSet.{0}).map α.op (c.app (op m) u)).1.1 (𝟙 ⦋k⦌) =
          (c.app (op m) u).1.1 α := by
        change (c.app (op m) u).1.1 (𝟙 ⦋k⦌ ≫ α) = _; rw [Category.id_comp]
      exact h1.symm.trans hnat.symm
    rw [hL]
    have hDeg : M.map α.op u ∈ M.degenerate k := by
      rw [SSet.HasDimensionLT.degenerate_eq_top (X := M) (d := d) k hk]; trivial
    rw [SSet.mem_degenerate_iff] at hDeg
    obtain ⟨l, hl, f, _, v, hv⟩ := hDeg
    rw [← hv]
    have hnat2 := congrArg (fun z ↦ z.1.1 (𝟙 ⦋k⦌))
      (ConcreteCategory.congr_hom (c.naturality f.op) v)
    simp only [ConcreteCategory.comp_apply] at hnat2
    rw [hnat2]
    change (c.app (op ⦋l⦌) v).1.1 (𝟙 ⦋k⦌ ≫ f) = 0
    rw [Category.id_comp]
    exact (c.app (op ⦋l⦌) v).1.2 f fun hm ↦ by
      have := SimplexCategory.len_le_of_mono f
      change k ≤ l at this; omega
  rw [hZero c₁, hZero c₂]

/-- Every finite simplicial set `M` (`M.Finite`) has bounded mod-2 cohomology. -/
theorem exists_bound_mod2Cohomology_of_finite (M : SSet.{0}) [M.Finite] :
    ∃ D : ℕ, ∀ k : ℕ, D < k → Subsingleton (Mod2Cohomology M k) := by
  obtain ⟨d, hd⟩ := M.hasDimensionLT_of_finite
  exact ⟨d, fun k hk ↦ subsingleton_mod2Cohomology_of_hasDimensionLT M d (le_of_lt hk)⟩

/-! ### Section 6: `(r, m, 1)`-Shuffle Relative Evaluation on `(B2 ⊗ Δ[m], B2 ⊗ ∂Δ[m])` -/

/-- Given a subset `S ⊆ Fin (r + m)` of size `r`, the `(r, m)`-shuffle `⦋r + m⦌ ⟶ ⦋r⦌`
(incrementing at step `t` iff `t ∈ S`). -/
private def shuffleFst {r m : ℕ} (S : Finset (Fin (r + m))) (hS : S.card = r) :
    ⦋r + m⦌ ⟶ ⦋r⦌ :=
  SimplexCategory.Hom.mk ⟨fun v ↦
    ⟨(S.filter fun t : Fin (r + m) ↦ t.1 < v.1).card, by
      have := Finset.card_le_card (Finset.filter_subset (fun t : Fin (r + m) ↦ t.1 < v.1) S)
      change _ < r + 1; omega⟩,
    fun a b hab ↦ Finset.card_le_card fun t ht ↦
      Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ht).1, lt_of_lt_of_le (Finset.mem_filter.1 ht).2 hab⟩⟩

/-- Given a subset `S ⊆ Fin (r + m)` of size `r`, the `(r, m)`-shuffle `⦋r + m⦌ ⟶ ⦋m⦌`
(incrementing at step `t` iff `t ∉ S`). -/
private def shuffleSnd {r m : ℕ} (S : Finset (Fin (r + m))) (hS : S.card = r) :
    ⦋r + m⦌ ⟶ ⦋m⦌ :=
  SimplexCategory.Hom.mk ⟨fun v ↦
    ⟨((Finset.univ \ S).filter fun t : Fin (r + m) ↦ t.1 < v.1).card, by
      have h1 := Finset.card_le_card (Finset.filter_subset (fun t : Fin (r + m) ↦ t.1 < v.1) (Finset.univ \ S))
      have h2 : (Finset.univ \ S).card = m := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hS]; omega
      change _ < m + 1; omega⟩,
    fun a b hab ↦ Finset.card_le_card fun t ht ↦
      Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ht).1, lt_of_lt_of_le (Finset.mem_filter.1 ht).2 hab⟩⟩

/-- The `(r + m)`-simplex of `B2 ⊗ Δ[m]` associated to an `(r, m)`-shuffle `S ⊆ Fin (r + m)`. -/
def shuffleSimplex (m r : ℕ) (S : Finset (Fin (r + m))) (hS : S.card = r) :
    (B2 ⊗ (Δ[m] : SSet.{0})).obj (op ⦋r + m⦌) :=
  (B2.map (shuffleFst S hS).op (altSimplex r), stdSimplex.objEquiv.symm (shuffleSnd S hS))

/-- Evaluation of a relative `(r + m)`-cocycle on `B2 ⊗ Δ[m]` against the fundamental relative
shuffle cycle `altSimplex r ⊗ Δ[m]`. -/
def evalSuspAlt (m r : ℕ) (z : B2 ⊗ (Δ[m] : SSet.{0}) ⟶ (cocycles (ZMod 2) (r + m) : SSet.{0})) :
    ZMod 2 :=
  ∑ S : Finset (Fin (r + m)),
    if hS : S.card = r then (z.app (op ⦋r + m⦌) (shuffleSimplex m r S hS)).1.1 (𝟙 ⦋r + m⦌)
    else 0

/-- `evalSuspAlt m r (suspCocycle m r (barCocycle2 r)) = 1` for EVERY `m, r : ℕ`. -/
theorem evalSuspAlt_suspBarCocycle2 (m r : ℕ) :
    evalSuspAlt m r (suspCocycle m r (barCocycle2 r)) = 1 := by
  classical
  unfold evalSuspAlt
  let S₀ : Finset (Fin (r + m)) := Finset.univ.filter fun t : Fin (r + m) ↦ t.1 < r
  have hS₀ : S₀.card = r := by
    have hEq : S₀ = (Finset.range r).attach.image fun x ↦ ⟨x.1, by have := Finset.mem_range.1 x.2; omega⟩ := by
      ext t; simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      exact ⟨fun h ↦ ⟨t.1, h, Fin.ext rfl⟩, fun ⟨x, hx, hEq⟩ ↦ by rw [← hEq]; exact hx⟩
    rw [hEq, Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (congrArg Fin.val h))]; simp
  rw [Finset.sum_eq_single S₀]
  · rw [dite_pos' hS₀, suspCocycle_app_val]
    dsimp only [shuffleSimplex]
    rw [Category.id_comp, Equiv.apply_symm_apply, barCocycle2_app_val]
    have hBack : backFace r m ≫ shuffleSnd S₀ hS₀ = 𝟙 ⦋m⦌ := by
      ext j
      change ((Finset.univ \ S₀).filter fun t : Fin (r + m) ↦ t.1 < r + j.1).card = j.1
      have hEq : ((Finset.univ \ S₀).filter fun t : Fin (r + m) ↦ t.1 < r + j.1) =
          (Finset.range j.1).attach.image fun x ↦ ⟨r + x.1, by have := Finset.mem_range.1 x.2; have := j.2; omega⟩ := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, S₀,
          Finset.mem_image, Finset.mem_attach, Subtype.exists, Finset.mem_range]
        exact ⟨fun ⟨hge, hlt⟩ ↦ ⟨t.1 - r, by omega, Fin.ext (by dsimp; omega)⟩,
          fun ⟨x, hx, hEq⟩ ↦ by rw [← hEq]; dsimp; omega⟩
      rw [hEq, Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (by
        have := congrArg Fin.val h; dsimp at this; omega))]; simp
    have hFront : frontFace r m ≫ shuffleFst S₀ hS₀ = 𝟙 ⦋r⦌ := by
      ext j
      change (S₀.filter fun t : Fin (r + m) ↦ t.1 < j.1).card = j.1
      have hEq : (S₀.filter fun t : Fin (r + m) ↦ t.1 < j.1) =
          (Finset.range j.1).attach.image fun x ↦ ⟨x.1, by have := Finset.mem_range.1 x.2; have := j.2; omega⟩ := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₀,
          Finset.mem_image, Finset.mem_attach, Subtype.exists, Finset.mem_range]
        exact ⟨fun ⟨_, hlt⟩ ↦ ⟨t.1, hlt, Fin.ext rfl⟩,
          fun ⟨x, hx, hEq⟩ ↦ by rw [← hEq]; have := j.2; exact ⟨by omega, hx⟩⟩
      rw [hEq, Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (congrArg Fin.val h))]; simp
    change barEval (B2.map (frontFace r m).op (B2.map (shuffleFst S₀ hS₀).op (altSimplex r))) *
      (if backFace r m ≫ shuffleSnd S₀ hS₀ = 𝟙 ⦋m⦌ then 1 else 0) = 1
    rw [sset_map_comp, ← op_comp, hFront, op_id, sset_map_id,
      barEval_altSimplex, ite_pos' hBack, mul_one]
  · intro S _ hne
    by_cases hS : S.card = r
    · rw [dite_pos' hS, suspCocycle_app_val]
      dsimp only [shuffleSimplex]
      rw [Category.id_comp, Equiv.apply_symm_apply]
      have hBackNe : backFace r m ≫ shuffleSnd S hS ≠ 𝟙 ⦋m⦌ := by
        intro hEq
        have h0 := congrArg (fun g : ⦋m⦌ ⟶ ⦋m⦌ ↦ (g.toOrderHom ⟨0, by omega⟩).1) hEq
        change ((Finset.univ \ S).filter fun t : Fin (r + m) ↦ t.1 < r + 0).card = 0 at h0
        rw [Nat.add_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
        have hSub : S₀ ⊆ S := by
          intro t ht
          by_contra htNotS
          exact h0 (Finset.mem_sdiff.2 ⟨Finset.mem_univ t, htNotS⟩) (Finset.mem_filter.1 ht).2
        exact hne (Finset.eq_of_subset_of_card_le hSub (by omega)).symm
      change _ * (if backFace r m ≫ shuffleSnd S hS = 𝟙 ⦋m⦌ then 1 else 0) = 0
      rw [ite_neg' hBackNe, mul_zero]
    · rw [dite_neg' hS]
  · intro h; exact absurd (Finset.mem_univ S₀) h

/-- A relative homotopy between two cocycles `z₀, z₁ : B2 ⊗ Δ[m] ⟶ K(ℤ/2, d)` that stays zero on
`(B2 ⊗ ∂Δ[m]) ⊗ Δ[1]`. -/
structure RelBoundaryHomotopy (m d : ℕ)
    (z₀ z₁ : B2 ⊗ (Δ[m] : SSet.{0}) ⟶ (cocycles (ZMod 2) d : SSet.{0})) where
  homotopy : SSet.Homotopy z₀ z₁
  relBoundary : ((𝟙 B2 ⊗ₘ (boundary.{0} m).ι) ⊗ₘ 𝟙 (Δ[1] : SSet.{0})) ≫ homotopy.h =
    zeroCocycle ((B2 ⊗ (boundary.{0} m : SSet.{0})) ⊗ (Δ[1] : SSet.{0})) d

def relBoundaryHomotopy_postcomp {m d d' : ℕ}
    {z₀ z₁ : B2 ⊗ (Δ[m] : SSet.{0}) ⟶ (cocycles (ZMod 2) d : SSet.{0})}
    (H : RelBoundaryHomotopy m d z₀ z₁)
    (g : (cocycles (ZMod 2) d : SSet.{0}) ⟶ (cocycles (ZMod 2) d' : SSet.{0}))
    (hg0 : zeroCocycle ((B2 ⊗ (boundary.{0} m : SSet.{0})) ⊗ (Δ[1] : SSet.{0})) d ≫ g =
      zeroCocycle _ d') :
    RelBoundaryHomotopy m d' (z₀ ≫ g) (z₁ ≫ g) where
  homotopy := SSet.RelativeMorphism.Homotopy.postcomp H.homotopy
    (SSet.RelativeMorphism.botEquiv.symm g) (by simp)
  relBoundary := by
    change ((𝟙 B2 ⊗ₘ (boundary.{0} m).ι) ⊗ₘ 𝟙 (Δ[1] : SSet.{0})) ≫ H.homotopy.h ≫ g = _
    rw [← Category.assoc, H.relBoundary, hg0]

/-- **Relative Homotopy Invariance of `evalSuspAlt`**:
Any `RelBoundaryHomotopy m (r + m) z₀ z₁` preserves `evalSuspAlt m r`! -/
theorem evalSuspAlt_eq_of_relBoundaryHomotopy {m r : ℕ}
    {z₀ z₁ : B2 ⊗ (Δ[m] : SSet.{0}) ⟶ (cocycles (ZMod 2) (r + m) : SSet.{0})}
    (H : RelBoundaryHomotopy m (r + m) z₀ z₁) :
    evalSuspAlt m r z₀ = evalSuspAlt m r z₁ := by
  classical
  let h : (B2 ⊗ (Δ[m] : SSet.{0})) ⊗ (Δ[1] : SSet.{0}) ⟶
      (cocycles (ZMod 2) (r + m) : SSet.{0}) := H.homotopy.h
  -- Index set of `(r, m, 1)`-shuffles: pairs `(S, t)` with `S ⊆ Fin (r + m + 1)`, `S.card = r`, `t ∉ S`.
  let N := r + m + 1
  let sh3Fst : (S : Finset (Fin N)) → S.card = r → (⦋N⦌ ⟶ ⦋r⦌) := fun S hS ↦
    SimplexCategory.Hom.mk ⟨fun v ↦
      ⟨(S.filter fun x : Fin N ↦ x.1 < v.1).card, by
        have := Finset.card_le_card (Finset.filter_subset (fun x : Fin N ↦ x.1 < v.1) S)
        change _ < r + 1; omega⟩,
      fun a b hab ↦ Finset.card_le_card fun x hx ↦
        Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).1, lt_of_lt_of_le (Finset.mem_filter.1 hx).2 hab⟩⟩
  let sh3Snd : (S : Finset (Fin N)) → (t : Fin N) → S.card = r → t ∉ S → (⦋N⦌ ⟶ ⦋m⦌) :=
    fun S t hS ht ↦
    SimplexCategory.Hom.mk ⟨fun v ↦
      ⟨(((Finset.univ \ S).erase t).filter fun x : Fin N ↦ x.1 < v.1).card, by
        have h1 := Finset.card_le_card (Finset.filter_subset (fun x : Fin N ↦ x.1 < v.1) ((Finset.univ \ S).erase t))
        have h2 : ((Finset.univ \ S).erase t).card = m := by
          rw [Finset.card_erase_of_mem (Finset.mem_sdiff.2 ⟨Finset.mem_univ t, ht⟩),
            Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hS]; omega
        change _ < m + 1; omega⟩,
      fun a b hab ↦ Finset.card_le_card fun x hx ↦
        Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).1, lt_of_lt_of_le (Finset.mem_filter.1 hx).2 hab⟩⟩
  let sh3Trd : Fin N → (⦋N⦌ ⟶ ⦋1⦌) := fun t ↦
    SimplexCategory.Hom.mk ⟨fun v ↦ if v.1 ≤ t.1 then 0 else 1, fun a b hab ↦ by
      change a.1 ≤ b.1 at hab; dsimp only
      split_ifs with h1 h2 h3
      · exact le_rfl
      · exact Fin.zero_le _
      · exfalso; omega
      · exact le_rfl⟩
  -- Helper: any `(r + m)`-simplex of `(B2 ⊗ Δ[m]) ⊗ Δ[1]` whose `Δ[m]`-coordinate is NOT surjective
  -- evaluates to `0` under `h` (by `H.relBoundary`).
  have hBdryZero : ∀ (u : ((B2 ⊗ (Δ[m] : SSet.{0})) ⊗ (Δ[1] : SSet.{0})).obj (op ⦋r + m⦌)),
      ¬ Function.Surjective (stdSimplex.asOrderHom u.1.2) →
      (h.app (op ⦋r + m⦌) u).1.1 (𝟙 ⦋r + m⦌) = 0 := by
    intro u hNotSurj
    let ub : ((B2 ⊗ (boundary.{0} m : SSet.{0})) ⊗ (Δ[1] : SSet.{0})).obj (op ⦋r + m⦌) :=
      ((u.1.1, ⟨u.1.2, hNotSurj⟩), u.2)
    have hEq := congrArg (fun z ↦ z.1.1 (𝟙 ⦋r + m⦌))
      (ConcreteCategory.congr_hom (NatTrans.congr_app H.relBoundary (op ⦋r + m⦌)) ub)
    exact hEq
  -- For each valid `(S, t)` and face `j : Fin (N + 1)`, evaluate `h (δ j (sh3(S, t)))`.
  let valid := (Finset.univ : Finset (Finset (Fin N) × Fin N)).filter
    fun p ↦ p.1.card = r ∧ p.2 ∉ p.1
  let F : Finset (Fin N) × Fin N → Fin (N + 1) → ZMod 2 := fun p j ↦
    if hp : p.1.card = r ∧ p.2 ∉ p.1 then
      let σ : ((B2 ⊗ (Δ[m] : SSet.{0})) ⊗ (Δ[1] : SSet.{0})).obj (op ⦋N⦌) :=
        ((B2.map (sh3Fst p.1 hp.1).op (altSimplex r),
          stdSimplex.objEquiv.symm (sh3Snd p.1 p.2 hp.1 hp.2)),
         stdSimplex.objEquiv.symm (sh3Trd p.2))
      (h.app (op ⦋r + m⦌) (((B2 ⊗ (Δ[m] : SSet.{0})) ⊗ (Δ[1] : SSet.{0})).map
        (SimplexCategory.δ j).op σ)).1.1 (𝟙 ⦋r + m⦌)
    else 0
  -- Each `p ∈ valid` has `∑ j, F p j = 0` by cocycle condition of `h`.
  have hCoc : ∀ p ∈ valid, ∑ j : Fin (N + 1), F p j = 0 := by
    intro p hp
    have hp' := (Finset.mem_filter.1 hp).2
    let σ : ((B2 ⊗ (Δ[m] : SSet.{0})) ⊗ (Δ[1] : SSet.{0})).obj (op ⦋N⦌) :=
      ((B2.map (sh3Fst p.1 hp'.1).op (altSimplex r),
        stdSimplex.objEquiv.symm (sh3Snd p.1 p.2 hp'.1 hp'.2)),
       stdSimplex.objEquiv.symm (sh3Trd p.2))
    have h0 := congrFun (h.app (op ⦋N⦌) σ).2 (𝟙 ⦋N⦌)
    rw [cobdry_zmod2] at h0
    convert h0 using 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [F, dite_pos' hp']
    have hnat := congrArg (fun z ↦ z.1.1 (𝟙 ⦋r + m⦌))
      (ConcreteCategory.congr_hom (h.naturality (SimplexCategory.δ j).op) σ)
    simp only [ConcreteCategory.comp_apply] at hnat
    rw [hnat]
    change (h.app (op ⦋N⦌) σ).1.1 (𝟙 ⦋r + m⦌ ≫ SimplexCategory.δ j) =
      (h.app (op ⦋N⦌) σ).1.1 (SimplexCategory.δ j ≫ 𝟙 ⦋N⦌)
    rw [Category.id_comp, Category.comp_id]
  have hTotal : ∑ p ∈ valid, ∑ j : Fin (N + 1), F p j = 0 :=
    Finset.sum_eq_zero hCoc
  -- Split `∑ j : Fin (N + 1)` into `j = 0`, `j = last`, and interior `1 ≤ j ≤ r + m`.
  -- Color of each step `x : Fin N` in `p = (S, t)`: `0` if `x ∈ S`, `1` if `x = t`, `2` otherwise (`Δ[m]`).
  let col : Finset (Fin N) × Fin N → Fin N → Fin 3 := fun p x ↦
    if x ∈ p.1 then 0 else if x = p.2 then 1 else 2
  -- Key helper for `sh3` coordinate values after `δ j`:
  -- Step `x` moves `(fst, snd, trd)` by `e_{col p x}`!
  -- 1. Interior face `j` (`1 ≤ j ≤ r + m`): look at `x₀ = j - 1` and `x₁ = j`.
  --    - If `col p x₀ ≠ col p x₁`: swapping `x₀ ↔ x₁` in `(S, t)` gives an involution on `valid`
  --      with the EXACT same `δ j` face (so sums to 0 in `ZMod 2`)!
  --    - If `col p x₀ = col p x₁ = 0`: both steps are in `B2`, so `δ j` has a `0`-edge in `B2` and
  --      constant `Δ[m]` and `Δ[1]` across `{j - 1, j}` → degenerate → `F p j = 0`!
  --    - If `col p x₀ = col p x₁ = 2`: both steps are in `Δ[m]`, so `δ j` skips a vertex of `Δ[m]`
  --      → not surjective → `F p j = 0` by `hBdryZero`!
  --    - `col p x₀ = col p x₁ = 1` is impossible since `t` is unique (`x₀ ≠ x₁`).
  have hIntZero : ∀ j : Fin (r + m),
      ∑ p ∈ valid, F p j.succ.castSucc = 0 := by
    intro j
    let x₀ : Fin N := ⟨j.1, by omega⟩
    let x₁ : Fin N := ⟨j.1 + 1, by omega⟩
    have hx01 : x₀ ≠ x₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [x₀, x₁] at this; omega
    -- Same-color terms vanish individually!
    have hSameZero : ∀ p ∈ valid, col p x₀ = col p x₁ → F p j.succ.castSucc = 0 := by
      intro p hp hcol
      have hp' := (Finset.mem_filter.1 hp).2
      simp only [F, dite_pos' hp']
      let σ : ((B2 ⊗ (Δ[m] : SSet.{0})) ⊗ (Δ[1] : SSet.{0})).obj (op ⦋N⦌) :=
        ((B2.map (sh3Fst p.1 hp'.1).op (altSimplex r),
          stdSimplex.objEquiv.symm (sh3Snd p.1 p.2 hp'.1 hp'.2)),
         stdSimplex.objEquiv.symm (sh3Trd p.2))
      let face := ((B2 ⊗ (Δ[m] : SSet.{0})) ⊗ (Δ[1] : SSet.{0})).map
        (SimplexCategory.δ j.succ.castSucc).op σ
      by_cases hx0S : x₀ ∈ p.1
      · have hx1S : x₁ ∈ p.1 := by
          by_contra hNot
          have h1 : col p x₀ = 0 := by simp [col, hx0S]
          have h2 : col p x₁ ≠ 0 := by simp [col, hNot]; split_ifs <;> decide
          exact h2 (hcol.symm.trans h1)
        -- Both `x₀, x₁ ∈ p.1` (hence `x₀ ≠ p.2` and `x₁ ≠ p.2`): `face` is degenerate along `σ j`!
        have hx0ne : x₀ ≠ p.2 := fun h ↦ hp'.2 (h ▸ hx0S)
        have hx1ne : x₁ ≠ p.2 := fun h ↦ hp'.2 (h ▸ hx1S)
        let d := r + m - 1
        have hrm : r + m = d + 1 := by have := j.2; omega
        let j' : Fin (d + 1) := ⟨j.1, by omega⟩
        have hd0 : ((SimplexCategory.δ j.succ.castSucc).toOrderHom j.castSucc).1 = j.1 := by
          rw [delta_val]; dsimp only [Fin.val_castSucc, Fin.val_succ]; rw [ite_pos' (by omega)]
        have hd1 : ((SimplexCategory.δ j.succ.castSucc).toOrderHom j.succ).1 = j.1 + 2 := by
          rw [delta_val]; dsimp only [Fin.val_castSucc, Fin.val_succ]; rw [ite_neg' (by omega)]
        -- Check the three coordinates on `{j, j + 1}` of `face`!
        have hFstDiff : ((SimplexCategory.δ j.succ.castSucc ≫ sh3Fst p.1 hp'.1).toOrderHom j.succ).1 -
            ((SimplexCategory.δ j.succ.castSucc ≫ sh3Fst p.1 hp'.1).toOrderHom j.castSucc).1 = 2 := by
          change (p.1.filter fun x : Fin N ↦ x.1 < ((SimplexCategory.δ j.succ.castSucc).toOrderHom j.succ).1).card -
            (p.1.filter fun x : Fin N ↦ x.1 < ((SimplexCategory.δ j.succ.castSucc).toOrderHom j.castSucc).1).card = 2
          rw [hd0, hd1]
          have hSplit : (p.1.filter fun x : Fin N ↦ x.1 < j.1 + 2) =
              insert x₁ (insert x₀ (p.1.filter fun x : Fin N ↦ x.1 < j.1)) := by
            ext x; simp only [Finset.mem_filter, Finset.mem_insert, Fin.ext_iff, x₀, x₁]
            constructor
            · rintro ⟨hx, hlt⟩
              by_cases h1 : x.1 = j.1 + 1
              · exact Or.inl h1
              · by_cases h0 : x.1 = j.1
                · exact Or.inr (Or.inl h0)
                · exact Or.inr (Or.inr ⟨hx, by omega⟩)
            · rintro (h1 | h0 | ⟨hx, hlt⟩)
              · exact ⟨(Fin.ext h1 : x = x₁) ▸ hx1S, by omega⟩
              · exact ⟨(Fin.ext h0 : x = x₀) ▸ hx0S, by omega⟩
              · exact ⟨hx, by omega⟩
          rw [hSplit, Finset.card_insert_of_notMem (by simp [Fin.ext_iff, x₀, x₁]),
            Finset.card_insert_of_notMem (by simp [x₀])]; omega
        have hSndEq : (SimplexCategory.δ j.succ.castSucc ≫ sh3Snd p.1 p.2 hp'.1 hp'.2).toOrderHom j.castSucc =
            (SimplexCategory.δ j.succ.castSucc ≫ sh3Snd p.1 p.2 hp'.1 hp'.2).toOrderHom j.succ := by
          ext
          change (((Finset.univ \ p.1).erase p.2).filter fun x : Fin N ↦
              x.1 < ((SimplexCategory.δ j.succ.castSucc).toOrderHom j.castSucc).1).card =
            (((Finset.univ \ p.1).erase p.2).filter fun x : Fin N ↦
              x.1 < ((SimplexCategory.δ j.succ.castSucc).toOrderHom j.succ).1).card
          rw [hd0, hd1]; congr 1; ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨hne, hxS⟩, hlt⟩; exact ⟨⟨hne, hxS⟩, by omega⟩
          · rintro ⟨⟨hne, hxS⟩, hlt⟩
            refine ⟨⟨hne, hxS⟩, ?_⟩
            have hne0 : x.1 ≠ j.1 := fun h ↦ hxS ((Fin.ext h : x = x₀) ▸ hx0S)
            have hne1 : x.1 ≠ j.1 + 1 := fun h ↦ hxS ((Fin.ext h : x = x₁) ▸ hx1S)
            omega
        have hTrdEq : (SimplexCategory.δ j.succ.castSucc ≫ sh3Trd p.2).toOrderHom j.castSucc =
            (SimplexCategory.δ j.succ.castSucc ≫ sh3Trd p.2).toOrderHom j.succ := by
          change (if ((SimplexCategory.δ j.succ.castSucc).toOrderHom j.castSucc).1 ≤ p.2.1 then 0 else 1) =
            (if ((SimplexCategory.δ j.succ.castSucc).toOrderHom j.succ).1 ≤ p.2.1 then 0 else 1)
          rw [hd0, hd1]
          have hne0 : j.1 ≠ p.2.1 := fun h ↦ hx0ne (Fin.ext h)
          have hne1 : j.1 + 1 ≠ p.2.1 := fun h ↦ hx1ne (Fin.ext h)
          by_cases hle : j.1 + 2 ≤ p.2.1
          · rw [ite_pos' (by omega), ite_pos' hle]
          · rw [ite_neg' (by omega), ite_neg' hle]
        -- Thus `face` factors through `σ j' : ⦋d + 1⦌ ⟶ ⦋d⦌`!
        let σj : ⦋r + m⦌ ⟶ ⦋d⦌ := eqToHom (by rw [hrm]) ≫ SimplexCategory.σ j'
        let δj : ⦋d⦌ ⟶ ⦋r + m⦌ := SimplexCategory.δ j'.succ ≫ eqToHom (by rw [hrm])
        have hDegFace : ((B2 ⊗ (Δ[m] : SSet.{0})) ⊗ (Δ[1] : SSet.{0})).map σj.op
            (((B2 ⊗ (Δ[m] : SSet.{0})) ⊗ (Δ[1] : SSet.{0})).map δj.op face) = face := by
          have hIdComp : ∀ (g : ⦋r + m⦌ ⟶ _),
              g.toOrderHom j.castSucc = g.toOrderHom j.succ → (σj ≫ δj) ≫ g = g := by
            intro target g hgj
            ext v
            have hvEq : ((σj ≫ δj).toOrderHom v).1 = if v.1 = j.1 + 1 then j.1 else v.1 := by
              have : ∀ {a b : ℕ} (hab : a = b + 1) (k : Fin (b + 1)) (w : Fin (a + 1)),
                  ((eqToHom (by rw [hab]) ≫ SimplexCategory.σ k ≫
                    SimplexCategory.δ k.succ ≫ eqToHom (by rw [hab])).toOrderHom w).1 =
                  if w.1 = k.1 + 1 then k.1 else w.1 := by
                intro a b hab k w; subst hab
                simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
                change ((SimplexCategory.δ k.succ).toOrderHom ((SimplexCategory.σ k).toOrderHom w)).1 = _
                rw [delta_val, sigma_val]
                dsimp only [Fin.val_succ]
                split_ifs <;> omega
              simpa [σj, δj, Category.assoc] using this hrm j' v
            change (g.toOrderHom ((σj ≫ δj).toOrderHom v)).1 = (g.toOrderHom v).1
            by_cases hv : v.1 = j.1 + 1
            · have h1 : (σj ≫ δj).toOrderHom v = j.castSucc := Fin.ext (by rw [hvEq, ite_pos' hv]; rfl)
              have h2 : v = j.succ := Fin.ext hv
              rw [h1, h2, hgj]
            · have h1 : (σj ≫ δj).toOrderHom v = v := Fin.ext (by rw [hvEq, ite_neg' hv])
              rw [h1]
          refine Prod.ext (Prod.ext ?_ ?_) ?_
          · change B2.map σj.op (B2.map δj.op face.1.1) = face.1.1
            have hEq0 : edgeLabel face.1.1 j = 0 := by
              change edgeLabel (B2.map (SimplexCategory.δ j.succ.castSucc).op
                (B2.map (sh3Fst p.1 hp'.1).op (altSimplex r))) j = 0
              rw [sset_map_comp, ← op_comp, b2_map_edgeLabel,
                altSimplex_map_toAdd]
              change (((((SimplexCategory.δ j.succ.castSucc ≫ sh3Fst p.1 hp'.1).toOrderHom j.succ).1 -
                ((SimplexCategory.δ j.succ.castSucc ≫ sh3Fst p.1 hp'.1).toOrderHom j.castSucc).1 : ℕ) : ZMod 2)) = 0
              rw [hFstDiff]; decide
            have hGen : ∀ {a b : ℕ} (hab : a = b + 1) (y : B2 _⦋a⦌) (k : Fin a),
                edgeLabel y k = 0 →
                B2.map (eqToHom (by rw [hab]) ≫ SimplexCategory.σ ⟨k.1, by omega⟩).op
                  (B2.map (SimplexCategory.δ (⟨k.1, by omega⟩ : Fin (b + 1)).succ ≫
                    eqToHom (by rw [hab])).op y) = y := by
              intro a b hab y k hk; subst hab
              simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
              exact b2_degenerate_of_edgeLabel_zero y k hk
            exact hGen hrm face.1.1 j hEq0
          · apply stdSimplex.objEquiv.injective
            change (σj ≫ δj) ≫ (SimplexCategory.δ j.succ.castSucc ≫ sh3Snd p.1 p.2 hp'.1 hp'.2) = _
            exact hIdComp _ hSndEq
          · apply stdSimplex.objEquiv.injective
            change (σj ≫ δj) ≫ (SimplexCategory.δ j.succ.castSucc ≫ sh3Trd p.2) = _
            exact hIdComp _ hTrdEq
        change (h.app (op ⦋r + m⦌) face).1.1 (𝟙 ⦋r + m⦌) = 0
        rw [← hDegFace]
        have hnat := congrArg (fun z ↦ z.1.1 (𝟙 ⦋r + m⦌))
          (ConcreteCategory.congr_hom (h.naturality σj.op)
            (((B2 ⊗ (Δ[m] : SSet.{0})) ⊗ (Δ[1] : SSet.{0})).map δj.op face))
        simp only [ConcreteCategory.comp_apply] at hnat
        rw [hnat]
        change (h.app (op ⦋d⦌) _).1.1 (𝟙 ⦋r + m⦌ ≫ σj) = 0
        rw [Category.id_comp]
        exact (h.app (op ⦋d⦌) _).1.2 σj fun hm ↦ by
          have := SimplexCategory.len_le_of_mono σj
          change r + m ≤ d at this; omega
      · -- `x₀ ∉ p.1`, so `col p x₀ ≠ 0`. Since `col p x₀ = col p x₁` and `x₀ ≠ x₁`, both must be `2`!
        have hx0ne : x₀ ≠ p.2 := by
          intro hEq
          have h1 : col p x₀ = 1 := by simp [col, hx0S, hEq]
          have h2 : col p x₁ ≠ 1 := by
            have hne' : x₁ ≠ p.2 := fun h ↦ hx01 (hEq.trans h.symm)
            simp only [col, hne', ↓reduceIte]; split_ifs <;> decide
          exact h2 (hcol.symm.trans h1)
        have hx1S : x₁ ∉ p.1 := by
          intro hIn
          have h1 : col p x₀ = 2 := by simp [col, hx0S, hx0ne]
          have h2 : col p x₁ = 0 := by simp [col, hIn]
          exact absurd (h1.symm.trans (hcol.trans h2)) (by decide)
        have hx1ne : x₁ ≠ p.2 := by
          intro hEq
          have h1 : col p x₀ = 2 := by simp [col, hx0S, hx0ne]
          have h2 : col p x₁ = 1 := by simp [col, hEq, hp'.2]
          exact absurd (h1.symm.trans (hcol.trans h2)) (by decide)
        -- Thus BOTH `x₀` and `x₁` are in `(univ \ p.1).erase p.2` (`Δ[m]`-steps)!
        -- So `sh3Snd` increases by 2 across `{j, j + 2}` and misses the intermediate vertex of `⦋m⦌`!
        refine hBdryZero face fun hSurj ↦ ?_
        let vMiss : Fin (m + 1) :=
          ⟨(((Finset.univ \ p.1).erase p.2).filter fun x : Fin N ↦ x.1 < j.1).card + 1, by
            have hx0M : x₀ ∈ (Finset.univ \ p.1).erase p.2 :=
              Finset.mem_erase.2 ⟨hx0ne, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hx0S⟩⟩
            have hSub : insert x₀ (((Finset.univ \ p.1).erase p.2).filter fun x : Fin N ↦ x.1 < j.1) ⊆
                (Finset.univ \ p.1).erase p.2 := by
              intro x hx
              rcases Finset.mem_insert.1 hx with rfl | h
              · exact hx0M
              · exact (Finset.mem_filter.1 h).1
            have hCard := Finset.card_le_card hSub
            rw [Finset.card_insert_of_notMem (by simp [x₀]),
              Finset.card_erase_of_mem (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hp'.2⟩),
              Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hp'.1] at hCard
            omega⟩
        obtain ⟨w, hw⟩ := hSurj vMiss
        have hwVal : (((Finset.univ \ p.1).erase p.2).filter fun x : Fin N ↦
            x.1 < ((SimplexCategory.δ j.succ.castSucc).toOrderHom w).1).card =
            (((Finset.univ \ p.1).erase p.2).filter fun x : Fin N ↦ x.1 < j.1).card + 1 :=
          congrArg Fin.val hw
        by_cases hlt : w.1 < j.1 + 1
        · have hdw : ((SimplexCategory.δ j.succ.castSucc).toOrderHom w).1 ≤ j.1 := by
            rw [delta_val]; dsimp only [Fin.val_castSucc, Fin.val_succ]; rw [ite_pos' hlt]; omega
          have hSub : (((Finset.univ \ p.1).erase p.2).filter fun x : Fin N ↦
                x.1 < ((SimplexCategory.δ j.succ.castSucc).toOrderHom w).1) ⊆
              (((Finset.univ \ p.1).erase p.2).filter fun x : Fin N ↦ x.1 < j.1) :=
            fun x hx ↦ Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).1, by
              have := (Finset.mem_filter.1 hx).2; omega⟩
          have := Finset.card_le_card hSub; omega
        · have hdw : j.1 + 2 ≤ ((SimplexCategory.δ j.succ.castSucc).toOrderHom w).1 := by
            rw [delta_val]; dsimp only [Fin.val_castSucc, Fin.val_succ]; rw [ite_neg' hlt]; omega
          have hx0M : x₀ ∈ (Finset.univ \ p.1).erase p.2 :=
            Finset.mem_erase.2 ⟨hx0ne, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hx0S⟩⟩
          have hx1M : x₁ ∈ (Finset.univ \ p.1).erase p.2 :=
            Finset.mem_erase.2 ⟨hx1ne, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hx1S⟩⟩
          have hSub : insert x₁ (insert x₀ (((Finset.univ \ p.1).erase p.2).filter fun x : Fin N ↦ x.1 < j.1)) ⊆
              (((Finset.univ \ p.1).erase p.2).filter fun x : Fin N ↦
                x.1 < ((SimplexCategory.δ j.succ.castSucc).toOrderHom w).1) := by
            intro x hx
            rcases Finset.mem_insert.1 hx with rfl | h1
            · exact Finset.mem_filter.2 ⟨hx1M, by change j.1 + 1 < _; omega⟩
            · rcases Finset.mem_insert.1 h1 with rfl | h2
              · exact Finset.mem_filter.2 ⟨hx0M, by change j.1 < _; omega⟩
              · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 h2).1, by
                  have := (Finset.mem_filter.1 h2).2; omega⟩
          have hCard := Finset.card_le_card hSub
          rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff, x₀, x₁]),
            Finset.card_insert_of_notMem (by simp [x₀])] at hCard
          omega
    -- Swapping `x₀ ↔ x₁` is a fixed-point-free involution on `{p ∈ valid | col p x₀ ≠ col p x₁}`
    -- preserving `F p j.succ.castSucc`!
    let diffSet := valid.filter fun p ↦ col p x₀ ≠ col p x₁
    have hSub : ∑ p ∈ valid, F p j.succ.castSucc = ∑ p ∈ diffSet, F p j.succ.castSucc := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hNot ↦ ?_
      have hEq : col p x₀ = col p x₁ := by
        by_contra hne; exact hNot (Finset.mem_filter.2 ⟨hp, hne⟩)
      exact hSameZero p hp hEq
    rw [hSub]
    let sw : Equiv.Perm (Fin N) := Equiv.swap x₀ x₁
    let swapPair : Finset (Fin N) × Fin N → Finset (Fin N) × Fin N :=
      fun p ↦ (p.1.map sw.toEmbedding, sw p.2)
    have hSwapInvol : ∀ p, swapPair (swapPair p) = p := fun ⟨S, t⟩ ↦ by
      refine Prod.ext ?_ (Equiv.swap_apply_self x₀ x₁ t)
      ext x; simp only [swapPair, Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨y, ⟨z, hz, hy⟩, hx⟩ ↦ by rw [← hx, ← hy, Equiv.swap_apply_self]; exact hz,
        fun hx ↦ ⟨sw x, ⟨x, hx, rfl⟩, Equiv.swap_apply_self x₀ x₁ x⟩⟩
    have hSwapMem : ∀ p ∈ diffSet, swapPair p ∈ diffSet := fun p hp ↦ by
      have ⟨hpV, hDiff⟩ := Finset.mem_filter.1 hp
      have hp' := (Finset.mem_filter.1 hpV).2
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · simp [swapPair, hp'.1]
      · simp [swapPair, hp'.2]
      · have hC0 : col (swapPair p) x₀ = col p x₁ := by
          simp only [col, swapPair, Finset.mem_map, Equiv.coe_toEmbedding]
          have h1 : (∃ a ∈ p.1, sw a = x₀) ↔ x₁ ∈ p.1 :=
            ⟨fun ⟨a, ha, hEq⟩ ↦ by have : a = x₁ := sw.injective (hEq.trans (Equiv.swap_apply_right x₀ x₁).symm); exact this ▸ ha,
             fun h ↦ ⟨x₁, h, Equiv.swap_apply_right x₀ x₁⟩⟩
          have h2 : (x₀ = sw p.2) ↔ (x₁ = p.2) :=
            ⟨fun h ↦ sw.injective (by rw [Equiv.swap_apply_right, h]),
             fun h ↦ by rw [← h, Equiv.swap_apply_right]⟩
          simp only [h1, h2]
        have hC1 : col (swapPair p) x₁ = col p x₀ := by
          simp only [col, swapPair, Finset.mem_map, Equiv.coe_toEmbedding]
          have h1 : (∃ a ∈ p.1, sw a = x₁) ↔ x₀ ∈ p.1 :=
            ⟨fun ⟨a, ha, hEq⟩ ↦ by have : a = x₀ := sw.injective (hEq.trans (Equiv.swap_apply_left x₀ x₁).symm); exact this ▸ ha,
             fun h ↦ ⟨x₀, h, Equiv.swap_apply_left x₀ x₁⟩⟩
          have h2 : (x₁ = sw p.2) ↔ (x₀ = p.2) :=
            ⟨fun h ↦ sw.injective (by rw [Equiv.swap_apply_left, h]),
             fun h ↦ by rw [← h, Equiv.swap_apply_left]⟩
          simp only [h1, h2]
        rw [hC0, hC1]; exact hDiff.symm
    have hSwapNe : ∀ p ∈ diffSet, swapPair p ≠ p := fun p hp hEq ↦ by
      have hDiff := (Finset.mem_filter.1 hp).2
      have hC0 : col (swapPair p) x₀ = col p x₁ := by
        simp only [col, swapPair, Finset.mem_map, Equiv.coe_toEmbedding]
        have h1 : (∃ a ∈ p.1, sw a = x₀) ↔ x₁ ∈ p.1 :=
          ⟨fun ⟨a, ha, hEq⟩ ↦ by have : a = x₁ := sw.injective (hEq.trans (Equiv.swap_apply_right x₀ x₁).symm); exact this ▸ ha,
           fun h ↦ ⟨x₁, h, Equiv.swap_apply_right x₀ x₁⟩⟩
        have h2 : (x₀ = sw p.2) ↔ (x₁ = p.2) :=
          ⟨fun h ↦ sw.injective (by rw [Equiv.swap_apply_right, h]),
           fun h ↦ by rw [← h, Equiv.swap_apply_right]⟩
        simp only [h1, h2]
      rw [hEq] at hC0; exact hDiff hC0
    have hSwapVal : ∀ p ∈ diffSet, F (swapPair p) j.succ.castSucc = F p j.succ.castSucc := by
      intro p hp
      have hp1 := (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2
      have hp2 := (Finset.mem_filter.1 (Finset.mem_filter.1 (hSwapMem p hp)).1).2
      simp only [F, dite_pos' hp1, dite_pos' hp2]
      refine congrArg (fun u ↦ (h.app (op ⦋r + m⦌) u).1.1 (𝟙 ⦋r + m⦌)) ?_
      have hNotJ : ∀ w : Fin (r + m + 1),
          ((SimplexCategory.δ j.succ.castSucc).toOrderHom w).1 ≠ j.1 + 1 := fun w ↦ by
        rw [delta_val]; dsimp only [Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega
      have hSwLt : ∀ (w : Fin (r + m + 1)) (x : Fin N),
          (sw x).1 < ((SimplexCategory.δ j.succ.castSucc).toOrderHom w).1 ↔
            x.1 < ((SimplexCategory.δ j.succ.castSucc).toOrderHom w).1 := by
        intro w x
        have hne := hNotJ w
        have hx0v : x₀.1 = j.1 := rfl
        have hx1v : x₁.1 = j.1 + 1 := rfl
        by_cases h0 : x = x₀
        · subst h0; rw [Equiv.swap_apply_left, hx0v, hx1v]; omega
        · by_cases h1 : x = x₁
          · subst h1; rw [Equiv.swap_apply_right, hx0v, hx1v]; omega
          · rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · change B2.map (SimplexCategory.δ j.succ.castSucc).op
            (B2.map (sh3Fst (swapPair p).1 hp2.1).op (altSimplex r)) =
          B2.map (SimplexCategory.δ j.succ.castSucc).op
            (B2.map (sh3Fst p.1 hp1.1).op (altSimplex r))
        rw [sset_map_comp, sset_map_comp, ← op_comp, ← op_comp]
        refine congrArg (fun φ : ⦋r + m⦌ ⟶ ⦋r⦌ ↦ B2.map φ.op (altSimplex r)) ?_
        ext w
        change ((p.1.map sw.toEmbedding).filter fun x : Fin N ↦
            x.1 < ((SimplexCategory.δ j.succ.castSucc).toOrderHom w).1).card =
          (p.1.filter fun x : Fin N ↦
            x.1 < ((SimplexCategory.δ j.succ.castSucc).toOrderHom w).1).card
        refine Finset.card_bij (fun x _ ↦ sw x)
          (fun x hx ↦ by
            obtain ⟨⟨a, ha, rfl⟩, hlt⟩ := Finset.mem_filter.1 hx
            exact Finset.mem_filter.2 ⟨by simpa using ha, (hSwLt w a).1 hlt⟩)
          (fun _ _ _ _ h ↦ sw.injective h)
          (fun y hy ↦ by
            obtain ⟨hy1, hlt⟩ := Finset.mem_filter.1 hy
            exact ⟨sw y, Finset.mem_filter.2 ⟨Finset.mem_map.2 ⟨y, hy1, rfl⟩, (hSwLt w y).2 hlt⟩,
              Equiv.swap_apply_self x₀ x₁ y⟩)
      · apply stdSimplex.objEquiv.injective; ext w
        change (((Finset.univ \ p.1.map sw.toEmbedding).erase (sw p.2)).filter fun x : Fin N ↦
            x.1 < ((SimplexCategory.δ j.succ.castSucc).toOrderHom w).1).card =
          (((Finset.univ \ p.1).erase p.2).filter fun x : Fin N ↦
            x.1 < ((SimplexCategory.δ j.succ.castSucc).toOrderHom w).1).card
        refine Finset.card_bij (fun x _ ↦ sw x)
          (fun x hx ↦ by
            obtain ⟨hx1, hlt⟩ := Finset.mem_filter.1 hx
            obtain ⟨hne, hxS⟩ := Finset.mem_erase.1 hx1
            have hxNotP : sw x ∉ p.1 := fun hIn ↦
              (Finset.mem_sdiff.1 hxS).2 (Finset.mem_map.2 ⟨sw x, hIn, Equiv.swap_apply_self x₀ x₁ x⟩)
            have hne' : sw x ≠ p.2 := fun hEq ↦ hne (sw.injective (by rw [Equiv.swap_apply_self, hEq]))
            exact Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hne', Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hxNotP⟩⟩,
              (hSwLt w (sw x)).1 (by rwa [Equiv.swap_apply_self])⟩)
          (fun _ _ _ _ h ↦ sw.injective h)
          (fun y hy ↦ by
            obtain ⟨hy1, hlt⟩ := Finset.mem_filter.1 hy
            obtain ⟨hne, hyS⟩ := Finset.mem_erase.1 hy1
            have hNotM : sw y ∉ p.1.map sw.toEmbedding := fun hIn ↦ by
              obtain ⟨a, ha, hEq⟩ := Finset.mem_map.1 hIn
              exact (Finset.mem_sdiff.1 hyS).2 (sw.injective hEq ▸ ha)
            exact ⟨sw y, Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨fun h ↦ hne (sw.injective h),
              Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hNotM⟩⟩, (hSwLt w y).2 hlt⟩,
              Equiv.swap_apply_self x₀ x₁ y⟩)
      · apply stdSimplex.objEquiv.injective; ext w
        change (if ((SimplexCategory.δ j.succ.castSucc).toOrderHom w).1 ≤ (sw p.2).1 then (0 : Fin 2) else 1).1 =
          (if ((SimplexCategory.δ j.succ.castSucc).toOrderHom w).1 ≤ p.2.1 then (0 : Fin 2) else 1).1
        have hIff : ((SimplexCategory.δ j.succ.castSucc).toOrderHom w).1 ≤ (sw p.2).1 ↔
            ((SimplexCategory.δ j.succ.castSucc).toOrderHom w).1 ≤ p.2.1 := by
          have hne := hNotJ w
          have hx0v : x₀.1 = j.1 := rfl
          have hx1v : x₁.1 = j.1 + 1 := rfl
          by_cases h0 : p.2 = x₀
          · rw [h0, Equiv.swap_apply_left, hx0v, hx1v]; omega
          · by_cases h1 : p.2 = x₁
            · rw [h1, Equiv.swap_apply_right, hx0v, hx1v]; omega
            · rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
        simp only [hIff]
    -- A fixed-point-free involution preserving `f` on `diffSet` forces `∑ f = 0` in `ZMod 2`!
    -- Partition `diffSet` into `{p | p.2 < (swapPair p).2 ∨ ...}` using a linear order via `Fintype.equivFin`!
    let e := Fintype.equivFin (Finset (Fin N) × Fin N)
    let half := diffSet.filter fun p ↦ e p < e (swapPair p)
    have hPart : diffSet = half ∪ half.image swapPair := by
      ext p
      simp only [half, Finset.mem_union, Finset.mem_filter, Finset.mem_image]
      constructor
      · intro hp
        rcases lt_or_gt_of_ne (fun hEq ↦ hSwapNe p hp (e.injective hEq.symm)) with hlt | hgt
        · exact Or.inl ⟨hp, hlt⟩
        · exact Or.inr ⟨swapPair p, ⟨hSwapMem p hp, by rw [hSwapInvol]; exact hgt⟩, hSwapInvol p⟩
      · rintro (⟨hp, _⟩ | ⟨q, ⟨hq, _⟩, rfl⟩)
        · exact hp
        · exact hSwapMem q hq
    have hDisj : Disjoint half (half.image swapPair) := by
      refine Finset.disjoint_left.2 fun p hp1 hp2 ↦ ?_
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp2
      have h1 := (Finset.mem_filter.1 hp1).2
      have h2 := (Finset.mem_filter.1 hq).2
      rw [hSwapInvol] at h1
      exact lt_asymm h1 h2
    rw [hPart, Finset.sum_union hDisj,
      Finset.sum_image (fun a _ b _ h ↦ by have := congrArg swapPair h; rwa [hSwapInvol, hSwapInvol] at this),
      Finset.sum_congr rfl fun p hp ↦ hSwapVal p (Finset.mem_filter.1 hp).1, zmod2_add_self]
  -- 2. Outer faces `j = 0` and `j = last`:
  --    - If step `0` (resp. step `r + m`) is in `Δ[m]`, `F p 0 = 0` (resp. `F p last = 0`) by `hBdryZero`.
  --    - If step `0` is in `B2` (i.e. `0 ∈ S`), `δ 0` cancels with `δ last` of the rotated pair!
  --    - If step `0` is `t` (`p.2 = 0`), `F p 0` sums to `evalSuspAlt m r z₁`!
  --    - If step `r + m` is `t` (`p.2 = last`), `F p last` sums to `evalSuspAlt m r z₀`!
  have hOuter0_Bdry : ∀ p ∈ valid, (0 : Fin N) ∉ p.1 → p.2 ≠ 0 → F p 0 = 0 := by
    intro p hp h0S h0t
    have hp' := (Finset.mem_filter.1 hp).2
    simp only [F, dite_pos' hp']
    refine hBdryZero _ fun hSurj ↦ ?_
    obtain ⟨w, hw⟩ := hSurj 0
    have hwVal := congrArg Fin.val hw
    change (((Finset.univ \ p.1).erase p.2).filter fun x : Fin N ↦
      x.1 < ((SimplexCategory.δ (0 : Fin (N + 1))).toOrderHom w).1).card = 0 at hwVal
    have h0Mem : (0 : Fin N) ∈ ((Finset.univ \ p.1).erase p.2).filter fun x : Fin N ↦
        x.1 < ((SimplexCategory.δ (0 : Fin (N + 1))).toOrderHom w).1 := by
      refine Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨Ne.symm h0t,
        Finset.mem_sdiff.2 ⟨Finset.mem_univ _, h0S⟩⟩, ?_⟩
      have hd : ((SimplexCategory.δ (0 : Fin (N + 1))).toOrderHom w).1 = w.1 + 1 := by
        rw [delta_val]; dsimp
      rw [hd]; simp
    exact absurd (Finset.card_pos.2 ⟨0, h0Mem⟩) (by omega)
  have hOuterL_Bdry : ∀ p ∈ valid, Fin.last (r + m) ∉ p.1 → p.2 ≠ Fin.last (r + m) →
      F p (Fin.last N) = 0 := by
    intro p hp hLS hLt
    have hp' := (Finset.mem_filter.1 hp).2
    simp only [F, dite_pos' hp']
    refine hBdryZero _ fun hSurj ↦ ?_
    obtain ⟨w, hw⟩ := hSurj (Fin.last m)
    have hwVal := congrArg Fin.val hw
    change (((Finset.univ \ p.1).erase p.2).filter fun x : Fin N ↦
      x.1 < ((SimplexCategory.δ (Fin.last N)).toOrderHom w).1).card = m at hwVal
    have hSub : (((Finset.univ \ p.1).erase p.2).filter fun x : Fin N ↦
          x.1 < ((SimplexCategory.δ (Fin.last N)).toOrderHom w).1) ⊆
        ((Finset.univ \ p.1).erase p.2).erase (Fin.last (r + m)) := by
      intro x hx
      refine Finset.mem_erase.2 ⟨?_, (Finset.mem_filter.1 hx).1⟩
      have hlt := (Finset.mem_filter.1 hx).2
      have hd : ((SimplexCategory.δ (Fin.last N)).toOrderHom w).1 = w.1 := by
        rw [delta_val]; dsimp; rw [ite_pos' w.2]
      rw [hd] at hlt
      intro hEq; rw [hEq] at hlt; simp only [Fin.val_last] at hlt; have := w.2; omega
    have hCard := Finset.card_le_card hSub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hLt, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hLS⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hp'.2⟩),
      Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hp'.1] at hCard
    have hmpos : 1 ≤ m := by
      have h0 : 0 < ((Finset.univ \ p.1).erase p.2).card :=
        Finset.card_pos.2 ⟨Fin.last (r + m), Finset.mem_erase.2 ⟨Ne.symm hLt,
          Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hLS⟩⟩⟩
      rw [Finset.card_erase_of_mem (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hp'.2⟩),
        Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hp'.1] at h0
      omega
    omega
  -- Rotation cancellation between `{p ∈ valid | 0 ∈ p.1}` at `j = 0` and `{p ∈ valid | last ∈ p.1}` at `j = last`!
  have hOuterCancel :
      (∑ p ∈ valid.filter (fun p ↦ (0 : Fin N) ∈ p.1), F p 0) =
      (∑ p ∈ valid.filter (fun p ↦ Fin.last (r + m) ∈ p.1), F p (Fin.last N)) := by
    let rot : Fin N → Fin N := fun x ↦ if hx : x.1 = 0 then Fin.last (r + m) else ⟨x.1 - 1, by omega⟩
    have hRotInj : Function.Injective rot := fun a b hEq ↦ by
      dsimp [rot] at hEq
      split_ifs at hEq with ha hb hb
      · exact Fin.ext (ha.trans hb.symm)
      · exfalso; have := congrArg Fin.val hEq; simp at this; have := b.2; omega
      · exfalso; have := congrArg Fin.val hEq; simp at this; have := a.2; omega
      · exact Fin.ext (by have := congrArg Fin.val hEq; dsimp at this; omega)
    let rotEmb : Fin N ↪ Fin N := ⟨rot, hRotInj⟩
    refine Finset.sum_bij (fun p _ ↦ (p.1.map rotEmb, rot p.2))
      (fun p hp ↦ by
        obtain ⟨hpV, h0S⟩ := Finset.mem_filter.1 hp
        have hp' := (Finset.mem_filter.1 hpV).2
        refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · simp [hp'.1]
        · intro hIn; obtain ⟨a, ha, hEq⟩ := Finset.mem_map.1 hIn
          exact hp'.2 (hRotInj hEq ▸ ha)
        · exact Finset.mem_map.2 ⟨0, h0S, by simp [rotEmb, rot]⟩)
      (fun p₁ _ p₂ _ hEq ↦ by
        refine Prod.ext ?_ (hRotInj (congrArg Prod.snd hEq))
        ext x
        have h1 := Finset.ext_iff.1 (congrArg Prod.fst hEq) (rot x)
        simp only [Finset.mem_map] at h1
        exact ⟨fun hx ↦ by obtain ⟨a, ha, hA⟩ := h1.1 ⟨x, hx, rfl⟩; exact hRotInj hA ▸ ha,
               fun hx ↦ by obtain ⟨a, ha, hA⟩ := h1.2 ⟨x, hx, rfl⟩; exact hRotInj hA ▸ ha⟩)
      (fun q hq ↦ by
        obtain ⟨hqV, hLS⟩ := Finset.mem_filter.1 hq
        have hq' := (Finset.mem_filter.1 hqV).2
        let unrot : Fin N → Fin N := fun x ↦ if hx : x.1 = r + m then 0 else ⟨x.1 + 1, by omega⟩
        have hLR : ∀ x, rot (unrot x) = x := fun x ↦ by
          by_cases hx : x.1 = r + m
          · dsimp [rot, unrot]; rw [dite_pos' hx, ite_pos' (Fin.val_zero _)]
            exact Fin.ext (by simp [hx])
          · dsimp [rot, unrot]; rw [dite_neg' hx, ite_neg' (by dsimp; omega)]
            exact Fin.ext (by dsimp; omega)
        have hUnrotInj : Function.Injective unrot := Function.LeftInverse.injective hLR
        let p : Finset (Fin N) × Fin N := (q.1.map ⟨unrot, hUnrotInj⟩, unrot q.2)
        refine ⟨p, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩, ?_⟩
        · simp [p, hq'.1]
        · intro hIn; obtain ⟨a, ha, hEq⟩ := Finset.mem_map.1 hIn
          exact hq'.2 (hUnrotInj hEq ▸ ha)
        · exact Finset.mem_map.2 ⟨Fin.last (r + m), hLS, by simp [unrot]⟩
        · refine Prod.ext ?_ (hLR q.2)
          ext x; simp only [p, Finset.mem_map, Function.Embedding.coeFn_mk]
          exact ⟨fun ⟨a, ⟨b, hb, ha⟩, hx⟩ ↦ by
              dsimp only [rotEmb, Function.Embedding.coeFn_mk] at hx
              rw [← hx, ← ha, hLR]; exact hb,
            fun hx ↦ ⟨unrot x, ⟨x, hx, rfl⟩, hLR x⟩⟩)
      (fun p hp ↦ by
        obtain ⟨hpV, h0S⟩ := Finset.mem_filter.1 hp
        have hp' := (Finset.mem_filter.1 hpV).2
        have hq' : (p.1.map rotEmb).card = r ∧ rot p.2 ∉ p.1.map rotEmb :=
          ⟨by simp [hp'.1], fun hIn ↦ by obtain ⟨a, ha, hEq⟩ := Finset.mem_map.1 hIn; exact hp'.2 (hRotInj hEq ▸ ha)⟩
        have hp2ne0 : p.2 ≠ 0 := fun h ↦ hp'.2 (h ▸ h0S)
        simp only [F, dite_pos' hp', dite_pos' hq']
        refine congrArg (fun u ↦ (h.app (op ⦋r + m⦌) u).1.1 (𝟙 ⦋r + m⦌)) ?_
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · change B2.map (SimplexCategory.δ 0).op (B2.map (sh3Fst p.1 hp'.1).op (altSimplex r)) =
            B2.map (SimplexCategory.δ (Fin.last N)).op
              (B2.map (sh3Fst (p.1.map rotEmb) hq'.1).op (altSimplex r))
          rw [sset_map_comp, sset_map_comp, ← op_comp, ← op_comp]
          refine b2_ext fun i ↦ ?_
          rw [b2_map_edgeLabel, b2_map_edgeLabel, altSimplex_map_toAdd, altSimplex_map_toAdd]
          have hShift : ∀ w : Fin (r + m + 1),
              ((SimplexCategory.δ (0 : Fin (N + 1)) ≫ sh3Fst p.1 hp'.1).toOrderHom w).1 =
                ((SimplexCategory.δ (Fin.last N) ≫ sh3Fst (p.1.map rotEmb) hq'.1).toOrderHom w).1 + 1 := by
            intro w
            change (p.1.filter fun x : Fin N ↦ x.1 < ((SimplexCategory.δ (0 : Fin (N + 1))).toOrderHom w).1).card =
              ((p.1.map rotEmb).filter fun x : Fin N ↦ x.1 < ((SimplexCategory.δ (Fin.last N)).toOrderHom w).1).card + 1
            have hd0 : ((SimplexCategory.δ (0 : Fin (N + 1))).toOrderHom w).1 = w.1 + 1 := by
              rw [delta_val]; dsimp
            have hdL : ((SimplexCategory.δ (Fin.last N)).toOrderHom w).1 = w.1 := by
              rw [delta_val]; dsimp; rw [ite_pos' w.2]
            rw [hd0, hdL]
            have h0In : (0 : Fin N) ∈ p.1.filter fun x : Fin N ↦ x.1 < w.1 + 1 :=
              Finset.mem_filter.2 ⟨h0S, by simp⟩
            rw [← Finset.card_erase_add_one h0In]; congr 1
            refine Finset.card_bij (fun x _ ↦ rot x)
              (fun x hx ↦ by
                obtain ⟨hne, hxF⟩ := Finset.mem_erase.1 hx
                obtain ⟨hxS, hlt⟩ := Finset.mem_filter.1 hxF
                refine Finset.mem_filter.2 ⟨Finset.mem_map.2 ⟨x, hxS, rfl⟩, ?_⟩
                have hne' : x.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
                dsimp [rot]; rw [ite_neg' hne']; dsimp; omega)
              (fun _ _ _ _ h ↦ hRotInj h)
              (fun y hy ↦ by
                obtain ⟨hyM, hlt⟩ := Finset.mem_filter.1 hy
                obtain ⟨x, hxS, rfl⟩ := Finset.mem_map.1 hyM
                have hxne0 : x.1 ≠ 0 := fun h0 ↦ by
                  dsimp [rotEmb, rot] at hlt; rw [ite_pos' h0] at hlt; simp at hlt; have := w.2; omega
                refine ⟨x, Finset.mem_erase.2 ⟨fun h ↦ hxne0 (congrArg Fin.val h),
                  Finset.mem_filter.2 ⟨hxS, ?_⟩⟩, rfl⟩
                dsimp [rotEmb, rot] at hlt; rw [ite_neg' hxne0] at hlt; dsimp at hlt; omega)
          change ((((SimplexCategory.δ (0 : Fin (N + 1)) ≫ sh3Fst p.1 hp'.1).toOrderHom i.succ).1 -
            ((SimplexCategory.δ (0 : Fin (N + 1)) ≫ sh3Fst p.1 hp'.1).toOrderHom i.castSucc).1 : ℕ) : ZMod 2) =
            ((((SimplexCategory.δ (Fin.last N) ≫ sh3Fst (p.1.map rotEmb) hq'.1).toOrderHom i.succ).1 -
              ((SimplexCategory.δ (Fin.last N) ≫ sh3Fst (p.1.map rotEmb) hq'.1).toOrderHom i.castSucc).1 : ℕ) : ZMod 2)
          rw [hShift i.succ, hShift i.castSucc, Nat.add_sub_add_right]
        · apply stdSimplex.objEquiv.injective; ext w
          have hd0 : ((SimplexCategory.δ (0 : Fin (N + 1))).toOrderHom w).1 = w.1 + 1 := by
            rw [delta_val]; dsimp
          have hdL : ((SimplexCategory.δ (Fin.last N)).toOrderHom w).1 = w.1 := by
            rw [delta_val]; dsimp; rw [ite_pos' w.2]
          change (((Finset.univ \ p.1).erase p.2).filter fun x : Fin N ↦
              x.1 < ((SimplexCategory.δ (0 : Fin (N + 1))).toOrderHom w).1).card =
            (((Finset.univ \ p.1.map rotEmb).erase (rot p.2)).filter fun x : Fin N ↦
              x.1 < ((SimplexCategory.δ (Fin.last N)).toOrderHom w).1).card
          rw [hd0, hdL]
          refine Finset.card_bij (fun x _ ↦ rot x)
            (fun x hx ↦ by
              obtain ⟨hx1, hlt⟩ := Finset.mem_filter.1 hx
              obtain ⟨hne, hxS⟩ := Finset.mem_erase.1 hx1
              have hxne0 : x.1 ≠ 0 := fun h0 ↦ (Finset.mem_sdiff.1 hxS).2 ((Fin.ext h0 : x = 0) ▸ h0S)
              have hNotM : rot x ∉ p.1.map rotEmb := fun hIn ↦ by
                obtain ⟨a, ha, hEq⟩ := Finset.mem_map.1 hIn
                exact (Finset.mem_sdiff.1 hxS).2 (hRotInj hEq ▸ ha)
              refine Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨fun h ↦ hne (hRotInj h),
                Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hNotM⟩⟩, ?_⟩
              dsimp [rot]; rw [ite_neg' hxne0]; dsimp; omega)
            (fun _ _ _ _ h ↦ hRotInj h)
            (fun y hy ↦ by
              obtain ⟨hy1, hlt⟩ := Finset.mem_filter.1 hy
              obtain ⟨hne, hyS⟩ := Finset.mem_erase.1 hy1
              have hyneL : y.1 ≠ r + m := fun hL ↦ by
                have hw2 : w.1 < r + m + 1 := w.2; omega
              let x : Fin N := ⟨y.1 + 1, by omega⟩
              have hrx : rot x = y := by
                dsimp [rot, x]; rw [ite_neg' (by omega)]; exact Fin.ext (by dsimp; omega)
              refine ⟨x, Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨fun h ↦ hne (hrx ▸ congrArg rot h),
                Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun hxIn ↦
                  (Finset.mem_sdiff.1 hyS).2 (Finset.mem_map.2 ⟨x, hxIn, hrx⟩)⟩⟩, ?_⟩, hrx⟩
              dsimp [x]; omega)
        · apply stdSimplex.objEquiv.injective; ext w
          have hd0 : ((SimplexCategory.δ (0 : Fin (N + 1))).toOrderHom w).1 = w.1 + 1 := by
            rw [delta_val]; dsimp
          have hdL : ((SimplexCategory.δ (Fin.last N)).toOrderHom w).1 = w.1 := by
            rw [delta_val]; dsimp; rw [ite_pos' w.2]
          change (if ((SimplexCategory.δ (0 : Fin (N + 1))).toOrderHom w).1 ≤ p.2.1 then (0 : Fin 2) else 1).1 =
            (if ((SimplexCategory.δ (Fin.last N)).toOrderHom w).1 ≤ (rot p.2).1 then (0 : Fin 2) else 1).1
          rw [hd0, hdL]
          have hp2ne0' : p.2.1 ≠ 0 := fun h ↦ hp2ne0 (Fin.ext h)
          have hrotVal : (rot p.2).1 = p.2.1 - 1 := by dsimp [rot]; rw [ite_neg' hp2ne0']
          rw [hrotVal]
          by_cases hle : w.1 + 1 ≤ p.2.1
          · rw [ite_pos' hle, ite_pos' (by omega)]
          · rw [ite_neg' hle, ite_neg' (by omega)])
  -- 3. `p.2 = 0` at `j = 0` gives `evalSuspAlt m r z₁`, and `p.2 = last` at `j = last` gives `evalSuspAlt m r z₀`!
  have hSumZ1 :
      (∑ p ∈ valid.filter (fun p ↦ p.2 = 0), F p 0) = evalSuspAlt m r z₁ := by
    unfold evalSuspAlt
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun S : Finset (Fin (r + m)) ↦ S.card = r))]
    · refine Finset.sum_bij (fun p _ ↦ (Finset.univ : Finset (Fin (r + m))).filter fun x ↦ x.succ ∈ p.1)
        (fun p hp ↦ by
          obtain ⟨hpV, ht0⟩ := Finset.mem_filter.1 hp
          have hp' := (Finset.mem_filter.1 hpV).2
          have h0Not : (0 : Fin N) ∉ p.1 := ht0 ▸ hp'.2
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          refine Eq.trans ?_ hp'.1
          refine Finset.card_bij (fun x _ ↦ x.succ)
            (fun _ hx ↦ (Finset.mem_filter.1 hx).2)
            (fun _ _ _ _ h ↦ Fin.succ_injective _ h)
            (fun y hy ↦ by
              have hne0 : y ≠ 0 := fun h ↦ h0Not (h ▸ hy)
              exact ⟨y.pred hne0, Finset.mem_filter.2 ⟨Finset.mem_univ _,
                by rwa [Fin.succ_pred]⟩, Fin.succ_pred y hne0⟩))
        (fun p₁ hp₁ p₂ hp₂ hEq ↦ by
          obtain ⟨hp1V, ht1⟩ := Finset.mem_filter.1 hp₁
          obtain ⟨hp2V, ht2⟩ := Finset.mem_filter.1 hp₂
          have h1 := (Finset.mem_filter.1 hp1V).2
          have h2 := (Finset.mem_filter.1 hp2V).2
          refine Prod.ext ?_ (ht1.trans ht2.symm)
          ext y
          by_cases hy0 : y = 0
          · subst hy0; simp [ht1 ▸ h1.2, ht2 ▸ h2.2]
          · have h := Finset.ext_iff.1 hEq (y.pred hy0)
            simpa [Fin.succ_pred] using h)
        (fun S hS ↦ by
          have hSc := (Finset.mem_filter.1 hS).2
          let S' : Finset (Fin N) := S.map ⟨Fin.succ, Fin.succ_injective _⟩
          have h0Not : (0 : Fin N) ∉ S' := by simp [S']
          refine ⟨(S', 0), Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
            by simp [S', hSc], h0Not⟩, rfl⟩, ?_⟩
          ext x; simp [S'])
        (fun p hp ↦ by
          obtain ⟨hpV, ht0⟩ := Finset.mem_filter.1 hp
          have hp' := (Finset.mem_filter.1 hpV).2
          have h0Not : (0 : Fin N) ∉ p.1 := ht0 ▸ hp'.2
          let S : Finset (Fin (r + m)) := Finset.univ.filter fun x ↦ x.succ ∈ p.1
          have hSc : S.card = r := by
            refine Eq.trans ?_ hp'.1
            refine Finset.card_bij (fun x _ ↦ x.succ)
              (fun _ hx ↦ (Finset.mem_filter.1 hx).2)
              (fun _ _ _ _ h ↦ Fin.succ_injective _ h)
              (fun y hy ↦ by
                have hne0 : y ≠ 0 := fun h ↦ h0Not (h ▸ hy)
                exact ⟨y.pred hne0, Finset.mem_filter.2 ⟨Finset.mem_univ _,
                  by rwa [Fin.succ_pred]⟩, Fin.succ_pred y hne0⟩)
          simp only [F, dite_pos' hp']
          rw [dite_pos' (show (Finset.univ.filter fun x : Fin (r + m) ↦ x.succ ∈ p.1).card = r from hSc)]
          have hFaceEq : ((B2 ⊗ (Δ[m] : SSet.{0})) ⊗ (Δ[1] : SSet.{0})).map (SimplexCategory.δ 0).op
              ((B2.map (sh3Fst p.1 hp'.1).op (altSimplex r),
                stdSimplex.objEquiv.symm (sh3Snd p.1 p.2 hp'.1 hp'.2)),
               stdSimplex.objEquiv.symm (sh3Trd p.2)) =
              (SSet.ι₁ (X := B2 ⊗ (Δ[m] : SSet.{0}))).app (op ⦋r + m⦌) (shuffleSimplex m r S hSc) := by
            refine Prod.ext (Prod.ext ?_ ?_) ?_
            · change B2.map (SimplexCategory.δ 0).op (B2.map (sh3Fst p.1 hp'.1).op (altSimplex r)) =
                B2.map (shuffleFst S hSc).op (altSimplex r)
              rw [sset_map_comp, ← op_comp]
              refine congrArg (fun φ : ⦋r + m⦌ ⟶ ⦋r⦌ ↦ B2.map φ.op (altSimplex r)) ?_
              ext w
              have hd0 : ((SimplexCategory.δ (0 : Fin (N + 1))).toOrderHom w).1 = w.1 + 1 := by
                rw [delta_val]; dsimp
              change (p.1.filter fun x : Fin N ↦ x.1 < ((SimplexCategory.δ (0 : Fin (N + 1))).toOrderHom w).1).card =
                (S.filter fun x : Fin (r + m) ↦ x.1 < w.1).card
              rw [hd0]
              refine Finset.card_bij (fun x hx ↦ x.pred (fun h0 ↦ h0Not (h0 ▸ (Finset.mem_filter.1 hx).1)))
                (fun x hx ↦ by
                  obtain ⟨hxS, hlt⟩ := Finset.mem_filter.1 hx
                  have hne0 : x ≠ 0 := fun h0 ↦ h0Not (h0 ▸ hxS)
                  exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, by rwa [Fin.succ_pred]⟩,
                    by simp [Fin.val_pred]; omega⟩)
                (fun x₁ hx₁ x₂ hx₂ hEq ↦ by
                  have := congrArg Fin.succ hEq; rwa [Fin.succ_pred, Fin.succ_pred] at this)
                (fun y hy ↦ by
                  obtain ⟨hyS, hlt⟩ := Finset.mem_filter.1 hy
                  exact ⟨y.succ, Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hyS).2, by simp; omega⟩,
                    Fin.pred_succ y⟩)
            · apply stdSimplex.objEquiv.injective; ext w
              have hd0 : ((SimplexCategory.δ (0 : Fin (N + 1))).toOrderHom w).1 = w.1 + 1 := by
                rw [delta_val]; dsimp
              change (((Finset.univ \ p.1).erase p.2).filter fun x : Fin N ↦
                  x.1 < ((SimplexCategory.δ (0 : Fin (N + 1))).toOrderHom w).1).card =
                ((Finset.univ \ S).filter fun x : Fin (r + m) ↦ x.1 < w.1).card
              rw [hd0]
              refine Finset.card_bij (fun x hx ↦ x.pred (fun h0 ↦ (Finset.mem_erase.1 (Finset.mem_filter.1 hx).1).1 (ht0 ▸ h0)))
                (fun x hx ↦ by
                  obtain ⟨hx1, hlt⟩ := Finset.mem_filter.1 hx
                  obtain ⟨hne, hxS⟩ := Finset.mem_erase.1 hx1
                  have hne0 : x ≠ 0 := ht0 ▸ hne
                  exact Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun hIn ↦
                    (Finset.mem_sdiff.1 hxS).2 (by simpa [S, Fin.succ_pred] using hIn)⟩,
                    by simp [Fin.val_pred]; omega⟩)
                (fun x₁ hx₁ x₂ hx₂ hEq ↦ by
                  have := congrArg Fin.succ hEq; rwa [Fin.succ_pred, Fin.succ_pred] at this)
                (fun y hy ↦ by
                  obtain ⟨hyS, hlt⟩ := Finset.mem_filter.1 hy
                  exact ⟨y.succ, Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨ht0 ▸ Fin.succ_ne_zero y,
                    Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun hIn ↦
                      (Finset.mem_sdiff.1 hyS).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hIn⟩)⟩⟩,
                    by simp; omega⟩, Fin.pred_succ y⟩)
            · apply stdSimplex.objEquiv.injective; ext w
              have hd0 : ((SimplexCategory.δ (0 : Fin (N + 1))).toOrderHom w).1 = w.1 + 1 := by
                rw [delta_val]; dsimp
              change (if ((SimplexCategory.δ (0 : Fin (N + 1))).toOrderHom w).1 ≤ p.2.1 then (0 : Fin 2) else 1).1 = (1 : Fin 2).1
              rw [hd0, ht0, ite_neg' (by simp)]
          rw [hFaceEq]
          exact congrArg (fun z ↦ z.1.1 (𝟙 ⦋r + m⦌))
            (ConcreteCategory.congr_hom (NatTrans.congr_app H.homotopy.h₁ (op ⦋r + m⦌))
              (shuffleSimplex m r S hSc)))
    · intro S _ hNot
      have hne : S.card ≠ r := fun hc ↦ hNot (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
      rw [dite_neg' hne]
  have hSumZ0 :
      (∑ p ∈ valid.filter (fun p ↦ p.2 = Fin.last (r + m)), F p (Fin.last N)) = evalSuspAlt m r z₀ := by
    unfold evalSuspAlt
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun S : Finset (Fin (r + m)) ↦ S.card = r))]
    · refine Finset.sum_bij (fun p _ ↦ (Finset.univ : Finset (Fin (r + m))).filter fun x ↦ x.castSucc ∈ p.1)
        (fun p hp ↦ by
          obtain ⟨hpV, htL⟩ := Finset.mem_filter.1 hp
          have hp' := (Finset.mem_filter.1 hpV).2
          have hLNot : Fin.last (r + m) ∉ p.1 := htL ▸ hp'.2
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          refine Eq.trans ?_ hp'.1
          refine Finset.card_bij (fun x _ ↦ x.castSucc)
            (fun _ hx ↦ (Finset.mem_filter.1 hx).2)
            (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)
            (fun y hy ↦ by
              have hneL : y ≠ Fin.last (r + m) := fun h ↦ hLNot (h ▸ hy)
              exact ⟨y.castPred hneL, Finset.mem_filter.2 ⟨Finset.mem_univ _,
                by rwa [Fin.castSucc_castPred]⟩, Fin.castSucc_castPred y hneL⟩))
        (fun p₁ hp₁ p₂ hp₂ hEq ↦ by
          obtain ⟨hp1V, ht1⟩ := Finset.mem_filter.1 hp₁
          obtain ⟨hp2V, ht2⟩ := Finset.mem_filter.1 hp₂
          have h1 := (Finset.mem_filter.1 hp1V).2
          have h2 := (Finset.mem_filter.1 hp2V).2
          refine Prod.ext ?_ (ht1.trans ht2.symm)
          ext y
          by_cases hyL : y = Fin.last (r + m)
          · subst hyL; simp [ht1 ▸ h1.2, ht2 ▸ h2.2]
          · have h := Finset.ext_iff.1 hEq (y.castPred hyL)
            simpa [Fin.castSucc_castPred] using h)
        (fun S hS ↦ by
          have hSc := (Finset.mem_filter.1 hS).2
          let S' : Finset (Fin N) := S.map ⟨Fin.castSucc, Fin.castSucc_injective _⟩
          have hLNot : Fin.last (r + m) ∉ S' := by
            simp only [S', Finset.mem_map, Function.Embedding.coeFn_mk]
            rintro ⟨a, _, hEq⟩; exact Fin.castSucc_ne_last a hEq
          refine ⟨(S', Fin.last (r + m)), Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
            by simp [S', hSc], hLNot⟩, rfl⟩, ?_⟩
          ext x; simp [S'])
        (fun p hp ↦ by
          obtain ⟨hpV, htL⟩ := Finset.mem_filter.1 hp
          have hp' := (Finset.mem_filter.1 hpV).2
          have hLNot : Fin.last (r + m) ∉ p.1 := htL ▸ hp'.2
          let S : Finset (Fin (r + m)) := Finset.univ.filter fun x ↦ x.castSucc ∈ p.1
          have hSc : S.card = r := by
            refine Eq.trans ?_ hp'.1
            refine Finset.card_bij (fun x _ ↦ x.castSucc)
              (fun _ hx ↦ (Finset.mem_filter.1 hx).2)
              (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)
              (fun y hy ↦ by
                have hneL : y ≠ Fin.last (r + m) := fun h ↦ hLNot (h ▸ hy)
                exact ⟨y.castPred hneL, Finset.mem_filter.2 ⟨Finset.mem_univ _,
                  by rwa [Fin.castSucc_castPred]⟩, Fin.castSucc_castPred y hneL⟩)
          simp only [F, dite_pos' hp']
          rw [dite_pos' (show (Finset.univ.filter fun x : Fin (r + m) ↦ x.castSucc ∈ p.1).card = r from hSc)]
          have hFaceEq : ((B2 ⊗ (Δ[m] : SSet.{0})) ⊗ (Δ[1] : SSet.{0})).map (SimplexCategory.δ (Fin.last N)).op
              ((B2.map (sh3Fst p.1 hp'.1).op (altSimplex r),
                stdSimplex.objEquiv.symm (sh3Snd p.1 p.2 hp'.1 hp'.2)),
               stdSimplex.objEquiv.symm (sh3Trd p.2)) =
              (SSet.ι₀ (X := B2 ⊗ (Δ[m] : SSet.{0}))).app (op ⦋r + m⦌) (shuffleSimplex m r S hSc) := by
            refine Prod.ext (Prod.ext ?_ ?_) ?_
            · change B2.map (SimplexCategory.δ (Fin.last N)).op (B2.map (sh3Fst p.1 hp'.1).op (altSimplex r)) =
                B2.map (shuffleFst S hSc).op (altSimplex r)
              rw [sset_map_comp, ← op_comp]
              refine congrArg (fun φ : ⦋r + m⦌ ⟶ ⦋r⦌ ↦ B2.map φ.op (altSimplex r)) ?_
              ext w
              have hdL : ((SimplexCategory.δ (Fin.last N)).toOrderHom w).1 = w.1 := by
                rw [delta_val]; dsimp; rw [ite_pos' w.2]
              change (p.1.filter fun x : Fin N ↦ x.1 < ((SimplexCategory.δ (Fin.last N)).toOrderHom w).1).card =
                (S.filter fun x : Fin (r + m) ↦ x.1 < w.1).card
              rw [hdL]
              refine Finset.card_bij (fun x hx ↦ x.castPred (fun hL ↦ hLNot (hL ▸ (Finset.mem_filter.1 hx).1)))
                (fun x hx ↦ by
                  obtain ⟨hxS, hlt⟩ := Finset.mem_filter.1 hx
                  have hneL : x ≠ Fin.last (r + m) := fun hL ↦ hLNot (hL ▸ hxS)
                  exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, by rwa [Fin.castSucc_castPred]⟩,
                    by simpa [Fin.coe_castPred] using hlt⟩)
                (fun x₁ hx₁ x₂ hx₂ hEq ↦ by
                  have := congrArg Fin.castSucc hEq; rwa [Fin.castSucc_castPred, Fin.castSucc_castPred] at this)
                (fun y hy ↦ by
                  obtain ⟨hyS, hlt⟩ := Finset.mem_filter.1 hy
                  exact ⟨y.castSucc, Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hyS).2, hlt⟩,
                    Fin.castPred_castSucc⟩)
            · apply stdSimplex.objEquiv.injective; ext w
              have hdL : ((SimplexCategory.δ (Fin.last N)).toOrderHom w).1 = w.1 := by
                rw [delta_val]; dsimp; rw [ite_pos' w.2]
              change (((Finset.univ \ p.1).erase p.2).filter fun x : Fin N ↦
                  x.1 < ((SimplexCategory.δ (Fin.last N)).toOrderHom w).1).card =
                ((Finset.univ \ S).filter fun x : Fin (r + m) ↦ x.1 < w.1).card
              rw [hdL]
              refine Finset.card_bij (fun x hx ↦ x.castPred (fun hL ↦ (Finset.mem_erase.1 (Finset.mem_filter.1 hx).1).1 (htL ▸ hL)))
                (fun x hx ↦ by
                  obtain ⟨hx1, hlt⟩ := Finset.mem_filter.1 hx
                  obtain ⟨hne, hxS⟩ := Finset.mem_erase.1 hx1
                  have hneL : x ≠ Fin.last (r + m) := htL ▸ hne
                  exact Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun hIn ↦
                    (Finset.mem_sdiff.1 hxS).2 (by simpa [S, Fin.castSucc_castPred] using hIn)⟩,
                    by simpa [Fin.coe_castPred] using hlt⟩)
                (fun x₁ hx₁ x₂ hx₂ hEq ↦ by
                  have := congrArg Fin.castSucc hEq; rwa [Fin.castSucc_castPred, Fin.castSucc_castPred] at this)
                (fun y hy ↦ by
                  obtain ⟨hyS, hlt⟩ := Finset.mem_filter.1 hy
                  exact ⟨y.castSucc, Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨htL ▸ Fin.castSucc_ne_last y,
                    Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun hIn ↦
                      (Finset.mem_sdiff.1 hyS).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hIn⟩)⟩⟩,
                    hlt⟩, Fin.castPred_castSucc⟩)
            · apply stdSimplex.objEquiv.injective; ext w
              have hdL : ((SimplexCategory.δ (Fin.last N)).toOrderHom w).1 = w.1 := by
                rw [delta_val]; dsimp; rw [ite_pos' w.2]
              change (if ((SimplexCategory.δ (Fin.last N)).toOrderHom w).1 ≤ p.2.1 then (0 : Fin 2) else 1).1 = (0 : Fin 2).1
              have hw2 : w.1 < r + m + 1 := w.2
              rw [hdL, htL, ite_pos' (by simp; omega)]
          rw [hFaceEq]
          exact congrArg (fun z ↦ z.1.1 (𝟙 ⦋r + m⦌))
            (ConcreteCategory.congr_hom (NatTrans.congr_app H.homotopy.h₀ (op ⦋r + m⦌))
              (shuffleSimplex m r S hSc)))
    · intro S _ hNot
      have hne : S.card ≠ r := fun hc ↦ hNot (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
      rw [dite_neg' hne]
  -- Assemble the full double sum!
  rw [Finset.sum_comm] at hTotal
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc] at hTotal
  have hIntAll : ∑ j : Fin (r + m), ∑ p ∈ valid, F p j.castSucc.succ = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      have : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
      rw [this]; exact hIntZero j
  have hLastEq : (Fin.last (r + m)).succ = Fin.last N := Fin.ext rfl
  rw [hIntAll, zero_add, hLastEq] at hTotal
  have hSplit0 : ∑ p ∈ valid, F p 0 =
      (∑ p ∈ valid.filter (fun p ↦ (0 : Fin N) ∈ p.1), F p 0) +
      (∑ p ∈ valid.filter (fun p ↦ p.2 = 0), F p 0) := by
    have hDisj : Disjoint (valid.filter fun p ↦ (0 : Fin N) ∈ p.1) (valid.filter fun p ↦ p.2 = 0) :=
      Finset.disjoint_left.2 fun p h1 h2 ↦
        (Finset.mem_filter.1 (Finset.mem_filter.1 h1).1).2.2
          ((Finset.mem_filter.1 h2).2.symm ▸ (Finset.mem_filter.1 h1).2)
    rw [← Finset.sum_union hDisj]
    symm; refine Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      fun p hp hNot ↦ ?_
    simp only [Finset.mem_union, Finset.mem_filter, not_or, not_and] at hNot
    exact hOuter0_Bdry p hp (hNot.1 hp) (hNot.2 hp)
  have hSplitL : ∑ p ∈ valid, F p (Fin.last N) =
      (∑ p ∈ valid.filter (fun p ↦ Fin.last (r + m) ∈ p.1), F p (Fin.last N)) +
      (∑ p ∈ valid.filter (fun p ↦ p.2 = Fin.last (r + m)), F p (Fin.last N)) := by
    have hDisj : Disjoint (valid.filter fun p ↦ Fin.last (r + m) ∈ p.1)
        (valid.filter fun p ↦ p.2 = Fin.last (r + m)) :=
      Finset.disjoint_left.2 fun p h1 h2 ↦
        (Finset.mem_filter.1 (Finset.mem_filter.1 h1).1).2.2
          ((Finset.mem_filter.1 h2).2.symm ▸ (Finset.mem_filter.1 h1).2)
    rw [← Finset.sum_union hDisj]
    symm; refine Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      fun p hp hNot ↦ ?_
    simp only [Finset.mem_union, Finset.mem_filter, not_or, not_and] at hNot
    exact hOuterL_Bdry p hp (hNot.1 hp) (hNot.2 hp)
  rw [hSplit0, hSplitL, hOuterCancel, hSumZ1, hSumZ0] at hTotal
  have hTot' : evalSuspAlt m r z₀ + evalSuspAlt m r z₁ +
      ((∑ p ∈ valid.filter (fun p ↦ Fin.last (r + m) ∈ p.1), F p (Fin.last N)) +
       (∑ p ∈ valid.filter (fun p ↦ Fin.last (r + m) ∈ p.1), F p (Fin.last N))) = 0 := by
    rw [← hTotal]; ring
  rw [zmod2_add_self, add_zero] at hTot'
  exact (zmod2_eq_iff_add_eq_zero _ _).2 hTot'

/-- **Non-nullhomotopy of `suspCocycle m r (barCocycle2 r)` rel `B2 ⊗ ∂Δ[m]`** for ALL `m, r : ℕ`! -/
theorem suspBarCocycle2_not_relBoundaryNullhomotopic (m r : ℕ) :
    IsEmpty (RelBoundaryHomotopy m (r + m) (suspCocycle m r (barCocycle2 r)) (zeroCocycle _ (r + m))) := by
  refine ⟨fun H ↦ ?_⟩
  have hEq := evalSuspAlt_eq_of_relBoundaryHomotopy H
  rw [evalSuspAlt_suspBarCocycle2] at hEq
  have h0 : evalSuspAlt m r (zeroCocycle _ (r + m)) = 0 := by
    unfold evalSuspAlt; refine Finset.sum_eq_zero fun S _ ↦ ?_; split_ifs <;> rfl
  rw [h0] at hEq
  exact absurd hEq (by decide)

/-- **All-Dimension, All-Suspension Steenrod Obstruction**:
Let `X : SSet.{0}` have bounded mod-2 cohomology (`∀ k > D, Subsingleton (Mod2Cohomology X k)`),
and let `f : B2 ⊗ Δ[m] ⟶ X` be ANY relative map sending `B2 ⊗ ∂Δ[m]` to a vertex `x₀ : X _⦋0⦌`.
Then for EVERY `r ≥ 1` and EVERY `c : X ⟶ K(ℤ/2, r + m)`, `f ≫ c` CANNOT be relatively homotopic
to `suspCocycle m r (barCocycle2 r)`! -/
theorem bounded_cohomology_susp_not_relHomotopic {X : SSet.{0}} (D : ℕ)
    (hBound : ∀ k : ℕ, D < k → Subsingleton (Mod2Cohomology X k))
    (m : ℕ) (x₀ : X _⦋0⦌) (f : B2 ⊗ (Δ[m] : SSet.{0}) ⟶ X)
    (hfBdry : (𝟙 B2 ⊗ₘ (boundary.{0} m).ι) ≫ f = SSet.const x₀)
    {r : ℕ} (hr : 1 ≤ r) (c : X ⟶ (cocycles (ZMod 2) (r + m) : SSet.{0})) :
    IsEmpty (RelBoundaryHomotopy m (r + m) (f ≫ c) (suspCocycle m r (barCocycle2 r))) := by
  -- Iterate `Sq^{2^v}` until `r' + m > max D 1` (so `r' + m ≥ 2` and `Mod2Cohomology X (r' + m)` is subsingleton).
  let B := max D 1
  have hIter : ∀ d : ℕ, ∀ r' : ℕ, 1 ≤ r' → B + 1 - (r' + m) ≤ d →
      ∀ c' : X ⟶ (cocycles (ZMod 2) (r' + m) : SSet.{0}),
      IsEmpty (RelBoundaryHomotopy m (r' + m) (f ≫ c') (suspCocycle m r' (barCocycle2 r'))) := by
    intro d
    induction d with
    | zero =>
      intro r' _ hle c'
      have hgtD : D < r' + m := by omega
      have hge2 : 2 ≤ r' + m := by omega
      have hSub := hBound (r' + m) hgtD
      have hClass0 : (Quotient.mk _ c' : Mod2Cohomology X (r' + m)) =
          Quotient.mk _ (zeroCocycle X (r' + m)) := hSub.elim _ _
      obtain ⟨H0⟩ := Quotient.exact hClass0
      -- Pull back `H0 : c' ≃ 0` along `f`; since `r' + m ≥ 2`, `K(ℤ/2, r' + m) _⦋1⦌` is subsingleton,
      -- so `(f ⊗ 𝟙 Δ[1]) ≫ H0` is AUTOMATICALLY zero on `(B2 ⊗ ∂Δ[m]) ⊗ Δ[1]`!
      have hRel0 : RelBoundaryHomotopy m (r' + m) (f ≫ c') (zeroCocycle _ (r' + m)) := by
        refine ⟨SSet.RelativeMorphism.Homotopy.precomp H0
          (SSet.RelativeMorphism.botEquiv.symm f) (by simp), ?_⟩
        refine NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)
        obtain ⟨k⟩ := k
        apply Subtype.ext; apply Subtype.ext; funext β
        change (H0.h.app (op k) (f.app (op k) (p.1.1, p.1.2.1), p.2)).1.1 β = 0
        have hfx : f.app (op k) (p.1.1, p.1.2.1) = X.map (SimplexCategory.const k ⦋0⦌ 0).op x₀ :=
          ConcreteCategory.congr_hom (NatTrans.congr_app hfBdry (op k)) p.1
        rw [hfx]
        -- `(X.map (const k 0) x₀, p.2)` is the image of `(x₀, 𝟙 ⦋1⦌)` along `stdSimplex.objEquiv p.2 : k ⟶ ⦋1⦌`!
        let γ : k ⟶ ⦋1⦌ := stdSimplex.objEquiv p.2
        have hMapEq : (X.map (SimplexCategory.const k ⦋0⦌ 0).op x₀, p.2) =
            (X ⊗ (Δ[1] : SSet.{0})).map γ.op
              (X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x₀, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
          refine Prod.ext ?_ ?_
          · change X.map (SimplexCategory.const k ⦋0⦌ 0).op x₀ =
              X.map γ.op (X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x₀)
            rw [sset_map_comp, ← op_comp]
            congr 2; ext v; exact Subsingleton.elim _ _
          · apply stdSimplex.objEquiv.injective
            change γ = γ ≫ 𝟙 ⦋1⦌; rw [Category.comp_id]
        rw [hMapEq]
        have hnat := congrArg (fun z ↦ z.1.1 β)
          (ConcreteCategory.congr_hom (H0.h.naturality γ.op)
            (X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x₀, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
        simp only [ConcreteCategory.comp_apply] at hnat
        rw [hnat]
        change (H0.h.app (op ⦋1⦌) _).1.1 (β ≫ γ) = 0
        have hnm : ¬ Mono (β ≫ γ) := fun hm ↦ by
          have := SimplexCategory.len_le_of_mono (β ≫ γ)
          change r' + m ≤ 1 at this; omega
        exact (H0.h.app (op ⦋1⦌) _).1.2 (β ≫ γ) hnm
      refine ⟨fun H ↦ ?_⟩
      have h1 := evalSuspAlt_eq_of_relBoundaryHomotopy H
      have h2 := evalSuspAlt_eq_of_relBoundaryHomotopy hRel0
      have h0 : evalSuspAlt m r' (zeroCocycle _ (r' + m)) = 0 := by
        unfold evalSuspAlt; refine Finset.sum_eq_zero fun S _ ↦ ?_; split_ifs <;> rfl
      rw [evalSuspAlt_suspBarCocycle2] at h1
      rw [h0] at h2
      exact absurd (h2.symm.trans h1) (by decide)
    | succ d ih =>
      intro r' hr' hle c'
      refine ⟨fun H ↦ ?_⟩
      obtain ⟨v, _, hChoose⟩ := exists_twoPow_choose_zmod2_eq_one hr'
      have hpos : 1 ≤ 2 ^ v := Nat.one_le_two_pow
      let castHom : (cocycles (ZMod 2) (r' + m + 2 ^ v) : SSet.{0}) ⟶
          (cocycles (ZMod 2) (r' + 2 ^ v + m) : SSet.{0}) :=
        eqToHom (by rw [show r' + m + 2 ^ v = r' + 2 ^ v + m by omega])
      let g : (cocycles (ZMod 2) (r' + m) : SSet.{0}) ⟶
          (cocycles (ZMod 2) (r' + 2 ^ v + m) : SSet.{0}) :=
        steenrodSq (2 ^ v) (r' + m) ≫ castHom
      have hg0 : zeroCocycle ((B2 ⊗ (boundary.{0} m : SSet.{0})) ⊗ (Δ[1] : SSet.{0})) (r' + m) ≫ g =
          zeroCocycle _ (r' + 2 ^ v + m) := by
        have h1 : zeroCocycle ((B2 ⊗ (boundary.{0} m : SSet.{0})) ⊗ (Δ[1] : SSet.{0})) (r' + m) ≫
            steenrodSq (2 ^ v) (r' + m) = zeroCocycle _ (r' + m + 2 ^ v) := by
          have := smulCocycle_comp_steenrodSq (X := (B2 ⊗ (boundary.{0} m : SSet.{0})) ⊗ (Δ[1] : SSet.{0}))
            0 (2 ^ v) (zeroCocycle _ (r' + m))
          simpa [smulCocycle_zero] using this
        rw [← Category.assoc, h1]
        have hEq : ∀ {a b : ℕ} (hab : a = b) (U : SSet.{0}),
            zeroCocycle U a ≫ (eqToHom (by rw [hab]) : (cocycles (ZMod 2) a : SSet.{0}) ⟶
              (cocycles (ZMod 2) b : SSet.{0})) = zeroCocycle U b := by
          intro a b hab U; subst hab; simp
        exact hEq (by omega) _
      have H' := relBoundaryHomotopy_postcomp H g hg0
      have hRHS : suspCocycle m r' (barCocycle2 r') ≫ g =
          suspCocycle m (r' + 2 ^ v) (barCocycle2 (r' + 2 ^ v)) := by
        dsimp only [g, castHom]
        rw [← Category.assoc, suspBarCocycle2_comp_steenrodSq, hChoose, smulCocycle_one,
          Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      rw [Category.assoc, hRHS] at H'
      exact (ih (r' + 2 ^ v) (by omega) (by omega) (c' ≫ g)).false H'
  exact hIter (B + 1) r hr (by omega) c

/-! ### Section 7: Algebraic Unstable `A₂`-Module Vanishing `Hom_U(M, Σ^m H̃*(Bℤ/2; ℤ/2)) = 0` -/

/-- An unstable module over the mod-2 Steenrod algebra (at the level needed for primary rigidity:
graded `ZMod 2`-module with additive operations `Sq^i`, `Sq^0 = id`, and instability `Sq^i = 0`
for `i > n`). -/
structure UnstableA2Module where
  grade : ℕ → Type
  [instGrp : ∀ n, AddCommGroup (grade n)]
  sq : ∀ (i n : ℕ), grade n →+ grade (n + i)
  sq_zero : ∀ n x, sq 0 n x = x
  sq_of_gt : ∀ {i n}, n < i → ∀ x, sq i n x = 0

attribute [instance] UnstableA2Module.instGrp

/-- Morphism of unstable `A₂`-modules (degreewise additive map commuting with all `Sq^i`). -/
structure UnstableA2Hom (M N : UnstableA2Module) where
  toFun : ∀ n, M.grade n →+ N.grade n
  comm_sq : ∀ i n x, toFun (n + i) (M.sq i n x) = N.sq i n (toFun n x)

/-- Every simplicial set `X : SSet.{0}` determines an `UnstableA2Module` via `Mod2Cohomology X`
and `mod2CohomologySq X`. -/
def unstableA2ModuleOfSSet (X : SSet.{0}) : UnstableA2Module where
  grade n := Mod2Cohomology X n
  sq i n := mod2CohomologySq X i n
  sq_zero n x := mod2CohomologySq_zero X n x
  sq_of_gt h x := mod2CohomologySq_of_gt X h x

/-- The `m`-fold suspension `Σ^m H̃*(B(ℤ/2); ℤ/2)` as an `UnstableA2Module`:
concentrated in degrees `k ≥ m + 1` (where `PLift (m < k) → ZMod 2` is canonically `ZMod 2`,
and in degrees `k ≤ m` it is a subsingleton), with Steenrod squares shifted strictly by `m`
(matching `suspCocycle_comp_steenrodSq`). -/
def suspReducedB2Module (m : ℕ) : UnstableA2Module where
  grade k := PLift (m < k) → ZMod 2
  sq i k :=
    { toFun := fun f _ ↦
        if hk : m < k then (Nat.choose (k - m) i : ZMod 2) * f ⟨hk⟩ else 0
      map_zero' := by funext _; split_ifs <;> simp
      map_add' := fun f g ↦ by funext _; split_ifs <;> simp [mul_add] }
  sq_zero k f := by
    funext ⟨hk⟩
    have hk' : m < k := by omega
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, dite_pos' hk', Nat.choose_zero_right,
      Nat.cast_one, one_mul]
  sq_of_gt {i k} hlt f := by
    funext ⟨hk'⟩
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply]
    split_ifs with hk
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
    · rfl

/-- **Algebraic All-Dimension, All-Suspension Unstable `A₂`-Module Vanishing**:
For EVERY `D, m : ℕ`, EVERY `D`-bounded unstable `A₂`-module `M` (`∀ k > D, Subsingleton (M.grade k)`),
and EVERY morphism `φ : UnstableA2Hom M (suspReducedB2Module m)`, `φ` is identically zero in every
degree `k : ℕ`! -/
theorem unstableA2Hom_bounded_to_suspReducedB2_eq_zero {M : UnstableA2Module} (D m : ℕ)
    (hBound : ∀ k : ℕ, D < k → Subsingleton (M.grade k))
    (φ : UnstableA2Hom M (suspReducedB2Module m)) (k : ℕ) (x : M.grade k) :
    φ.toFun k x = 0 := by
  have hIter : ∀ d : ℕ, ∀ k' : ℕ, D + 1 - k' ≤ d → ∀ y : M.grade k', φ.toFun k' y = 0 := by
    intro d
    induction d with
    | zero =>
      intro k' hle y
      have hSub := hBound k' (by omega)
      rw [Subsingleton.elim y 0, map_zero]
    | succ d ih =>
      intro k' hle y
      by_cases hgt : D < k'
      · have hSub := hBound k' hgt
        rw [Subsingleton.elim y 0, map_zero]
      · funext ⟨hmk⟩
        obtain ⟨v, _, hChoose⟩ := exists_twoPow_choose_zmod2_eq_one (r := k' - m) (by omega)
        have hpos : 1 ≤ 2 ^ v := Nat.one_le_two_pow
        have hNext := congrFun (ih (k' + 2 ^ v) (by omega) (M.sq (2 ^ v) k' y)) ⟨by omega⟩
        rw [φ.comm_sq] at hNext
        change (if hk : m < k' then (Nat.choose (k' - m) (2 ^ v) : ZMod 2) * (φ.toFun k' y) ⟨hk⟩
          else 0) = 0 at hNext
        rw [dite_pos' hmk, hChoose, one_mul] at hNext
        exact hNext
  exact hIter (D + 1) k (by omega) x

end

end HigherToposTheory.ClassifyingSteenrod
