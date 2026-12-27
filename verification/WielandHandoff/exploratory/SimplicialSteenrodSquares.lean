import HigherToposTheory.Foundations.SimplicialEilenbergMacLane
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.Tactic.Linarith

/-!
# General Simplicial Cup-$k$ Products and Mod-2 Steenrod Squares

Constructs Steenrod's explicit combinatorial cup-$k$ products `cupKFun` for **all** `k p q : ℕ`
directly on the Book's normalized simplicial cochains (`SimplicialEilenbergMacLane.cochains (ZMod 2)`)
and establishes **all** mod-2 Steenrod squares as strict morphisms of simplicial Eilenberg–MacLane
complexes:
```
steenrodSq (i n : ℕ) : (cocycles (ZMod 2) n : SSet.{0}) ⟶ (cocycles (ZMod 2) (n + i) : SSet.{0})
```

## Main Results

1. **General cup-$k$ products (`cupKFun`)**:
   - Term-by-term normalization (`isNormalized_cupKFun`) and strict naturality (`cupKFun_comp`).
   - **Steenrod's Fundamental Coboundary Formula** (Steenrod 1947, Theorem 5.1) over `ZMod 2`
     for all `k p q : ℕ` (`cobdry_cupKFun_zero`, `cobdry_cupKFun_succ`).
   - Boundary cases: `cupKFun 0` is the Alexander–Whitney cup product (`cupKFun_zero_eq_awCup`),
     `cupKFun n c c = c` (`cupKFun_self_eq_self`), and `cupKFun k a b = 0` for `k > min p q`.
2. **All mod-2 Steenrod squares (`steenrodSq i n`)**:
   - Strict naturality (as an `SSet` morphism `K(ℤ/2, n) ⟶ K(ℤ/2, n + i)`).
   - Strict `Sq⁰ = id` (`steenrodSq_zero`), strict instability `Sq^i = 0` for `i > n`
     (`steenrodSq_of_gt`), strict pointedness (`steenrodSq_zeroVertex`), and strict top-degree
     cup square `Sq^n(c) = c ⌣₀ c` (`steenrodSq_top_app_val`).
   - **Strict Bockstein identification (`steenrodSqFun_one_eq_bockstein2Fun`)**: `Sq¹ = β₂` strictly
     on the nose for every `n ≥ 1`.
   - **Explicit homotopy additivity (`steenrodSq_add_homotopy`)**: `Sq^i(a + b)` is simplicially
     homotopic to `Sq^i(a) + Sq^i(b)` for every `i n : ℕ`, with explicit coboundary witness
     `a ⌣_{n - i + 1} b`.
3. **Natural mod-2 simplicial cohomology (`Mod2Cohomology X n`)**:
   - Abelian group structure, contravariant functoriality, graded-commutative cup product
     (`cupKCocycles_comm_homotopy`), and natural additive Steenrod squares
     `mod2CohomologySq X i n : Mod2Cohomology X n →+ Mod2Cohomology X (n + i)`.
4. **Strict iterated suspension stability (`suspCocycle`, `suspCocycle_comp_steenrodSq`)**:
   - On `W ⊗ Δ[m]` (relative to `W ⊗ ∂Δ[m]`), the canonical `m`-fold suspension cocycle
     `σ^m(c) = p₁*(c) ⌣₀ p₂*(u_m)` satisfies
     `suspCocycle m r c ≫ steenrodSq i (r + m) = suspCocycle m (r + i) (c ≫ steenrodSq i r)`
     strictly on the nose for every `W : SSet.{0}` and every `m r i : ℕ`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite SSet
open MonoidalCategory CartesianMonoidalCategory
open HigherToposTheory HigherToposTheory.SimplicialEilenbergMacLane
open scoped Simplicial

namespace HigherToposTheory.SimplicialSteenrod

/-! ### Section 1: Basic `ZMod 2` arithmetic helpers -/

@[simp]
lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

@[simp]
lemma zmod2_neg (x : ZMod 2) : -x = x := by
  fin_cases x <;> rfl

lemma zmod2_sub_eq_add (x y : ZMod 2) : x - y = x + y := by
  rw [sub_eq_add_neg, zmod2_neg]

@[simp]
lemma zmod2_mul_self (x : ZMod 2) : x * x = x := by
  fin_cases x <;> rfl

lemma zmod2_neg_one_pow_smul (k : ℕ) (x : ZMod 2) : ((-1 : ℤ) ^ k) • x = x := by
  rw [zsmul_eq_mul]
  change (((-1 : ℤ) ^ k : ℤ) : ZMod 2) * x = x
  rw [Int.cast_pow, Int.cast_neg, Int.cast_one]
  have h : (-1 : ZMod 2) = 1 := rfl
  rw [h, one_pow, one_mul]

lemma zmod2_add_eq_zero_iff (x y z : ZMod 2) (h : x + y + z = 0) : x = y + z := by
  have h1 := congrArg (· + y + z) h
  rw [zero_add] at h1
  have h2 : x + y + z + y + z = x := by
    calc x + y + z + y + z = x + (y + y) + (z + z) := by
          rw [add_assoc (x + y) z y, add_comm z y, ← add_assoc (x + y) y z,
            add_assoc x y y, add_assoc]
      _ = x := by rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
  exact h2.symm.trans h1

lemma zmod2_add3_eq_add2 (x y z u v : ZMod 2) (h : x + y + z = u + v) : x = y + z + u + v := by
  have h1 := congrArg (· + y + z) h
  have h2 : x + y + z + y + z = x := by
    calc x + y + z + y + z = x + (y + y) + (z + z) := by
          rw [add_assoc (x + y) z y, add_comm z y, ← add_assoc (x + y) y z,
            add_assoc x y y, add_assoc]
      _ = x := by rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
  have h3 : u + v + y + z = y + z + u + v := by
    rw [add_assoc (u + v) y z, add_comm (u + v) (y + z), ← add_assoc]
  exact h2.symm.trans (h1.trans h3)

private lemma dite_pos {p : Prop} [Decidable p] {α : Sort*} {a : p → α} {b : ¬p → α} (h : p) :
    (if hp : p then a hp else b hp) = a h := by
  split_ifs; rfl

private lemma dite_neg {p : Prop} [Decidable p] {α : Sort*} {a : p → α} {b : ¬p → α} (h : ¬p) :
    (if hp : p then a hp else b hp) = b h := by
  split_ifs; rfl

private lemma ite_pos {p : Prop} [Decidable p] {α : Sort*} {a b : α} (h : p) :
    (if p then a else b) = a := by
  split_ifs; rfl

private lemma ite_neg {p : Prop} [Decidable p] {α : Sort*} {a b : α} (h : ¬p) :
    (if p then a else b) = b := by
  split_ifs; rfl

lemma cobdry_zmod2_apply {m : ℕ} {n : SimplexCategory} (c : (⦋m⦌ ⟶ n) → ZMod 2)
    (β : ⦋m + 1⦌ ⟶ n) :
    cobdry c β = ∑ i : Fin (m + 2), c (SimplexCategory.δ i ≫ β) := by
  unfold cobdry
  refine Finset.sum_congr rfl fun i _ ↦ zmod2_neg_one_pow_smul _ _

/-! ### Section 2: Boolean-array parity lemma (core of Steenrod's coboundary formula) -/

/-- For any finite linearly ordered set `S` and any predicate `b : S → Bool`, the number of
cut positions `v ∈ S` (where all elements `< v` have `b = true` and all elements `> v` have
`b = false`) equals, modulo 2, `1_{∀ x ∈ S, b x = true} + 1_{∀ x ∈ S, b x = false}`. -/
lemma card_cut_positions_zmod2 {α : Type*} [LinearOrder α] (S : Finset α) (b : α → Bool) :
    ((S.filter fun v ↦
        (∀ x ∈ S, x < v → b x = true) ∧ (∀ x ∈ S, v < x → b x = false)).card : ZMod 2) =
      (if ∀ x ∈ S, b x = true then (1 : ZMod 2) else 0) +
      (if ∀ x ∈ S, b x = false then (1 : ZMod 2) else 0) := by
  classical
  let T : Finset α := S.filter fun v ↦
    (∀ x ∈ S, x < v → b x = true) ∧ (∀ x ∈ S, v < x → b x = false)
  change (T.card : ZMod 2) = _
  by_cases hEmpty : S = ∅
  · subst hEmpty
    simp [T]
  · have hS : S.Nonempty := Finset.nonempty_iff_ne_empty.2 hEmpty
    by_cases hAllT : ∀ x ∈ S, b x = true
    · have hNotAllF : ¬ ∀ x ∈ S, b x = false := by
        intro hF
        obtain ⟨x, hx⟩ := hS
        exact Bool.noConfusion ((hAllT x hx).symm.trans (hF x hx))
      have hT : T = {S.max' hS} := by
        ext v
        simp only [T, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hv, _, hgt⟩
          by_contra hne
          have hlt : v < S.max' hS := lt_of_le_of_ne (Finset.le_max' S v hv) hne
          exact Bool.noConfusion ((hgt (S.max' hS) (Finset.max'_mem S hS) hlt).symm.trans
            (hAllT (S.max' hS) (Finset.max'_mem S hS)))
        · rintro rfl
          refine ⟨Finset.max'_mem S hS, fun x hx _ ↦ hAllT x hx, fun x hx hlt ↦ ?_⟩
          exact absurd (Finset.le_max' S x hx) (not_le.2 hlt)
      rw [hT, ite_pos hAllT, ite_neg hNotAllF, Finset.card_singleton, Nat.cast_one, add_zero]
    · by_cases hAllF : ∀ x ∈ S, b x = false
      · have hT : T = {S.min' hS} := by
          ext v
          simp only [T, Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hv, hlt, _⟩
            by_contra hne
            have hgt : S.min' hS < v := lt_of_le_of_ne (Finset.min'_le S v hv) (Ne.symm hne)
            exact Bool.noConfusion ((hlt (S.min' hS) (Finset.min'_mem S hS) hgt).symm.trans
              (hAllF (S.min' hS) (Finset.min'_mem S hS)))
          · rintro rfl
            refine ⟨Finset.min'_mem S hS, fun x hx hlt ↦ ?_, fun x hx _ ↦ hAllF x hx⟩
            exact absurd (Finset.min'_le S x hx) (not_le.2 hlt)
        rw [hT, ite_neg hAllT, ite_pos hAllF, Finset.card_singleton, Nat.cast_one, zero_add]
      · let Fset : Finset α := S.filter fun x ↦ b x = false
        let Tset : Finset α := S.filter fun x ↦ b x = true
        have hFne : Fset.Nonempty := by
          push Not at hAllT
          obtain ⟨x, hx, hbx⟩ := hAllT
          exact ⟨x, Finset.mem_filter.2 ⟨hx, Bool.eq_false_iff.2 hbx⟩⟩
        have hTne : Tset.Nonempty := by
          push Not at hAllF
          obtain ⟨x, hx, hbx⟩ := hAllF
          have hbt : b x = true := by cases h : b x <;> simp_all
          exact ⟨x, Finset.mem_filter.2 ⟨hx, hbt⟩⟩
        let mF : α := Fset.min' hFne
        let mT : α := Tset.max' hTne
        have hmF_mem : mF ∈ S := (Finset.mem_filter.1 (Finset.min'_mem Fset hFne)).1
        have hmF_val : b mF = false := (Finset.mem_filter.1 (Finset.min'_mem Fset hFne)).2
        have hmT_mem : mT ∈ S := (Finset.mem_filter.1 (Finset.max'_mem Tset hTne)).1
        have hmT_val : b mT = true := (Finset.mem_filter.1 (Finset.max'_mem Tset hTne)).2
        by_cases hOrd : mT < mF
        · have hT : T = {mT, mF} := by
            ext v
            simp only [T, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hv, hlt, hgt⟩
              cases hbv : b v with
              | true =>
                left
                have hle : v ≤ mT := Finset.le_max' Tset v (Finset.mem_filter.2 ⟨hv, hbv⟩)
                by_contra hne
                exact Bool.noConfusion
                  ((hgt mT hmT_mem (lt_of_le_of_ne hle hne)).symm.trans hmT_val)
              | false =>
                right
                have hge : mF ≤ v := Finset.min'_le Fset v (Finset.mem_filter.2 ⟨hv, hbv⟩)
                by_contra hne
                exact Bool.noConfusion
                  ((hlt mF hmF_mem (lt_of_le_of_ne hge (Ne.symm hne))).symm.trans hmF_val)
            · rintro (rfl | rfl)
              · refine ⟨hmT_mem, fun x hx hlt ↦ ?_, fun x hx hgt ↦ ?_⟩
                · cases hbx : b x with
                  | true => rfl
                  | false =>
                    have h1 : mF ≤ x := Finset.min'_le Fset x (Finset.mem_filter.2 ⟨hx, hbx⟩)
                    exact absurd (lt_trans hlt (lt_of_lt_of_le hOrd h1)) (lt_irrefl x)
                · cases hbx : b x with
                  | false => rfl
                  | true =>
                    have h1 : x ≤ mT := Finset.le_max' Tset x (Finset.mem_filter.2 ⟨hx, hbx⟩)
                    exact absurd (lt_of_lt_of_le hgt h1) (lt_irrefl mT)
              · refine ⟨hmF_mem, fun x hx hlt ↦ ?_, fun x hx hgt ↦ ?_⟩
                · cases hbx : b x with
                  | true => rfl
                  | false =>
                    have h1 : mF ≤ x := Finset.min'_le Fset x (Finset.mem_filter.2 ⟨hx, hbx⟩)
                    exact absurd (lt_of_lt_of_le hlt h1) (lt_irrefl x)
                · cases hbx : b x with
                  | false => rfl
                  | true =>
                    have h1 : x ≤ mT := Finset.le_max' Tset x (Finset.mem_filter.2 ⟨hx, hbx⟩)
                    exact absurd (lt_trans hOrd (lt_of_lt_of_le hgt h1)) (lt_irrefl mT)
          rw [hT, Finset.card_pair (ne_of_lt hOrd), ite_neg hAllT, ite_neg hAllF, add_zero]
          rfl
        · have hFmT : mF < mT := by
            refine lt_of_le_of_ne (not_lt.1 hOrd) ?_
            intro heq
            exact Bool.noConfusion (hmF_val.symm.trans (heq ▸ hmT_val))
          have hT : T = ∅ := by
            ext v
            simp only [T, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hv hlt hgt
            rcases lt_or_ge mF v with h1 | h1
            · exact Bool.noConfusion ((hlt mF hmF_mem h1).symm.trans hmF_val)
            · exact Bool.noConfusion ((hgt mT hmT_mem (lt_of_le_of_lt h1 hFmT)).symm.trans hmT_val)
          rw [hT, ite_neg hAllT, ite_neg hAllF, Finset.card_empty, Nat.cast_zero, add_zero]

/-! ### Section 3: Overlap partitions `evenFaceSet`, `oddFaceSet`, and simplex faces -/

/-- The number of elements of `I` strictly less than `v`. -/
def rankBefore {N : ℕ} (I : Finset (Fin (N + 1))) (v : Fin (N + 1)) : ℕ :=
  (I.filter (· < v)).card

/-- The even-block face subset of `Fin (N + 1)` associated to an overlap subset `I`. -/
def evenFaceSet {N : ℕ} (I : Finset (Fin (N + 1))) : Finset (Fin (N + 1)) :=
  Finset.univ.filter fun v ↦ v ∈ I ∨ Even (rankBefore I v)

/-- The odd-block face subset of `Fin (N + 1)` associated to an overlap subset `I`. -/
def oddFaceSet {N : ℕ} (I : Finset (Fin (N + 1))) : Finset (Fin (N + 1)) :=
  Finset.univ.filter fun v ↦ v ∈ I ∨ Odd (rankBefore I v)

@[simp]
lemma mem_evenFaceSet {N : ℕ} {I : Finset (Fin (N + 1))} {v : Fin (N + 1)} :
    v ∈ evenFaceSet I ↔ v ∈ I ∨ Even (rankBefore I v) := by
  simp [evenFaceSet]

@[simp]
lemma mem_oddFaceSet {N : ℕ} {I : Finset (Fin (N + 1))} {v : Fin (N + 1)} :
    v ∈ oddFaceSet I ↔ v ∈ I ∨ Odd (rankBefore I v) := by
  simp [oddFaceSet]

lemma subset_evenFaceSet {N : ℕ} (I : Finset (Fin (N + 1))) : I ⊆ evenFaceSet I :=
  fun _ hv ↦ mem_evenFaceSet.2 (Or.inl hv)

lemma subset_oddFaceSet {N : ℕ} (I : Finset (Fin (N + 1))) : I ⊆ oddFaceSet I :=
  fun _ hv ↦ mem_oddFaceSet.2 (Or.inl hv)

lemma evenFaceSet_union_oddFaceSet {N : ℕ} (I : Finset (Fin (N + 1))) :
    evenFaceSet I ∪ oddFaceSet I = Finset.univ := by
  ext v
  simp only [Finset.mem_union, mem_evenFaceSet, mem_oddFaceSet, Finset.mem_univ, iff_true]
  rcases Nat.even_or_odd (rankBefore I v) with h | h
  · exact Or.inl (Or.inr h)
  · exact Or.inr (Or.inr h)

lemma evenFaceSet_inter_oddFaceSet {N : ℕ} (I : Finset (Fin (N + 1))) :
    evenFaceSet I ∩ oddFaceSet I = I := by
  ext v
  simp only [Finset.mem_inter, mem_evenFaceSet, mem_oddFaceSet]
  constructor
  · rintro ⟨hvE | hEv, hvO | hOd⟩
    · exact hvE
    · exact hvE
    · exact hvO
    · exact (Nat.not_even_iff_odd.2 hOd hEv).elim
  · intro hv
    exact ⟨Or.inl hv, Or.inl hv⟩

lemma card_evenFaceSet_add_card_oddFaceSet {N : ℕ} (I : Finset (Fin (N + 1))) :
    (evenFaceSet I).card + (oddFaceSet I).card = (N + 1) + I.card := by
  rw [← Finset.card_union_add_card_inter, evenFaceSet_union_oddFaceSet,
    evenFaceSet_inter_oddFaceSet, Finset.card_univ, Fintype.card_fin]

lemma card_oddFaceSet_of_card_evenFaceSet {p q k N : ℕ} (hN : p + q = N + k)
    {I : Finset (Fin (N + 1))} (hI : I.card = k + 1) (hE : (evenFaceSet I).card = p + 1) :
    (oddFaceSet I).card = q + 1 := by
  have hsum := card_evenFaceSet_add_card_oddFaceSet I
  omega

/-- Adjacent vertices `t.castSucc` and `t.succ` always lie together in `evenFaceSet I` or
together in `oddFaceSet I`. -/
lemma adjacent_in_even_or_odd {N : ℕ} (I : Finset (Fin (N + 1))) (t : Fin N) :
    (t.castSucc ∈ evenFaceSet I ∧ t.succ ∈ evenFaceSet I) ∨
    (t.castSucc ∈ oddFaceSet I ∧ t.succ ∈ oddFaceSet I) := by
  by_cases h0 : t.castSucc ∈ I
  · rcases Nat.even_or_odd (rankBefore I t.succ) with h | h
    · exact Or.inl ⟨mem_evenFaceSet.2 (Or.inl h0), mem_evenFaceSet.2 (Or.inr h)⟩
    · exact Or.inr ⟨mem_oddFaceSet.2 (Or.inl h0), mem_oddFaceSet.2 (Or.inr h)⟩
  · have hrank : rankBefore I t.succ = rankBefore I t.castSucc := by
      unfold rankBefore
      congr 1
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hx, hlt⟩
        have hle : x ≤ t.castSucc := by
          change x.val ≤ t.val
          have : x.val < t.val + 1 := hlt
          omega
        exact ⟨hx, lt_of_le_of_ne hle (fun heq ↦ h0 (heq ▸ hx))⟩
      · rintro ⟨hx, hlt⟩
        exact ⟨hx, lt_trans hlt Fin.castSucc_lt_succ⟩
    rcases Nat.even_or_odd (rankBefore I t.castSucc) with h | h
    · exact Or.inl ⟨mem_evenFaceSet.2 (Or.inr h), mem_evenFaceSet.2 (Or.inr (hrank ▸ h))⟩
    · exact Or.inr ⟨mem_oddFaceSet.2 (Or.inr h), mem_oddFaceSet.2 (Or.inr (hrank ▸ h))⟩

/-- The strictly increasing simplex map `⦋p⦌ ⟶ ⦋N⦌` with image `S : Finset (Fin (N + 1))`. -/
def faceOfFinset {p N : ℕ} (S : Finset (Fin (N + 1))) (hS : S.card = p + 1) : ⦋p⦌ ⟶ ⦋N⦌ :=
  SimplexCategory.mkHom (S.orderEmbOfFin hS).toOrderHom

lemma faceOfFinset_apply {p N : ℕ} (S : Finset (Fin (N + 1))) (hS : S.card = p + 1)
    (i : Fin (p + 1)) :
    (faceOfFinset S hS).toOrderHom i = S.orderEmbOfFin hS i := rfl

lemma faceOfFinset_eq_of_eq {p N : ℕ} {S S' : Finset (Fin (N + 1))}
    (hS : S.card = p + 1) (hS' : S'.card = p + 1) (h : S = S') :
    faceOfFinset S hS = faceOfFinset S' hS' := by
  subst h; rfl

lemma faceOfFinset_comp_δ {p N : ℕ} (S : Finset (Fin (N + 1))) (hS : S.card = p + 1)
    (v : Fin (N + 2)) :
    faceOfFinset S hS ≫ SimplexCategory.δ v =
      faceOfFinset (S.map v.succAboveEmb) (by rw [Finset.card_map, hS]) := by
  ext i
  have hEmb : (S.orderEmbOfFin hS).trans v.succAboveOrderEmb =
      (S.map v.succAboveEmb).orderEmbOfFin (by rw [Finset.card_map, hS]) := by
    apply Finset.orderEmbOfFin_unique'
    intro j
    simp only [RelEmbedding.trans_apply, Finset.mem_map]
    exact ⟨S.orderEmbOfFin hS j, Finset.orderEmbOfFin_mem S hS j, rfl⟩
  exact congrArg (fun e : Fin (p + 1) ↪o Fin (N + 2) ↦ (e i).val) hEmb

lemma δ_comp_faceOfFinset {p N : ℕ} (S : Finset (Fin (N + 1))) (hS : S.card = p + 2)
    (i : Fin (p + 2)) :
    SimplexCategory.δ i ≫ faceOfFinset S hS =
      faceOfFinset (S.erase (S.orderEmbOfFin hS i))
        (by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem S hS i), hS]; omega) := by
  ext j
  have hEmb : i.succAboveOrderEmb.trans (S.orderEmbOfFin hS) =
      (S.erase (S.orderEmbOfFin hS i)).orderEmbOfFin
        (by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem S hS i), hS]; omega) := by
    apply Finset.orderEmbOfFin_unique'
    intro k
    simp only [RelEmbedding.trans_apply, Finset.mem_erase]
    refine ⟨?_, Finset.orderEmbOfFin_mem S hS _⟩
    intro heq
    exact Fin.succAbove_ne i k ((S.orderEmbOfFin hS).injective heq)
  exact congrArg (fun e : Fin (p + 1) ↪o Fin (N + 1) ↦ (e j).val) hEmb

lemma sum_δ_comp_faceOfFinset {p N : ℕ} {n : SimplexCategory} (S : Finset (Fin (N + 1)))
    (hS : S.card = p + 2) (β : ⦋N⦌ ⟶ n) (a : (⦋p⦌ ⟶ n) → ZMod 2) :
    cobdry a (faceOfFinset S hS ≫ β) =
      ∑ v : Fin (N + 1), if hv : v ∈ S then
        a (faceOfFinset (S.erase v) (by rw [Finset.card_erase_of_mem hv, hS]; omega) ≫ β)
      else 0 := by
  rw [cobdry_zmod2_apply, ← Finset.sum_subset (Finset.subset_univ S)]
  · refine Finset.sum_bij (fun i _ ↦ S.orderEmbOfFin hS i)
      (fun i _ ↦ Finset.orderEmbOfFin_mem S hS i)
      (fun _ _ _ _ h ↦ (S.orderEmbOfFin hS).injective h)
      (fun v hv ↦ by
        have hv' : v ∈ Set.range (S.orderEmbOfFin hS) := by
          rw [Finset.range_orderEmbOfFin]; exact hv
        obtain ⟨i, hi⟩ := hv'
        exact ⟨i, Finset.mem_univ _, hi⟩)
      (fun i _ ↦ by
        simp only [Finset.orderEmbOfFin_mem S hS i, ↓reduceDIte, ← Category.assoc, δ_comp_faceOfFinset])
  · intro v _ hv; simp only [hv, ↓reduceDIte]

lemma not_mono_faceOfFinset_comp_of_adjacent {p N : ℕ} {n : SimplexCategory}
    (S : Finset (Fin (N + 1))) (hS : S.card = p + 1)
    {β : ⦋N⦌ ⟶ n} {t : Fin N}
    (hβ : β.toOrderHom t.castSucc = β.toOrderHom t.succ)
    (h0 : t.castSucc ∈ S) (h1 : t.succ ∈ S) :
    ¬ Mono (faceOfFinset S hS ≫ β) := by
  rw [SimplexCategory.mono_iff_injective]
  intro hinj
  have hr0 : t.castSucc ∈ Set.range (S.orderEmbOfFin hS) := by
    rw [Finset.range_orderEmbOfFin]; exact h0
  have hr1 : t.succ ∈ Set.range (S.orderEmbOfFin hS) := by
    rw [Finset.range_orderEmbOfFin]; exact h1
  obtain ⟨i0, hi0⟩ := hr0
  obtain ⟨i1, hi1⟩ := hr1
  have hne : i0 ≠ i1 := by
    rintro rfl
    exact Fin.castSucc_lt_succ.ne (hi0.symm.trans hi1)
  apply hne
  apply hinj
  change β.toOrderHom ((faceOfFinset S hS).toOrderHom i0) =
    β.toOrderHom ((faceOfFinset S hS).toOrderHom i1)
  rw [faceOfFinset_apply, faceOfFinset_apply, hi0, hi1, hβ]

/-! ### Section 4: General Steenrod cup-$k$ products `cupKFun` -/

/-- Steenrod's explicit combinatorial cup-$k$ product `a ⌣_k b` on mod-2 simplicial cochains
of degrees `p` and `q`, yielding a `(p + q - k)`-cochain (whenever `p + q = N + k`). -/
def cupKFun {p q k N : ℕ} (hN : p + q = N + k) {n : SimplexCategory}
    (a : (⦋p⦌ ⟶ n) → ZMod 2) (b : (⦋q⦌ ⟶ n) → ZMod 2) : (⦋N⦌ ⟶ n) → ZMod 2 :=
  fun β ↦ ∑ I : Finset (Fin (N + 1)),
    if h : I.card = k + 1 ∧ (evenFaceSet I).card = p + 1 then
      a (faceOfFinset (evenFaceSet I) h.2 ≫ β) *
        b (faceOfFinset (oddFaceSet I) (card_oddFaceSet_of_card_evenFaceSet hN h.1 h.2) ≫ β)
    else 0

lemma cupKFun_comp {p q k N : ℕ} (hN : p + q = N + k) {n n' : SimplexCategory}
    (a : (⦋p⦌ ⟶ n) → ZMod 2) (b : (⦋q⦌ ⟶ n) → ZMod 2) (θ : n' ⟶ n) (β : ⦋N⦌ ⟶ n') :
    cupKFun hN (fun α ↦ a (α ≫ θ)) (fun α ↦ b (α ≫ θ)) β = cupKFun hN a b (β ≫ θ) := by
  unfold cupKFun
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  split_ifs with h
  · simp only [Category.assoc]
  · rfl

lemma cupKFun_add_left {p q k N : ℕ} (hN : p + q = N + k) {n : SimplexCategory}
    (a₁ a₂ : (⦋p⦌ ⟶ n) → ZMod 2) (b : (⦋q⦌ ⟶ n) → ZMod 2) :
    cupKFun hN (a₁ + a₂) b = cupKFun hN a₁ b + cupKFun hN a₂ b := by
  funext β
  simp only [cupKFun, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  split_ifs with h
  · exact add_mul _ _ _
  · exact (add_zero 0).symm

lemma cupKFun_add_right {p q k N : ℕ} (hN : p + q = N + k) {n : SimplexCategory}
    (a : (⦋p⦌ ⟶ n) → ZMod 2) (b₁ b₂ : (⦋q⦌ ⟶ n) → ZMod 2) :
    cupKFun hN a (b₁ + b₂) = cupKFun hN a b₁ + cupKFun hN a b₂ := by
  funext β
  simp only [cupKFun, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  split_ifs with h
  · exact mul_add _ _ _
  · exact (add_zero 0).symm

lemma cupKFun_zero_left {p q k N : ℕ} (hN : p + q = N + k) {n : SimplexCategory}
    (b : (⦋q⦌ ⟶ n) → ZMod 2) :
    cupKFun hN (0 : (⦋p⦌ ⟶ n) → ZMod 2) b = 0 := by
  funext β; simp [cupKFun]

lemma cupKFun_zero_right {p q k N : ℕ} (hN : p + q = N + k) {n : SimplexCategory}
    (a : (⦋p⦌ ⟶ n) → ZMod 2) :
    cupKFun hN a (0 : (⦋q⦌ ⟶ n) → ZMod 2) = 0 := by
  funext β; simp [cupKFun]

/-- Term-by-term normalization of `cupKFun`: if `a` and `b` are normalized, then `a ⌣_k b` is
normalized. -/
lemma isNormalized_cupKFun {p q k N : ℕ} (hN : p + q = N + k) {n : SimplexCategory}
    {a : (⦋p⦌ ⟶ n) → ZMod 2} {b : (⦋q⦌ ⟶ n) → ZMod 2}
    (ha : IsNormalized (ZMod 2) a) (hb : IsNormalized (ZMod 2) b) :
    IsNormalized (ZMod 2) (cupKFun hN a b) := by
  intro β hβ
  cases N with
  | zero =>
    exfalso
    apply hβ
    rw [SimplexCategory.mono_iff_injective]
    intro x y _
    exact Subsingleton.elim (α := Fin 1) x y
  | succ N' =>
    rw [SimplexCategory.mono_iff_injective] at hβ
    obtain ⟨t, β', rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective β hβ
    have hEq : (SimplexCategory.σ t ≫ β').toOrderHom t.castSucc =
        (SimplexCategory.σ t ≫ β').toOrderHom t.succ := by
      change β'.toOrderHom (t.predAbove t.castSucc) = β'.toOrderHom (t.predAbove t.succ)
      rw [Fin.predAbove_castSucc_self, Fin.predAbove_succ_self]
    unfold cupKFun
    refine Finset.sum_eq_zero fun I _ ↦ ?_
    split_ifs with h
    · rcases adjacent_in_even_or_odd I t with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · rw [ha _ (not_mono_faceOfFinset_comp_of_adjacent _ h.2 hEq h0 h1), zero_mul]
      · rw [hb _ (not_mono_faceOfFinset_comp_of_adjacent _ _ hEq h0 h1), mul_zero]
    · rfl

lemma cupKFun_eq_zero_of_gt_left {p q k N : ℕ} (hN : p + q = N + k) (h : p < k)
    {n : SimplexCategory} (a : (⦋p⦌ ⟶ n) → ZMod 2) (b : (⦋q⦌ ⟶ n) → ZMod 2) :
    cupKFun hN a b = 0 := by
  funext β
  unfold cupKFun
  refine Finset.sum_eq_zero fun I _ ↦ ?_
  have hneg : ¬ (I.card = k + 1 ∧ (evenFaceSet I).card = p + 1) := by
    rintro ⟨hI, hE⟩
    have hle : I.card ≤ (evenFaceSet I).card := Finset.card_le_card (subset_evenFaceSet I)
    omega
  simp only [hneg, ↓reduceDIte]

lemma cupKFun_eq_zero_of_gt_right {p q k N : ℕ} (hN : p + q = N + k) (h : q < k)
    {n : SimplexCategory} (a : (⦋p⦌ ⟶ n) → ZMod 2) (b : (⦋q⦌ ⟶ n) → ZMod 2) :
    cupKFun hN a b = 0 := by
  funext β
  unfold cupKFun
  refine Finset.sum_eq_zero fun I _ ↦ ?_
  have hneg : ¬ (I.card = k + 1 ∧ (evenFaceSet I).card = p + 1) := by
    rintro ⟨hI, hE⟩
    have hO := card_oddFaceSet_of_card_evenFaceSet hN hI hE
    have hle : I.card ≤ (oddFaceSet I).card := Finset.card_le_card (subset_oddFaceSet I)
    omega
  simp only [hneg, ↓reduceDIte]

/-- At `k = p = q`, `c ⌣_p c = c` strictly on the nose (giving `Sq⁰ = id`). -/
lemma cupKFun_self_eq_self {p : ℕ} {n : SimplexCategory} (c : (⦋p⦌ ⟶ n) → ZMod 2) :
    cupKFun (p := p) (q := p) (k := p) (N := p) rfl c c = c := by
  funext β
  unfold cupKFun
  rw [Finset.sum_eq_single (Finset.univ : Finset (Fin (p + 1)))]
  · have hE : evenFaceSet (Finset.univ : Finset (Fin (p + 1))) = Finset.univ := by ext v; simp
    have hO : oddFaceSet (Finset.univ : Finset (Fin (p + 1))) = Finset.univ := by ext v; simp
    have hCond : (Finset.univ : Finset (Fin (p + 1))).card = p + 1 ∧
        (evenFaceSet (Finset.univ : Finset (Fin (p + 1)))).card = p + 1 := by
      simp [hE]
    rw [dite_pos hCond]
    have hFaceE : faceOfFinset (evenFaceSet (Finset.univ : Finset (Fin (p + 1)))) hCond.2 = 𝟙 ⦋p⦌ := by
      ext i
      rw [faceOfFinset_apply]
      have hEmb : (evenFaceSet (Finset.univ : Finset (Fin (p + 1)))).orderEmbOfFin hCond.2 =
          RelEmbedding.refl (· ≤ ·) := by
        symm
        apply Finset.orderEmbOfFin_unique'
        intro j; simp [hE]
      exact congrArg (fun e : Fin (p + 1) ↪o Fin (p + 1) ↦ (e i).val) hEmb
    have hOcard := card_oddFaceSet_of_card_evenFaceSet (p := p) (q := p) (k := p) (N := p) rfl hCond.1 hCond.2
    have hFaceO : faceOfFinset (oddFaceSet (Finset.univ : Finset (Fin (p + 1)))) hOcard = 𝟙 ⦋p⦌ := by
      ext i
      rw [faceOfFinset_apply]
      have hEmb : (oddFaceSet (Finset.univ : Finset (Fin (p + 1)))).orderEmbOfFin hOcard =
          RelEmbedding.refl (· ≤ ·) := by
        symm
        apply Finset.orderEmbOfFin_unique'
        intro j; simp [hO]
      exact congrArg (fun e : Fin (p + 1) ↪o Fin (p + 1) ↦ (e i).val) hEmb
    rw [hFaceE, hFaceO, Category.id_comp, zmod2_mul_self]
  · intro I _ hne
    have hneg : ¬ (I.card = p + 1 ∧ (evenFaceSet I).card = p + 1) := by
      rintro ⟨hcard, _⟩
      exact hne (Finset.eq_univ_of_card I (by simpa using hcard))
    simp only [hneg, ↓reduceDIte]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Front face `⦋p⦌ ⟶ ⦋p + q⦌` sending `i ↦ i`. -/
def frontFace (p q : ℕ) : ⦋p⦌ ⟶ ⦋p + q⦌ :=
  SimplexCategory.mkHom ⟨fun i ↦ ⟨i.1, by omega⟩, fun _ _ h ↦ h⟩

/-- Back face `⦋q⦌ ⟶ ⦋p + q⦌` sending `j ↦ p + j`. -/
def backFace (p q : ℕ) : ⦋q⦌ ⟶ ⦋p + q⦌ :=
  SimplexCategory.mkHom ⟨fun j ↦ ⟨p + j.1, by omega⟩, fun _ _ h ↦ by
    change p + _ ≤ p + _; exact Nat.add_le_add_left h p⟩

/-- At `k = 0`, `cupKFun 0` equals the standard Alexander–Whitney cup product. -/
lemma cupKFun_zero_eq_awCup {p q : ℕ} {n : SimplexCategory}
    (a : (⦋p⦌ ⟶ n) → ZMod 2) (b : (⦋q⦌ ⟶ n) → ZMod 2) (β : ⦋p + q⦌ ⟶ n) :
    cupKFun (p := p) (q := q) (k := 0) (N := p + q) rfl a b β =
      a (frontFace p q ≫ β) * b (backFace p q ≫ β) := by
  let vp : Fin (p + q + 1) := ⟨p, by omega⟩
  have heven_sing : ∀ w : Fin (p + q + 1),
      evenFaceSet ({w} : Finset (Fin (p + q + 1))) = Finset.univ.filter (· ≤ w) := by
    intro w
    ext v
    simp only [mem_evenFaceSet, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and]
    unfold rankBefore
    rcases lt_trichotomy v w with hlt | rfl | hgt
    · have h0 : ({w} : Finset _).filter (· < v) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, h⟩; exact not_lt.2 (le_of_lt hlt) h
      simp [h0, le_of_lt hlt]
    · simp
    · have h1 : ({w} : Finset _).filter (· < v) = {w} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hgt⟩⟩
      simp [h1, ne_of_gt hgt, not_le.2 hgt]
  have hodd_sing : oddFaceSet ({vp} : Finset (Fin (p + q + 1))) = Finset.univ.filter (vp ≤ ·) := by
    ext v
    simp only [mem_oddFaceSet, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and]
    unfold rankBefore
    rcases lt_trichotomy v vp with hlt | rfl | hgt
    · have h0 : ({vp} : Finset _).filter (· < v) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, h⟩; exact not_lt.2 (le_of_lt hlt) h
      simp [h0, ne_of_lt hlt, not_le.2 hlt]
    · simp
    · have h1 : ({vp} : Finset _).filter (· < v) = {vp} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hgt⟩⟩
      simp [h1, le_of_lt hgt]
  have hcard_le : ∀ w : Fin (p + q + 1), (Finset.univ.filter (· ≤ w)).card = w.1 + 1 := by
    intro w
    have hEq : (Finset.univ.filter (· ≤ w)) =
        (Finset.range (w.1 + 1)).attach.image fun x ↦ ⟨x.1, by
          have := Finset.mem_range.1 x.2; omega⟩ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
      constructor
      · intro hv; exact ⟨v.1, Nat.lt_succ_of_le hv, Fin.ext rfl⟩
      · rintro ⟨m, hm, rfl⟩; exact Nat.le_of_lt_succ hm
    rw [hEq, Finset.card_image_of_injective]
    · simp
    · intro x y hxy; exact Subtype.ext (congrArg Fin.val hxy)
  unfold cupKFun
  rw [Finset.sum_eq_single ({vp} : Finset (Fin (p + q + 1)))]
  · have hCond : ({vp} : Finset (Fin (p + q + 1))).card = 0 + 1 ∧
        (evenFaceSet ({vp} : Finset (Fin (p + q + 1)))).card = p + 1 := by
      refine ⟨Finset.card_singleton vp, ?_⟩
      rw [heven_sing, hcard_le]
    rw [dite_pos hCond]
    have hFront : faceOfFinset (evenFaceSet ({vp} : Finset (Fin (p + q + 1)))) hCond.2 = frontFace p q := by
      ext i
      rw [faceOfFinset_apply]
      let emb : Fin (p + 1) ↪o Fin (p + q + 1) :=
        OrderEmbedding.ofStrictMono (fun j ↦ ⟨j.1, by omega⟩) (fun _ _ h ↦ h)
      have hEmb : (evenFaceSet ({vp} : Finset (Fin (p + q + 1)))).orderEmbOfFin hCond.2 = emb := by
        symm
        apply Finset.orderEmbOfFin_unique'
        intro j
        rw [heven_sing, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Nat.le_of_lt_succ j.2⟩
      exact congrArg (fun e : Fin (p + 1) ↪o Fin (p + q + 1) ↦ (e i).val) hEmb
    have hOcard := card_oddFaceSet_of_card_evenFaceSet (p := p) (q := q) (k := 0) (N := p + q) rfl
      hCond.1 hCond.2
    have hBack : faceOfFinset (oddFaceSet ({vp} : Finset (Fin (p + q + 1)))) hOcard = backFace p q := by
      ext j
      rw [faceOfFinset_apply]
      let emb : Fin (q + 1) ↪o Fin (p + q + 1) :=
        OrderEmbedding.ofStrictMono (fun j ↦ ⟨p + j.1, by omega⟩)
          (fun _ _ h ↦ by change p + _ < p + _; exact Nat.add_lt_add_left h p)
      have hEmb : (oddFaceSet ({vp} : Finset (Fin (p + q + 1)))).orderEmbOfFin hOcard = emb := by
        symm
        apply Finset.orderEmbOfFin_unique'
        intro i
        rw [hodd_sing, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Nat.le_add_right p i.1⟩
      exact congrArg (fun e : Fin (q + 1) ↪o Fin (p + q + 1) ↦ (e j).val) hEmb
    rw [hFront, hBack]
  · intro I _ hne
    have hneg : ¬ (I.card = 0 + 1 ∧ (evenFaceSet I).card = p + 1) := by
      rintro ⟨hcard, hE⟩
      obtain ⟨w, rfl⟩ := Finset.card_eq_one.1 hcard
      rw [heven_sing, hcard_le] at hE
      have hw : w = vp := Fin.ext (by change w.1 = p; omega)
      exact hne (by rw [hw])
    simp only [hneg, ↓reduceDIte]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-! ### Section 5: Steenrod's Fundamental Coboundary Formula (`cobdry_cupKFun`) -/

section CoboundaryFormula

private lemma rankBefore_map_succAbove {N : ℕ} (I₀ : Finset (Fin (N + 1))) (v : Fin (N + 2))
    (u : Fin (N + 1)) :
    rankBefore (I₀.map v.succAboveEmb) (v.succAbove u) = rankBefore I₀ u := by
  unfold rankBefore
  have hEq : (I₀.map v.succAboveEmb).filter (· < v.succAbove u) =
      (I₀.filter (· < u)).map v.succAboveEmb := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hlt⟩
      exact ⟨a, ⟨ha, v.succAboveOrderEmb.lt_iff_lt.1 hlt⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hlt⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, v.succAboveOrderEmb.lt_iff_lt.2 hlt⟩
  rw [hEq, Finset.card_map]

private lemma evenFaceSet_map_succAbove {N : ℕ} (I₀ : Finset (Fin (N + 1))) (v : Fin (N + 2)) :
    (evenFaceSet I₀).map v.succAboveEmb = (evenFaceSet (I₀.map v.succAboveEmb)).erase v := by
  ext x
  simp only [Finset.mem_map, Finset.mem_erase, mem_evenFaceSet]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨Fin.succAbove_ne v u, ?_⟩
    rcases hu with huI | hEv
    · exact Or.inl ⟨u, huI, rfl⟩
    · exact Or.inr (by simp only [Fin.succAboveEmb_apply, rankBefore_map_succAbove]; exact hEv)
  · rintro ⟨hne, hx⟩
    obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hne
    refine ⟨u, ?_, rfl⟩
    rcases hx with ⟨a, ha, hEq⟩ | hEv
    · exact Or.inl (v.succAbove_right_injective hEq ▸ ha)
    · rw [rankBefore_map_succAbove] at hEv
      exact Or.inr hEv

private lemma oddFaceSet_map_succAbove {N : ℕ} (I₀ : Finset (Fin (N + 1))) (v : Fin (N + 2)) :
    (oddFaceSet I₀).map v.succAboveEmb = (oddFaceSet (I₀.map v.succAboveEmb)).erase v := by
  ext x
  simp only [Finset.mem_map, Finset.mem_erase, mem_oddFaceSet]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨Fin.succAbove_ne v u, ?_⟩
    rcases hu with huI | hOd
    · exact Or.inl ⟨u, huI, rfl⟩
    · exact Or.inr (by simp only [Fin.succAboveEmb_apply, rankBefore_map_succAbove]; exact hOd)
  · rintro ⟨hne, hx⟩
    obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hne
    refine ⟨u, ?_, rfl⟩
    rcases hx with ⟨a, ha, hEq⟩ | hOd
    · exact Or.inl (v.succAbove_right_injective hEq ▸ ha)
    · rw [rankBefore_map_succAbove] at hOd
      exact Or.inr hOd

/-- Parity matching bit for a pair `(E, O)` covering `Fin (N + 2)` at a vertex `x ∉ E ∩ O`. -/
private def isEvenMatch {N : ℕ} (E O : Finset (Fin (N + 2))) (x : Fin (N + 2)) : Bool :=
  decide (if Even (rankBefore (E ∩ O) x) then x ∈ E else x ∈ O)

private lemma rankBefore_insert_lt {N : ℕ} {B : Finset (Fin (N + 2))} {v x : Fin (N + 2)}
    (hx : x < v) :
    rankBefore (insert v B) x = rankBefore B x := by
  unfold rankBefore
  congr 1
  ext y
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hy, hlt⟩
    · exact (not_lt.2 (le_of_lt hx) hlt).elim
    · exact ⟨hy, hlt⟩
  · rintro ⟨hy, hlt⟩
    exact ⟨Or.inr hy, hlt⟩

private lemma rankBefore_insert_gt {N : ℕ} {B : Finset (Fin (N + 2))} {v x : Fin (N + 2)}
    (hvB : v ∉ B) (hx : v < x) :
    rankBefore (insert v B) x = rankBefore B x + 1 := by
  unfold rankBefore
  have hEq : (insert v B).filter (· < x) = insert v (B.filter (· < x)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hy, hlt⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hy, hlt⟩
    · rintro (rfl | ⟨hy, hlt⟩)
      · exact ⟨Or.inl rfl, hx⟩
      · exact ⟨Or.inr hy, hlt⟩
  rw [hEq, Finset.card_insert_of_notMem (by simp [hvB])]

private lemma insert_reproduces_pair_iff {N : ℕ} {E O : Finset (Fin (N + 2))}
    (hUnion : E ∪ O = Finset.univ) {v : Fin (N + 2)} (hvB : v ∉ E ∩ O) :
    let B := E ∩ O
    let I := insert v B
    ((evenFaceSet I).erase v = E ∧ oddFaceSet I = O ∨
     evenFaceSet I = E ∧ (oddFaceSet I).erase v = O) ↔
    ((∀ x ∈ (Finset.univ \ B), x < v → isEvenMatch E O x = true) ∧
     (∀ x ∈ (Finset.univ \ B), v < x → isEvenMatch E O x = false)) := by
  intro B I
  have hDisj : ∀ x ∉ B, (x ∈ E ↔ x ∉ O) := by
    intro x hx
    have hu : x ∈ E ∪ O := by rw [hUnion]; exact Finset.mem_univ x
    rw [Finset.mem_union] at hu
    exact ⟨fun hE hO ↦ hx (Finset.mem_inter.2 ⟨hE, hO⟩), hu.resolve_right⟩
  have hMatch_mem : ∀ x ∉ B,
      (isEvenMatch E O x = true ↔ (x ∈ E ↔ Even (rankBefore B x))) ∧
      (isEvenMatch E O x = false ↔ (x ∈ E ↔ Odd (rankBefore B x))) := by
    intro x hx
    have hd := hDisj x hx
    rcases Nat.even_or_odd (rankBefore B x) with hEv | hOd
    · have hNotOd : ¬ Odd (rankBefore B x) := Nat.not_odd_iff_even.2 hEv
      have h1 : isEvenMatch E O x = decide (x ∈ E) := by
        unfold isEvenMatch; change decide (if Even (rankBefore B x) then x ∈ E else x ∈ O) = _
        simp only [hEv, ↓reduceIte]
      rw [h1]
      simp only [decide_eq_true_eq, decide_eq_false_iff_not, hEv, hNotOd, iff_true, iff_false]
      exact ⟨trivial, trivial⟩
    · have hNotEv : ¬ Even (rankBefore B x) := Nat.not_even_iff_odd.2 hOd
      have h1 : isEvenMatch E O x = decide (x ∈ O) := by
        unfold isEvenMatch; change decide (if Even (rankBefore B x) then x ∈ E else x ∈ O) = _
        simp only [hNotEv, ↓reduceIte]
      rw [h1]
      simp only [decide_eq_true_eq, decide_eq_false_iff_not, hNotEv, hOd, iff_true, iff_false]
      exact ⟨by rw [hd]; exact not_not.symm, by rw [hd]⟩
  constructor
  · rintro (⟨hE, _⟩ | ⟨hE, _⟩)
    · refine ⟨fun x hx hlt ↦ ?_, fun x hx hgt ↦ ?_⟩
      · have hxB : x ∉ B := (Finset.mem_sdiff.1 hx).2
        have hxne : x ≠ v := ne_of_lt hlt
        rw [(hMatch_mem x hxB).1, ← hE, Finset.mem_erase, mem_evenFaceSet]
        have hr : rankBefore I x = rankBefore B x := rankBefore_insert_lt hlt
        simp only [I, Finset.mem_insert, hxne, hxB, ne_eq, not_false_eq_true, true_and, or_false,
          false_or]
        exact Iff.of_eq (congrArg Even hr)
      · have hxB : x ∉ B := (Finset.mem_sdiff.1 hx).2
        have hxne : x ≠ v := ne_of_gt hgt
        rw [(hMatch_mem x hxB).2, ← hE, Finset.mem_erase, mem_evenFaceSet]
        have hr : rankBefore I x = rankBefore B x + 1 := rankBefore_insert_gt hvB hgt
        simp only [I, Finset.mem_insert, hxne, hxB, ne_eq, not_false_eq_true, true_and, or_false,
          false_or]
        change Even (rankBefore I x) ↔ Odd (rankBefore B x)
        rw [hr, Nat.even_add_one, Nat.not_even_iff_odd]
    · refine ⟨fun x hx hlt ↦ ?_, fun x hx hgt ↦ ?_⟩
      · have hxB : x ∉ B := (Finset.mem_sdiff.1 hx).2
        have hxne : x ≠ v := ne_of_lt hlt
        rw [(hMatch_mem x hxB).1, ← hE, mem_evenFaceSet]
        have hr : rankBefore I x = rankBefore B x := rankBefore_insert_lt hlt
        simp only [I, Finset.mem_insert, hxne, hxB, or_false, false_or]
        exact Iff.of_eq (congrArg Even hr)
      · have hxB : x ∉ B := (Finset.mem_sdiff.1 hx).2
        have hxne : x ≠ v := ne_of_gt hgt
        rw [(hMatch_mem x hxB).2, ← hE, mem_evenFaceSet]
        have hr : rankBefore I x = rankBefore B x + 1 := rankBefore_insert_gt hvB hgt
        simp only [I, Finset.mem_insert, hxne, hxB, or_false, false_or]
        change Even (rankBefore I x) ↔ Odd (rankBefore B x)
        rw [hr, Nat.even_add_one, Nat.not_even_iff_odd]
  · rintro ⟨hlt_cond, hgt_cond⟩
    have hE_other : ∀ x ≠ v, x ∈ evenFaceSet I ↔ x ∈ E := by
      intro x hxne
      by_cases hxB : x ∈ B
      · have hxE : x ∈ E := (Finset.mem_inter.1 hxB).1
        simp [mem_evenFaceSet, I, hxB, hxE]
      · have hxS : x ∈ Finset.univ \ B := Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hxB⟩
        simp only [mem_evenFaceSet, I, Finset.mem_insert, hxne, hxB, or_false, false_or]
        rcases lt_or_gt_of_ne hxne with hlt | hgt
        · rw [rankBefore_insert_lt hlt]
          exact ((hMatch_mem x hxB).1.1 (hlt_cond x hxS hlt)).symm
        · rw [rankBefore_insert_gt hvB hgt, Nat.even_add_one, Nat.not_even_iff_odd]
          exact ((hMatch_mem x hxB).2.1 (hgt_cond x hxS hgt)).symm
    have hO_other : ∀ x ≠ v, x ∈ oddFaceSet I ↔ x ∈ O := by
      intro x hxne
      by_cases hxB : x ∈ B
      · have hxO : x ∈ O := (Finset.mem_inter.1 hxB).2
        simp [mem_oddFaceSet, I, hxB, hxO]
      · have hxI : x ∉ I := by simp [I, hxne, hxB]
        have hEO : x ∈ oddFaceSet I ↔ x ∉ evenFaceSet I := by
          simp only [mem_oddFaceSet, mem_evenFaceSet, hxI, false_or, Nat.not_even_iff_odd]
        rw [hEO, hE_other x hxne, hDisj x hxB, not_not]
    by_cases hvE : v ∈ E
    · right
      have hvO : v ∉ O := (hDisj v hvB).1 hvE
      refine ⟨?_, ?_⟩
      · ext x
        by_cases hx : x = v
        · subst hx; simp [I, hvE]
        · exact hE_other x hx
      · ext x
        by_cases hx : x = v
        · subst hx; simp [hvO]
        · rw [Finset.mem_erase]; simp only [hx, ne_eq, not_false_eq_true, true_and]
          exact hO_other x hx
    · left
      have hvO : v ∈ O := not_not.1 (mt (hDisj v hvB).2 hvE)
      refine ⟨?_, ?_⟩
      · ext x
        by_cases hx : x = v
        · subst hx; simp [hvE]
        · rw [Finset.mem_erase]; simp only [hx, ne_eq, not_false_eq_true, true_and]
          exact hE_other x hx
      · ext x
        by_cases hx : x = v
        · subst hx; simp [I, hvO]
        · exact hO_other x hx

/-- **Steenrod's Fundamental Coboundary Formula (unified form over `ZMod 2`)**. -/
theorem cobdry_cupKFun_unified {p q k N : ℕ} (hN : p + q = N + k) {n : SimplexCategory}
    (a : (⦋p⦌ ⟶ n) → ZMod 2) (b : (⦋q⦌ ⟶ n) → ZMod 2) (β : ⦋N + 1⦌ ⟶ n) :
    cobdry (cupKFun hN a b) β +
      cupKFun (p := p + 1) (q := q) (k := k) (N := N + 1) (by omega) (cobdry a) b β +
      cupKFun (p := p) (q := q + 1) (k := k) (N := N + 1) (by omega) a (cobdry b) β =
    ∑ EO : Finset (Fin (N + 2)) × Finset (Fin (N + 2)),
      if hEO : EO.1.card = p + 1 ∧ EO.2.card = q + 1 ∧ EO.1 ∪ EO.2 = Finset.univ then
        ((if ∀ x ∈ (Finset.univ \ (EO.1 ∩ EO.2)), isEvenMatch EO.1 EO.2 x = true
            then (1 : ZMod 2) else 0) +
         (if ∀ x ∈ (Finset.univ \ (EO.1 ∩ EO.2)), isEvenMatch EO.1 EO.2 x = false
            then (1 : ZMod 2) else 0)) *
          (a (faceOfFinset EO.1 hEO.1 ≫ β) * b (faceOfFinset EO.2 hEO.2.1 ≫ β))
      else 0 := by
  classical
  let termA : Finset (Fin (N + 2)) → Fin (N + 2) → ZMod 2 := fun I v ↦
    if h : (I.card = k + 1 ∧ (evenFaceSet I).card = p + 2) ∧ v ∈ evenFaceSet I then
      a (faceOfFinset ((evenFaceSet I).erase v)
          (by rw [Finset.card_erase_of_mem h.2, h.1.2]; omega) ≫ β) *
        b (faceOfFinset (oddFaceSet I)
          (card_oddFaceSet_of_card_evenFaceSet (p := p + 1) (q := q) (k := k) (N := N + 1)
            (by omega) h.1.1 h.1.2) ≫ β)
    else 0
  let termB : Finset (Fin (N + 2)) → Fin (N + 2) → ZMod 2 := fun I v ↦
    if h : (I.card = k + 1 ∧ (evenFaceSet I).card = p + 1) ∧ v ∈ oddFaceSet I then
      have hO := card_oddFaceSet_of_card_evenFaceSet (p := p) (q := q + 1) (k := k) (N := N + 1)
        (by omega) h.1.1 h.1.2
      a (faceOfFinset (evenFaceSet I) h.1.2 ≫ β) *
        b (faceOfFinset ((oddFaceSet I).erase v)
          (by rw [Finset.card_erase_of_mem h.2, hO]; omega) ≫ β)
    else 0
  have hExpandA :
      cupKFun (p := p + 1) (q := q) (k := k) (N := N + 1) (by omega) (cobdry a) b β =
        ∑ I : Finset (Fin (N + 2)), ∑ v : Fin (N + 2), termA I v := by
    unfold cupKFun
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    by_cases hI : I.card = k + 1 ∧ (evenFaceSet I).card = p + 2
    · rw [dite_pos hI, sum_δ_comp_faceOfFinset (evenFaceSet I) hI.2 β a, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv : v ∈ evenFaceSet I
      · simp only [termA, hI, hv, and_self, ↓reduceDIte]
      · simp only [termA, hv, and_false, ↓reduceDIte, zero_mul]
    · rw [dite_neg hI]
      exact (Finset.sum_eq_zero fun v _ ↦ by simp only [termA, hI, false_and, ↓reduceDIte]).symm
  have hExpandB :
      cupKFun (p := p) (q := q + 1) (k := k) (N := N + 1) (by omega) a (cobdry b) β =
        ∑ I : Finset (Fin (N + 2)), ∑ v : Fin (N + 2), termB I v := by
    unfold cupKFun
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    by_cases hI : I.card = k + 1 ∧ (evenFaceSet I).card = p + 1
    · have hO := card_oddFaceSet_of_card_evenFaceSet (p := p) (q := q + 1) (k := k) (N := N + 1)
        (by omega) hI.1 hI.2
      rw [dite_pos hI, sum_δ_comp_faceOfFinset (oddFaceSet I) hO β b, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv : v ∈ oddFaceSet I
      · simp only [termB, hI, hv, and_self, ↓reduceDIte]
      · simp only [termB, hv, and_false, ↓reduceDIte, mul_zero]
    · rw [dite_neg hI]
      exact (Finset.sum_eq_zero fun v _ ↦ by simp only [termB, hI, false_and, ↓reduceDIte]).symm
  have hCobdry :
      cobdry (cupKFun hN a b) β =
        ∑ I : Finset (Fin (N + 2)), ∑ v : Fin (N + 2),
          if v ∉ I then termA I v + termB I v else 0 := by
    rw [cobdry_zmod2_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    let push : Finset (Fin (N + 1)) → Finset (Fin (N + 2)) := fun I₀ ↦ I₀.map v.succAboveEmb
    have hPush_inj : Function.Injective push := fun I₁ I₂ h ↦ by
      ext u
      have := Finset.ext_iff.1 h (v.succAbove u)
      simpa [push, Finset.mem_map] using this
    have hRHS :
        (∑ I : Finset (Fin (N + 2)), if v ∉ I then termA I v + termB I v else 0) =
        ∑ I₀ : Finset (Fin (N + 1)), (termA (push I₀) v + termB (push I₀) v) := by
      rw [← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun I₀ _ ↦ push I₀)
        (fun I₀ _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          simp only [push, Finset.mem_map, not_exists, not_and]
          intro u _ h; exact Fin.succAbove_ne v u h⟩)
        (fun _ _ _ _ h ↦ hPush_inj h)
        (fun I hI ↦ by
          have hvI : v ∉ I := (Finset.mem_filter.1 hI).2
          let I₀ : Finset (Fin (N + 1)) := Finset.univ.filter fun u ↦ v.succAbove u ∈ I
          refine ⟨I₀, Finset.mem_univ _, ?_⟩
          ext x
          simp only [push, I₀, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨u, hu, rfl⟩; exact hu
          · intro hx
            have hxv : x ≠ v := fun heq ↦ hvI (heq ▸ hx)
            obtain ⟨u, hu⟩ := Fin.exists_succAbove_eq hxv
            exact ⟨u, hu ▸ hx, hu⟩)
        (fun _ _ ↦ rfl)
    rw [hRHS]
    unfold cupKFun
    refine Finset.sum_congr rfl fun I₀ _ ↦ ?_
    have hvI : v ∉ push I₀ := by
      simp only [push, Finset.mem_map, not_exists, not_and]
      intro u _ h; exact Fin.succAbove_ne v u h
    have hEmap := evenFaceSet_map_succAbove I₀ v
    have hOmap := oddFaceSet_map_succAbove I₀ v
    by_cases hI₀ : I₀.card = k + 1 ∧ (evenFaceSet I₀).card = p + 1
    · rw [dite_pos hI₀]
      have hCardI : (push I₀).card = k + 1 := by rw [Finset.card_map, hI₀.1]
      rcases Nat.even_or_odd (rankBefore (push I₀) v) with hEv | hOd
      · have hvE : v ∈ evenFaceSet (push I₀) := mem_evenFaceSet.2 (Or.inr hEv)
        have hvO : v ∉ oddFaceSet (push I₀) := by
          simp only [mem_oddFaceSet, hvI, false_or, Nat.not_odd_iff_even]; exact hEv
        have hEcard : (evenFaceSet (push I₀)).card = p + 2 := by
          have h1 := congrArg Finset.card hEmap
          rw [Finset.card_map, Finset.card_erase_of_mem hvE, hI₀.2] at h1
          have hpos : 0 < (evenFaceSet (push I₀)).card := Finset.card_pos.2 ⟨v, hvE⟩
          omega
        have hB0 : termB (push I₀) v = 0 := by simp only [termB, hvO, and_false, ↓reduceDIte]
        rw [hB0, add_zero]
        simp only [termA, hCardI, hEcard, hvE, and_self, ↓reduceDIte]
        congr 1
        · rw [← Category.assoc, faceOfFinset_comp_δ]
          congr 2; exact faceOfFinset_eq_of_eq _ _ hEmap
        · rw [← Category.assoc, faceOfFinset_comp_δ]
          congr 2; exact faceOfFinset_eq_of_eq _ _ (hOmap.trans (Finset.erase_eq_of_notMem hvO))
      · have hvO : v ∈ oddFaceSet (push I₀) := mem_oddFaceSet.2 (Or.inr hOd)
        have hvE : v ∉ evenFaceSet (push I₀) := by
          simp only [mem_evenFaceSet, hvI, false_or, Nat.not_even_iff_odd]; exact hOd
        have hEcard : (evenFaceSet (push I₀)).card = p + 1 := by
          have h1 := congrArg Finset.card hEmap
          rw [Finset.card_map, Finset.erase_eq_of_notMem hvE, hI₀.2] at h1
          exact h1.symm
        have hA0 : termA (push I₀) v = 0 := by simp only [termA, hvE, and_false, ↓reduceDIte]
        rw [hA0, zero_add]
        simp only [termB, hCardI, hEcard, hvO, and_self, ↓reduceDIte]
        congr 1
        · rw [← Category.assoc, faceOfFinset_comp_δ]
          congr 2; exact faceOfFinset_eq_of_eq _ _ (hEmap.trans (Finset.erase_eq_of_notMem hvE))
        · rw [← Category.assoc, faceOfFinset_comp_δ]
          congr 2; exact faceOfFinset_eq_of_eq _ _ hOmap
    · rw [dite_neg hI₀]
      have hA0 : termA (push I₀) v = 0 := by
        by_cases h : ((push I₀).card = k + 1 ∧ (evenFaceSet (push I₀)).card = p + 2) ∧
            v ∈ evenFaceSet (push I₀)
        · exfalso; apply hI₀
          have h1 := congrArg Finset.card hEmap
          rw [Finset.card_map, Finset.card_erase_of_mem h.2, h.1.2] at h1
          exact ⟨by have := h.1.1; rw [Finset.card_map] at this; exact this, by omega⟩
        · simp only [termA, h, ↓reduceDIte]
      have hB0 : termB (push I₀) v = 0 := by
        by_cases h : ((push I₀).card = k + 1 ∧ (evenFaceSet (push I₀)).card = p + 1) ∧
            v ∈ oddFaceSet (push I₀)
        · exfalso; apply hI₀
          have hvE : v ∉ evenFaceSet (push I₀) := fun hvE' ↦
            hvI (evenFaceSet_inter_oddFaceSet (push I₀) ▸ Finset.mem_inter.2 ⟨hvE', h.2⟩)
          have h1 := congrArg Finset.card hEmap
          rw [Finset.card_map, Finset.erase_eq_of_notMem hvE, h.1.2] at h1
          exact ⟨by have := h.1.1; rw [Finset.card_map] at this; exact this, by omega⟩
        · simp only [termB, h, ↓reduceDIte]
      rw [hA0, hB0, add_zero]
  have hLHS :
      cobdry (cupKFun hN a b) β +
        cupKFun (p := p + 1) (q := q) (k := k) (N := N + 1) (by omega) (cobdry a) b β +
        cupKFun (p := p) (q := q + 1) (k := k) (N := N + 1) (by omega) a (cobdry b) β =
      ∑ I : Finset (Fin (N + 2)), ∑ v : Fin (N + 2),
        if v ∈ I then termA I v + termB I v else 0 := by
    rw [hCobdry, hExpandA, hExpandB, add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : v ∈ I
    · simp only [hv, not_true_eq_false, ↓reduceIte, zero_add]
    · simp only [hv, not_false_eq_true, ↓reduceIte, zmod2_add_self]
  rw [hLHS]
  let pairA : Finset (Fin (N + 2)) → Fin (N + 2) →
      Finset (Fin (N + 2)) × Finset (Fin (N + 2)) :=
    fun I v ↦ ((evenFaceSet I).erase v, oddFaceSet I)
  let pairB : Finset (Fin (N + 2)) → Fin (N + 2) →
      Finset (Fin (N + 2)) × Finset (Fin (N + 2)) :=
    fun I v ↦ (evenFaceSet I, (oddFaceSet I).erase v)
  have hFiber :
      (∑ I : Finset (Fin (N + 2)), ∑ v : Fin (N + 2),
        if v ∈ I then termA I v + termB I v else 0) =
      ∑ EO : Finset (Fin (N + 2)) × Finset (Fin (N + 2)),
        ∑ I : Finset (Fin (N + 2)), ∑ v : Fin (N + 2),
          if v ∈ I then
            (if pairA I v = EO then termA I v else 0) +
            (if pairB I v = EO then termB I v else 0)
          else 0 := by
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : v ∈ I
    · simp only [hv, ↓reduceIte, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single (pairA I v)]
        · simp
        · intro EO _ hne; simp [Ne.symm hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [Finset.sum_eq_single (pairB I v)]
        · simp
        · intro EO _ hne; simp [Ne.symm hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
    · simp [hv]
  rw [hFiber]
  refine Finset.sum_congr rfl fun EO _ ↦ ?_
  rcases EO with ⟨E, O⟩
  by_cases hEO : E.card = p + 1 ∧ O.card = q + 1 ∧ E ∪ O = Finset.univ
  · rw [dite_pos hEO]
    have hEcard : E.card = p + 1 := hEO.1
    have hOcard : O.card = q + 1 := hEO.2.1
    have hUnion : E ∪ O = Finset.univ := hEO.2.2
    have hBcard : (E ∩ O).card = k := by
      have h1 := Finset.card_union_add_card_inter E O
      rw [hUnion, Finset.card_univ, Fintype.card_fin, hEcard, hOcard] at h1
      omega
    let cutSet : Finset (Fin (N + 2)) :=
      (Finset.univ \ (E ∩ O)).filter fun v ↦
        (∀ x ∈ Finset.univ \ (E ∩ O), x < v → isEvenMatch E O x = true) ∧
        (∀ x ∈ Finset.univ \ (E ∩ O), v < x → isEvenMatch E O x = false)
    have hCut :
        (∑ I : Finset (Fin (N + 2)), ∑ v : Fin (N + 2),
          if v ∈ I then
            (if pairA I v = (E, O) then termA I v else 0) +
            (if pairB I v = (E, O) then termB I v else 0)
          else 0) =
        cutSet.card • (a (faceOfFinset E hEcard ≫ β) * b (faceOfFinset O hOcard ≫ β)) := by
      rw [← Finset.sum_const, Finset.sum_comm, ← Finset.sum_subset (Finset.subset_univ cutSet)]
      · refine Finset.sum_congr rfl fun v hvCut ↦ ?_
        have hvF := Finset.mem_filter.1 hvCut
        have hvB : v ∉ E ∩ O := (Finset.mem_sdiff.1 hvF.1).2
        let Iv : Finset (Fin (N + 2)) := insert v (E ∩ O)
        have hIvCard : Iv.card = k + 1 := by
          rw [Finset.card_insert_of_notMem hvB, hBcard]
        have hReprod := (insert_reproduces_pair_iff hUnion hvB).2 hvF.2
        rw [Finset.sum_eq_single Iv]
        · have hvIv : v ∈ Iv := Finset.mem_insert_self v _
          simp only [hvIv, ↓reduceIte]
          rcases hReprod with ⟨hEr, hOr⟩ | ⟨hEr, hOr⟩
          · have hvNotE : v ∉ E := by rw [← hEr]; exact Finset.notMem_erase v _
            have hNEB : pairB Iv v ≠ (E, O) := fun h ↦ by
              have h1 : evenFaceSet Iv = E := congrArg Prod.fst h
              exact hvNotE (h1 ▸ subset_evenFaceSet Iv hvIv)
            have hEcardIv : (evenFaceSet Iv).card = p + 2 := by
              have h1 := congrArg Finset.card hEr
              rw [Finset.card_erase_of_mem (subset_evenFaceSet Iv hvIv)] at h1
              have hpos : 0 < (evenFaceSet Iv).card := Finset.card_pos.2 ⟨v, subset_evenFaceSet Iv hvIv⟩
              omega
            have hPA : pairA Iv v = (E, O) := Prod.ext hEr hOr
            simp only [hPA, hNEB, ↓reduceIte, add_zero, termA, hIvCard, hEcardIv,
              subset_evenFaceSet Iv hvIv, and_self, ↓reduceDIte]
            congr 1
            · congr 2; exact faceOfFinset_eq_of_eq _ _ hEr
            · congr 2; exact faceOfFinset_eq_of_eq _ _ hOr
          · have hvNotO : v ∉ O := by rw [← hOr]; exact Finset.notMem_erase v _
            have hNEA : pairA Iv v ≠ (E, O) := fun h ↦ by
              have h1 : oddFaceSet Iv = O := congrArg Prod.snd h
              exact hvNotO (h1 ▸ subset_oddFaceSet Iv hvIv)
            have hEcardIv : (evenFaceSet Iv).card = p + 1 := by rw [hEr, hEcard]
            have hPB : pairB Iv v = (E, O) := Prod.ext hEr hOr
            simp only [hNEA, hPB, ↓reduceIte, zero_add, termB, hIvCard, hEcardIv,
              subset_oddFaceSet Iv hvIv, and_self, ↓reduceDIte]
            congr 1
            · congr 2; exact faceOfFinset_eq_of_eq _ _ hEr
            · congr 2; exact faceOfFinset_eq_of_eq _ _ hOr
        · intro I _ hIne
          by_cases hvI : v ∈ I
          · simp only [hvI, ↓reduceIte]
            have hPA : pairA I v ≠ (E, O) := fun h ↦ by
              apply hIne
              have hEr : (evenFaceSet I).erase v = E := congrArg Prod.fst h
              have hOr : oddFaceSet I = O := congrArg Prod.snd h
              have h1 : E ∩ O = I.erase v := by
                rw [← hEr, ← hOr]
                ext x
                simp only [Finset.mem_inter, Finset.mem_erase]
                exact ⟨fun ⟨⟨hx, hE⟩, hO⟩ ↦ ⟨hx, evenFaceSet_inter_oddFaceSet I ▸
                  Finset.mem_inter.2 ⟨hE, hO⟩⟩,
                  fun ⟨hx, hxI⟩ ↦ ⟨⟨hx, subset_evenFaceSet I hxI⟩, subset_oddFaceSet I hxI⟩⟩
              dsimp only [Iv]; rw [h1, Finset.insert_erase hvI]
            have hPB : pairB I v ≠ (E, O) := fun h ↦ by
              apply hIne
              have hEr : evenFaceSet I = E := congrArg Prod.fst h
              have hOr : (oddFaceSet I).erase v = O := congrArg Prod.snd h
              have h1 : E ∩ O = I.erase v := by
                rw [← hEr, ← hOr]
                ext x
                simp only [Finset.mem_inter, Finset.mem_erase]
                exact ⟨fun ⟨hE, hx, hO⟩ ↦ ⟨hx, evenFaceSet_inter_oddFaceSet I ▸
                  Finset.mem_inter.2 ⟨hE, hO⟩⟩,
                  fun ⟨hx, hxI⟩ ↦ ⟨subset_evenFaceSet I hxI, hx, subset_oddFaceSet I hxI⟩⟩
              dsimp only [Iv]; rw [h1, Finset.insert_erase hvI]
            simp [hPA, hPB]
          · simp [hvI]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro v _ hvNotCut
        refine Finset.sum_eq_zero fun I _ ↦ ?_
        by_cases hvI : v ∈ I
        · simp only [hvI, ↓reduceIte]
          have hPA : pairA I v ≠ (E, O) := fun h ↦ by
            have hEr : (evenFaceSet I).erase v = E := congrArg Prod.fst h
            have hOr : oddFaceSet I = O := congrArg Prod.snd h
            have hvB : v ∉ E ∩ O := fun h' ↦ Finset.notMem_erase v _ (hEr.symm ▸ (Finset.mem_inter.1 h').1)
            have hIeq : I = insert v (E ∩ O) := by
              ext x
              simp only [Finset.mem_insert, Finset.mem_inter, ← hEr, ← hOr, Finset.mem_erase]
              by_cases hx : x = v
              · subst hx; simp [hvI]
              · simp only [hx, ne_eq, not_false_eq_true, true_and, false_or, ← Finset.mem_inter,
                  evenFaceSet_inter_oddFaceSet]
            rw [hIeq] at hEr hOr
            have hCond := (insert_reproduces_pair_iff hUnion hvB).1 (Or.inl ⟨hEr, hOr⟩)
            exact hvNotCut (Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ v, hvB⟩, hCond⟩)
          have hPB : pairB I v ≠ (E, O) := fun h ↦ by
            have hEr : evenFaceSet I = E := congrArg Prod.fst h
            have hOr : (oddFaceSet I).erase v = O := congrArg Prod.snd h
            have hvB : v ∉ E ∩ O := fun h' ↦ Finset.notMem_erase v _ (hOr.symm ▸ (Finset.mem_inter.1 h').2)
            have hIeq : I = insert v (E ∩ O) := by
              ext x
              simp only [Finset.mem_insert, Finset.mem_inter, ← hEr, ← hOr, Finset.mem_erase]
              by_cases hx : x = v
              · subst hx; simp [hvI]
              · simp only [hx, ne_eq, not_false_eq_true, true_and, false_or, ← Finset.mem_inter,
                  evenFaceSet_inter_oddFaceSet]
            rw [hIeq] at hEr hOr
            have hCond := (insert_reproduces_pair_iff hUnion hvB).1 (Or.inr ⟨hEr, hOr⟩)
            exact hvNotCut (Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ v, hvB⟩, hCond⟩)
          simp [hPA, hPB]
        · simp [hvI]
    rw [hCut, nsmul_eq_mul]
    have hCard := card_cut_positions_zmod2 (Finset.univ \ (E ∩ O)) (isEvenMatch E O)
    convert congrArg (· * (a (faceOfFinset E hEcard ≫ β) * b (faceOfFinset O hOcard ≫ β))) hCard
  · rw [dite_neg hEO]
    refine Finset.sum_eq_zero fun I _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases hvI : v ∈ I
    · simp only [hvI, ↓reduceIte]
      have hA0 : (if pairA I v = (E, O) then termA I v else 0) = 0 := by
        split_ifs with hPA
        · by_cases hA : (I.card = k + 1 ∧ (evenFaceSet I).card = p + 2) ∧ v ∈ evenFaceSet I
          · exfalso; apply hEO
            have hEr : (evenFaceSet I).erase v = E := congrArg Prod.fst hPA
            have hOr : oddFaceSet I = O := congrArg Prod.snd hPA
            have hO_eq : O.card = q + 1 := by
              rw [← hOr]
              exact card_oddFaceSet_of_card_evenFaceSet (p := p + 1) (q := q) (k := k)
                (N := N + 1) (by omega) hA.1.1 hA.1.2
            refine ⟨by rw [← hEr, Finset.card_erase_of_mem hA.2, hA.1.2]; omega, hO_eq, ?_⟩
            rw [← hEr, ← hOr]; ext x
            simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, iff_true]
            by_cases hx : x = v
            · exact Or.inr (hx ▸ subset_oddFaceSet I hvI)
            · have hu := Finset.ext_iff.1 (evenFaceSet_union_oddFaceSet I) x
              simp only [Finset.mem_union, Finset.mem_univ, iff_true] at hu
              rcases hu with h1 | h2
              · exact Or.inl ⟨hx, h1⟩
              · exact Or.inr h2
          · simp only [termA, hA, ↓reduceDIte]
        · rfl
      have hB0 : (if pairB I v = (E, O) then termB I v else 0) = 0 := by
        split_ifs with hPB
        · by_cases hB : (I.card = k + 1 ∧ (evenFaceSet I).card = p + 1) ∧ v ∈ oddFaceSet I
          · exfalso; apply hEO
            have hEr : evenFaceSet I = E := congrArg Prod.fst hPB
            have hOr : (oddFaceSet I).erase v = O := congrArg Prod.snd hPB
            have hO := card_oddFaceSet_of_card_evenFaceSet (p := p) (q := q + 1) (k := k)
              (N := N + 1) (by omega) hB.1.1 hB.1.2
            refine ⟨hEr ▸ hB.1.2, by rw [← hOr, Finset.card_erase_of_mem hB.2, hO]; omega, ?_⟩
            rw [← hEr, ← hOr]; ext x
            simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, iff_true]
            by_cases hx : x = v
            · exact Or.inl (hx ▸ subset_evenFaceSet I hvI)
            · have hu := Finset.ext_iff.1 (evenFaceSet_union_oddFaceSet I) x
              simp only [Finset.mem_union, Finset.mem_univ, iff_true] at hu
              rcases hu with h1 | h2
              · exact Or.inl h1
              · exact Or.inr ⟨hx, h2⟩
          · simp only [termB, hB, ↓reduceDIte]
        · rfl
      rw [hA0, hB0, add_zero]
    · simp [hvI]

/-- **Leibniz Rule (`k = 0`)**: `δ(a ⌣₀ b) = (δ a) ⌣₀ b + a ⌣₀ (δ b)` over `ZMod 2`. -/
theorem cobdry_cupKFun_zero {p q : ℕ} {n : SimplexCategory}
    (a : (⦋p⦌ ⟶ n) → ZMod 2) (b : (⦋q⦌ ⟶ n) → ZMod 2) :
    cobdry (cupKFun (p := p) (q := q) (k := 0) (N := p + q) rfl a b) =
      cupKFun (p := p + 1) (q := q) (k := 0) (N := p + q + 1) (by omega) (cobdry a) b +
      cupKFun (p := p) (q := q + 1) (k := 0) (N := p + q + 1) (by omega) a (cobdry b) := by
  funext β
  have h := cobdry_cupKFun_unified (p := p) (q := q) (k := 0) (N := p + q) rfl a b β
  have hZero :
      (∑ EO : Finset (Fin (p + q + 2)) × Finset (Fin (p + q + 2)),
        if hEO : EO.1.card = p + 1 ∧ EO.2.card = q + 1 ∧ EO.1 ∪ EO.2 = Finset.univ then
          ((if ∀ x ∈ (Finset.univ \ (EO.1 ∩ EO.2)), isEvenMatch EO.1 EO.2 x = true
              then (1 : ZMod 2) else 0) +
           (if ∀ x ∈ (Finset.univ \ (EO.1 ∩ EO.2)), isEvenMatch EO.1 EO.2 x = false
              then (1 : ZMod 2) else 0)) *
            (a (faceOfFinset EO.1 hEO.1 ≫ β) * b (faceOfFinset EO.2 hEO.2.1 ≫ β))
        else 0) = 0 := by
    refine Finset.sum_eq_zero fun EO _ ↦ ?_
    rcases EO with ⟨E, O⟩
    by_cases hEO : E.card = p + 1 ∧ O.card = q + 1 ∧ E ∪ O = Finset.univ
    · rw [dite_pos hEO]
      have hBempty : E ∩ O = ∅ := by
        have h1 := Finset.card_union_add_card_inter E O
        rw [hEO.2.2, Finset.card_univ, Fintype.card_fin, hEO.1, hEO.2.1] at h1
        exact Finset.card_eq_zero.1 (by omega)
      have hNotT : ¬ ∀ x ∈ (Finset.univ \ (E ∩ O)), isEvenMatch E O x = true := by
        intro hT
        obtain ⟨x, hxO⟩ := Finset.card_pos.1 (show 0 < O.card by omega)
        have hxNotB : x ∉ E ∩ O := by rw [hBempty]; exact Finset.notMem_empty x
        have hxNotE : x ∉ E := fun hxE ↦ hxNotB (Finset.mem_inter.2 ⟨hxE, hxO⟩)
        have hx := hT x (Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hxNotB⟩)
        simp only [isEvenMatch, hBempty, rankBefore, Finset.filter_empty, Finset.card_empty,
          Even.zero, ↓reduceIte, decide_eq_true_eq] at hx
        exact hxNotE hx
      have hNotF : ¬ ∀ x ∈ (Finset.univ \ (E ∩ O)), isEvenMatch E O x = false := by
        intro hF
        obtain ⟨x, hxE⟩ := Finset.card_pos.1 (show 0 < E.card by omega)
        have hxNotB : x ∉ E ∩ O := by rw [hBempty]; exact Finset.notMem_empty x
        have hx := hF x (Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hxNotB⟩)
        simp only [isEvenMatch, hBempty, rankBefore, Finset.filter_empty, Finset.card_empty,
          Even.zero, ↓reduceIte, decide_eq_false_iff_not] at hx
        exact hx hxE
      rw [ite_neg hNotT, ite_neg hNotF, add_zero, zero_mul]
    · rw [dite_neg hEO]
  rw [hZero] at h
  exact zmod2_add_eq_zero_iff _ _ _ h

/-- **Steenrod's Fundamental Coboundary Formula (`k = k' + 1`, Steenrod 1947, Thm 5.1)**:
`δ(a ⌣_{k'+1} b) = (δ a) ⌣_{k'+1} b + a ⌣_{k'+1} (δ b) + a ⌣_{k'} b + b ⌣_{k'} a` over `ZMod 2`. -/
theorem cobdry_cupKFun_succ {p q k N : ℕ} (hN : p + q = N + (k + 1)) {n : SimplexCategory}
    (a : (⦋p⦌ ⟶ n) → ZMod 2) (b : (⦋q⦌ ⟶ n) → ZMod 2) :
    cobdry (cupKFun hN a b) =
      cupKFun (p := p + 1) (q := q) (k := k + 1) (N := N + 1) (by omega) (cobdry a) b +
      cupKFun (p := p) (q := q + 1) (k := k + 1) (N := N + 1) (by omega) a (cobdry b) +
      cupKFun (p := p) (q := q) (k := k) (N := N + 1) (by omega) a b +
      cupKFun (p := q) (q := p) (k := k) (N := N + 1) (by omega) b a := by
  classical
  funext β
  have h := cobdry_cupKFun_unified hN a b β
  have hSplit :
      (∑ EO : Finset (Fin (N + 2)) × Finset (Fin (N + 2)),
        if hEO : EO.1.card = p + 1 ∧ EO.2.card = q + 1 ∧ EO.1 ∪ EO.2 = Finset.univ then
          ((if ∀ x ∈ (Finset.univ \ (EO.1 ∩ EO.2)), isEvenMatch EO.1 EO.2 x = true
              then (1 : ZMod 2) else 0) +
           (if ∀ x ∈ (Finset.univ \ (EO.1 ∩ EO.2)), isEvenMatch EO.1 EO.2 x = false
              then (1 : ZMod 2) else 0)) *
            (a (faceOfFinset EO.1 hEO.1 ≫ β) * b (faceOfFinset EO.2 hEO.2.1 ≫ β))
        else 0) =
      cupKFun (p := p) (q := q) (k := k) (N := N + 1) (by omega) a b β +
      cupKFun (p := q) (q := p) (k := k) (N := N + 1) (by omega) b a β := by
    have hDist :
        (∑ EO : Finset (Fin (N + 2)) × Finset (Fin (N + 2)),
          if hEO : EO.1.card = p + 1 ∧ EO.2.card = q + 1 ∧ EO.1 ∪ EO.2 = Finset.univ then
            ((if ∀ x ∈ (Finset.univ \ (EO.1 ∩ EO.2)), isEvenMatch EO.1 EO.2 x = true
                then (1 : ZMod 2) else 0) +
             (if ∀ x ∈ (Finset.univ \ (EO.1 ∩ EO.2)), isEvenMatch EO.1 EO.2 x = false
                then (1 : ZMod 2) else 0)) *
              (a (faceOfFinset EO.1 hEO.1 ≫ β) * b (faceOfFinset EO.2 hEO.2.1 ≫ β))
          else 0) =
        (∑ EO : Finset (Fin (N + 2)) × Finset (Fin (N + 2)),
          if hEO : (EO.1.card = p + 1 ∧ EO.2.card = q + 1 ∧ EO.1 ∪ EO.2 = Finset.univ) ∧
              (∀ x ∈ (Finset.univ \ (EO.1 ∩ EO.2)), isEvenMatch EO.1 EO.2 x = true) then
            a (faceOfFinset EO.1 hEO.1.1 ≫ β) * b (faceOfFinset EO.2 hEO.1.2.1 ≫ β)
          else 0) +
        (∑ EO : Finset (Fin (N + 2)) × Finset (Fin (N + 2)),
          if hEO : (EO.1.card = p + 1 ∧ EO.2.card = q + 1 ∧ EO.1 ∪ EO.2 = Finset.univ) ∧
              (∀ x ∈ (Finset.univ \ (EO.1 ∩ EO.2)), isEvenMatch EO.1 EO.2 x = false) then
            a (faceOfFinset EO.1 hEO.1.1 ≫ β) * b (faceOfFinset EO.2 hEO.1.2.1 ≫ β)
          else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun EO _ ↦ ?_
      by_cases h1 : EO.1.card = p + 1 ∧ EO.2.card = q + 1 ∧ EO.1 ∪ EO.2 = Finset.univ
      · rw [dite_pos h1]
        by_cases hT : ∀ x ∈ (Finset.univ \ (EO.1 ∩ EO.2)), isEvenMatch EO.1 EO.2 x = true <;>
        by_cases hF : ∀ x ∈ (Finset.univ \ (EO.1 ∩ EO.2)), isEvenMatch EO.1 EO.2 x = false
        · rw [ite_pos hT, ite_pos hF, dite_pos ⟨h1, hT⟩, dite_pos ⟨h1, hF⟩, add_mul, one_mul]
        · rw [ite_pos hT, ite_neg hF, dite_pos ⟨h1, hT⟩, dite_neg (fun h ↦ hF h.2), add_zero,
            one_mul, add_zero]
        · rw [ite_neg hT, ite_pos hF, dite_neg (fun h ↦ hT h.2), dite_pos ⟨h1, hF⟩, zero_add,
            one_mul, zero_add]
        · rw [ite_neg hT, ite_neg hF, dite_neg (fun h ↦ hT h.2), dite_neg (fun h ↦ hF h.2),
            add_zero, zero_mul]
      · rw [dite_neg h1, dite_neg (fun h ↦ h1 h.1), dite_neg (fun h ↦ h1 h.1), add_zero]
    rw [hDist]
    congr 1
    · -- First sum = `cupKFun k a b β` via `B ↦ (evenFaceSet B, oddFaceSet B)`.
      unfold cupKFun
      let S_eo := Finset.univ.filter (fun EO : Finset (Fin (N + 2)) × Finset (Fin (N + 2)) ↦
          (EO.1.card = p + 1 ∧ EO.2.card = q + 1 ∧ EO.1 ∪ EO.2 = Finset.univ) ∧
          (∀ x ∈ (Finset.univ \ (EO.1 ∩ EO.2)), isEvenMatch EO.1 EO.2 x = true))
      let S_I := Finset.univ.filter (fun I : Finset (Fin (N + 2)) ↦
          I.card = k + 1 ∧ (evenFaceSet I).card = p + 1)
      rw [← Finset.sum_subset (Finset.subset_univ S_eo) (fun EO _ hNot ↦ by
            have h' : ¬ ((EO.1.card = p + 1 ∧ EO.2.card = q + 1 ∧ EO.1 ∪ EO.2 = Finset.univ) ∧
              ∀ x ∈ Finset.univ \ (EO.1 ∩ EO.2), isEvenMatch EO.1 EO.2 x = true) := by
              simpa [S_eo] using hNot
            simp only [h', ↓reduceDIte]),
          ← Finset.sum_subset (Finset.subset_univ S_I) (fun I _ hNot ↦ by
            have h' : ¬ (I.card = k + 1 ∧ (evenFaceSet I).card = p + 1) := by
              simpa [S_I] using hNot
            simp only [h', ↓reduceDIte])]
      symm
      refine Finset.sum_bij (fun I _ ↦ (evenFaceSet I, oddFaceSet I))
        (fun I hI ↦ by
          have hIf := (Finset.mem_filter.1 hI).2
          have hO := card_oddFaceSet_of_card_evenFaceSet (p := p) (q := q) (k := k) (N := N + 1)
            (by omega) hIf.1 hIf.2
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨hIf.2, hO, evenFaceSet_union_oddFaceSet I⟩,
            fun x hx ↦ ?_⟩
          rw [evenFaceSet_inter_oddFaceSet] at hx
          unfold isEvenMatch; rw [evenFaceSet_inter_oddFaceSet]
          rcases Nat.even_or_odd (rankBefore I x) with hEv | hOd
          · simp [hEv, mem_evenFaceSet]
          · simp [Nat.not_even_iff_odd.2 hOd, mem_oddFaceSet, hOd])
        (fun I₁ _ I₂ _ hEq ↦ by
          have h1 := congrArg (fun z ↦ z.1 ∩ z.2) hEq
          dsimp only at h1
          rwa [evenFaceSet_inter_oddFaceSet, evenFaceSet_inter_oddFaceSet] at h1)
        (fun EO hEO ↦ by
          rcases EO with ⟨E, O⟩
          have ⟨hC, hT⟩ := (Finset.mem_filter.1 hEO).2
          let B := E ∩ O
          have hBcard : B.card = k + 1 := by
            change (E ∩ O).card = k + 1
            have h1 := Finset.card_union_add_card_inter E O
            rw [hC.2.2, Finset.card_univ, Fintype.card_fin, hC.1, hC.2.1] at h1; omega
          have hEeq : evenFaceSet B = E := by
            ext x
            by_cases hxB : x ∈ B
            · simp [mem_evenFaceSet, hxB, (Finset.mem_inter.1 hxB).1]
            · have hx := hT x (Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hxB⟩)
              unfold isEvenMatch at hx
              rcases Nat.even_or_odd (rankBefore B x) with hEv | hOd
              · simp only [B, hEv, ↓reduceIte, decide_eq_true_eq] at hx
                simp [mem_evenFaceSet, hEv, hx]
              · have hNotEv := Nat.not_even_iff_odd.2 hOd
                simp only [B, hNotEv, ↓reduceIte, decide_eq_true_eq] at hx
                have hxNotE : x ∉ E := fun hxE ↦ hxB (Finset.mem_inter.2 ⟨hxE, hx⟩)
                simp [mem_evenFaceSet, hxB, hNotEv, hxNotE]
          have hOeq : oddFaceSet B = O := by
            ext x
            by_cases hxB : x ∈ B
            · simp [mem_oddFaceSet, hxB, (Finset.mem_inter.1 hxB).2]
            · have h1 : x ∈ oddFaceSet B ↔ x ∉ evenFaceSet B := by
                simp only [mem_oddFaceSet, mem_evenFaceSet, hxB, false_or, Nat.not_even_iff_odd]
              have h2 : x ∈ O ↔ x ∉ E := by
                have hu : x ∈ E ∪ O := by rw [hC.2.2]; exact Finset.mem_univ x
                rw [Finset.mem_union] at hu
                exact ⟨fun hxO hxE ↦ hxB (Finset.mem_inter.2 ⟨hxE, hxO⟩), hu.resolve_left⟩
              rw [h1, hEeq, h2]
          exact ⟨B, Finset.mem_filter.2 ⟨Finset.mem_univ _, hBcard, hEeq.symm ▸ hC.1⟩,
            Prod.ext hEeq hOeq⟩)
        (fun I hI ↦ by
          have hIf := (Finset.mem_filter.1 hI).2
          have hO := card_oddFaceSet_of_card_evenFaceSet (p := p) (q := q) (k := k) (N := N + 1)
            (by omega) hIf.1 hIf.2
          have hCond : ((evenFaceSet I).card = p + 1 ∧ (oddFaceSet I).card = q + 1 ∧
              evenFaceSet I ∪ oddFaceSet I = Finset.univ) ∧
              ∀ x ∈ Finset.univ \ (evenFaceSet I ∩ oddFaceSet I),
                isEvenMatch (evenFaceSet I) (oddFaceSet I) x = true := by
            refine ⟨⟨hIf.2, hO, evenFaceSet_union_oddFaceSet I⟩, fun x _ ↦ ?_⟩
            unfold isEvenMatch; rw [evenFaceSet_inter_oddFaceSet]
            rcases Nat.even_or_odd (rankBefore I x) with hEv | hOd
            · simp [hEv, mem_evenFaceSet]
            · simp [Nat.not_even_iff_odd.2 hOd, mem_oddFaceSet, hOd]
          rw [dite_pos hIf, dite_pos hCond])
    · -- Second sum = `cupKFun k b a β` via `B ↦ (oddFaceSet B, evenFaceSet B)`.
      unfold cupKFun
      let S_eo := Finset.univ.filter (fun EO : Finset (Fin (N + 2)) × Finset (Fin (N + 2)) ↦
          (EO.1.card = p + 1 ∧ EO.2.card = q + 1 ∧ EO.1 ∪ EO.2 = Finset.univ) ∧
          (∀ x ∈ (Finset.univ \ (EO.1 ∩ EO.2)), isEvenMatch EO.1 EO.2 x = false))
      let S_I := Finset.univ.filter (fun I : Finset (Fin (N + 2)) ↦
          I.card = k + 1 ∧ (evenFaceSet I).card = q + 1)
      rw [← Finset.sum_subset (Finset.subset_univ S_eo) (fun EO _ hNot ↦ by
            have h' : ¬ ((EO.1.card = p + 1 ∧ EO.2.card = q + 1 ∧ EO.1 ∪ EO.2 = Finset.univ) ∧
              ∀ x ∈ Finset.univ \ (EO.1 ∩ EO.2), isEvenMatch EO.1 EO.2 x = false) := by
              simpa [S_eo] using hNot
            simp only [h', ↓reduceDIte]),
          ← Finset.sum_subset (Finset.subset_univ S_I) (fun I _ hNot ↦ by
            have h' : ¬ (I.card = k + 1 ∧ (evenFaceSet I).card = q + 1) := by
              simpa [S_I] using hNot
            simp only [h', ↓reduceDIte])]
      symm
      refine Finset.sum_bij (fun I _ ↦ (oddFaceSet I, evenFaceSet I))
        (fun I hI ↦ by
          have hIf := (Finset.mem_filter.1 hI).2
          have hO := card_oddFaceSet_of_card_evenFaceSet (p := q) (q := p) (k := k) (N := N + 1)
            (by omega) hIf.1 hIf.2
          have hInter : oddFaceSet I ∩ evenFaceSet I = I := by
            rw [Finset.inter_comm]; exact evenFaceSet_inter_oddFaceSet I
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _,
            ⟨hO, hIf.2, by rw [Finset.union_comm]; exact evenFaceSet_union_oddFaceSet I⟩,
            fun x hx ↦ ?_⟩
          rw [hInter] at hx
          have hxI : x ∉ I := (Finset.mem_sdiff.1 hx).2
          unfold isEvenMatch; rw [hInter]
          rcases Nat.even_or_odd (rankBefore I x) with hEv | hOd
          · simp [hEv, mem_oddFaceSet, hxI, Nat.not_odd_iff_even.2 hEv]
          · simp [Nat.not_even_iff_odd.2 hOd, mem_evenFaceSet, hxI])
        (fun I₁ _ I₂ _ hEq ↦ by
          have h1 := congrArg (fun z ↦ z.2 ∩ z.1) hEq
          dsimp only at h1
          rwa [evenFaceSet_inter_oddFaceSet, evenFaceSet_inter_oddFaceSet] at h1)
        (fun EO hEO ↦ by
          rcases EO with ⟨E, O⟩
          have ⟨hC, hF⟩ := (Finset.mem_filter.1 hEO).2
          let B := E ∩ O
          have hBcard : B.card = k + 1 := by
            change (E ∩ O).card = k + 1
            have h1 := Finset.card_union_add_card_inter E O
            rw [hC.2.2, Finset.card_univ, Fintype.card_fin, hC.1, hC.2.1] at h1; omega
          have hEeq : oddFaceSet B = E := by
            ext x
            by_cases hxB : x ∈ B
            · simp [mem_oddFaceSet, hxB, (Finset.mem_inter.1 hxB).1]
            · have hx := hF x (Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hxB⟩)
              unfold isEvenMatch at hx
              have hu : x ∈ E ∪ O := by rw [hC.2.2]; exact Finset.mem_univ x
              rw [Finset.mem_union] at hu
              rcases Nat.even_or_odd (rankBefore B x) with hEv | hOd
              · simp only [B, hEv, ↓reduceIte, decide_eq_false_iff_not] at hx
                simp [mem_oddFaceSet, hxB, Nat.not_odd_iff_even.2 hEv, hx]
              · have hNotEv := Nat.not_even_iff_odd.2 hOd
                simp only [B, hNotEv, ↓reduceIte, decide_eq_false_iff_not] at hx
                simp [mem_oddFaceSet, hOd, hu.resolve_right hx]
          have hOeq : evenFaceSet B = O := by
            ext x
            by_cases hxB : x ∈ B
            · simp [mem_evenFaceSet, hxB, (Finset.mem_inter.1 hxB).2]
            · have h1 : x ∈ evenFaceSet B ↔ x ∉ oddFaceSet B := by
                simp only [mem_evenFaceSet, mem_oddFaceSet, hxB, false_or, Nat.not_odd_iff_even]
              have h2 : x ∈ O ↔ x ∉ E := by
                have hu : x ∈ E ∪ O := by rw [hC.2.2]; exact Finset.mem_univ x
                rw [Finset.mem_union] at hu
                exact ⟨fun hxO hxE ↦ hxB (Finset.mem_inter.2 ⟨hxE, hxO⟩), hu.resolve_left⟩
              rw [h1, hEeq, h2]
          exact ⟨B, Finset.mem_filter.2 ⟨Finset.mem_univ _, hBcard, hOeq.symm ▸ hC.2.1⟩,
            Prod.ext hEeq hOeq⟩)
        (fun I hI ↦ by
          have hIf := (Finset.mem_filter.1 hI).2
          have hO := card_oddFaceSet_of_card_evenFaceSet (p := q) (q := p) (k := k) (N := N + 1)
            (by omega) hIf.1 hIf.2
          have hInter : oddFaceSet I ∩ evenFaceSet I = I := by
            rw [Finset.inter_comm]; exact evenFaceSet_inter_oddFaceSet I
          have hCond : ((oddFaceSet I).card = p + 1 ∧ (evenFaceSet I).card = q + 1 ∧
              oddFaceSet I ∪ evenFaceSet I = Finset.univ) ∧
              ∀ x ∈ Finset.univ \ (oddFaceSet I ∩ evenFaceSet I),
                isEvenMatch (oddFaceSet I) (evenFaceSet I) x = false := by
            refine ⟨⟨hO, hIf.2, by rw [Finset.union_comm]; exact evenFaceSet_union_oddFaceSet I⟩,
              fun x hx ↦ ?_⟩
            rw [hInter] at hx
            have hxI : x ∉ I := (Finset.mem_sdiff.1 hx).2
            unfold isEvenMatch; rw [hInter]
            rcases Nat.even_or_odd (rankBefore I x) with hEv | hOd
            · simp [hEv, mem_oddFaceSet, hxI, Nat.not_odd_iff_even.2 hEv]
            · simp [Nat.not_even_iff_odd.2 hOd, mem_evenFaceSet, hxI]
          rw [dite_pos hIf, dite_pos hCond, mul_comm])
  rw [hSplit] at h
  exact zmod2_add3_eq_add2 _ _ _ _ _ h

end CoboundaryFormula

/-! ### Section 6: Strict Simplicial Steenrod Squares `steenrodSq i n` -/

/-- Cochain-level Steenrod square `Sq^i` on a mod-2 `n`-cocycle: `c ⌣_{n - i} c` for `i ≤ n`,
and `0` for `i > n`. -/
def steenrodSqFun (i n : ℕ) {m : SimplexCategory} (c : (⦋n⦌ ⟶ m) → ZMod 2) :
    (⦋n + i⦌ ⟶ m) → ZMod 2 :=
  if h : i ≤ n then
    cupKFun (p := n) (q := n) (k := n - i) (N := n + i) (by omega) c c
  else 0

lemma steenrodSqFun_comp (i n : ℕ) {m m' : SimplexCategory} (c : (⦋n⦌ ⟶ m) → ZMod 2)
    (θ : m' ⟶ m) (β : ⦋n + i⦌ ⟶ m') :
    steenrodSqFun i n (fun α ↦ c (α ≫ θ)) β = steenrodSqFun i n c (β ≫ θ) := by
  unfold steenrodSqFun
  split_ifs with h
  · exact cupKFun_comp (by omega) c c θ β
  · rfl

lemma isNormalized_steenrodSqFun (i n : ℕ) {m : SimplexCategory} {c : (⦋n⦌ ⟶ m) → ZMod 2}
    (hc : IsNormalized (ZMod 2) c) :
    IsNormalized (ZMod 2) (steenrodSqFun i n c) := by
  unfold steenrodSqFun
  split_ifs with h
  · exact isNormalized_cupKFun (by omega) hc hc
  · intro _ _; rfl

/-- If `c` is a mod-2 `n`-cocycle, then `steenrodSqFun i n c` is strictly a mod-2 `(n + i)`-cocycle. -/
lemma cobdry_steenrodSqFun_eq_zero (i n : ℕ) {m : SimplexCategory} {c : (⦋n⦌ ⟶ m) → ZMod 2}
    (hc : cobdry c = 0) :
    cobdry (steenrodSqFun i n c) = 0 := by
  unfold steenrodSqFun
  split_ifs with h
  · rcases eq_or_lt_of_le h with hEq | hlt
    · subst hEq
      have h0 := cobdry_cupKFun_zero c c
      rw [hc, cupKFun_zero_left, cupKFun_zero_right, add_zero] at h0
      have hsub : i - i = 0 := Nat.sub_self i
      have hEqFun : cupKFun (p := i) (q := i) (k := i - i) (N := i + i) (by omega) c c =
          cupKFun (p := i) (q := i) (k := 0) (N := i + i) rfl c c := by
        generalize_proofs h1; revert h1; rw [hsub]; intro h1; rfl
      rw [hEqFun, h0]
    · obtain ⟨k', hk'⟩ : ∃ k', n - i = k' + 1 := ⟨n - i - 1, by omega⟩
      have h1 := cobdry_cupKFun_succ (p := n) (q := n) (k := k') (N := n + i) (by omega) c c
      rw [hc, cupKFun_zero_left, cupKFun_zero_right, zero_add, zero_add] at h1
      have h2 : cupKFun (p := n) (q := n) (k := k') (N := n + i + 1) (by omega) c c +
          cupKFun (p := n) (q := n) (k := k') (N := n + i + 1) (by omega) c c = 0 := by
        funext β; exact zmod2_add_self _
      rw [h2] at h1
      have hEqFun : cupKFun (p := n) (q := n) (k := n - i) (N := n + i) (by omega) c c =
          cupKFun (p := n) (q := n) (k := k' + 1) (N := n + i) (by omega) c c := by
        generalize_proofs h1' h2'; revert h1'; rw [hk']; intro h1'; rfl
      rw [hEqFun, h1]
  · funext β; simp [cobdry]

/-- **All mod-2 Steenrod squares as strict morphisms of simplicial Eilenberg–MacLane complexes:**
`steenrodSq i n : K(ℤ/2, n) ⟶ K(ℤ/2, n + i)` for every `i n : ℕ`. -/
def steenrodSq (i n : ℕ) :
    (cocycles (ZMod 2) n : SSet.{0}) ⟶ (cocycles (ZMod 2) (n + i) : SSet.{0}) where
  app m := TypeCat.ofHom fun c ↦
    ⟨⟨steenrodSqFun i n c.1.1, isNormalized_steenrodSqFun i n c.1.2⟩,
      cobdry_steenrodSqFun_eq_zero i n c.2⟩
  naturality m m' θ := by
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext; apply Subtype.ext
    funext β
    exact steenrodSqFun_comp i n c.1.1 θ.unop β

@[simp]
lemma steenrodSq_app_val (i n : ℕ) {m : SimplexCategoryᵒᵖ}
    (c : (cocycles (ZMod 2) n : SSet.{0}).obj m) :
    ((steenrodSq i n).app m c).1.1 = steenrodSqFun i n c.1.1 := rfl

/-- **Strict `Sq⁰ = id`** on `K(ℤ/2, n)` for every `n : ℕ`. -/
theorem steenrodSq_zero (n : ℕ) : steenrodSq 0 n = 𝟙 (cocycles (ZMod 2) n : SSet.{0}) := by
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun c ↦ ?_)
  apply Subtype.ext; apply Subtype.ext
  change steenrodSqFun 0 n c.1.1 = c.1.1
  simp only [steenrodSqFun, Nat.zero_le, ↓reduceDIte, Nat.sub_zero]
  exact cupKFun_self_eq_self c.1.1

/-- **Strict instability (`i > n`)**: `Sq^i = 0` on `K(ℤ/2, n)` whenever `n < i`. -/
theorem steenrodSq_of_gt {i n : ℕ} (h : n < i) :
    steenrodSq i n = SSet.const (zeroVertex (ZMod 2) (n + i)) := by
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun c ↦ ?_)
  apply Subtype.ext; apply Subtype.ext
  change steenrodSqFun i n c.1.1 = 0
  simp [steenrodSqFun, not_le.2 h]

/-- **Strict pointedness**: `Sq^i` maps the zero vertex of `K(ℤ/2, n)` to the zero vertex of
`K(ℤ/2, n + i)`. -/
theorem steenrodSq_zeroVertex (i n : ℕ) :
    (steenrodSq i n).app (op ⦋0⦌) (zeroVertex (ZMod 2) n) = zeroVertex (ZMod 2) (n + i) := by
  apply Subtype.ext; apply Subtype.ext
  change steenrodSqFun i n 0 = 0
  unfold steenrodSqFun
  split_ifs with h
  · exact cupKFun_zero_left (by omega) 0
  · rfl

/-- **Strict top-degree cup square (`Sq^n = cupSquare`)**: `(Sq^n c)(β) = c(front ≫ β) * c(back ≫ β)`. -/
theorem steenrodSq_top_app_val (n : ℕ) {m : SimplexCategoryᵒᵖ}
    (c : (cocycles (ZMod 2) n : SSet.{0}).obj m) (β : ⦋n + n⦌ ⟶ m.unop) :
    ((steenrodSq n n).app m c).1.1 β =
      c.1.1 (frontFace n n ≫ β) * c.1.1 (backFace n n ≫ β) := by
  change steenrodSqFun n n c.1.1 β = _
  simp only [steenrodSqFun, le_refl, ↓reduceDIte, Nat.sub_self]
  exact cupKFun_zero_eq_awCup c.1.1 c.1.1 β

/-! ### Section 7: Strict Identification `Sq¹ = β₂` (Mod-2 Bockstein) -/

/-- Lift a `ZMod 2` value to `{0, 1} ⊂ ℤ`. -/
def liftZMod2 (x : ZMod 2) : ℤ := (ZMod.val x : ℤ)

/-- Explicit cochain-level mod-2 Bockstein `β₂`. -/
def bockstein2Fun {n : ℕ} {m : SimplexCategory} (c : (⦋n⦌ ⟶ m) → ZMod 2) :
    (⦋n + 1⦌ ⟶ m) → ZMod 2 :=
  fun β ↦ ((cobdry (A := ℤ) (fun α ↦ liftZMod2 (c α)) β / 2 : ℤ) : ZMod 2)

private lemma bockstein2_eq_same_parity_pairs {M : ℕ} (x : Fin M → ZMod 2)
    (hsum : ∑ i : Fin M, x i = 0) :
    (((∑ i : Fin M, ((-1 : ℤ) ^ (i : ℕ)) * liftZMod2 (x i)) / 2 : ℤ) : ZMod 2) =
      ∑ p ∈ (Finset.univ.product Finset.univ).filter (fun p : Fin M × Fin M ↦
        p.1 < p.2 ∧ Even (p.1.1 + p.2.1)), x p.1 * x p.2 := by
  classical
  let Ev : Finset (Fin M) := Finset.univ.filter fun i ↦ Even i.1
  let Od : Finset (Fin M) := Finset.univ.filter fun i ↦ Odd i.1
  let E1 : Finset (Fin M) := Ev.filter fun i ↦ x i = 1
  let O1 : Finset (Fin M) := Od.filter fun i ↦ x i = 1
  have hLift : ∀ i : Fin M, liftZMod2 (x i) = if x i = 1 then 1 else 0 := by
    intro i; generalize x i = y; fin_cases y <;> rfl
  have hSigned :
      (∑ i : Fin M, ((-1 : ℤ) ^ (i : ℕ)) * liftZMod2 (x i)) =
        (E1.card : ℤ) - (O1.card : ℤ) := by
    have hDisj : Disjoint Ev Od := Finset.disjoint_filter.2 fun i _ hE hO ↦
      Nat.not_even_iff_odd.2 hO hE
    have hUni : Ev ∪ Od = Finset.univ := by
      ext i
      simp only [Ev, Od, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Nat.even_or_odd i.1
    rw [← hUni, Finset.sum_union hDisj]
    have hEsum : (∑ i ∈ Ev, ((-1 : ℤ) ^ (i : ℕ)) * liftZMod2 (x i)) = (E1.card : ℤ) := by
      have : ∀ i ∈ Ev, ((-1 : ℤ) ^ (i : ℕ)) * liftZMod2 (x i) = if x i = 1 then 1 else 0 := by
        intro i hi
        rw [Even.neg_one_pow (Finset.mem_filter.1 hi).2, one_mul, hLift]
      rw [Finset.sum_congr rfl this, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul, mul_one]
    have hOsum : (∑ i ∈ Od, ((-1 : ℤ) ^ (i : ℕ)) * liftZMod2 (x i)) = -(O1.card : ℤ) := by
      have : ∀ i ∈ Od, ((-1 : ℤ) ^ (i : ℕ)) * liftZMod2 (x i) = -(if x i = 1 then 1 else 0) := by
        intro i hi
        rw [Odd.neg_one_pow (Finset.mem_filter.1 hi).2, neg_one_mul, hLift]
      rw [Finset.sum_congr rfl this, Finset.sum_neg_distrib, Finset.sum_ite,
        Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hEsum, hOsum, sub_eq_add_neg]
  have hEvenDiff : (2 : ℤ) ∣ ((E1.card : ℤ) - (O1.card : ℤ)) := by
    change ((2 : ℕ) : ℤ) ∣ ((E1.card : ℤ) - (O1.card : ℤ))
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [zmod2_sub_eq_add]
    have hcast : ((E1.card + O1.card : ℕ) : ZMod 2) = ∑ i : Fin M, x i := by
      have hDisj : Disjoint E1 O1 := Finset.disjoint_left.2 fun i hiE hiO ↦
        Nat.not_even_iff_odd.2 (Finset.mem_filter.1 (Finset.mem_filter.1 hiO).1).2
          (Finset.mem_filter.1 (Finset.mem_filter.1 hiE).1).2
      rw [← Finset.card_union_of_disjoint hDisj]
      have hUnion : E1 ∪ O1 = Finset.univ.filter fun i : Fin M ↦ x i = 1 := by
        ext i
        simp only [E1, O1, Ev, Od, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨_, h1⟩ | ⟨_, h1⟩) <;> exact h1
        · intro h1
          rcases Nat.even_or_odd i.1 with hE | hO
          · exact Or.inl ⟨hE, h1⟩
          · exact Or.inr ⟨hO, h1⟩
      rw [hUnion]
      have hx : ∀ i : Fin M, x i = if x i = 1 then 1 else 0 := fun i ↦ by
        generalize x i = y; fin_cases y <;> rfl
      calc ((Finset.univ.filter fun i : Fin M ↦ x i = 1).card : ZMod 2)
          = ∑ i : Fin M, if x i = 1 then (1 : ZMod 2) else 0 := by
              symm; rw [Finset.sum_boole]
        _ = ∑ i : Fin M, x i := Finset.sum_congr rfl fun i _ ↦ (hx i).symm
    rw [hsum] at hcast
    exact_mod_cast hcast
  have hRHS :
      (∑ p ∈ (Finset.univ.product Finset.univ).filter (fun p : Fin M × Fin M ↦
        p.1 < p.2 ∧ Even (p.1.1 + p.2.1)), x p.1 * x p.2) =
      ((Nat.choose E1.card 2 + Nat.choose O1.card 2 : ℕ) : ZMod 2) := by
    have hFilter : ∀ S : Finset (Fin M),
        ((S.product S).filter (fun p : Fin M × Fin M ↦ p.1 < p.2)).card = Nat.choose S.card 2 := by
      intro S
      rw [← Finset.card_powersetCard 2 S]
      refine Finset.card_bij (fun p _ ↦ {p.1, p.2}) ?_ ?_ ?_
      · intro p hp
        have hp' := Finset.mem_filter.1 hp
        have hmem := Finset.mem_product.1 hp'.1
        refine Finset.mem_powersetCard.2 ⟨?_, Finset.card_pair (ne_of_lt hp'.2)⟩
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hmem.1
        · exact hmem.2
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 := (Finset.mem_filter.1 hp₁).2
        have h2 := (Finset.mem_filter.1 hp₂).2
        have h1m : p₁.1 ∈ ({p₂.1, p₂.2} : Finset _) := heq ▸ Finset.mem_insert_self _ _
        have h2m : p₁.2 ∈ ({p₂.1, p₂.2} : Finset _) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1m h2m
        rcases h1m with h11 | h12 <;> rcases h2m with h21 | h22
        · exact absurd (h11.trans h21.symm) (ne_of_lt h1)
        · exact Prod.ext h11 h22
        · exact absurd (lt_trans (h12 ▸ h1) (h21 ▸ h2)) (lt_irrefl _)
        · exact absurd (h12.trans h22.symm) (ne_of_lt h1)
      · intro s hs
        obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.1 hs
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hcard
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_product.2
            ⟨hsub (Finset.mem_insert_self _ _),
             hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩, hlt⟩, rfl⟩
        · exact ⟨(b, a), Finset.mem_filter.2 ⟨Finset.mem_product.2
            ⟨hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
             hsub (Finset.mem_insert_self _ _)⟩, hgt⟩, Finset.pair_comm b a⟩
    let P_all := (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin M × Fin M ↦
      p.1 < p.2 ∧ Even (p.1.1 + p.2.1))
    let P_E := (E1 ×ˢ E1).filter (fun p : Fin M × Fin M ↦ p.1 < p.2)
    let P_O := (O1 ×ˢ O1).filter (fun p : Fin M × Fin M ↦ p.1 < p.2)
    have hDisjP : Disjoint P_E P_O := by
      refine Finset.disjoint_left.2 fun p hpE hpO ↦ ?_
      have h1 := (Finset.mem_product.1 (Finset.mem_filter.1 hpE).1).1
      have h2 := (Finset.mem_product.1 (Finset.mem_filter.1 hpO).1).1
      exact Nat.not_even_iff_odd.2 (Finset.mem_filter.1 (Finset.mem_filter.1 h2).1).2
        (Finset.mem_filter.1 (Finset.mem_filter.1 h1).1).2
    have hNonzero : P_all.filter (fun p ↦ x p.1 * x p.2 = 1) = P_E ∪ P_O := by
      ext ⟨i, j⟩
      have hmul1 : x i * x j = 1 ↔ x i = 1 ∧ x j = 1 := by
        have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := fun a ↦ by
          fin_cases a
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases h2 (x i) with hi | hi <;> rcases h2 (x j) with hj | hj <;> simp [hi, hj]
      simp only [P_all, P_E, P_O, E1, O1, Ev, Od, Finset.mem_filter, Finset.mem_union,
        Finset.mem_product, Finset.mem_univ, true_and, hmul1]
      constructor
      · rintro ⟨⟨hlt, hEv⟩, hxi, hxj⟩
        rcases Nat.even_or_odd i.1 with hiE | hiO
        · left
          have hjE : Even j.1 := by
            rcases hEv with ⟨r, hr⟩; rcases hiE with ⟨a, ha⟩; exact ⟨r - a, by omega⟩
          exact ⟨⟨⟨hiE, hxi⟩, ⟨hjE, hxj⟩⟩, hlt⟩
        · right
          have hjO : Odd j.1 := by
            rcases hEv with ⟨r, hr⟩; rcases hiO with ⟨a, ha⟩; exact ⟨r - a - 1, by omega⟩
          exact ⟨⟨⟨hiO, hxi⟩, ⟨hjO, hxj⟩⟩, hlt⟩
      · rintro (⟨⟨⟨hiE, hxi⟩, ⟨hjE, hxj⟩⟩, hlt⟩ | ⟨⟨⟨hiO, hxi⟩, ⟨hjO, hxj⟩⟩, hlt⟩)
        · exact ⟨⟨hlt, Even.add hiE hjE⟩, hxi, hxj⟩
        · exact ⟨⟨hlt, Odd.add_odd hiO hjO⟩, hxi, hxj⟩
    have hVal : ∀ p ∈ P_all, x p.1 * x p.2 = if x p.1 * x p.2 = 1 then 1 else 0 := fun p _ ↦ by
      generalize x p.1 * x p.2 = y; fin_cases y <;> rfl
    change (∑ p ∈ P_all, x p.1 * x p.2) = _
    rw [Finset.sum_congr rfl hVal, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, mul_one, hNonzero, Finset.card_union_of_disjoint hDisjP,
      show P_E.card = Nat.choose E1.card 2 from hFilter E1,
      show P_O.card = Nat.choose O1.card 2 from hFilter O1]
  rw [hSigned, hRHS]
  obtain ⟨m, hm⟩ := hEvenDiff
  rw [hm, Int.mul_ediv_cancel_left m (by norm_num : (2 : ℤ) ≠ 0)]
  have hC : ∀ k : ℕ, ((Nat.choose k 2 : ℕ) : ℤ) * 2 = (k : ℤ) * ((k : ℤ) - 1) := by
    intro k
    rw [Nat.choose_two_right k]
    have hdvd : 2 ∣ k * (k - 1) := Nat.even_mul_pred_self k |>.two_dvd
    cases k with
    | zero => simp
    | succ k' =>
      have h1 : (k' + 1) * k' / 2 * 2 = (k' + 1) * k' := Nat.div_mul_cancel hdvd
      have h2 : (((k' + 1) * k' / 2 * 2 : ℕ) : ℤ) = (((k' + 1) * k' : ℕ) : ℤ) := by exact_mod_cast h1
      push_cast at h2 ⊢
      linarith
  have hEven : ((2 : ℕ) : ℤ) ∣ (((Nat.choose E1.card 2 + Nat.choose O1.card 2 : ℕ) : ℤ) - m) := by
    have hEeq : (E1.card : ℤ) = (O1.card : ℤ) + 2 * m := by linarith
    have hCE := hC E1.card
    have hCO := hC O1.card
    have h2 : (2 : ℤ) * (((Nat.choose E1.card 2 + Nat.choose O1.card 2 : ℕ) : ℤ) - m) =
        2 * (2 * (m ^ 2 + m * (O1.card : ℤ) + (Nat.choose O1.card 2 : ℕ) - m)) := by
      push_cast; nlinarith [hEeq, hCE, hCO]
    have h1 : ((Nat.choose E1.card 2 + Nat.choose O1.card 2 : ℕ) : ℤ) - m =
        2 * (m ^ 2 + m * (O1.card : ℤ) + (Nat.choose O1.card 2 : ℕ) - m) :=
      mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) h2
    exact ⟨m ^ 2 + m * (O1.card : ℤ) + (Nat.choose O1.card 2 : ℕ) - m, by simpa using h1⟩
  have hZ : ((((Nat.choose E1.card 2 + Nat.choose O1.card 2 : ℕ) : ℤ) - m : ℤ) : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 hEven
  push_cast at hZ
  rw [sub_eq_zero] at hZ
  simpa using hZ.symm

/-- **Strict Bockstein Identification (`Sq¹ = β₂` on the nose)**: for every `n ≥ 1` and every
mod-2 `n`-cocycle `c`, `steenrodSqFun 1 n c = bockstein2Fun c`. -/
theorem steenrodSqFun_one_eq_bockstein2Fun {n : ℕ} (hn : 1 ≤ n) {m : SimplexCategory}
    {c : (⦋n⦌ ⟶ m) → ZMod 2} (hc : cobdry c = 0) :
    steenrodSqFun 1 n c = bockstein2Fun c := by
  classical
  funext β
  simp only [steenrodSqFun, hn, ↓reduceDIte]
  unfold bockstein2Fun cobdry
  have hsum : ∑ i : Fin (n + 2), c (SimplexCategory.δ i ≫ β) = 0 := by
    rw [← cobdry_zmod2_apply, hc]; rfl
  have hArith := bockstein2_eq_same_parity_pairs (fun i : Fin (n + 2) ↦ c (SimplexCategory.δ i ≫ β)) hsum
  simp only [zsmul_eq_mul, Int.cast_id]
  rw [hArith]
  have hCardLt : ∀ w : Fin (n + 2), (Finset.univ.filter (· < w)).card = w.1 := by
    intro w
    have hE2 : (Finset.univ.filter (· < w)) =
        (Finset.range w.1).attach.image fun x ↦ ⟨x.1, by
          have := Finset.mem_range.1 x.2; omega⟩ := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
      exact ⟨fun hz ↦ ⟨z.1, hz, Fin.ext rfl⟩, fun ⟨_, hm, h⟩ ↦ h ▸ hm⟩
    rw [hE2, Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (congrArg Fin.val h))]
    simp
  have hFaceErase : ∀ w : Fin (n + 2),
      faceOfFinset (Finset.univ.erase w)
        (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega) =
      SimplexCategory.δ w := by
    intro w
    ext i
    rw [faceOfFinset_apply]
    have hEmb : (Finset.univ.erase w).orderEmbOfFin
        (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega) =
        w.succAboveOrderEmb := by
      symm
      apply Finset.orderEmbOfFin_unique'
      intro j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact Fin.succAbove_ne w j
    exact congrArg (fun e : Fin (n + 1) ↪o Fin (n + 2) ↦ (e i).val) hEmb
  have hRankPair : ∀ (u v : Fin (n + 2)), u < v →
      rankBefore ((Finset.univ.erase u).erase v) u = u.1 ∧
      rankBefore ((Finset.univ.erase u).erase v) v = v.1 - 1 := by
    intro u v huv
    constructor
    · unfold rankBefore
      have hEq : ((Finset.univ.erase u).erase v).filter (· < u) = Finset.univ.filter (· < u) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
        exact ⟨fun ⟨_, hlt⟩ ↦ hlt, fun hlt ↦ ⟨⟨ne_of_lt (lt_trans hlt huv), ne_of_lt hlt⟩, hlt⟩⟩
      rw [hEq, hCardLt]
    · unfold rankBefore
      have hEq : ((Finset.univ.erase u).erase v).filter (· < v) = (Finset.univ.filter (· < v)).erase u := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
        exact ⟨fun ⟨⟨_, hxu⟩, hlt⟩ ↦ ⟨hxu, hlt⟩, fun ⟨hxu, hlt⟩ ↦ ⟨⟨ne_of_lt hlt, hxu⟩, hlt⟩⟩
      have hu : u ∈ Finset.univ.filter (· < v) := Finset.mem_filter.2 ⟨Finset.mem_univ _, huv⟩
      rw [hEq, Finset.card_erase_of_mem hu, hCardLt]
  unfold cupKFun
  let S_I := Finset.univ.filter (fun I : Finset (Fin (n + 2)) ↦
    I.card = (n - 1) + 1 ∧ (evenFaceSet I).card = n + 1)
  rw [← Finset.sum_subset (Finset.subset_univ S_I) (fun I _ hNot ↦ by
    have h' : ¬ (I.card = (n - 1) + 1 ∧ (evenFaceSet I).card = n + 1) := by simpa [S_I] using hNot
    simp only [h', ↓reduceDIte])]
  symm
  refine Finset.sum_bij (fun p _ ↦ (Finset.univ.erase p.1).erase p.2)
    (fun p hp ↦ by
      have hp' := (Finset.mem_filter.1 hp).2
      let I := (Finset.univ.erase p.1).erase p.2
      have hcardI : I.card = (n - 1) + 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨ne_of_gt hp'.1, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      have ⟨hRank1, hRank2⟩ := hRankPair p.1 p.2 hp'.1
      have h1 : p.1 ∉ I := by simp [I]
      have h2 : p.2 ∉ I := by simp [I]
      have hEcard : (evenFaceSet I).card = n + 1 := by
        rcases Nat.even_or_odd p.1.1 with hp1E | hp1O
        · have hp2E : Even p.2.1 := by
            rcases hp'.2 with ⟨r, hr⟩; rcases hp1E with ⟨a, ha⟩; exact ⟨r - a, by omega⟩
          have hp2m1 : ¬ Even (p.2.1 - 1) := by
            rcases hp2E with ⟨b, hb⟩
            have hpos : 0 < p.2.1 := lt_of_le_of_lt (Nat.zero_le _) hp'.1
            rw [Nat.not_even_iff_odd]; exact ⟨b - 1, by omega⟩
          have hEeq : evenFaceSet I = Finset.univ.erase p.2 := by
            ext x
            by_cases hx1 : x = p.1
            · subst hx1
              simp only [mem_evenFaceSet, h1, false_or, Finset.mem_erase, Finset.mem_univ, and_true]
              refine ⟨fun _ ↦ ne_of_lt hp'.1, fun _ ↦ ?_⟩
              change Even (rankBefore ((Finset.univ.erase p.1).erase p.2) p.1)
              rw [hRank1]; exact hp1E
            · by_cases hx2 : x = p.2
              · subst hx2
                simp only [mem_evenFaceSet, h2, false_or, Finset.mem_erase, Finset.mem_univ, and_true,
                  ne_eq, not_true_eq_false, iff_false]
                intro hEv
                change Even (rankBefore ((Finset.univ.erase p.1).erase p.2) p.2) at hEv
                rw [hRank2] at hEv; exact hp2m1 hEv
              · have hxI : x ∈ I := by simp [I, hx1, hx2]
                simp [mem_evenFaceSet, hxI, hx2]
          rw [hEeq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          omega
        · have hp2O : Odd p.2.1 := by
            rcases hp'.2 with ⟨r, hr⟩; rcases hp1O with ⟨a, ha⟩; exact ⟨r - a - 1, by omega⟩
          have hp2m1 : Even (p.2.1 - 1) := by rcases hp2O with ⟨b, hb⟩; exact ⟨b, by omega⟩
          have hEeq : evenFaceSet I = Finset.univ.erase p.1 := by
            ext x
            by_cases hx1 : x = p.1
            · subst hx1
              simp only [mem_evenFaceSet, h1, false_or, Finset.mem_erase, Finset.mem_univ, and_true,
                ne_eq, not_true_eq_false, iff_false]
              intro hEv
              change Even (rankBefore ((Finset.univ.erase p.1).erase p.2) p.1) at hEv
              rw [hRank1] at hEv; exact Nat.not_even_iff_odd.2 hp1O hEv
            · by_cases hx2 : x = p.2
              · subst hx2
                simp only [mem_evenFaceSet, h2, false_or, Finset.mem_erase, Finset.mem_univ, and_true]
                refine ⟨fun _ ↦ ne_of_gt hp'.1, fun _ ↦ ?_⟩
                change Even (rankBefore ((Finset.univ.erase p.1).erase p.2) p.2)
                rw [hRank2]; exact hp2m1
              · have hxI : x ∈ I := by simp [I, hx1, hx2]
                simp [mem_evenFaceSet, hxI, hx1]
          rw [hEeq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          omega
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hcardI, hEcard⟩)
    (fun p₁ hp₁ p₂ hp₂ hIeq ↦ by
      have h1 := (Finset.mem_filter.1 hp₁).2.1
      have h2 := (Finset.mem_filter.1 hp₂).2.1
      have hCompl : ({p₁.1, p₁.2} : Finset (Fin (n + 2))) = {p₂.1, p₂.2} := by
        ext x
        have := Finset.ext_iff.1 hIeq x
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at this
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
      have h1m : p₁.1 ∈ ({p₂.1, p₂.2} : Finset _) := hCompl ▸ Finset.mem_insert_self _ _
      have h2m : p₁.2 ∈ ({p₂.1, p₂.2} : Finset _) := hCompl ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1m h2m
      rcases h1m with h11 | h12 <;> rcases h2m with h21 | h22
      · exact absurd (h11.trans h21.symm) (ne_of_lt h1)
      · exact Prod.ext h11 h22
      · exact absurd (lt_trans (h12 ▸ h1) (h21 ▸ h2)) (lt_irrefl _)
      · exact absurd (h12.trans h22.symm) (ne_of_lt h1))
    (fun I hI ↦ by
      have hIf := (Finset.mem_filter.1 hI).2
      have hComplCard : (Finset.univ \ I).card = 2 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hIf.1]
        omega
      obtain ⟨a, b, hab, hCompl⟩ := Finset.card_eq_two.1 hComplCard
      let u := min a b
      let v := max a b
      have huv : u < v := by
        rcases lt_or_gt_of_ne hab with h | h
        · simp [u, v, min_eq_left (le_of_lt h), max_eq_right (le_of_lt h), h]
        · simp [u, v, min_eq_right (le_of_lt h), max_eq_left (le_of_lt h), h]
      have hComplUV : Finset.univ \ I = {u, v} := by
        rw [hCompl]
        rcases le_total a b with h | h
        · simp [u, v, min_eq_left h, max_eq_right h]
        · simp [u, v, min_eq_right h, max_eq_left h, Finset.pair_comm]
      have hIeq : I = (Finset.univ.erase u).erase v := by
        ext x
        have := Finset.ext_iff.1 hComplUV x
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton] at this
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        tauto
      have ⟨hRankU, hRankV⟩ := hRankPair u v huv
      rw [← hIeq] at hRankU hRankV
      have hEvenSum : Even (u.1 + v.1) := by
        by_contra hNotEv
        have huI : u ∉ I := by rw [hIeq]; simp
        have hvI : v ∉ I := by rw [hIeq]; simp
        have hpos : 0 < v.1 := lt_of_le_of_lt (Nat.zero_le _) huv
        have hSame : Even (rankBefore I u) ↔ Even (rankBefore I v) := by
          rw [hRankU, hRankV]
          rcases Nat.not_even_iff_odd.1 hNotEv with ⟨r, hr⟩
          exact ⟨fun ⟨a, ha⟩ ↦ ⟨r - a, by omega⟩, fun ⟨b, hb⟩ ↦ ⟨r - b, by omega⟩⟩
        by_cases hEu : Even (rankBefore I u)
        · have hEv := hSame.1 hEu
          have hUniv : evenFaceSet I = Finset.univ := by
            ext x
            by_cases hxu : x = u
            · subst hxu; simp [mem_evenFaceSet, hEu]
            · by_cases hxv : x = v
              · subst hxv; simp [mem_evenFaceSet, hEv]
              · have hxI : x ∈ I := by rw [hIeq]; simp [hxu, hxv]
                simp [mem_evenFaceSet, hxI]
          have := hIf.2; rw [hUniv, Finset.card_univ, Fintype.card_fin] at this; omega
        · have hNotEv' : ¬ Even (rankBefore I v) := fun h ↦ hEu (hSame.2 h)
          have hEqI : evenFaceSet I = I := by
            ext x
            by_cases hxu : x = u
            · subst hxu; simp [mem_evenFaceSet, huI, hEu]
            · by_cases hxv : x = v
              · subst hxv; simp [mem_evenFaceSet, hvI, hNotEv']
              · have hxI : x ∈ I := by rw [hIeq]; simp [hxu, hxv]
                simp [mem_evenFaceSet, hxI]
          have := hIf.2; rw [hEqI, hIf.1] at this; omega
      exact ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
        huv, hEvenSum⟩, hIeq.symm⟩)
    (fun p hp ↦ by
      have hp' := (Finset.mem_filter.1 hp).2
      let I := (Finset.univ.erase p.1).erase p.2
      have hcardI : I.card = (n - 1) + 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨ne_of_gt hp'.1, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      have ⟨hRank1, hRank2⟩ := hRankPair p.1 p.2 hp'.1
      have h1 : p.1 ∉ I := by simp [I]
      have h2 : p.2 ∉ I := by simp [I]
      rcases Nat.even_or_odd p.1.1 with hp1E | hp1O
      · have hp2E : Even p.2.1 := by
          rcases hp'.2 with ⟨r, hr⟩; rcases hp1E with ⟨a, ha⟩; exact ⟨r - a, by omega⟩
        have hp2m1 : Odd (p.2.1 - 1) := by
          rcases hp2E with ⟨b, hb⟩
          have hpos : 0 < p.2.1 := lt_of_le_of_lt (Nat.zero_le _) hp'.1
          exact ⟨b - 1, by omega⟩
        have hEeq : evenFaceSet I = Finset.univ.erase p.2 := by
          ext x
          by_cases hx1 : x = p.1
          · subst hx1
            simp only [mem_evenFaceSet, h1, false_or, Finset.mem_erase, Finset.mem_univ, and_true]
            refine ⟨fun _ ↦ ne_of_lt hp'.1, fun _ ↦ ?_⟩
            change Even (rankBefore ((Finset.univ.erase p.1).erase p.2) p.1)
            rw [hRank1]; exact hp1E
          · by_cases hx2 : x = p.2
            · subst hx2
              simp only [mem_evenFaceSet, h2, false_or, Finset.mem_erase, Finset.mem_univ, and_true,
                ne_eq, not_true_eq_false, iff_false]
              intro hEv
              change Even (rankBefore ((Finset.univ.erase p.1).erase p.2) p.2) at hEv
              rw [hRank2] at hEv; exact Nat.not_even_iff_odd.2 hp2m1 hEv
            · have hxI : x ∈ I := by simp [I, hx1, hx2]
              simp [mem_evenFaceSet, hxI, hx2]
        have hOeq : oddFaceSet I = Finset.univ.erase p.1 := by
          ext x
          by_cases hx1 : x = p.1
          · subst hx1
            simp only [mem_oddFaceSet, h1, false_or, Finset.mem_erase, Finset.mem_univ, and_true,
              ne_eq, not_true_eq_false, iff_false]
            intro hOd
            change Odd (rankBefore ((Finset.univ.erase p.1).erase p.2) p.1) at hOd
            rw [hRank1] at hOd; exact Nat.not_odd_iff_even.2 hp1E hOd
          · by_cases hx2 : x = p.2
            · subst hx2
              simp only [mem_oddFaceSet, h2, false_or, Finset.mem_erase, Finset.mem_univ, and_true]
              refine ⟨fun _ ↦ ne_of_gt hp'.1, fun _ ↦ ?_⟩
              change Odd (rankBefore ((Finset.univ.erase p.1).erase p.2) p.2)
              rw [hRank2]; exact hp2m1
            · have hxI : x ∈ I := by simp [I, hx1, hx2]
              simp [mem_oddFaceSet, hxI, hx1]
        have hEcard : (evenFaceSet I).card = n + 1 := by
          rw [hEeq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
        rw [dite_pos ⟨hcardI, hEcard⟩,
          faceOfFinset_eq_of_eq _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega) hEeq,
          faceOfFinset_eq_of_eq _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega) hOeq,
          hFaceErase p.2, hFaceErase p.1, mul_comm]
      · have hp2O : Odd p.2.1 := by
          rcases hp'.2 with ⟨r, hr⟩; rcases hp1O with ⟨a, ha⟩; exact ⟨r - a - 1, by omega⟩
        have hp2m1 : Even (p.2.1 - 1) := by rcases hp2O with ⟨b, hb⟩; exact ⟨b, by omega⟩
        have hEeq : evenFaceSet I = Finset.univ.erase p.1 := by
          ext x
          by_cases hx1 : x = p.1
          · subst hx1
            simp only [mem_evenFaceSet, h1, false_or, Finset.mem_erase, Finset.mem_univ, and_true,
              ne_eq, not_true_eq_false, iff_false]
            intro hEv
            change Even (rankBefore ((Finset.univ.erase p.1).erase p.2) p.1) at hEv
            rw [hRank1] at hEv; exact Nat.not_even_iff_odd.2 hp1O hEv
          · by_cases hx2 : x = p.2
            · subst hx2
              simp only [mem_evenFaceSet, h2, false_or, Finset.mem_erase, Finset.mem_univ, and_true]
              refine ⟨fun _ ↦ ne_of_gt hp'.1, fun _ ↦ ?_⟩
              change Even (rankBefore ((Finset.univ.erase p.1).erase p.2) p.2)
              rw [hRank2]; exact hp2m1
            · have hxI : x ∈ I := by simp [I, hx1, hx2]
              simp [mem_evenFaceSet, hxI, hx1]
        have hOeq : oddFaceSet I = Finset.univ.erase p.2 := by
          ext x
          by_cases hx1 : x = p.1
          · subst hx1
            simp only [mem_oddFaceSet, h1, false_or, Finset.mem_erase, Finset.mem_univ, and_true]
            refine ⟨fun _ ↦ ne_of_lt hp'.1, fun _ ↦ ?_⟩
            change Odd (rankBefore ((Finset.univ.erase p.1).erase p.2) p.1)
            rw [hRank1]; exact hp1O
          · by_cases hx2 : x = p.2
            · subst hx2
              simp only [mem_oddFaceSet, h2, false_or, Finset.mem_erase, Finset.mem_univ, and_true,
                ne_eq, not_true_eq_false, iff_false]
              intro hOd
              change Odd (rankBefore ((Finset.univ.erase p.1).erase p.2) p.2) at hOd
              rw [hRank2] at hOd; exact Nat.not_odd_iff_even.2 hp2m1 hOd
            · have hxI : x ∈ I := by simp [I, hx1, hx2]
              simp [mem_oddFaceSet, hxI, hx2]
        have hEcard : (evenFaceSet I).card = n + 1 := by
          rw [hEeq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
        rw [dite_pos ⟨hcardI, hEcard⟩,
          faceOfFinset_eq_of_eq _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega) hEeq,
          faceOfFinset_eq_of_eq _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega) hOeq,
          hFaceErase p.1, hFaceErase p.2])

/-! ### Section 8: Addition, Cup Products, Homotopies on `K(ℤ/2, n)`, and `Mod2Cohomology` -/

/-- Pointwise addition of mod-2 `n`-cocycles on any simplicial set `X`. -/
def addCocycles {X : SSet.{0}} {n : ℕ}
    (a b : X ⟶ (cocycles (ZMod 2) n : SSet.{0})) :
    X ⟶ (cocycles (ZMod 2) n : SSet.{0}) where
  app m := TypeCat.ofHom fun x ↦
    ⟨⟨(a.app m x).1.1 + (b.app m x).1.1, fun α hα ↦ by
      simp [(a.app m x).1.2 α hα, (b.app m x).1.2 α hα]⟩, by
      change cobdry ((a.app m x).1.1 + (b.app m x).1.1) = 0
      rw [cobdry_add, (a.app m x).2, (b.app m x).2, add_zero]⟩
  naturality m m' θ := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext; apply Subtype.ext
    funext α
    have ha := congrArg (fun z ↦ z.1.1 α) (ConcreteCategory.congr_hom (a.naturality θ) x)
    have hb := congrArg (fun z ↦ z.1.1 α) (ConcreteCategory.congr_hom (b.naturality θ) x)
    simp only [ConcreteCategory.comp_apply] at ha hb
    change (a.app m' (X.map θ x)).1.1 α + (b.app m' (X.map θ x)).1.1 α =
      (a.app m x).1.1 (α ≫ θ.unop) + (b.app m x).1.1 (α ≫ θ.unop)
    rw [ha, hb]; rfl

@[simp]
lemma addCocycles_app_val {X : SSet.{0}} {n : ℕ}
    (a b : X ⟶ (cocycles (ZMod 2) n : SSet.{0})) {m : SimplexCategoryᵒᵖ} (x : X.obj m) :
    ((addCocycles a b).app m x).1.1 = (a.app m x).1.1 + (b.app m x).1.1 := rfl

/-- Constant zero `n`-cocycle on `X`. -/
def zeroCocycle (X : SSet.{0}) (n : ℕ) : X ⟶ (cocycles (ZMod 2) n : SSet.{0}) :=
  SSet.const (zeroVertex (ZMod 2) n)

@[simp]
lemma zeroCocycle_app_val (X : SSet.{0}) (n : ℕ) {m : SimplexCategoryᵒᵖ} (x : X.obj m) :
    ((zeroCocycle X n).app m x).1.1 = 0 := rfl

/-- Pointwise Alexander–Whitney cup product of mod-2 cocycles. -/
def cupKCocycles {X : SSet.{0}} {p q : ℕ}
    (a : X ⟶ (cocycles (ZMod 2) p : SSet.{0}))
    (b : X ⟶ (cocycles (ZMod 2) q : SSet.{0})) :
    X ⟶ (cocycles (ZMod 2) (p + q) : SSet.{0}) where
  app m := TypeCat.ofHom fun x ↦
    ⟨⟨cupKFun (p := p) (q := q) (k := 0) (N := p + q) rfl (a.app m x).1.1 (b.app m x).1.1,
      isNormalized_cupKFun (p := p) (q := q) (k := 0) (N := p + q) rfl
        (a.app m x).1.2 (b.app m x).1.2⟩, by
      change cobdry (cupKFun (p := p) (q := q) (k := 0) (N := p + q) rfl
        (a.app m x).1.1 (b.app m x).1.1) = 0
      rw [cobdry_cupKFun_zero, (a.app m x).2, (b.app m x).2, cupKFun_zero_left,
        cupKFun_zero_right, add_zero]⟩
  naturality m m' θ := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext; apply Subtype.ext
    funext β
    have ha : (a.app m' (X.map θ x)).1.1 = fun α ↦ (a.app m x).1.1 (α ≫ θ.unop) := by
      funext α
      exact congrArg (fun z ↦ z.1.1 α) (ConcreteCategory.congr_hom (a.naturality θ) x)
    have hb : (b.app m' (X.map θ x)).1.1 = fun α ↦ (b.app m x).1.1 (α ≫ θ.unop) := by
      funext α
      exact congrArg (fun z ↦ z.1.1 α) (ConcreteCategory.congr_hom (b.naturality θ) x)
    change cupKFun (p := p) (q := q) (k := 0) (N := p + q) rfl
        (a.app m' (X.map θ x)).1.1 (b.app m' (X.map θ x)).1.1 β =
      cupKFun (p := p) (q := q) (k := 0) (N := p + q) rfl
        (a.app m x).1.1 (b.app m x).1.1 (β ≫ θ.unop)
    rw [ha, hb, cupKFun_comp]

private lemma bot_prod_hom_ext {X Y : SSet.{0}}
    (f g : ((⊥ : X.Subcomplex) : SSet.{0}) ⊗ (Δ[1] : SSet.{0}) ⟶ Y) : f = g :=
  NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun p ↦ p.1.2.elim)

/-- Reflexive simplicial homotopy on arbitrary morphisms. -/
def homotopyRefl {X Y : SSet.{0}} (f : X ⟶ Y) : SSet.Homotopy f f :=
  SSet.RelativeMorphism.Homotopy.refl (SSet.RelativeMorphism.botEquiv.symm f)

/-- Simplicial homotopy from equality. -/
def homotopyOfEq {X Y : SSet.{0}} {f g : X ⟶ Y} (h : f = g) : SSet.Homotopy f g :=
  SSet.RelativeMorphism.Homotopy.ofEq (congrArg SSet.RelativeMorphism.botEquiv.symm h)

/-- Precomposition of a simplicial homotopy. -/
def homotopyWhiskerLeft {X Y Z : SSet.{0}} (f : X ⟶ Y) {g₁ g₂ : Y ⟶ Z}
    (H : SSet.Homotopy g₁ g₂) : SSet.Homotopy (f ≫ g₁) (f ≫ g₂) :=
  SSet.RelativeMorphism.Homotopy.precomp H (SSet.RelativeMorphism.botEquiv.symm f) (by simp)

/-- Postcomposition of a simplicial homotopy. -/
def homotopyWhiskerRight {X Y Z : SSet.{0}} {f₁ f₂ : X ⟶ Y}
    (H : SSet.Homotopy f₁ f₂) (g : Y ⟶ Z) : SSet.Homotopy (f₁ ≫ g) (f₂ ≫ g) :=
  SSet.RelativeMorphism.Homotopy.postcomp H (SSet.RelativeMorphism.botEquiv.symm g) (by simp)

/-- Pointwise sum of simplicial homotopies into `K(ℤ/2, n)`. -/
def addCocycles_homotopy {X : SSet.{0}} {n : ℕ}
    {a₁ a₂ b₁ b₂ : X ⟶ (cocycles (ZMod 2) n : SSet.{0})}
    (ha : SSet.Homotopy a₁ a₂) (hb : SSet.Homotopy b₁ b₂) :
    SSet.Homotopy (addCocycles a₁ b₁) (addCocycles a₂ b₂) where
  h := addCocycles ha.h hb.h
  h₀ := by
    refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    apply Subtype.ext; apply Subtype.ext
    funext α
    have h1 := congrArg (fun z ↦ z.1.1 α) (ConcreteCategory.congr_hom (congr_app ha.h₀ m) x)
    have h2 := congrArg (fun z ↦ z.1.1 α) (ConcreteCategory.congr_hom (congr_app hb.h₀ m) x)
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h1 h2
    change (ha.h.app m (ι₀.app m x)).1.1 α + (hb.h.app m (ι₀.app m x)).1.1 α =
      (a₁.app m x).1.1 α + (b₁.app m x).1.1 α
    rw [h1, h2]
  h₁ := by
    refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    apply Subtype.ext; apply Subtype.ext
    funext α
    have h1 := congrArg (fun z ↦ z.1.1 α) (ConcreteCategory.congr_hom (congr_app ha.h₁ m) x)
    have h2 := congrArg (fun z ↦ z.1.1 α) (ConcreteCategory.congr_hom (congr_app hb.h₁ m) x)
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h1 h2
    change (ha.h.app m (ι₁.app m x)).1.1 α + (hb.h.app m (ι₁.app m x)).1.1 α =
      (a₂.app m x).1.1 α + (b₂.app m x).1.1 α
    rw [h1, h2]
  rel := bot_prod_hom_ext _ _

/-- Explicit symmetry of simplicial homotopy into `K(ℤ/2, n)` (via `a + b + H`). -/
def cocycleHomotopySymm {X : SSet.{0}} {n : ℕ}
    {a b : X ⟶ (cocycles (ZMod 2) n : SSet.{0})} (H : SSet.Homotopy a b) :
    SSet.Homotopy b a where
  h := addCocycles (addCocycles (fst _ _ ≫ a) (fst _ _ ≫ b)) H.h
  h₀ := by
    refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    apply Subtype.ext; apply Subtype.ext
    funext α
    have h0 := congrArg (fun z ↦ z.1.1 α) (ConcreteCategory.congr_hom (congr_app H.h₀ m) x)
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h0
    change ((a.app m x).1.1 α + (b.app m x).1.1 α) + (H.h.app m (ι₀.app m x)).1.1 α = (b.app m x).1.1 α
    rw [h0, add_comm ((a.app m x).1.1 α), add_assoc, zmod2_add_self, add_zero]
  h₁ := by
    refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    apply Subtype.ext; apply Subtype.ext
    funext α
    have h1 := congrArg (fun z ↦ z.1.1 α) (ConcreteCategory.congr_hom (congr_app H.h₁ m) x)
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h1
    change ((a.app m x).1.1 α + (b.app m x).1.1 α) + (H.h.app m (ι₁.app m x)).1.1 α = (a.app m x).1.1 α
    rw [h1, add_assoc, zmod2_add_self, add_zero]
  rel := bot_prod_hom_ext _ _

/-- Explicit transitivity of simplicial homotopy into `K(ℤ/2, n)` (via `H₁ + b + H₂`). -/
def cocycleHomotopyTrans {X : SSet.{0}} {n : ℕ}
    {a b c : X ⟶ (cocycles (ZMod 2) n : SSet.{0})}
    (H₁ : SSet.Homotopy a b) (H₂ : SSet.Homotopy b c) :
    SSet.Homotopy a c where
  h := addCocycles H₁.h (addCocycles (fst _ _ ≫ b) H₂.h)
  h₀ := by
    refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    apply Subtype.ext; apply Subtype.ext
    funext α
    have h1 := congrArg (fun z ↦ z.1.1 α) (ConcreteCategory.congr_hom (congr_app H₁.h₀ m) x)
    have h2 := congrArg (fun z ↦ z.1.1 α) (ConcreteCategory.congr_hom (congr_app H₂.h₀ m) x)
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h1 h2
    change (H₁.h.app m (ι₀.app m x)).1.1 α + ((b.app m x).1.1 α + (H₂.h.app m (ι₀.app m x)).1.1 α) = (a.app m x).1.1 α
    rw [h1, h2, zmod2_add_self, add_zero]
  h₁ := by
    refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    apply Subtype.ext; apply Subtype.ext
    funext α
    have h1 := congrArg (fun z ↦ z.1.1 α) (ConcreteCategory.congr_hom (congr_app H₁.h₁ m) x)
    have h2 := congrArg (fun z ↦ z.1.1 α) (ConcreteCategory.congr_hom (congr_app H₂.h₁ m) x)
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h1 h2
    change (H₁.h.app m (ι₁.app m x)).1.1 α + ((b.app m x).1.1 α + (H₂.h.app m (ι₁.app m x)).1.1 α) = (c.app m x).1.1 α
    rw [h1, h2, ← add_assoc, zmod2_add_self, zero_add]
  rel := bot_prod_hom_ext _ _

/-- Explicit simplicial homotopy between two `(n + 1)`-cocycles `a, b : X ⟶ K(ℤ/2, n + 1)` whose
sum is the coboundary of a normalized `n`-cochain `u : X ⟶ cochains (ZMod 2) n`. -/
def homotopyOfCoboundary {X : SSet.{0}} {n : ℕ}
    {a b : X ⟶ (cocycles (ZMod 2) (n + 1) : SSet.{0})}
    (u : X ⟶ cochains (ZMod 2) n)
    (hu : ∀ (m : SimplexCategoryᵒᵖ) (x : X.obj m),
      (a.app m x).1.1 + (b.app m x).1.1 = cobdry (u.app m x).1) :
    SSet.Homotopy a b := by
  let χ : {m : SimplexCategory} → (Δ[1] : SSet.{0}).obj (op m) → (⦋0⦌ ⟶ m) → ZMod 2 :=
    fun γ α ↦ if (stdSimplex.objEquiv γ).toOrderHom (α.toOrderHom 0) = 1 then 1 else 0
  have hχ_norm : ∀ {m : SimplexCategory} (γ : (Δ[1] : SSet.{0}).obj (op m)),
      IsNormalized (ZMod 2) (χ γ) := fun γ α hα ↦ by
    exfalso; apply hα
    rw [SimplexCategory.mono_iff_injective]
    intro i j _; exact Subsingleton.elim (α := Fin 1) i j
  let wFun : {m : SimplexCategory} → (X ⊗ (Δ[1] : SSet.{0})).obj (op m) →
      (⦋n⦌ ⟶ m) → ZMod 2 :=
    fun p ↦ cupKFun (p := n) (q := 0) (k := 0) (N := n) rfl (u.app _ p.1).1 (χ p.2)
  have hw_norm : ∀ {m : SimplexCategory} (p : (X ⊗ (Δ[1] : SSet.{0})).obj (op m)),
      IsNormalized (ZMod 2) (wFun p) := fun p ↦
    isNormalized_cupKFun rfl (u.app _ p.1).2 (hχ_norm p.2)
  have hw_nat : ∀ {m m' : SimplexCategory} (θ : m' ⟶ m)
      (p : (X ⊗ (Δ[1] : SSet.{0})).obj (op m)) (α : ⦋n⦌ ⟶ m'),
      wFun ((X ⊗ (Δ[1] : SSet.{0})).map θ.op p) α = wFun p (α ≫ θ) := by
    intro m m' θ p α
    change cupKFun rfl (u.app (op m') (X.map θ.op p.1)).1 (χ ((Δ[1] : SSet.{0}).map θ.op p.2)) α = _
    have hu_nat : (u.app (op m') (X.map θ.op p.1)).1 = fun γ ↦ (u.app (op m) p.1).1 (γ ≫ θ) := by
      funext γ
      exact congrArg (fun z ↦ z.1 γ) (ConcreteCategory.congr_hom (u.naturality θ.op) p.1)
    have hχ_nat : χ ((Δ[1] : SSet.{0}).map θ.op p.2) = fun γ ↦ χ p.2 (γ ≫ θ) := by
      funext γ; rfl
    rw [hu_nat, hχ_nat, cupKFun_comp]
  let H : X ⊗ (Δ[1] : SSet.{0}) ⟶ (cocycles (ZMod 2) (n + 1) : SSet.{0}) :=
    { app := fun m ↦ TypeCat.ofHom fun p ↦
        ⟨⟨(a.app m p.1).1.1 + cobdry (wFun p), fun α hα ↦ by
          simp [(a.app m p.1).1.2 α hα, isNormalized_cobdry (hw_norm p) α hα]⟩, by
          change cobdry ((a.app m p.1).1.1 + cobdry (wFun p)) = 0
          rw [cobdry_add, (a.app m p.1).2, cobdry_cobdry, add_zero]⟩
      naturality := fun m m' θ ↦ by
        apply ConcreteCategory.hom_ext
        intro p
        apply Subtype.ext; apply Subtype.ext
        funext β
        have ha_nat : (a.app m' (X.map θ p.1)).1.1 β = (a.app m p.1).1.1 (β ≫ θ.unop) :=
          congrArg (fun z ↦ z.1.1 β) (ConcreteCategory.congr_hom (a.naturality θ) p.1)
        have hw_c : cobdry (wFun ((X ⊗ (Δ[1] : SSet.{0})).map θ p)) β =
            cobdry (wFun p) (β ≫ θ.unop) := by
          rw [← cobdry_comp]
          congr 1; funext α; exact hw_nat θ.unop p α
        change (a.app m' (X.map θ p.1)).1.1 β + cobdry (wFun ((X ⊗ (Δ[1] : SSet.{0})).map θ p)) β =
          (a.app m p.1).1.1 (β ≫ θ.unop) + cobdry (wFun p) (β ≫ θ.unop)
        rw [ha_nat, hw_c] }
  refine
    { h := H
      h₀ := ?_
      h₁ := ?_
      rel := bot_prod_hom_ext _ _ }
  · refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    apply Subtype.ext; apply Subtype.ext
    have hw0 : wFun ((ι₀.app m x : (X ⊗ (Δ[1] : SSet.{0})).obj m)) = 0 := by
      funext α
      change cupKFun (p := n) (q := 0) (k := 0) (N := n) rfl (u.app m x).1 _ α = 0
      rw [cupKFun_zero_eq_awCup]
      have hχ0 : χ (ι₀.app m x).2 (backFace n 0 ≫ α) = 0 := by
        have h0 : (stdSimplex.objEquiv (ι₀.app m x).2).toOrderHom ((backFace n 0 ≫ α).toOrderHom 0) = 0 := by
          have hsnd : (ι₀.app m x).2 = (SSet.const (stdSimplex.obj₀Equiv.{0}.symm 0)).app m x := rfl
          rw [hsnd]
          rfl
        change (if (stdSimplex.objEquiv (ι₀.app m x).2).toOrderHom ((backFace n 0 ≫ α).toOrderHom 0) = 1
          then (1 : ZMod 2) else 0) = 0
        rw [h0]; decide
      rw [hχ0, mul_zero]
    change (a.app m x).1.1 + cobdry (wFun (ι₀.app m x)) = (a.app m x).1.1
    rw [hw0, show cobdry (0 : (⦋n⦌ ⟶ m.unop) → ZMod 2) = 0 from by funext β; simp [cobdry],
      add_zero]
  · refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    apply Subtype.ext; apply Subtype.ext
    have hw1 : wFun ((ι₁.app m x : (X ⊗ (Δ[1] : SSet.{0})).obj m)) = (u.app m x).1 := by
      funext α
      change cupKFun (p := n) (q := 0) (k := 0) (N := n) rfl (u.app m x).1 _ α = (u.app m x).1 α
      rw [cupKFun_zero_eq_awCup]
      have hχ1 : χ (ι₁.app m x).2 (backFace n 0 ≫ α) = 1 := by
        have h1 : (stdSimplex.objEquiv (ι₁.app m x).2).toOrderHom ((backFace n 0 ≫ α).toOrderHom 0) = 1 := by
          have hsnd : (ι₁.app m x).2 = (SSet.const (stdSimplex.obj₀Equiv.{0}.symm 1)).app m x := rfl
          rw [hsnd]
          rfl
        change (if (stdSimplex.objEquiv (ι₁.app m x).2).toOrderHom ((backFace n 0 ≫ α).toOrderHom 0) = 1
          then (1 : ZMod 2) else 0) = 1
        rw [h1]; rfl
      have hFront : frontFace n 0 = 𝟙 ⦋n⦌ := by ext i; rfl
      rw [hχ1, mul_one, hFront, Category.id_comp]
    change (a.app m x).1.1 + cobdry (wFun (ι₁.app m x)) = (b.app m x).1.1
    rw [hw1, ← hu m x]
    funext β
    simp only [Pi.add_apply]
    rw [← add_assoc, zmod2_add_self, zero_add]

/-- **Homotopy Additivity of ALL Mod-2 Steenrod Squares**: for EVERY `i n : ℕ` and any two
cocycles `a b : X ⟶ K(ℤ/2, n)`, `Sq^i(a + b)` is simplicially homotopic to `Sq^i(a) + Sq^i(b)`,
with explicit coboundary witness `a ⌣_{n - i + 1} b`. -/
theorem steenrodSq_add_homotopy {X : SSet.{0}} (i n : ℕ)
    (a b : X ⟶ (cocycles (ZMod 2) n : SSet.{0})) :
    Nonempty (SSet.Homotopy
      (addCocycles a b ≫ steenrodSq i n)
      (addCocycles (a ≫ steenrodSq i n) (b ≫ steenrodSq i n))) := by
  by_cases hi0 : i = 0
  · subst hi0
    rw [steenrodSq_zero, Category.comp_id, Category.comp_id, Category.comp_id]
    exact ⟨homotopyRefl _⟩
  · by_cases hle : i ≤ n
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      let k : ℕ := n - (i' + 1)
      let u : X ⟶ cochains (ZMod 2) (n + i') :=
        { app := fun m ↦ TypeCat.ofHom fun x ↦
            ⟨cupKFun (p := n) (q := n) (k := k + 1) (N := n + i') (by omega)
                (a.app m x).1.1 (b.app m x).1.1,
              isNormalized_cupKFun (by omega) (a.app m x).1.2 (b.app m x).1.2⟩
          naturality := fun m m' θ ↦ by
            apply ConcreteCategory.hom_ext
            intro x
            apply Subtype.ext
            funext β
            have ha : (a.app m' (X.map θ x)).1.1 = fun α ↦ (a.app m x).1.1 (α ≫ θ.unop) := by
              funext α; exact congrArg (fun z ↦ z.1.1 α) (ConcreteCategory.congr_hom (a.naturality θ) x)
            have hb : (b.app m' (X.map θ x)).1.1 = fun α ↦ (b.app m x).1.1 (α ≫ θ.unop) := by
              funext α; exact congrArg (fun z ↦ z.1.1 α) (ConcreteCategory.congr_hom (b.naturality θ) x)
            change cupKFun (by omega) (a.app m' (X.map θ x)).1.1 (b.app m' (X.map θ x)).1.1 β =
              cupKFun (by omega) (a.app m x).1.1 (b.app m x).1.1 (β ≫ θ.unop)
            rw [ha, hb, cupKFun_comp] }
      refine ⟨homotopyOfCoboundary u fun m x ↦ ?_⟩
      have hCob := cobdry_cupKFun_succ (p := n) (q := n) (k := k) (N := n + i') (by omega)
        (a.app m x).1.1 (b.app m x).1.1
      rw [(a.app m x).2, (b.app m x).2, cupKFun_zero_left, cupKFun_zero_right, zero_add, zero_add] at hCob
      change steenrodSqFun (i' + 1) n ((a.app m x).1.1 + (b.app m x).1.1) +
        (steenrodSqFun (i' + 1) n (a.app m x).1.1 + steenrodSqFun (i' + 1) n (b.app m x).1.1) = _
      simp only [steenrodSqFun, hle, ↓reduceDIte]
      change cupKFun (p := n) (q := n) (k := k) (N := n + (i' + 1)) (by omega)
          ((a.app m x).1.1 + (b.app m x).1.1) ((a.app m x).1.1 + (b.app m x).1.1) +
        (cupKFun (p := n) (q := n) (k := k) (N := n + (i' + 1)) (by omega)
          (a.app m x).1.1 (a.app m x).1.1 +
          cupKFun (p := n) (q := n) (k := k) (N := n + (i' + 1)) (by omega)
          (b.app m x).1.1 (b.app m x).1.1) = _
      rw [cupKFun_add_left, cupKFun_add_right, cupKFun_add_right]
      change _ = cobdry (cupKFun (p := n) (q := n) (k := k + 1) (N := n + i') (by omega)
        (a.app m x).1.1 (b.app m x).1.1)
      rw [hCob]
      funext β
      simp only [Pi.add_apply]
      have h1 : ∀ u v w t : ZMod 2, ((u + v) + (w + t)) + (u + t) = v + w := fun u v w t ↦ by
        fin_cases u <;> fin_cases v <;> fin_cases w <;> fin_cases t <;> rfl
      exact h1 _ _ _ _
    · have hgt : n < i := not_le.1 hle
      have hEq : addCocycles a b ≫ steenrodSq i n =
          addCocycles (a ≫ steenrodSq i n) (b ≫ steenrodSq i n) := by
        rw [steenrodSq_of_gt hgt]
        refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
        apply Subtype.ext; apply Subtype.ext
        funext β; change (0 : ZMod 2) = 0 + 0; simp
      rw [hEq]
      exact ⟨homotopyRefl _⟩

/-- **Graded commutativity of the mod-2 cup product up to simplicial homotopy** (immediate
corollary of `cobdry_cupKFun_succ` at `k = 0`, using `a ⌣₁ b` as coboundary witness). -/
theorem cupKCocycles_comm_homotopy {X : SSet.{0}} {p q : ℕ} (hpq : 1 ≤ p + q)
    (a : X ⟶ (cocycles (ZMod 2) p : SSet.{0}))
    (b : X ⟶ (cocycles (ZMod 2) q : SSet.{0})) :
    Nonempty (SSet.Homotopy
      (cupKCocycles a b)
      (cupKCocycles b a ≫ eqToHom (by rw [add_comm]))) := by
  obtain ⟨r, hr⟩ : ∃ r, p + q = r + 1 := ⟨p + q - 1, by omega⟩
  let u : X ⟶ cochains (ZMod 2) r :=
    { app := fun m ↦ TypeCat.ofHom fun x ↦
        ⟨cupKFun (p := p) (q := q) (k := 1) (N := r) (by omega) (a.app m x).1.1 (b.app m x).1.1,
          isNormalized_cupKFun (by omega) (a.app m x).1.2 (b.app m x).1.2⟩
      naturality := fun m m' θ ↦ by
        apply ConcreteCategory.hom_ext; intro x; apply Subtype.ext; funext β
        have ha : (a.app m' (X.map θ x)).1.1 = fun α ↦ (a.app m x).1.1 (α ≫ θ.unop) := by
          funext α; exact congrArg (fun z ↦ z.1.1 α) (ConcreteCategory.congr_hom (a.naturality θ) x)
        have hb : (b.app m' (X.map θ x)).1.1 = fun α ↦ (b.app m x).1.1 (α ≫ θ.unop) := by
          funext α; exact congrArg (fun z ↦ z.1.1 α) (ConcreteCategory.congr_hom (b.naturality θ) x)
        change cupKFun (by omega) (a.app m' (X.map θ x)).1.1 (b.app m' (X.map θ x)).1.1 β =
          cupKFun (by omega) (a.app m x).1.1 (b.app m x).1.1 (β ≫ θ.unop)
        rw [ha, hb, cupKFun_comp] }
  let a' : X ⟶ (cocycles (ZMod 2) (r + 1) : SSet.{0}) :=
    cupKCocycles a b ≫ eqToHom (by rw [hr])
  let b' : X ⟶ (cocycles (ZMod 2) (r + 1) : SSet.{0}) :=
    cupKCocycles b a ≫ eqToHom (by rw [add_comm, hr])
  have hH : SSet.Homotopy a' b' := homotopyOfCoboundary u fun m x ↦ by
    have hCob := cobdry_cupKFun_succ (p := p) (q := q) (k := 0) (N := r) (by omega)
      (a.app m x).1.1 (b.app m x).1.1
    have hCob' : cobdry (cupKFun (p := p) (q := q) (k := 1) (N := r) (by omega)
        (a.app m x).1.1 (b.app m x).1.1) =
        cupKFun (p := p) (q := q) (k := 0) (N := r + 1) (by omega) (a.app m x).1.1 (b.app m x).1.1 +
        cupKFun (p := q) (q := p) (k := 0) (N := r + 1) (by omega) (b.app m x).1.1 (a.app m x).1.1 := by
      rw [hCob, (a.app m x).2, (b.app m x).2, cupKFun_zero_left, cupKFun_zero_right]
      funext β; simp only [Pi.add_apply, zero_add]
    funext β
    have hcast : ∀ {d₁ d₂ : ℕ} (hd : d₁ = d₂) (c : (cocycles (ZMod 2) d₁ : SSet.{0}).obj m)
        (γ : ⦋d₂⦌ ⟶ m.unop),
        ((eqToHom (by rw [hd]) : (cocycles (ZMod 2) d₁ : SSet.{0}) ⟶
            (cocycles (ZMod 2) d₂ : SSet.{0})).app m c).1.1 γ =
          c.1.1 (eqToHom (by rw [hd]) ≫ γ) := by
      intro d₁ d₂ hd c γ; subst hd; simp
    have hCupCast : ∀ {p' q' N₁ N₂ : ℕ} (hEq : N₁ = N₂) (h1 : p' + q' = N₁ + 0) (h2 : p' + q' = N₂ + 0)
        (f₁ : (⦋p'⦌ ⟶ m.unop) → ZMod 2) (f₂ : (⦋q'⦌ ⟶ m.unop) → ZMod 2) (γ : ⦋N₂⦌ ⟶ m.unop),
        cupKFun h1 f₁ f₂ (eqToHom (by rw [hEq]) ≫ γ) = cupKFun h2 f₁ f₂ γ := by
      intro p' q' N₁ N₂ hEq h1 h2 f₁ f₂ γ; subst hEq; simp
    have hVal : (a'.app m x).1.1 β + (b'.app m x).1.1 β =
        cupKFun (p := p) (q := q) (k := 0) (N := r + 1) (by omega) (a.app m x).1.1 (b.app m x).1.1 β +
        cupKFun (p := q) (q := p) (k := 0) (N := r + 1) (by omega) (b.app m x).1.1 (a.app m x).1.1 β := by
      dsimp only [a', b']
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
      rw [hcast hr, hcast (by rw [add_comm, hr])]
      change cupKFun (p := p) (q := q) (k := 0) (N := p + q) rfl (a.app m x).1.1 (b.app m x).1.1
          (eqToHom (by rw [hr]) ≫ β) +
        cupKFun (p := q) (q := p) (k := 0) (N := q + p) rfl (b.app m x).1.1 (a.app m x).1.1
          (eqToHom (by rw [add_comm, hr]) ≫ β) = _
      rw [hCupCast hr, hCupCast (by rw [add_comm, hr])]
    change (a'.app m x).1.1 β + (b'.app m x).1.1 β =
      cobdry (cupKFun (p := p) (q := q) (k := 1) (N := r) (by omega)
        (a.app m x).1.1 (b.app m x).1.1) β
    rw [hVal, hCob']; rfl
  exact ⟨{
    h := hH.h ≫ eqToHom (by rw [hr])
    h₀ := by rw [← Category.assoc, hH.h₀]; simp [a']
    h₁ := by rw [← Category.assoc, hH.h₁]; simp [b']
    rel := bot_prod_hom_ext _ _ }⟩

/-- Simplicial homotopy is an equivalence relation on maps into `K(ℤ/2, n)`. -/
def cocycleSetoid (X : SSet.{0}) (n : ℕ) :
    Setoid (X ⟶ (cocycles (ZMod 2) n : SSet.{0})) where
  r a b := Nonempty (SSet.Homotopy a b)
  iseqv :=
    { refl := fun a ↦ ⟨homotopyRefl a⟩
      symm := fun ⟨h⟩ ↦ ⟨cocycleHomotopySymm h⟩
      trans := fun ⟨h₁⟩ ⟨h₂⟩ ↦ ⟨cocycleHomotopyTrans h₁ h₂⟩ }

/-- Simplicial mod-2 cohomology `H^n(X; ℤ/2) := [X, K(ℤ/2, n)]` as homotopy classes of
normalized cocycles. -/
def Mod2Cohomology (X : SSet.{0}) (n : ℕ) : Type :=
  Quotient (cocycleSetoid X n)

instance (X : SSet.{0}) (n : ℕ) : AddCommGroup (Mod2Cohomology X n) :=
  letI : Zero (Mod2Cohomology X n) := ⟨Quotient.mk (cocycleSetoid X n) (zeroCocycle X n)⟩
  letI : Add (Mod2Cohomology X n) :=
    ⟨Quotient.lift₂ (fun a b ↦ Quotient.mk (cocycleSetoid X n) (addCocycles a b))
      fun _ _ _ _ ⟨ha⟩ ⟨hb⟩ ↦ Quotient.sound ⟨addCocycles_homotopy ha hb⟩⟩
  letI : Neg (Mod2Cohomology X n) := ⟨id⟩
  { add_assoc := fun x y z ↦ Quotient.inductionOn₃ x y z fun a b c ↦ by
      apply Quotient.sound; refine ⟨homotopyOfEq ?_⟩
      refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun u ↦ ?_)
      apply Subtype.ext; apply Subtype.ext; funext α; exact add_assoc _ _ _
    zero_add := fun x ↦ Quotient.inductionOn x fun a ↦ by
      apply Quotient.sound; refine ⟨homotopyOfEq ?_⟩
      refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun u ↦ ?_)
      apply Subtype.ext; apply Subtype.ext; funext α; exact zero_add _
    add_zero := fun x ↦ Quotient.inductionOn x fun a ↦ by
      apply Quotient.sound; refine ⟨homotopyOfEq ?_⟩
      refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun u ↦ ?_)
      apply Subtype.ext; apply Subtype.ext; funext α; exact add_zero _
    add_comm := fun x y ↦ Quotient.inductionOn₂ x y fun a b ↦ by
      apply Quotient.sound; refine ⟨homotopyOfEq ?_⟩
      refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun u ↦ ?_)
      apply Subtype.ext; apply Subtype.ext; funext α; exact add_comm _ _
    neg_add_cancel := fun x ↦ Quotient.inductionOn x fun a ↦ by
      apply Quotient.sound; refine ⟨homotopyOfEq ?_⟩
      refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun u ↦ ?_)
      apply Subtype.ext; apply Subtype.ext; funext α; exact zmod2_add_self _
    nsmul := nsmulRec
    zsmul := zsmulRec }

/-- Contravariant pullback on `Mod2Cohomology` induced by any morphism `f : X ⟶ Y`. -/
def mod2CohomologyMap {X Y : SSet.{0}} (f : X ⟶ Y) (n : ℕ) :
    Mod2Cohomology Y n →+ Mod2Cohomology X n where
  toFun := Quotient.lift (fun a ↦ Quotient.mk (cocycleSetoid X n) (f ≫ a))
    fun _ _ ⟨h⟩ ↦ Quotient.sound ⟨homotopyWhiskerLeft f h⟩
  map_zero' := by
    apply Quotient.sound; refine ⟨homotopyOfEq ?_⟩
    refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    apply Subtype.ext; apply Subtype.ext; rfl
  map_add' := fun x y ↦ Quotient.inductionOn₂ x y fun a b ↦ by
    apply Quotient.sound; refine ⟨homotopyOfEq ?_⟩
    refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun u ↦ ?_)
    apply Subtype.ext; apply Subtype.ext; rfl

/-- **Natural additive Steenrod squares on simplicial mod-2 cohomology:**
`mod2CohomologySq X i n : Mod2Cohomology X n →+ Mod2Cohomology X (n + i)` for all `X, i, n`. -/
def mod2CohomologySq (X : SSet.{0}) (i n : ℕ) :
    Mod2Cohomology X n →+ Mod2Cohomology X (n + i) where
  toFun := Quotient.lift (fun a ↦ Quotient.mk (cocycleSetoid X (n + i)) (a ≫ steenrodSq i n))
    fun _ _ ⟨h⟩ ↦ Quotient.sound ⟨homotopyWhiskerRight h (steenrodSq i n)⟩
  map_zero' := by
    apply Quotient.sound; refine ⟨homotopyOfEq ?_⟩
    refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    apply Subtype.ext; apply Subtype.ext
    change steenrodSqFun i n 0 = 0
    unfold steenrodSqFun
    split_ifs with h
    · exact cupKFun_zero_left (by omega) 0
    · rfl
  map_add' := fun x y ↦ Quotient.inductionOn₂ x y fun a b ↦
    Quotient.sound (steenrodSq_add_homotopy i n a b)

theorem mod2CohomologySq_natural {X Y : SSet.{0}} (f : X ⟶ Y) (i n : ℕ)
    (x : Mod2Cohomology Y n) :
    mod2CohomologyMap f (n + i) (mod2CohomologySq Y i n x) =
      mod2CohomologySq X i n (mod2CohomologyMap f n x) := by
  refine Quotient.inductionOn x fun a ↦ ?_
  apply Quotient.sound
  exact ⟨homotopyOfEq (Category.assoc f a (steenrodSq i n))⟩

theorem mod2CohomologySq_zero (X : SSet.{0}) (n : ℕ) (x : Mod2Cohomology X n) :
    mod2CohomologySq X 0 n x = x := by
  refine Quotient.inductionOn x fun a ↦ ?_
  apply Quotient.sound
  rw [steenrodSq_zero, Category.comp_id]

theorem mod2CohomologySq_of_gt (X : SSet.{0}) {i n : ℕ} (h : n < i) (x : Mod2Cohomology X n) :
    mod2CohomologySq X i n x = 0 := by
  refine Quotient.inductionOn x fun a ↦ ?_
  apply Quotient.sound
  rw [steenrodSq_of_gt h]
  refine ⟨homotopyOfEq ?_⟩
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun u ↦ ?_)
  apply Subtype.ext; apply Subtype.ext; rfl

/-! ### Section 9: Strict Iterated Suspension Stability on `W ⊗ Δ[m]` -/

/-- The fundamental `m`-cocycle `u_m : Δ[m] ⟶ K(ℤ/2, m)`. -/
def fundamentalDeltaCocycle (m : ℕ) : (Δ[m] : SSet.{0}) ⟶ (cocycles (ZMod 2) m : SSet.{0}) :=
  yonedaEquiv.symm
    ⟨⟨fun α ↦ if α = 𝟙 ⦋m⦌ then 1 else 0, fun α hα ↦ by
      have hne : α ≠ 𝟙 ⦋m⦌ := fun h ↦ hα (h ▸ inferInstance)
      simp [hne]⟩, by
      funext β
      have hnot : ¬ Mono β := fun hm ↦ by
        have := SimplexCategory.len_le_of_mono β
        simp only at this; omega
      have hnorm : IsNormalized (ZMod 2)
          (fun α : ⦋m⦌ ⟶ ⦋m⦌ ↦ if α = 𝟙 ⦋m⦌ then (1 : ZMod 2) else 0) :=
        fun α hα ↦ by simp [show α ≠ 𝟙 ⦋m⦌ from fun h ↦ hα (h ▸ inferInstance)]
      exact isNormalized_cobdry hnorm β hnot⟩

lemma fundamentalDeltaCocycle_app_val (m : ℕ) {k : SimplexCategory}
    (γ : (Δ[m] : SSet.{0}).obj (op k)) (α : ⦋m⦌ ⟶ k) :
    ((fundamentalDeltaCocycle m).app (op k) γ).1.1 α =
      if α ≫ stdSimplex.objEquiv γ = 𝟙 ⦋m⦌ then 1 else 0 := rfl

/-- The canonical `m`-fold suspension cocycle `σ^m(c) = p₁*(c) ⌣₀ p₂*(u_m)` on `W ⊗ Δ[m]`,
vanishing strictly on `W ⊗ ∂Δ[m]` (and on `{w₀} ⊗ Δ[m]` whenever `r ≥ 1`). -/
def suspCocycle {W : SSet.{0}} (m r : ℕ) (c : W ⟶ (cocycles (ZMod 2) r : SSet.{0})) :
    W ⊗ (Δ[m] : SSet.{0}) ⟶ (cocycles (ZMod 2) (r + m) : SSet.{0}) :=
  cupKCocycles (fst W (Δ[m] : SSet.{0}) ≫ c)
    (snd W (Δ[m] : SSet.{0}) ≫ fundamentalDeltaCocycle m)

lemma suspCocycle_app_val {W : SSet.{0}} (m r : ℕ) (c : W ⟶ (cocycles (ZMod 2) r : SSet.{0}))
    {k : SimplexCategory} (p : (W ⊗ (Δ[m] : SSet.{0})).obj (op k)) (β : ⦋r + m⦌ ⟶ k) :
    ((suspCocycle m r c).app (op k) p).1.1 β =
      (c.app (op k) p.1).1.1 (frontFace r m ≫ β) *
        if backFace r m ≫ β ≫ stdSimplex.objEquiv p.2 = 𝟙 ⦋m⦌ then 1 else 0 := by
  unfold suspCocycle cupKCocycles
  change cupKFun (p := r) (q := m) (k := 0) (N := r + m) rfl _ _ β = _
  rw [cupKFun_zero_eq_awCup]
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, fundamentalDeltaCocycle_app_val,
    Category.assoc]
  rfl

/-- `suspCocycle m r c` vanishes strictly on the boundary `W ⊗ ∂Δ[m]`. -/
theorem suspCocycle_vanishes_on_boundary {W : SSet.{0}} (m r : ℕ)
    (c : W ⟶ (cocycles (ZMod 2) r : SSet.{0})) :
    (𝟙 W ⊗ₘ (boundary.{0} m).ι) ≫ suspCocycle m r c = zeroCocycle _ (r + m) := by
  refine NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)
  obtain ⟨k⟩ := k
  apply Subtype.ext; apply Subtype.ext
  funext β
  change ((suspCocycle m r c).app (op k) (p.1, p.2.1)).1.1 β = 0
  rw [suspCocycle_app_val m r c (p := (p.1, p.2.1))]
  have hnot : backFace r m ≫ β ≫ stdSimplex.objEquiv p.2.1 ≠ 𝟙 ⦋m⦌ := by
    intro heq
    have hmem : stdSimplex.objEquiv.symm (backFace r m ≫ β ≫ stdSimplex.objEquiv p.2.1) ∈
        (boundary.{0} m).obj (op ⦋m⦌) :=
      (boundary.{0} m).map (backFace r m ≫ β).op p.2.2
    rw [heq] at hmem
    exact (show ¬ Function.Surjective (stdSimplex.asOrderHom (stdSimplex.objEquiv.symm (𝟙 ⦋m⦌)))
      from hmem) (fun j ↦ ⟨j, rfl⟩)
  simp [hnot]

/-- For `r ≥ 1`, `suspCocycle m r c` vanishes strictly on `{w₀} ⊗ Δ[m]`. -/
theorem suspCocycle_vanishes_on_basepoint {U W : SSet.{0}} (w₀ : W _⦋0⦌) (m : ℕ) {r : ℕ}
    (hr : 1 ≤ r) (c : W ⟶ (cocycles (ZMod 2) r : SSet.{0})) :
    (SSet.const (X := U) w₀ ⊗ₘ 𝟙 (Δ[m] : SSet.{0})) ≫ suspCocycle m r c = zeroCocycle _ (r + m) := by
  refine NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)
  obtain ⟨k⟩ := k
  apply Subtype.ext; apply Subtype.ext
  funext β
  change ((suspCocycle m r c).app (op k) (W.map (SimplexCategory.const _ _ 0).op w₀, p.2)).1.1 β = 0
  rw [suspCocycle_app_val m r c (p := (W.map (SimplexCategory.const _ _ 0).op w₀, p.2))]
  have hnat := congrArg (fun z ↦ z.1.1 (frontFace r m ≫ β))
    (ConcreteCategory.congr_hom (c.naturality (SimplexCategory.const k ⦋0⦌ 0).op) w₀)
  simp only [ConcreteCategory.comp_apply] at hnat
  rw [hnat]
  have hnm : ¬ Mono ((frontFace r m ≫ β) ≫ SimplexCategory.const k ⦋0⦌ 0) := fun hm ↦ by
    have := SimplexCategory.len_le_of_mono ((frontFace r m ≫ β) ≫ SimplexCategory.const k ⦋0⦌ 0)
    change r ≤ 0 at this; omega
  change (c.app (op ⦋0⦌) w₀).1.1 ((frontFace r m ≫ β) ≫ SimplexCategory.const k ⦋0⦌ 0) * _ = 0
  rw [(c.app (op ⦋0⦌) w₀).1.2 _ hnm, zero_mul]

private def tailSet (r m i : ℕ) : Finset (Fin (r + m + i + 1)) :=
  Finset.univ.filter fun v ↦ r + i < v.1

private def initEmb (r m i : ℕ) : Fin (r + i + 1) ↪o Fin (r + m + i + 1) :=
  OrderEmbedding.ofStrictMono (fun v ↦ ⟨v.1, by omega⟩) (fun _ _ h ↦ h)

private lemma tail_pattern_iff {r m i : ℕ} (f : ⦋r + m + i⦌ ⟶ ⦋m⦌) :
    (backFace (r + i) m ≫ (eqToHom (by congr 1; omega) : ⦋r + i + m⦌ ⟶ ⦋r + m + i⦌) ≫ f = 𝟙 ⦋m⦌) ↔
      (∀ v : Fin (r + m + i + 1),
        (v.1 ≤ r + i → f.toOrderHom v = 0) ∧
        (r + i < v.1 → (f.toOrderHom v).1 = v.1 - (r + i))) := by
  have hcast : ∀ j : Fin (m + 1),
      ((eqToHom (by congr 1; omega) : ⦋r + i + m⦌ ⟶ ⦋r + m + i⦌).toOrderHom
        ⟨r + i + j.1, by change r + i + j.1 < r + i + m + 1; omega⟩) =
        ⟨r + i + j.1, by change r + i + j.1 < r + m + i + 1; omega⟩ := by
    intro j
    generalize_proofs h1 h2 h3
    revert h1 h2 h3
    have heq' : r + i + m = r + m + i := by omega
    rw [heq']; intro h1 h2 h3; rfl
  constructor
  · intro heq v
    have hval : ∀ j : Fin (m + 1),
        (f.toOrderHom ⟨r + i + j.1, by change r + i + j.1 < r + m + i + 1; omega⟩).1 = j.1 := by
      intro j
      have hj := congrArg (fun g : ⦋m⦌ ⟶ ⦋m⦌ ↦ (g.toOrderHom j).1) heq
      have hLHS : ((backFace (r + i) m ≫ (eqToHom (by congr 1; omega) : ⦋r + i + m⦌ ⟶ ⦋r + m + i⦌) ≫ f).toOrderHom j).1 =
          (f.toOrderHom ⟨r + i + j.1, by change r + i + j.1 < r + m + i + 1; omega⟩).1 := by
        change (f.toOrderHom ((eqToHom (by congr 1; omega) : ⦋r + i + m⦌ ⟶ ⦋r + m + i⦌).toOrderHom
          ⟨r + i + j.1, by change r + i + j.1 < r + i + m + 1; omega⟩)).1 = _
        rw [hcast j]
      rw [← hLHS, hj]; rfl
    constructor
    · intro hle
      have h0 : (f.toOrderHom ⟨r + i, by change r + i < r + m + i + 1; omega⟩).1 = 0 := hval ⟨0, by omega⟩
      have hmono : (f.toOrderHom v).1 ≤ (f.toOrderHom ⟨r + i, by change r + i < r + m + i + 1; omega⟩).1 :=
        f.toOrderHom.monotone (show v ≤ ⟨r + i, by omega⟩ from hle)
      exact Fin.ext (by change (f.toOrderHom v).1 = 0; omega)
    · intro hgt
      have hj := hval ⟨v.1 - (r + i), by omega⟩
      have hv : (⟨r + i + (v.1 - (r + i)), by omega⟩ : Fin (r + m + i + 1)) = v :=
        Fin.ext (by dsimp only; omega)
      rw [hv] at hj
      exact hj
  · intro h
    ext j
    have hjlt : j.1 < m + 1 := j.2
    change (f.toOrderHom ((eqToHom (by congr 1; omega) : ⦋r + i + m⦌ ⟶ ⦋r + m + i⦌).toOrderHom
      ⟨r + i + j.1, by change r + i + j.1 < r + i + m + 1; omega⟩)).1 = j.1
    rw [hcast ⟨j.1, hjlt⟩]
    change (f.toOrderHom ⟨r + i + j.1, by change r + i + j.1 < r + m + i + 1; omega⟩).1 = j.1
    by_cases hj0 : j.1 = 0
    · have h0 := (h ⟨r + i + j.1, by omega⟩).1 (by dsimp only; omega)
      rw [h0]; change 0 = j.1; omega
    · have h1 := (h ⟨r + i + j.1, by omega⟩).2 (by dsimp only; omega)
      dsimp only at h1; omega

/-- **Strict Iterated Suspension Stability of ALL Steenrod Squares (`Sq^i ∘ σ^m = σ^m ∘ Sq^i`)**:
For EVERY simplicial set `W : SSet.{0}`, EVERY `m r i : ℕ`, and EVERY `r`-cocycle `c`,
`suspCocycle m r c ≫ steenrodSq i (r + m)` equals `suspCocycle m (r + i) (c ≫ steenrodSq i r)`
**strictly on the nose**. -/
theorem suspCocycle_comp_steenrodSq {W : SSet.{0}} (m r i : ℕ)
    (c : W ⟶ (cocycles (ZMod 2) r : SSet.{0})) :
    suspCocycle m r c ≫ steenrodSq i (r + m) =
      suspCocycle m (r + i) (c ≫ steenrodSq i r) ≫
        (eqToHom (by rw [show r + i + m = r + m + i by omega]) :
          (cocycles (ZMod 2) (r + i + m) : SSet.{0}) ⟶
          (cocycles (ZMod 2) (r + m + i) : SSet.{0})) := by
  classical
  refine NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)
  obtain ⟨k⟩ := k
  apply Subtype.ext; apply Subtype.ext
  funext β
  have hcast :
      (((suspCocycle m (r + i) (c ≫ steenrodSq i r) ≫
        (eqToHom (by rw [show r + i + m = r + m + i by omega]) :
          (cocycles (ZMod 2) (r + i + m) : SSet.{0}) ⟶
          (cocycles (ZMod 2) (r + m + i) : SSet.{0}))).app (op k) p).1.1 β) =
      ((suspCocycle m (r + i) (c ≫ steenrodSq i r)).app (op k) p).1.1
        ((eqToHom (by congr 1; omega) : ⦋r + i + m⦌ ⟶ ⦋r + m + i⦌) ≫ β) := by
    have hEq : ∀ {d₁ d₂ : ℕ} (hd : d₁ = d₂) (z : (cocycles (ZMod 2) d₁ : SSet.{0}).obj (op k))
        (γ : ⦋d₂⦌ ⟶ k),
        ((eqToHom (by rw [hd]) : (cocycles (ZMod 2) d₁ : SSet.{0}) ⟶
            (cocycles (ZMod 2) d₂ : SSet.{0})).app (op k) z).1.1 γ =
          z.1.1 (eqToHom (by rw [hd]) ≫ γ) := by
      intro d₁ d₂ hd z γ; subst hd; simp
    exact hEq (by omega) _ β
  rw [hcast]
  change steenrodSqFun i (r + m) ((suspCocycle m r c).app (op k) p).1.1 β =
    ((suspCocycle m (r + i) (c ≫ steenrodSq i r)).app (op k) p).1.1
      ((eqToHom (by congr 1; omega) : ⦋r + i + m⦌ ⟶ ⦋r + m + i⦌) ≫ β)
  rw [suspCocycle_app_val]
  let f : ⦋r + m + i⦌ ⟶ ⦋m⦌ := β ≫ stdSimplex.objEquiv p.2
  have hBackEq : backFace (r + i) m ≫ (eqToHom (by congr 1; omega) : ⦋r + i + m⦌ ⟶ ⦋r + m + i⦌) ≫ f =
      backFace (r + i) m ≫ ((eqToHom (by congr 1; omega) : ⦋r + i + m⦌ ⟶ ⦋r + m + i⦌) ≫ β) ≫
        stdSimplex.objEquiv p.2 := by
    simp only [f, Category.assoc]
  have hFaceCond : ∀ (S : Finset (Fin (r + m + i + 1))) (hS : S.card = r + m + 1),
      (backFace r m ≫ faceOfFinset S hS ≫ f = 𝟙 ⦋m⦌) →
      (∀ v ∈ S, (f.toOrderHom v).1 ≥ 1 →
        ∀ w ∈ S, w ≠ v → f.toOrderHom w ≠ f.toOrderHom v) ∧
      (∀ j : Fin m, ∃ v ∈ S, (f.toOrderHom v).1 = j.1 + 1) := by
    intro S hS hEq
    have hVal : ∀ j : Fin (m + 1),
        (f.toOrderHom (S.orderEmbOfFin hS ⟨r + j.1, by omega⟩)).1 = j.1 := fun j ↦
      congrArg (fun g : ⦋m⦌ ⟶ ⦋m⦌ ↦ (g.toOrderHom j).1) hEq
    constructor
    · intro v hv hpos w hw hne hfeq
      obtain ⟨iv, hiv⟩ : ∃ iv, S.orderEmbOfFin hS iv = v := by
        have hv' : v ∈ (S : Set _) := hv
        rw [← Finset.range_orderEmbOfFin S hS] at hv'; exact hv'
      obtain ⟨iw, hiw⟩ : ∃ iw, S.orderEmbOfFin hS iw = w := by
        have hw' : w ∈ (S : Set _) := hw
        rw [← Finset.range_orderEmbOfFin S hS] at hw'; exact hw'
      have hiv_ge : r < iv.1 := by
        by_contra hle
        have h1 : (f.toOrderHom v).1 ≤ (f.toOrderHom (S.orderEmbOfFin hS ⟨r, by omega⟩)).1 := by
          rw [← hiv]
          exact f.toOrderHom.monotone ((S.orderEmbOfFin hS).monotone (by change iv.1 ≤ r; omega))
        have h0 := hVal ⟨0, by omega⟩
        simp only [Nat.add_zero] at h0; omega
      have hiw_ge : r < iw.1 := by
        by_contra hle
        have h1 : (f.toOrderHom w).1 ≤ (f.toOrderHom (S.orderEmbOfFin hS ⟨r, by omega⟩)).1 := by
          rw [← hiw]
          exact f.toOrderHom.monotone ((S.orderEmbOfFin hS).monotone (by change iw.1 ≤ r; omega))
        have h0 := hVal ⟨0, by omega⟩
        simp only [Nat.add_zero] at h0; rw [hfeq] at h1; omega
      have h1 := hVal ⟨iv.1 - r, by have := iv.2; omega⟩
      have h2 := hVal ⟨iw.1 - r, by have := iw.2; omega⟩
      have e1 : (⟨r + (iv.1 - r), by have := iv.2; omega⟩ : Fin (r + m + 1)) = iv :=
        Fin.ext (by dsimp only; omega)
      have e2 : (⟨r + (iw.1 - r), by have := iw.2; omega⟩ : Fin (r + m + 1)) = iw :=
        Fin.ext (by dsimp only; omega)
      rw [e1, hiv] at h1; rw [e2, hiw] at h2
      dsimp only at h1 h2
      have h3 : iv = iw := Fin.ext (by have := congrArg Fin.val hfeq; omega)
      exact hne (hiw.symm.trans (h3 ▸ hiv))
    · intro j
      exact ⟨S.orderEmbOfFin hS ⟨r + (j.1 + 1), by omega⟩,
        Finset.orderEmbOfFin_mem S hS _, hVal ⟨j.1 + 1, by omega⟩⟩
  change steenrodSqFun i (r + m) ((suspCocycle m r c).app (op k) p).1.1 β =
    steenrodSqFun i r (c.app (op k) p.1).1.1
      (frontFace (r + i) m ≫ (eqToHom (by congr 1; omega) : ⦋r + i + m⦌ ⟶ ⦋r + m + i⦌) ≫ β) *
      if backFace (r + i) m ≫ ((eqToHom (by congr 1; omega) : ⦋r + i + m⦌ ⟶ ⦋r + m + i⦌) ≫ β) ≫
          stdSimplex.objEquiv p.2 = 𝟙 ⦋m⦌ then 1 else 0
  by_cases hir : i ≤ r
  · have hirm : i ≤ r + m := by omega
    simp only [steenrodSqFun, hirm, hir, ↓reduceDIte]
    unfold cupKFun
    by_cases hTail : backFace (r + i) m ≫
        (eqToHom (by congr 1; omega) : ⦋r + i + m⦌ ⟶ ⦋r + m + i⦌) ≫ f = 𝟙 ⦋m⦌
    · have hPat := (tail_pattern_iff f).1 hTail
      rw [← hBackEq]; simp only [hTail, ↓reduceIte, mul_one]
      let I_of : Finset (Fin (r + i + 1)) → Finset (Fin (r + m + i + 1)) :=
        fun I' ↦ I'.map (initEmb r m i).toEmbedding ∪ tailSet r m i
      have hDisj_init_tail : ∀ I' : Finset (Fin (r + i + 1)),
          Disjoint (I'.map (initEmb r m i).toEmbedding) (tailSet r m i) := by
        intro I'
        refine Finset.disjoint_left.2 fun x hx1 hx2 ↦ ?_
        obtain ⟨u, _, rfl⟩ := Finset.mem_map.1 hx1
        have hgt := (Finset.mem_filter.1 hx2).2
        change r + i < u.1 at hgt; omega
      have hCardTail : (tailSet r m i).card = m := by
        have hEq : tailSet r m i = (Finset.range m).attach.image fun j ↦
            ⟨r + i + 1 + j.1, by have := Finset.mem_range.1 j.2; omega⟩ := by
          ext v
          simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
          exact ⟨fun hgt ↦ ⟨v.1 - (r + i + 1), by have := v.2; omega, Fin.ext (by dsimp only; omega)⟩,
            fun ⟨j, _, hj⟩ ↦ by rw [← hj]; dsimp only; omega⟩
        rw [hEq, Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (by
          have := congrArg Fin.val h; dsimp only at this; omega))]
        simp
      have hRank_init : ∀ (I' : Finset (Fin (r + i + 1))) (u : Fin (r + i + 1)),
          rankBefore (I_of I') (initEmb r m i u) = rankBefore I' u := by
        intro I' u
        unfold rankBefore
        have hEq : (I_of I').filter (· < initEmb r m i u) =
            (I'.filter (· < u)).map (initEmb r m i).toEmbedding := by
          ext x
          simp only [I_of, Finset.mem_filter, Finset.mem_union, Finset.mem_map, tailSet,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨a, ha, rfl⟩ | hgt, hlt⟩
            · exact ⟨a, ⟨ha, (initEmb r m i).lt_iff_lt.1 hlt⟩, rfl⟩
            · exfalso; change x.1 < u.1 at hlt; omega
          · rintro ⟨a, ⟨ha, hlt⟩, rfl⟩
            exact ⟨Or.inl ⟨a, ha, rfl⟩, (initEmb r m i).lt_iff_lt.2 hlt⟩
        rw [hEq, Finset.card_map]
      have hEven_Iof : ∀ I' : Finset (Fin (r + i + 1)),
          evenFaceSet (I_of I') = (evenFaceSet I').map (initEmb r m i).toEmbedding ∪ tailSet r m i := by
        intro I'
        ext x
        by_cases hx : r + i < x.1
        · simp [mem_evenFaceSet, I_of, tailSet, hx]
        · let u : Fin (r + i + 1) := ⟨x.1, by omega⟩
          have hux : initEmb r m i u = x := Fin.ext rfl
          rw [← hux, mem_evenFaceSet, hRank_init, Finset.mem_union, Finset.mem_map]
          have huNotTail : initEmb r m i u ∉ tailSet r m i := by
            simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact hx
          simp only [Finset.mem_union, Finset.mem_map, huNotTail, or_false]
          constructor
          · rintro (⟨a, ha, hEq⟩ | hEv)
            · exact ⟨a, mem_evenFaceSet.2 (Or.inl ha), hEq⟩
            · exact ⟨u, mem_evenFaceSet.2 (Or.inr hEv), rfl⟩
          · rintro ⟨a, ha, hEq⟩
            have hau : a = u := (initEmb r m i).injective hEq
            subst hau
            rcases mem_evenFaceSet.1 ha with haI | hEv
            · exact Or.inl ⟨u, haI, rfl⟩
            · exact Or.inr hEv
      have hOdd_Iof : ∀ I' : Finset (Fin (r + i + 1)),
          oddFaceSet (I_of I') = (oddFaceSet I').map (initEmb r m i).toEmbedding ∪ tailSet r m i := by
        intro I'
        ext x
        by_cases hx : r + i < x.1
        · simp [mem_oddFaceSet, I_of, tailSet, hx]
        · let u : Fin (r + i + 1) := ⟨x.1, by omega⟩
          have hux : initEmb r m i u = x := Fin.ext rfl
          rw [← hux, mem_oddFaceSet, hRank_init, Finset.mem_union, Finset.mem_map]
          have huNotTail : initEmb r m i u ∉ tailSet r m i := by
            simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact hx
          simp only [Finset.mem_union, Finset.mem_map, huNotTail, or_false]
          constructor
          · rintro (⟨a, ha, hEq⟩ | hOd)
            · exact ⟨a, mem_oddFaceSet.2 (Or.inl ha), hEq⟩
            · exact ⟨u, mem_oddFaceSet.2 (Or.inr hOd), rfl⟩
          · rintro ⟨a, ha, hEq⟩
            have hau : a = u := (initEmb r m i).injective hEq
            subst hau
            rcases mem_oddFaceSet.1 ha with haI | hOd
            · exact Or.inl ⟨u, haI, rfl⟩
            · exact Or.inr hOd
      have hFaceTail : ∀ (S' : Finset (Fin (r + i + 1))) (hS' : S'.card = r + 1),
          let S := S'.map (initEmb r m i).toEmbedding ∪ tailSet r m i
          have hS : S.card = r + m + 1 := by
            rw [Finset.card_union_of_disjoint (hDisj_init_tail S'), Finset.card_map, hS', hCardTail]
            omega
          (frontFace r m ≫ faceOfFinset S hS =
              faceOfFinset S' hS' ≫ frontFace (r + i) m ≫
                (eqToHom (by congr 1; omega) : ⦋r + i + m⦌ ⟶ ⦋r + m + i⦌)) ∧
          (backFace r m ≫ faceOfFinset S hS ≫ f = 𝟙 ⦋m⦌) := by
        intro S' hS' S hS
        let g : Fin (r + m + 1) → Fin (r + m + i + 1) := fun j ↦
          if h : j.1 < r + 1 then initEmb r m i (S'.orderEmbOfFin hS' ⟨j.1, h⟩)
          else ⟨r + i + (j.1 - r), by omega⟩
        have hg_mono : StrictMono g := by
          intro a b hab
          by_cases ha : a.1 < r + 1 <;> by_cases hb : b.1 < r + 1
          · simp only [g, ha, hb, ↓reduceDIte]
            exact (initEmb r m i).strictMono ((S'.orderEmbOfFin hS').strictMono hab)
          · simp only [g, ha, hb, ↓reduceDIte]
            change (S'.orderEmbOfFin hS' ⟨a.1, ha⟩).1 < r + i + (b.1 - r)
            have := (S'.orderEmbOfFin hS' ⟨a.1, ha⟩).2; omega
          · exfalso; omega
          · simp only [g, ha, hb, ↓reduceDIte]
            change r + i + (a.1 - r) < r + i + (b.1 - r); omega
        have hEmb : S.orderEmbOfFin hS = OrderEmbedding.ofStrictMono g hg_mono := by
          symm
          apply Finset.orderEmbOfFin_unique'
          intro j
          simp only [OrderEmbedding.coe_ofStrictMono, g, S, Finset.mem_union, Finset.mem_map,
            tailSet, Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with hj
          · exact Or.inl ⟨S'.orderEmbOfFin hS' ⟨j.1, hj⟩, Finset.orderEmbOfFin_mem S' hS' _, rfl⟩
          · exact Or.inr (by change r + i < r + i + (j.1 - r); omega)
        constructor
        · ext j
          have hjlt : j.1 < r + 1 := j.2
          have h1 := congrArg (fun e : Fin (r + m + 1) ↪o Fin (r + m + i + 1) ↦
            (e ⟨j.1, by omega⟩).val) hEmb
          change ((S.orderEmbOfFin hS) ⟨j.1, by omega⟩).1 = _
          rw [h1]
          simp only [OrderEmbedding.coe_ofStrictMono, g, hjlt, ↓reduceDIte]
          have hcast' : ∀ a : Fin (r + i + 1),
              ((eqToHom (by congr 1; omega) : ⦋r + i + m⦌ ⟶ ⦋r + m + i⦌).toOrderHom
                ⟨a.1, by change a.1 < r + i + m + 1; omega⟩).1 = a.1 := by
            intro a
            generalize_proofs h1 h2
            revert h1 h2
            have heq' : r + i + m = r + m + i := by omega
            rw [heq']; intro h1 h2; rfl
          exact (hcast' (S'.orderEmbOfFin hS' j)).symm
        · ext j
          have hjlt : j.1 < m + 1 := j.2
          have h1 := congrArg (fun e : Fin (r + m + 1) ↪o Fin (r + m + i + 1) ↦
            (e ⟨r + j.1, by omega⟩).val) hEmb
          change (f.toOrderHom ((S.orderEmbOfFin hS) ⟨r + j.1, by omega⟩)).1 = j.1
          have h1' : (S.orderEmbOfFin hS) ⟨r + j.1, by omega⟩ = g ⟨r + j.1, by omega⟩ := Fin.ext h1
          rw [h1']
          simp only [g]
          by_cases hj0 : j.1 = 0
          · have hlt : r + j.1 < r + 1 := by omega
            simp only [hlt, ↓reduceDIte]
            have hle : (initEmb r m i (S'.orderEmbOfFin hS' ⟨r + j.1, hlt⟩)).1 ≤ r + i :=
              Nat.le_of_lt_succ (S'.orderEmbOfFin hS' _).2
            rw [(hPat _).1 hle]; change 0 = j.1; omega
          · have hge : ¬ (r + j.1 < r + 1) := by omega
            simp only [hge, ↓reduceDIte]
            have h2 := (hPat ⟨r + i + (r + j.1 - r), by omega⟩).2 (by dsimp only; omega)
            dsimp only at h2; omega
      -- Filter LHS sum to `I` satisfying `tailSet r m i ⊆ I` and the `cupK` condition, then biject with `I'`.
      let lhsGood : Finset (Finset (Fin (r + m + i + 1))) :=
        Finset.univ.filter fun I ↦
          (I.card = (r + m - i) + 1 ∧ (evenFaceSet I).card = (r + m) + 1) ∧ tailSet r m i ⊆ I
      let rhsGood : Finset (Finset (Fin (r + i + 1))) :=
        Finset.univ.filter fun I' ↦ I'.card = (r - i) + 1 ∧ (evenFaceSet I').card = r + 1
      rw [← Finset.sum_subset (Finset.subset_univ lhsGood),
        ← Finset.sum_subset (Finset.subset_univ rhsGood)]
      · symm
        refine Finset.sum_bij (fun I' _ ↦ I_of I')
          (fun I' hI' ↦ by
            have hIf := (Finset.mem_filter.1 hI').2
            have hCard : (I_of I').card = (r + m - i) + 1 := by
              rw [Finset.card_union_of_disjoint (hDisj_init_tail I'), Finset.card_map, hIf.1, hCardTail]
              omega
            have hECard : (evenFaceSet (I_of I')).card = (r + m) + 1 := by
              rw [hEven_Iof, Finset.card_union_of_disjoint (hDisj_init_tail _), Finset.card_map,
                hIf.2, hCardTail]
              omega
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨hCard, hECard⟩, Finset.subset_union_right⟩)
          (fun I₁ _ I₂ _ hEq ↦ by
            ext u
            have hu := Finset.ext_iff.1 hEq (initEmb r m i u)
            have hNotTail : initEmb r m i u ∉ tailSet r m i := by
              simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and]
              change ¬ (r + i < u.1); omega
            simpa [I_of, Finset.mem_union, Finset.mem_map, hNotTail] using hu)
          (fun I hI ↦ by
            have ⟨hIf, hSub⟩ := (Finset.mem_filter.1 hI).2
            let I' : Finset (Fin (r + i + 1)) := Finset.univ.filter fun u ↦ initEmb r m i u ∈ I
            have hIeq : I_of I' = I := by
              ext x
              simp only [I_of, I', Finset.mem_union, Finset.mem_map, Finset.mem_filter,
                Finset.mem_univ, true_and, tailSet]
              by_cases hx : r + i < x.1
              · simp [hx, hSub (Finset.mem_filter.2 ⟨Finset.mem_univ x, hx⟩)]
              · simp only [hx, or_false]
                exact ⟨fun ⟨u, hu, heq⟩ ↦ heq ▸ hu, fun hxI ↦ ⟨⟨x.1, by omega⟩, hxI, Fin.ext rfl⟩⟩
            have hCard' : I'.card = (r - i) + 1 := by
              have h1 := congrArg Finset.card hIeq
              rw [Finset.card_union_of_disjoint (hDisj_init_tail I'), Finset.card_map, hCardTail,
                hIf.1] at h1
              omega
            have hECard' : (evenFaceSet I').card = r + 1 := by
              have h1 := congrArg (fun S ↦ (evenFaceSet S).card) hIeq
              rw [hEven_Iof, Finset.card_union_of_disjoint (hDisj_init_tail _), Finset.card_map,
                hCardTail, hIf.2] at h1
              omega
            exact ⟨I', Finset.mem_filter.2 ⟨Finset.mem_univ _, hCard', hECard'⟩, hIeq⟩)
          (fun I' hI' ↦ by
            have hIf := (Finset.mem_filter.1 hI').2
            have hO' := card_oddFaceSet_of_card_evenFaceSet (p := r) (q := r) (k := r - i)
              (N := r + i) (by omega) hIf.1 hIf.2
            have hCard : (I_of I').card = (r + m - i) + 1 := by
              rw [Finset.card_union_of_disjoint (hDisj_init_tail I'), Finset.card_map, hIf.1, hCardTail]
              omega
            have hECard : (evenFaceSet (I_of I')).card = (r + m) + 1 := by
              rw [hEven_Iof, Finset.card_union_of_disjoint (hDisj_init_tail _), Finset.card_map,
                hIf.2, hCardTail]
              omega
            rw [dite_pos hIf, dite_pos ⟨hCard, hECard⟩]
            rw [suspCocycle_app_val, suspCocycle_app_val]
            have hFE := hFaceTail (evenFaceSet I') hIf.2
            have hFO := hFaceTail (oddFaceSet I') hO'
            have hECard' : ((evenFaceSet I').map (initEmb r m i).toEmbedding ∪ tailSet r m i).card = r + m + 1 :=
              hEven_Iof I' ▸ hECard
            have hOCard' : ((oddFaceSet I').map (initEmb r m i).toEmbedding ∪ tailSet r m i).card = r + m + 1 := by
              rw [Finset.card_union_of_disjoint (hDisj_init_tail _), Finset.card_map, hO', hCardTail]
              omega
            rw [faceOfFinset_eq_of_eq _ hECard' (hEven_Iof I'),
              faceOfFinset_eq_of_eq _ hOCard' (hOdd_Iof I')]
            have hE1 : backFace r m ≫ (faceOfFinset ((evenFaceSet I').map (initEmb r m i).toEmbedding ∪ tailSet r m i) hECard' ≫ β) ≫
                stdSimplex.objEquiv p.2 = 𝟙 ⦋m⦌ := by
              simpa [f, Category.assoc] using hFE.2
            have hO1 : backFace r m ≫ (faceOfFinset ((oddFaceSet I').map (initEmb r m i).toEmbedding ∪ tailSet r m i) hOCard' ≫ β) ≫
                stdSimplex.objEquiv p.2 = 𝟙 ⦋m⦌ := by
              simpa [f, Category.assoc] using hFO.2
            rw [ite_pos hE1, ite_pos hO1, mul_one, mul_one]
            have h1 : frontFace r m ≫
                faceOfFinset ((evenFaceSet I').map (initEmb r m i).toEmbedding ∪ tailSet r m i) hECard' ≫ β =
                faceOfFinset (evenFaceSet I') hIf.2 ≫ frontFace (r + i) m ≫
                  (eqToHom (by congr 1; omega) : ⦋r + i + m⦌ ⟶ ⦋r + m + i⦌) ≫ β := by
              rw [← Category.assoc, hFE.1]; simp only [Category.assoc]
            have h2 : frontFace r m ≫
                faceOfFinset ((oddFaceSet I').map (initEmb r m i).toEmbedding ∪ tailSet r m i) hOCard' ≫ β =
                faceOfFinset (oddFaceSet I') hO' ≫ frontFace (r + i) m ≫
                  (eqToHom (by congr 1; omega) : ⦋r + i + m⦌ ⟶ ⦋r + m + i⦌) ≫ β := by
              rw [← Category.assoc, hFO.1]; simp only [Category.assoc]
            rw [h1, h2])
      · intro I' _ hNot
        have h' : ¬ (I'.card = r - i + 1 ∧ (evenFaceSet I').card = r + 1) := by
          simpa [rhsGood] using hNot
        rw [dite_neg h']
      · intro I _ hNot
        by_cases hI : I.card = (r + m - i) + 1 ∧ (evenFaceSet I).card = (r + m) + 1
        · rw [dite_pos hI]
          rw [suspCocycle_app_val, suspCocycle_app_val]
          have hNotSub : ¬ tailSet r m i ⊆ I := fun hSub ↦
            hNot (Finset.mem_filter.2 ⟨Finset.mem_univ _, hI, hSub⟩)
          rw [Finset.not_subset] at hNotSub
          obtain ⟨v, hvTail, hvNotI⟩ := hNotSub
          have hvgt : r + i < v.1 := (Finset.mem_filter.1 hvTail).2
          have hfv : (f.toOrderHom v).1 = v.1 - (r + i) := (hPat v).2 hvgt
          have hUnique : ∀ w : Fin (r + m + i + 1), (f.toOrderHom w).1 = v.1 - (r + i) → w = v := by
            intro w hw
            by_cases hle : w.1 ≤ r + i
            · rw [(hPat w).1 hle] at hw; simp at hw; omega
            · have h2 := (hPat w).2 (not_le.1 hle); exact Fin.ext (by omega)
          have hNotBoth : v ∉ evenFaceSet I ∨ v ∉ oddFaceSet I := by
            by_contra hBoth; push Not at hBoth
            exact hvNotI (evenFaceSet_inter_oddFaceSet I ▸ Finset.mem_inter.2 hBoth)
          rcases hNotBoth with hvE | hvO
          · have hne : backFace r m ≫ (faceOfFinset (evenFaceSet I) hI.2 ≫ β) ≫ stdSimplex.objEquiv p.2 ≠ 𝟙 ⦋m⦌ := by
              intro hEq
              obtain ⟨w, hw, hfw⟩ := (hFaceCond (evenFaceSet I) hI.2 (by simpa [f, Category.assoc] using hEq)).2
                ⟨v.1 - (r + i) - 1, by omega⟩
              dsimp only at hfw
              exact hvE (hUnique w (by omega) ▸ hw)
            rw [ite_neg hne, mul_zero, zero_mul]
          · have hOcard := card_oddFaceSet_of_card_evenFaceSet (p := r + m) (q := r + m)
              (k := r + m - i) (N := r + m + i) (by omega) hI.1 hI.2
            have hne : backFace r m ≫ (faceOfFinset (oddFaceSet I) hOcard ≫ β) ≫ stdSimplex.objEquiv p.2 ≠ 𝟙 ⦋m⦌ := by
              intro hEq
              obtain ⟨w, hw, hfw⟩ := (hFaceCond (oddFaceSet I) hOcard (by simpa [f, Category.assoc] using hEq)).2
                ⟨v.1 - (r + i) - 1, by omega⟩
              dsimp only at hfw
              exact hvO (hUnique w (by omega) ▸ hw)
            rw [ite_neg hne, mul_zero, mul_zero]
        · rw [dite_neg hI]
    · -- Case 2: `f` does NOT have the tail pattern.
      rw [← hBackEq]; simp only [hTail, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun I _ ↦ ?_
      split_ifs with hI
      · rw [suspCocycle_app_val, suspCocycle_app_val]
        by_contra hne
        have hOcard := card_oddFaceSet_of_card_evenFaceSet (p := r + m) (q := r + m)
          (k := r + m - i) (N := r + m + i) (by omega) hI.1 hI.2
        have hE1 : backFace r m ≫ (faceOfFinset (evenFaceSet I) hI.2 ≫ β) ≫ stdSimplex.objEquiv p.2 = 𝟙 ⦋m⦌ := by
          by_contra hc'; exact hne (by simp only [hc', ↓reduceIte, mul_zero, zero_mul])
        have hO1 : backFace r m ≫ (faceOfFinset (oddFaceSet I) hOcard ≫ β) ≫ stdSimplex.objEquiv p.2 = 𝟙 ⦋m⦌ := by
          by_contra hc'; exact hne (by simp only [hc', ↓reduceIte, mul_zero])
        have hCE := hFaceCond (evenFaceSet I) hI.2 (by simpa [f, Category.assoc] using hE1)
        have hCO := hFaceCond (oddFaceSet I) hOcard (by simpa [f, Category.assoc] using hO1)
        have hNoAdj : ∀ t : Fin (r + m + i), (f.toOrderHom t.castSucc).1 ≥ 1 →
            f.toOrderHom t.castSucc ≠ f.toOrderHom t.succ := by
          intro t hpos heq
          rcases adjacent_in_even_or_odd I t with ⟨h0, h1⟩ | ⟨h0, h1⟩
          · exact hCE.1 t.castSucc h0 hpos t.succ h1 (ne_of_gt Fin.castSucc_lt_succ) heq.symm
          · exact hCO.1 t.castSucc h0 hpos t.succ h1 (ne_of_gt Fin.castSucc_lt_succ) heq.symm
        have hHits : ∀ j : Fin m, ∃ v : Fin (r + m + i + 1), (f.toOrderHom v).1 = j.1 + 1 := by
          intro j; obtain ⟨v, _, hv⟩ := hCE.2 j; exact ⟨v, hv⟩
        apply hTail
        rw [tail_pattern_iff]
        have hPosStrict : ∀ (v₁ v₂ : Fin (r + m + i + 1)), v₁ < v₂ → (f.toOrderHom v₁).1 ≥ 1 →
            (f.toOrderHom v₁).1 < (f.toOrderHom v₂).1 := by
          intro v₁ v₂ hlt hpos
          let v₁' : Fin (r + m + i + 1) := ⟨v₁.1 + 1, by omega⟩
          have hstep : f.toOrderHom v₁ ≠ f.toOrderHom v₁' :=
            hNoAdj ⟨v₁.1, by omega⟩ hpos
          have hlt1 : (f.toOrderHom v₁).1 < (f.toOrderHom v₁').1 :=
            lt_of_le_of_ne (f.toOrderHom.monotone (by change v₁.1 ≤ v₁.1 + 1; omega))
              (fun h ↦ hstep (Fin.ext h))
          exact lt_of_lt_of_le hlt1 (f.toOrderHom.monotone (by change v₁.1 + 1 ≤ v₂.1; omega))
        have hStep : ∀ (v₁ v₂ : Fin (r + m + i + 1)), v₁ ≤ v₂ → (f.toOrderHom v₁).1 ≥ 1 →
            (f.toOrderHom v₁).1 + (v₂.1 - v₁.1) ≤ (f.toOrderHom v₂).1 := by
          intro v₁ v₂ hle hpos
          obtain ⟨d, hd⟩ : ∃ d, v₂.1 = v₁.1 + d := ⟨v₂.1 - v₁.1, by omega⟩
          induction d generalizing v₂ with
          | zero => have hv : v₂ = v₁ := Fin.ext (by omega); subst hv; omega
          | succ d ih =>
            let vp : Fin (r + m + i + 1) := ⟨v₁.1 + d, by omega⟩
            have hvp : vp.1 = v₁.1 + d := rfl
            have h1 := ih vp (by change v₁.1 ≤ v₁.1 + d; omega) rfl
            have h2 := hPosStrict vp v₂ (by change v₁.1 + d < v₂.1; omega) (by omega)
            omega
        let vTop : Fin (r + m + i + 1) := ⟨r + m + i, by omega⟩
        have hvTop_val : vTop.1 = r + m + i := rfl
        have hmax : (f.toOrderHom vTop).1 ≤ m :=
          Nat.le_of_lt_succ (show (f.toOrderHom vTop).1 < m + 1 from (f.toOrderHom vTop).2)
        intro v
        constructor
        · intro hle
          by_contra hne0
          have hpos : (f.toOrderHom v).1 ≥ 1 :=
            Nat.pos_of_ne_zero (fun h ↦ hne0 (Fin.ext (by change (f.toOrderHom v).1 = 0; exact h)))
          have htop := hStep v vTop (by change v.1 ≤ r + m + i; omega) hpos
          rw [hvTop_val] at htop
          omega
        · intro hgt
          have hmpos : 0 < m := by omega
          obtain ⟨v1, hv1⟩ := hHits ⟨0, hmpos⟩
          dsimp only at hv1
          have hv1_le : v1.1 ≤ r + i + 1 := by
            have hCardPos : m ≤ (Finset.univ.filter fun w : Fin (r + m + i + 1) ↦ v1.1 ≤ w.1).card := by
              let img : Finset (Fin (r + m + i + 1)) :=
                (Finset.univ : Finset (Fin m)).image fun j ↦ Classical.choose (hHits j)
              have hSub : img ⊆ Finset.univ.filter fun w : Fin (r + m + i + 1) ↦ v1.1 ≤ w.1 := by
                intro w hw
                obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hw
                refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
                by_contra hlt'
                have hlt : Classical.choose (hHits j) < v1 := not_le.1 hlt'
                have hj := Classical.choose_spec (hHits j)
                have hstrict := hPosStrict _ _ hlt (by omega)
                omega
              have hInj : Function.Injective (fun j : Fin m ↦ Classical.choose (hHits j)) := by
                intro j₁ j₂ hEq
                dsimp only at hEq
                have h1 := Classical.choose_spec (hHits j₁)
                have h2 := Classical.choose_spec (hHits j₂)
                rw [hEq] at h1; exact Fin.ext (by omega)
              have hImgCard : img.card = m := by
                rw [Finset.card_image_of_injective _ hInj, Finset.card_univ, Fintype.card_fin]
              have hle := Finset.card_le_card hSub
              omega
            have hFilterCard : (Finset.univ.filter fun w : Fin (r + m + i + 1) ↦ v1.1 ≤ w.1).card =
                r + m + i + 1 - v1.1 := by
              have hEq : (Finset.univ.filter fun w : Fin (r + m + i + 1) ↦ v1.1 ≤ w.1) =
                  (Finset.range (r + m + i + 1 - v1.1)).attach.image fun d ↦
                    ⟨v1.1 + d.1, by have := Finset.mem_range.1 d.2; omega⟩ := by
                ext w
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                  Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
                exact ⟨fun h ↦ ⟨w.1 - v1.1, by omega, Fin.ext (by dsimp only; omega)⟩,
                  fun ⟨d, _, hd⟩ ↦ by rw [← hd]; dsimp only; omega⟩
              rw [hEq, Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (by
                have := congrArg Fin.val h; dsimp only at this; omega))]
              simp
            omega
          have hv1_ge : r + i + 1 ≤ v1.1 := by
            have htop := hStep v1 vTop (by change v1.1 ≤ r + m + i; omega) (by omega)
            rw [hvTop_val] at htop
            omega
          have h1 := hStep v1 v (by change v1.1 ≤ v.1; omega) (by omega)
          have h2 := hStep v vTop (by change v.1 ≤ r + m + i; omega) (by omega)
          rw [hvTop_val] at h2
          omega
      · rfl
  · have hRHS0 : steenrodSqFun i r (c.app (op k) p.1).1.1 (frontFace (r + i) m ≫
        (eqToHom (by congr 1; omega) : ⦋r + i + m⦌ ⟶ ⦋r + m + i⦌) ≫ β) = 0 := by
      simp [steenrodSqFun, hir]
    rw [hRHS0, zero_mul]
    unfold steenrodSqFun
    split_ifs with hirm
    · unfold cupKFun
      refine Finset.sum_eq_zero fun I _ ↦ ?_
      split_ifs with hI
      · rw [suspCocycle_app_val, suspCocycle_app_val]
        by_contra hne
        have hOcard := card_oddFaceSet_of_card_evenFaceSet (p := r + m) (q := r + m)
          (k := r + m - i) (N := r + m + i) (by omega) hI.1 hI.2
        have hE1 : backFace r m ≫ (faceOfFinset (evenFaceSet I) hI.2 ≫ β) ≫ stdSimplex.objEquiv p.2 = 𝟙 ⦋m⦌ := by
          by_contra hc'; exact hne (by simp only [hc', ↓reduceIte, mul_zero, zero_mul])
        have hO1 : backFace r m ≫ (faceOfFinset (oddFaceSet I) hOcard ≫ β) ≫ stdSimplex.objEquiv p.2 = 𝟙 ⦋m⦌ := by
          by_contra hc'; exact hne (by simp only [hc', ↓reduceIte, mul_zero])
        have hCE := hFaceCond (evenFaceSet I) hI.2 (by simpa [f, Category.assoc] using hE1)
        have hCO := hFaceCond (oddFaceSet I) hOcard (by simpa [f, Category.assoc] using hO1)
        have hNoAdj : ∀ t : Fin (r + m + i), (f.toOrderHom t.castSucc).1 ≥ 1 →
            f.toOrderHom t.castSucc ≠ f.toOrderHom t.succ := by
          intro t hpos heq
          rcases adjacent_in_even_or_odd I t with ⟨h0, h1⟩ | ⟨h0, h1⟩
          · exact hCE.1 t.castSucc h0 hpos t.succ h1 (ne_of_gt Fin.castSucc_lt_succ) heq.symm
          · exact hCO.1 t.castSucc h0 hpos t.succ h1 (ne_of_gt Fin.castSucc_lt_succ) heq.symm
        have hInjPos : ∀ w₁ w₂ : Fin (r + m + i + 1), (f.toOrderHom w₁).1 ≥ 1 →
            f.toOrderHom w₁ = f.toOrderHom w₂ → w₁ = w₂ := by
          intro w₁ w₂ hpos heq
          by_contra hne'
          rcases lt_or_gt_of_ne hne' with hlt | hgt
          · let w₁' : Fin (r + m + i + 1) := ⟨w₁.1 + 1, by omega⟩
            have h1 : f.toOrderHom w₁ = f.toOrderHom w₁' := by
              have ha := f.toOrderHom.monotone (by change w₁.1 ≤ w₁.1 + 1; omega : w₁ ≤ w₁')
              have hb := f.toOrderHom.monotone (by change w₁.1 + 1 ≤ w₂.1; omega : w₁' ≤ w₂)
              exact le_antisymm ha (heq ▸ hb)
            exact hNoAdj ⟨w₁.1, by omega⟩ hpos h1
          · let w₂' : Fin (r + m + i + 1) := ⟨w₂.1 + 1, by omega⟩
            have h1 : f.toOrderHom w₂ = f.toOrderHom w₂' := by
              have ha := f.toOrderHom.monotone (by change w₂.1 ≤ w₂.1 + 1; omega : w₂ ≤ w₂')
              have hb := f.toOrderHom.monotone (by change w₂.1 + 1 ≤ w₁.1; omega : w₂' ≤ w₁)
              exact le_antisymm ha (heq.symm ▸ hb)
            exact hNoAdj ⟨w₂.1, by omega⟩ (heq ▸ hpos) h1
        let posVerts : Finset (Fin (r + m + i + 1)) :=
          (Finset.univ : Finset (Fin m)).image fun j ↦ Classical.choose (hCE.2 j)
        have hSubI : posVerts ⊆ I := by
          intro w hw
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hw
          have hE_mem := (Classical.choose_spec (hCE.2 j)).1
          have hE_val := (Classical.choose_spec (hCE.2 j)).2
          obtain ⟨w', hO_mem, hO_val⟩ := hCO.2 j
          have hww' : Classical.choose (hCE.2 j) = w' :=
            hInjPos _ _ (by omega) (Fin.ext (hE_val.trans hO_val.symm))
          have hO_mem' : Classical.choose (hCE.2 j) ∈ oddFaceSet I := hww'.symm ▸ hO_mem
          have hInter : Classical.choose (hCE.2 j) ∈ evenFaceSet I ∩ oddFaceSet I :=
            Finset.mem_inter.2 ⟨hE_mem, hO_mem'⟩
          rwa [evenFaceSet_inter_oddFaceSet I] at hInter
        have hCardPos : posVerts.card = m := by
          rw [Finset.card_image_of_injective]
          · simp
          · intro j₁ j₂ hEq
            dsimp only at hEq
            have h1 := (Classical.choose_spec (hCE.2 j₁)).2
            have h2 := (Classical.choose_spec (hCE.2 j₂)).2
            rw [hEq] at h1; exact Fin.ext (by omega)
        have hCardLe : m ≤ I.card := by
          have hle := Finset.card_le_card hSubI
          omega
        have hIEq : I = posVerts :=
          (Finset.eq_of_subset_of_card_le hSubI (by omega)).symm
        have hOddEq : oddFaceSet I = I := by
          ext v
          simp only [mem_oddFaceSet]
          constructor
          · rintro (hvI | hOd)
            · exact hvI
            · by_cases hvI : v ∈ I
              · exact hvI
              · exfalso
                have hv0 : (f.toOrderHom v).1 = 0 := by
                  by_contra hne0
                  have hpos : (f.toOrderHom v).1 ≥ 1 := Nat.pos_of_ne_zero hne0
                  have hltm : (f.toOrderHom v).1 - 1 < m := by
                    have hlt : (f.toOrderHom v).1 < m + 1 := (f.toOrderHom v).2
                    omega
                  let j : Fin m := ⟨(f.toOrderHom v).1 - 1, hltm⟩
                  have hjval : j.1 = (f.toOrderHom v).1 - 1 := rfl
                  have hSpec := (Classical.choose_spec (hCE.2 j)).2
                  have hvEq : v = Classical.choose (hCE.2 j) :=
                    hInjPos _ _ hpos (Fin.ext (by omega))
                  exact hvI (hSubI (Finset.mem_image.2 ⟨j, Finset.mem_univ j, hvEq.symm⟩))
                have hZero : rankBefore I v = 0 := by
                  unfold rankBefore
                  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                  intro w hwI hlt
                  rw [hIEq] at hwI
                  obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hwI
                  have hwval := (Classical.choose_spec (hCE.2 j)).2
                  have hmono := f.toOrderHom.monotone (le_of_lt hlt)
                  change (f.toOrderHom _).1 ≤ (f.toOrderHom v).1 at hmono
                  omega
                rw [hZero] at hOd
                exact Nat.not_odd_zero hOd
          · exact Or.inl
        rw [hOddEq, hI.1] at hOcard
        omega
      · rfl
    · rfl

end HigherToposTheory.SimplicialSteenrod
