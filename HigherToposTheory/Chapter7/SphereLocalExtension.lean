module

public import HigherToposTheory.Chapter7.ExtensionSpaces
public import HigherToposTheory.Chapter7.SphereMapExtension
public import HigherToposTheory.Chapter7.RelativeSingularPresheaf
import Mathlib.Topology.LocallyFinite

/-!
# Local extension of parametrized sphere maps over the simplex

This is the topological step in the proof of the implication (2) ⇒ (3) of
[HTT Corollary 7.2.3.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=759)
(April 9, 2017, printed p. 741).
Let `A ⊆ X` be closed, `f₀ : A → Sᵐ`, `U ⊆ X` open, `k ≤ m`, and `g : U × ∂Δᵏ → Sᵐ` with
`g (a, z) = f₀ a` for `a ∈ A ∩ U`. Every `x ∈ U` has an open neighbourhood `W ⊆ U` on which `g`
extends over `Δᵏ`, with value `f₀ a` on `{a} × Δᵏ` for `a ∈ A ∩ W`.

The printed proof extends a map defined on a closed subset of `U × Dᵏ` to a neighbourhood. We
use a collar instead and need no hypothesis on `X` once `k ≥ 1`. On the inner half of the disk
we put a filler `h` at `x`; on the outer half we interpolate radially between `h` and `g`. The
interpolation avoids the origin as long as `h` and `g` are not antipodal on the sphere, an open
condition which holds at `x`. For `x ∉ A`, `h` is a filler of `g` at `x` from
`exists_extension_closedBall`, and `W` avoids `A`. For `x ∈ A`, `h (w, y) = g (w, θ₀)` for a fixed
point `θ₀` of the sphere: this restricts to the constant filler with value `f₀ x` at `x` and to
`f₀ a` at `a ∈ A`. When `k = 0` there is no such `θ₀`, and the statement asks for an extension
of `f₀` near `x`; this is where normality of `X` is used.

The last theorem restates the result for the relative singular sets of HTT 7.1.3.14: maps from
`∂Δᵏ` into the singular sections of `extensionOver A f₀ → X` have local fillers.
-/

public section

open Convexity Metric Set
open scoped Topology unitInterval Simplicial

universe u

namespace HigherToposTheory.SphereLocalExtension

open SphereMapExtension

noncomputable section

local notation "Euc " n:max => EuclideanSpace ℝ (Fin n)
local notation "Sph " m:max => Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1

private theorem norm_sph {m : ℕ} (c : Sph m) : ‖(c : Euc (m + 1))‖ = 1 :=
  mem_sphere_zero_iff_norm.1 c.2

private theorem ne_neg_self {m : ℕ} (c : Sph m) : (c : Euc (m + 1)) ≠ -(c : Euc (m + 1)) := by
  intro h
  have h2 : (2 : ℝ) • (c : Euc (m + 1)) = 0 := by rw [two_smul]; nth_rewrite 2 [h]; simp
  have hc : (c : Euc (m + 1)) ≠ 0 := ne_zero_of_mem_sphere one_ne_zero c
  exact hc ((smul_eq_zero.1 h2).resolve_left two_ne_zero)

/-- The radial retraction of `ℝᵏ` onto the closed unit ball. -/
private def clamp (k : ℕ) (v : Euc k) : closedBall (0 : Euc k) 1 :=
  ⟨(max 1 ‖v‖)⁻¹ • v, by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg
      (le_trans zero_le_one (le_max_left _ _))]
    rw [inv_mul_le_iff₀ (lt_of_lt_of_le one_pos (le_max_left _ _)), mul_one]
    exact le_max_right _ _⟩

private theorem continuous_clamp (k : ℕ) : Continuous (clamp k) :=
  ((continuous_const.max continuous_norm).inv₀ fun v ↦
    (lt_of_lt_of_le one_pos (le_max_left 1 ‖v‖)).ne').smul continuous_id |>.subtype_mk _

private theorem clamp_of_one_le {k : ℕ} {v : Euc k} (hv : 1 ≤ ‖v‖) :
    (clamp k v : Euc k) = ‖v‖⁻¹ • v := by
  simp [clamp, max_eq_right hv]

/-- The weight of the outer map in the collar. -/
private def weight {k : ℕ} (y : Euc k) : ℝ := max 0 (2 * ‖y‖ - 1)

private theorem continuous_weight (k : ℕ) : Continuous (weight (k := k)) :=
  continuous_const.max ((continuous_const.mul continuous_norm).sub continuous_const)

private theorem weight_nonneg {k : ℕ} (y : Euc k) : 0 ≤ weight y := le_max_left _ _

private theorem weight_le_one {k : ℕ} (y : closedBall (0 : Euc k) 1) : weight (y : Euc k) ≤ 1 :=
  max_le zero_le_one (by linarith [mem_closedBall_zero_iff.1 y.2])

private theorem pos_of_weight_ne_zero {k : ℕ} {y : Euc k} (h : weight y ≠ 0) :
    1 / 2 < ‖y‖ := by
  by_contra! h'
  exact h (max_eq_left (by linarith))

/-- The direction of a nonzero vector, as a point of the unit sphere. -/
private def direction {k : ℕ} (y : Euc k) (hy : y ≠ 0) : sphere (0 : Euc k) 1 :=
  sphereNormalize y hy

private theorem clamp_two_smul {k : ℕ} {y : Euc k} (hy : 1 / 2 < ‖y‖) :
    clamp k ((2 : ℝ) • y) = ⟨direction y (norm_pos_iff.1 (by linarith)),
      sphere_subset_closedBall (direction y _).2⟩ := by
  have h2 : ‖(2 : ℝ) • y‖ = 2 * ‖y‖ := by rw [norm_smul, Real.norm_two]
  apply Subtype.ext
  rw [clamp_of_one_le (by rw [h2]; linarith)]
  change ‖(2 : ℝ) • y‖⁻¹ • (2 : ℝ) • y = ‖y‖⁻¹ • y
  rw [h2, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ two_ne_zero, mul_one]

/-- **The collar construction.** Let `g` be a family of maps from the sphere `Sᵏ⁻¹` to `Sᵐ`,
parametrized by `T`, and `h` a family of maps from the ball `Dᵏ` such that `h` and `g` are never
antipodal on the sphere. Then `g` extends to a family of maps on `Dᵏ`. At a parameter where `g`
and `h` take one constant value, so does the extension. -/
theorem exists_collar_extension {T : Type*} [TopologicalSpace T] {k m : ℕ}
    (g : C(T × sphere (0 : EuclideanSpace ℝ (Fin k)) 1, Sph m))
    (h : C(T × closedBall (0 : EuclideanSpace ℝ (Fin k)) 1, Sph m))
    (hne : ∀ t (θ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1),
      (h (t, ⟨θ, sphere_subset_closedBall θ.2⟩) : Euc (m + 1)) ≠ -(g (t, θ) : _)) :
    ∃ G : C(T × closedBall (0 : EuclideanSpace ℝ (Fin k)) 1, Sph m),
      (∀ t (θ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1),
        G (t, ⟨θ, sphere_subset_closedBall θ.2⟩) = g (t, θ)) ∧
      ∀ t c, (∀ θ, g (t, θ) = c) → (∀ y, h (t, y) = c) → ∀ y, G (t, y) = c := by
  classical
  let inner (p : T × closedBall (0 : Euc k) 1) : Euc (m + 1) :=
    h (p.1, clamp k ((2 : ℝ) • (p.2 : Euc k)))
  let outer (p : T × closedBall (0 : Euc k) 1) : Euc (m + 1) :=
    if hp : (p.2 : Euc k) = 0 then 0 else weight (p.2 : Euc k) • (g (p.1, direction _ hp) : _)
  have hinner : Continuous inner := continuous_subtype_val.comp (h.continuous.comp
    (continuous_fst.prodMk ((continuous_clamp k).comp (by fun_prop))))
  have houter : Continuous outer := by
    refine continuous_iff_continuousAt.2 fun p ↦ ?_
    by_cases hp : (p.2 : Euc k) = 0
    · have hev : outer =ᶠ[𝓝 p] fun _ ↦ 0 := by
        have hopen : IsOpen ({q | ‖(q.2 : Euc k)‖ < 1 / 2} : Set (T × closedBall (0 : Euc k) 1)) :=
          isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))
            continuous_const
        filter_upwards [hopen.mem_nhds (by simp [hp])] with q hq
        by_cases hq0 : (q.2 : Euc k) = 0
        · simp [outer, hq0]
        · have hq' : ‖(q.2 : Euc k)‖ < 1 / 2 := hq
          have hw : weight (q.2 : Euc k) = 0 := max_eq_left (by linarith)
          simp [outer, hq0, hw]
      exact continuousAt_const.congr hev.symm
    · let N : Set (T × closedBall (0 : Euc k) 1) := {q | (q.2 : Euc k) ≠ 0}
      have hopen : IsOpen N :=
        isOpen_ne_fun (continuous_subtype_val.comp continuous_snd) continuous_const
      have hon : ContinuousOn outer N := by
        rw [continuousOn_iff_continuous_domRestrict]
        let dir (q : N) :
            sphere (0 : Euc k) 1 := direction _ q.2
        have hdir : Continuous dir := continuous_sphereNormalize
          (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)) fun q ↦ q.2
        have hcont : Continuous fun q : N ↦
            weight (q.1.2 : Euc k) • (g (q.1.1, dir q) : Euc (m + 1)) :=
          ((continuous_weight k).comp (continuous_subtype_val.comp
            (continuous_snd.comp continuous_subtype_val))).smul (continuous_subtype_val.comp
              (g.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk hdir)))
        refine hcont.congr fun q ↦ ?_
        simp only [domRestrict_apply, outer, dite_eq_right q.2]
        rfl
      exact hon.continuousAt (hopen.mem_nhds hp)
  have hvne (p : T × closedBall (0 : Euc k) 1) :
      (1 - weight (p.2 : Euc k)) • inner p + outer p ≠ 0 := by
    by_cases hw : weight (p.2 : Euc k) = 0
    · have hout : outer p = 0 := by
        by_cases hp : (p.2 : Euc k) = 0
        · simp [outer, hp]
        · simp [outer, hp, hw]
      rw [hw, hout, sub_zero, one_smul, add_zero]
      exact ne_zero_of_mem_sphere one_ne_zero _
    · have hy := pos_of_weight_ne_zero hw
      have hp : (p.2 : Euc k) ≠ 0 := norm_pos_iff.1 (by linarith)
      have hin : inner p =
          h (p.1, ⟨direction _ hp, sphere_subset_closedBall (direction _ hp).2⟩) := by
        simp only [inner, clamp_two_smul hy]
      have hout : outer p = weight (p.2 : Euc k) • (g (p.1, direction _ hp) : Euc (m + 1)) := by
        simp [outer, hp]
      rw [hin, hout]
      exact segment_ne_zero (norm_sph _) (norm_sph _) (hne _ _) (weight_nonneg _)
        (weight_le_one _)
  refine ⟨⟨fun p ↦ sphereNormalize _ (hvne p), continuous_sphereNormalize
    (((continuous_const.sub ((continuous_weight k).comp (continuous_subtype_val.comp
      continuous_snd))).smul hinner).add houter) hvne⟩, fun t θ ↦ ?_, fun t c hg hh y ↦ ?_⟩
  · have hθ : ‖(θ : Euc k)‖ = 1 := mem_sphere_zero_iff_norm.1 θ.2
    have hw : weight (θ : Euc k) = 1 := by
      simp only [weight, hθ]
      norm_num
    have hp : (θ : Euc k) ≠ 0 := ne_zero_of_mem_sphere one_ne_zero θ
    have hdir : direction (θ : Euc k) hp = θ := by
      apply Subtype.ext
      simp [direction, hθ]
    apply Subtype.ext
    show (sphereNormalize _ (hvne (t, ⟨θ, sphere_subset_closedBall θ.2⟩)) : Euc (m + 1)) = _
    have hout : outer (t, ⟨θ, sphere_subset_closedBall θ.2⟩) = (g (t, θ) : Euc (m + 1)) := by
      simp only [outer]
      rw [dite_eq_right hp]
      change weight (θ : Euc k) • (g (t, direction (θ : Euc k) hp) : Euc (m + 1)) = _
      rw [hw, hdir, one_smul]
    simp only [hw, sub_self, zero_smul, zero_add]
    rw [sphereNormalize_of_norm_eq_one _ (by rw [hout]; exact norm_sph _), hout]
  · have hout : outer (t, y) = weight (y : Euc k) • (c : Euc (m + 1)) := by
      by_cases hp : (y : Euc k) = 0
      · have hw : weight (y : Euc k) = 0 := max_eq_left (by simp [hp])
        rw [hw, zero_smul]
        simp [outer, hp]
      · simp [outer, hp, hg]
    have hin : inner (t, y) = c := by simp [inner, hh]
    apply Subtype.ext
    show (sphereNormalize _ (hvne (t, y)) : Euc (m + 1)) = _
    have hsum : (1 - weight (y : Euc k)) • inner (t, y) + outer (t, y) = c := by
      rw [hin, hout, ← add_smul, sub_add_cancel, one_smul]
    rw [sphereNormalize_of_norm_eq_one _ (by rw [hsum]; exact norm_sph _), hsum]

/-- **Local extension over the ball.** Let `A ⊆ X` be closed, `f₀ : A → Sᵐ`, `U ⊆ X` open,
`k ≤ m`, and `g : U × Sᵏ⁻¹ → Sᵐ` with `g (a, θ) = f₀ a` for `a ∈ A ∩ U`. Suppose that, if
`x ∈ A`, the map `f₀` extends to an open neighbourhood of `x`. Then `x` has an open neighbourhood
`W ⊆ U` such that `g` extends to `W × Dᵏ` with value `f₀ a` on `{a} × Dᵏ` for `a ∈ A ∩ W`. -/
theorem exists_local_extension_closedBall {X : Type*} [TopologicalSpace X] {A : Set X}
    (hA : IsClosed A) {k m : ℕ} (hkm : k ≤ m) (f₀ : C(A, Sph m)) {U : Set X} (hU : IsOpen U)
    (g : C(U × sphere (0 : EuclideanSpace ℝ (Fin k)) 1, Sph m))
    (hg : ∀ (u : U) θ (hu : (u : X) ∈ A), g (u, θ) = f₀ ⟨u, hu⟩) {x : X} (hx : x ∈ U)
    (hext : x ∈ A → ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ e : C(V, Sph m),
      ∀ (v : V) (hv : (v : X) ∈ A), e v = f₀ ⟨v, hv⟩) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ∃ hWU : W ⊆ U,
      ∃ G : C(W × closedBall (0 : EuclideanSpace ℝ (Fin k)) 1, Sph m),
        (∀ w (θ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1),
          G (w, ⟨θ, sphere_subset_closedBall θ.2⟩) = g (inclusion hWU w, θ)) ∧
        ∀ (w : W) y (hw : (w : X) ∈ A), G (w, y) = f₀ ⟨w, hw⟩ := by
  obtain ⟨V', hV', hxV', hV'U, h₁, h₁x, h₁A⟩ : ∃ V' : Set X, IsOpen V' ∧ ∃ hxV' : x ∈ V',
      ∃ hV'U : V' ⊆ U, ∃ h₁ : C(V' × closedBall (0 : Euc k) 1, Sph m),
        (∀ θ : sphere (0 : Euc k) 1,
          h₁ (⟨x, hxV'⟩, ⟨θ, sphere_subset_closedBall θ.2⟩) = g (⟨x, hx⟩, θ)) ∧
        ∀ (v : V') y (hv : (v : X) ∈ A), h₁ (v, y) = f₀ ⟨v, hv⟩ := by
    by_cases hxA : x ∈ A
    · obtain ⟨V, hV, hxV, e, he⟩ := hext hxA
      refine ⟨U ∩ V, hU.inter hV, ⟨hx, hxV⟩, inter_subset_left,
        ⟨fun p ↦ e (inclusion inter_subset_right p.1),
          e.continuous.comp ((ContinuousMap.inclusion inter_subset_right).continuous.comp
            continuous_fst)⟩, fun θ ↦ ?_, fun v y hv ↦ he _ hv⟩
      exact (he ⟨x, hxV⟩ hxA).trans (hg ⟨x, hx⟩ θ hxA).symm
    · obtain ⟨Gx, hGx⟩ := exists_extension_closedBall hkm
        ⟨fun θ ↦ g (⟨x, hx⟩, θ), g.continuous.comp (continuous_const.prodMk continuous_id)⟩
      exact ⟨U ∩ Aᶜ, hU.inter hA.isOpen_compl, ⟨hx, hxA⟩, inter_subset_left,
        ⟨fun p ↦ Gx p.2, Gx.continuous.comp continuous_snd⟩, fun θ ↦ hGx θ,
        fun v _ hv ↦ absurd hv v.2.2⟩
  let gV : C(V' × sphere (0 : Euc k) 1, Sph m) :=
    g.comp ((ContinuousMap.inclusion hV'U).prodMap (ContinuousMap.id _))
  let bad : Set (V' × sphere (0 : Euc k) 1) :=
    {p | (h₁ (p.1, ⟨p.2, sphere_subset_closedBall p.2.2⟩) : Euc (m + 1)) = -(gV p : Euc (m + 1))}
  have hbad : IsClosed bad := isClosed_eq
    (continuous_subtype_val.comp (h₁.continuous.comp (continuous_fst.prodMk
      ((continuous_subtype_val.comp continuous_snd).subtype_mk _))))
    (continuous_subtype_val.comp gV.continuous).neg
  have hB : IsClosed (Prod.fst '' bad) := isClosedMap_fst_of_compactSpace _ hbad
  let W : Set X := Subtype.val '' (Prod.fst '' bad)ᶜ
  have hWV' : W ⊆ V' := by
    rintro _ ⟨v, -, rfl⟩
    exact v.2
  have hWgood (w : W) : (⟨w, hWV' w.2⟩ : V') ∉ Prod.fst '' bad := by
    obtain ⟨v, hv, hvw⟩ := w.2
    have : v = ⟨w, hWV' w.2⟩ := Subtype.ext hvw
    exact this ▸ hv
  have hxW : x ∈ W := by
    refine ⟨⟨x, hxV'⟩, ?_, rfl⟩
    rintro ⟨⟨v, θ⟩, hθ, rfl⟩
    refine ne_neg_self (g (⟨x, hx⟩, θ)) ?_
    have hθ' : (h₁ (⟨x, hxV'⟩, ⟨θ, _⟩) : Euc (m + 1)) = -(gV (⟨x, hxV'⟩, θ) : Euc (m + 1)) := hθ
    rw [h₁x] at hθ'
    exact hθ'
  let gW : C(W × sphere (0 : Euc k) 1, Sph m) :=
    g.comp ((ContinuousMap.inclusion (hWV'.trans hV'U)).prodMap (ContinuousMap.id _))
  let hW : C(W × closedBall (0 : Euc k) 1, Sph m) :=
    h₁.comp ((ContinuousMap.inclusion hWV').prodMap (ContinuousMap.id _))
  obtain ⟨G, hGb, hGc⟩ := exists_collar_extension gW hW fun w θ hθ ↦
    hWgood w ⟨(⟨w, hWV' w.2⟩, θ), hθ, rfl⟩
  refine ⟨W, hV'.isOpenMap_subtype_val _ hB.isOpen_compl, hxW, hWV'.trans hV'U, G, hGb,
    fun w y hw ↦ hGc w (f₀ ⟨w, hw⟩) (fun θ ↦ hg (inclusion (hWV'.trans hV'U) w) θ hw)
      (fun y ↦ h₁A (inclusion hWV' w) y hw) y⟩

/-- **Local extension over the simplex.** The statement of `exists_local_extension_closedBall`
for the topological simplex `Δᵏ` and the points `∂Δᵏ` of `Δᵏ` with a vanishing barycentric
coordinate. -/
theorem exists_local_simplex_extension {X : Type*} [TopologicalSpace X] {A : Set X}
    (hA : IsClosed A) {k m : ℕ} (hkm : k ≤ m) (f₀ : C(A, Sph m)) {U : Set X} (hU : IsOpen U)
    (g : C(U × RealizedSimplex.boundaryPoints k, Sph m))
    (hg : ∀ (u : U) z (hu : (u : X) ∈ A), g (u, z) = f₀ ⟨u, hu⟩) {x : X} (hx : x ∈ U)
    (hext : x ∈ A → ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ e : C(V, Sph m),
      ∀ (v : V) (hv : (v : X) ∈ A), e v = f₀ ⟨v, hv⟩) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ∃ hWU : W ⊆ U,
      ∃ G : C(W × StdSimplex ℝ (Fin (k + 1)), Sph m),
        (∀ w (z : RealizedSimplex.boundaryPoints k), G (w, z) = g (inclusion hWU w, z)) ∧
        ∀ (w : W) t (hw : (w : X) ∈ A), G (w, t) = f₀ ⟨w, hw⟩ := by
  obtain ⟨e, he⟩ := exists_simplex_homeomorph_closedBall k
  let back (θ : sphere (0 : Euc k) 1) : RealizedSimplex.boundaryPoints k :=
    ⟨e.symm ⟨θ, sphere_subset_closedBall θ.2⟩, (he _).1 (by rw [e.apply_symm_apply]; exact θ.2)⟩
  have hback : Continuous back := ((e.symm.continuous.comp
    (continuous_subtype_val.subtype_mk _)).subtype_mk _)
  let g' : C(U × sphere (0 : Euc k) 1, Sph m) :=
    ⟨fun p ↦ g (p.1, back p.2),
      g.continuous.comp (continuous_fst.prodMk (hback.comp continuous_snd))⟩
  obtain ⟨W, hW, hxW, hWU, G', hG'b, hG'A⟩ := exists_local_extension_closedBall hA hkm f₀ hU g'
    (fun u θ hu ↦ hg u _ hu) hx hext
  refine ⟨W, hW, hxW, hWU, ⟨fun p ↦ G' (p.1, e p.2),
    G'.continuous.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd))⟩,
    fun w z ↦ ?_, fun w t hw ↦ hG'A w _ hw⟩
  let θ : sphere (0 : Euc k) 1 := ⟨e z, (he z).2 z.2⟩
  have hθ : back θ = z := Subtype.ext (e.symm_apply_apply z)
  exact (hG'b w θ).trans (congrArg (fun z ↦ g (inclusion hWU w, z)) hθ)

/-- **Local extension over the simplex, normal case.** For a normal space `X` the hypothesis on
points of `A` holds automatically by `exists_isOpen_extension`. At a point `x ∈ A` the
extension is the constant map with value `f₀ x`. -/
theorem exists_local_simplex_extension_of_normalSpace {X : Type*} [TopologicalSpace X]
    [NormalSpace X] {A : Set X} (hA : IsClosed A) {k m : ℕ} (hkm : k ≤ m) (f₀ : C(A, Sph m))
    {U : Set X} (hU : IsOpen U) (g : C(U × RealizedSimplex.boundaryPoints k, Sph m))
    (hg : ∀ (u : U) z (hu : (u : X) ∈ A), g (u, z) = f₀ ⟨u, hu⟩) {x : X} (hx : x ∈ U) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ∃ hWU : W ⊆ U,
      ∃ G : C(W × StdSimplex ℝ (Fin (k + 1)), Sph m),
        (∀ w (z : RealizedSimplex.boundaryPoints k), G (w, z) = g (inclusion hWU w, z)) ∧
        ∀ (w : W) t (hw : (w : X) ∈ A), G (w, t) = f₀ ⟨w, hw⟩ := by
  obtain ⟨V, hV, hAV, H, hH⟩ := exists_isOpen_extension hA f₀
  exact exists_local_simplex_extension hA hkm f₀ hU g hg hx fun hxA ↦
    ⟨V, hV, hAV hxA, H, fun v hv ↦ hH ⟨v, hv⟩⟩

/-- **Local extension over the simplex in positive dimension.** For `k ≥ 1` no hypothesis on
`X` is needed: near a point of `A`, the map `u ↦ g (u, z₀)` for a fixed boundary point `z₀`
extends `f₀`. -/
theorem exists_local_simplex_extension_of_pos {X : Type*} [TopologicalSpace X] {A : Set X}
    (hA : IsClosed A) {k m : ℕ} (hk : 0 < k) (hkm : k ≤ m) (f₀ : C(A, Sph m)) {U : Set X}
    (hU : IsOpen U) (g : C(U × RealizedSimplex.boundaryPoints k, Sph m))
    (hg : ∀ (u : U) z (hu : (u : X) ∈ A), g (u, z) = f₀ ⟨u, hu⟩) {x : X} (hx : x ∈ U) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ∃ hWU : W ⊆ U,
      ∃ G : C(W × StdSimplex ℝ (Fin (k + 1)), Sph m),
        (∀ w (z : RealizedSimplex.boundaryPoints k), G (w, z) = g (inclusion hWU w, z)) ∧
        ∀ (w : W) t (hw : (w : X) ∈ A), G (w, t) = f₀ ⟨w, hw⟩ := by
  obtain ⟨e, he⟩ := exists_simplex_homeomorph_closedBall k
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hk
  let θ₀ : closedBall (0 : Euc (0 + j + 1)) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  have hθ₀ : (θ₀ : Euc (0 + j + 1)) ∈ sphere (0 : Euc (0 + j + 1)) 1 := by simp [θ₀]
  let z₀ : RealizedSimplex.boundaryPoints (0 + j + 1) :=
    ⟨e.symm θ₀, (he _).1 (by rw [e.apply_symm_apply]; exact hθ₀)⟩
  exact exists_local_simplex_extension hA hkm f₀ hU g hg hx fun _ ↦
    ⟨U, hU, hx, ⟨fun u ↦ g (u, z₀), g.continuous.comp (continuous_id.prodMk continuous_const)⟩,
      fun v hv ↦ hg v z₀ hv⟩

/-- **Local extension over the realized simplex.** The normal case of
`exists_local_simplex_extension` for the realized boundary inclusion `|∂Δᵏ| → |Δᵏ|`. -/
theorem exists_local_realizedSimplex_extension {X : Type*} [TopologicalSpace X] [NormalSpace X]
    {A : Set X} (hA : IsClosed A) {k m : ℕ} (hkm : k ≤ m) (f₀ : C(A, Sph m)) {U : Set X}
    (hU : IsOpen U) (g : C(U × |(∂Δ[k] : SSet.{u})|, Sph m))
    (hg : ∀ (u : U) z (hu : (u : X) ∈ A), g (u, z) = f₀ ⟨u, hu⟩) {x : X} (hx : x ∈ U) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ∃ hWU : W ⊆ U,
      ∃ G : C(W × |(Δ[k] : SSet.{u})|, Sph m),
        (∀ w z, G (w, SSet.toTop.map (SSet.boundary k).ι z) = g (inclusion hWU w, z)) ∧
        ∀ (w : W) t (hw : (w : X) ∈ A), G (w, t) = f₀ ⟨w, hw⟩ := by
  let bh := RealizedSimplex.boundaryHomeo.{u} k
  let th := ⦋k⦌.toTopHomeo.{u}
  let g' : C(U × RealizedSimplex.boundaryPoints k, Sph m) :=
    ⟨fun p ↦ g (p.1, bh.symm p.2), g.continuous.comp
      (continuous_fst.prodMk (bh.symm.continuous.comp continuous_snd))⟩
  obtain ⟨W, hW, hxW, hWU, G', hG'b, hG'A⟩ := exists_local_simplex_extension_of_normalSpace hA hkm
    f₀ hU g' (fun u z hu ↦ hg u _ hu) hx
  refine ⟨W, hW, hxW, hWU, ⟨fun p ↦ G' (p.1, th p.2),
    G'.continuous.comp (continuous_fst.prodMk (th.continuous.comp continuous_snd))⟩,
    fun w z ↦ ?_, fun w t hw ↦ hG'A w _ hw⟩
  have hz : th (SSet.toTop.map (SSet.boundary k).ι z) = (bh z).val :=
    (RealizedSimplex.boundaryHomeo_apply k z).symm
  change G' (w, th (SSet.toTop.map (SSet.boundary k).ι z)) = _
  rw [hz, hG'b w (bh z)]
  exact congrArg (fun z ↦ g (inclusion hWU w, z)) (bh.symm_apply_apply z)

section Sheaf

open CategoryTheory TopologicalSpace Opposite

/-! ### The local fillers for the relative singular sections

Let `Y ⊆ X × Sᵐ` consist of the pairs `(x, s)` with `s = f₀ x` whenever `x ∈ A`. A section of
`Y → X` over `U` is an extension of `f₀|A ∩ U` to `U`, and an `n`-simplex of the relative singular
set of `Y` over `U` is a map `U × Δⁿ → Sᵐ` that restricts to `f₀` on `(A ∩ U) × Δⁿ`. The local
extension theorem says that every map from `∂Δᵏ` into these relative singular sets with
`k ≤ m` extends over `Δᵏ` near each point. The faces of a map from `∂Δᵏ` agree on overlaps by
the simplicial identities, so they glue to a map on `U × ∂Δᵏ`; the face calculus below is
adapted from `HigherToposTheory.Chapter1.SingularKanComplex`.
-/

private abbrev Bary (m : ℕ) := StdSimplex ℝ (Fin m)

private def delFace {n : ℕ} (j : Fin (n + 2)) (t : Bary (n + 2)) (h : t.weights j = 0) :
    Bary (n + 1) where
  weights := Finsupp.equivFunOnFinite.symm fun k ↦ t.weights (j.succAbove k)
  nonneg k := by simp
  total := by
    have ht := t.total_of_fintype
    rw [Fin.sum_univ_succAbove _ j, h, zero_add] at ht
    simpa [Finsupp.sum_fintype] using ht

@[simp]
private theorem delFace_weight {n : ℕ} (j : Fin (n + 2)) (t : Bary (n + 2))
    (h : t.weights j = 0) (k : Fin (n + 1)) :
    (delFace j t h).weights k = t.weights (j.succAbove k) := by
  simp [delFace]

@[simp]
private theorem map_succAbove_weight {n : ℕ} (j : Fin (n + 2)) (t : Bary (n + 1))
    (k : Fin (n + 1)) : (t.map j.succAbove).weights (j.succAbove k) = t.weights k :=
  Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective _ _

@[simp]
private theorem map_succAbove_zero {n : ℕ} (j : Fin (n + 2)) (t : Bary (n + 1)) :
    (t.map j.succAbove).weights j = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ (by simp)

private theorem map_delFace {n : ℕ} (j : Fin (n + 2)) (t : Bary (n + 2)) (h : t.weights j = 0) :
    (delFace j t h).map j.succAbove = t := by
  ext k
  by_cases hkj : k = j
  · subst k
    rw [map_succAbove_zero]
    exact h.symm
  · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hkj
    rw [map_succAbove_weight, delFace_weight]

private theorem delFace_map {n : ℕ} (j : Fin (n + 2)) (t : Bary (n + 1)) :
    delFace j (t.map j.succAbove) (map_succAbove_zero j t) = t := by
  ext k
  rw [delFace_weight, map_succAbove_weight]

private theorem continuous_delFace {n : ℕ} (j : Fin (n + 2)) :
    Continuous (fun t : {t : Bary (n + 2) // t.weights j = 0} ↦ delFace j t.1 t.2) := by
  refine (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).continuous_iff.2
    (continuous_pi fun k ↦ ?_)
  simp only [Function.comp_apply, delFace_weight]
  exact (StdSimplex.continuous_weights_apply ℝ (j.succAbove k)).comp continuous_subtype_val

private theorem map_map_succAbove {n : ℕ} {j k : Fin (n + 3)} (hjk : j < k) (t : Bary (n + 1)) :
    (t.map (j.castPred (Fin.ne_last_of_lt hjk)).succAbove).map k.succAbove =
      (t.map (k.pred (Fin.ne_zero_of_lt hjk)).succAbove).map j.succAbove := by
  simp only [StdSimplex.map_map]
  apply congrArg (t.map (R := ℝ))
  have h := SimplexCategory.δ_comp_δ' (i := j.castPred (Fin.ne_last_of_lt hjk))
    (j := k) (by simpa using hjk)
  have h' := congrArg (fun f : ⦋n⦌ ⟶ ⦋n + 2⦌ ↦ fun a ↦ f a) h
  simpa only [ConcreteCategory.comp_apply, SimplexCategory.δ_apply,
    Fin.castSucc_castPred] using h'

variable {X : TopCat.{u}}

/-- The face of a boundary map opposite to the vertex `j`. -/
private abbrev face {p : Over X} {V : Opens X} {n : ℕ}
    (φ : (∂Δ[n + 1] : SSet.{u}) ⟶ relativeSingularSet p V) (j : Fin (n + 2)) :
    RelativeSingularSimplex p V ⦋n⦌ :=
  SSet.yonedaEquiv (SSet.boundary.ι j ≫ φ)

private theorem face_agree_of_lt {p : Over X} {V : Opens X} {n : ℕ}
    (φ : (∂Δ[n + 2] : SSet.{u}) ⟶ relativeSingularSet p V) {j k : Fin (n + 3)} (hjk : j < k)
    {t : Bary (n + 3)} (hj : t.weights j = 0) (hk : t.weights k = 0) (u : V) :
    (face φ j).val (u, delFace j t hj) = (face φ k).val (u, delFace k t hk) := by
  let a := j.castPred (Fin.ne_last_of_lt hjk)
  let b := k.pred (Fin.ne_zero_of_lt hjk)
  have hz : (delFace j t hj).weights b = 0 := by
    simpa only [delFace_weight, b, Fin.succAbove_pred_of_lt _ _ hjk] using hk
  let s := delFace b (delFace j t hj) hz
  have hleft : s.map b.succAbove = delFace j t hj := map_delFace _ _ _
  have hright : s.map a.succAbove = delFace k t hk := by
    have h := map_map_succAbove hjk s
    change (s.map a.succAbove).map k.succAbove = (s.map b.succAbove).map j.succAbove at h
    rw [hleft, map_delFace] at h
    ext l
    rw [delFace_weight, ← h, map_succAbove_weight]
  have hφ : SSet.stdSimplex.δ b ≫ SSet.boundary.ι j = SSet.stdSimplex.δ a ≫ SSet.boundary.ι k := by
    rw [← cancel_mono (SSet.boundary (n + 2)).ι, Category.assoc, Category.assoc,
      SSet.boundary.ι_ι, SSet.boundary.ι_ι]
    change SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _ =
      SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _
    rw [← Functor.map_comp, ← Functor.map_comp,
      SimplexCategory.δ_comp_δ' (i := a) (j := k) (by simpa [a] using hjk)]
    simp [a, b]
  rw [← hleft, ← hright]
  have h1 := SSet.yonedaEquiv_naturality (SimplexCategory.δ b) (SSet.boundary.ι j ≫ φ)
  have h2 := (SSet.yonedaEquiv_naturality (SimplexCategory.δ a) (SSet.boundary.ι k ≫ φ)).symm
  have h3 : SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ b) ≫ SSet.boundary.ι j ≫ φ) =
      SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ a) ≫ SSet.boundary.ι k ≫ φ) := by
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (fun f ↦ SSet.yonedaEquiv (f ≫ φ)) hφ
  exact congrArg (fun r : RelativeSingularSimplex p V ⦋n⦌ ↦ r.val (u, s))
    (h1.trans (h3.trans h2))

private theorem face_agree {p : Over X} {V : Opens X} {n : ℕ}
    (φ : (∂Δ[n + 1] : SSet.{u}) ⟶ relativeSingularSet p V) {j k : Fin (n + 2)}
    {t : Bary (n + 2)} (hj : t.weights j = 0) (hk : t.weights k = 0) (u : V) :
    (face φ j).val (u, delFace j t hj) = (face φ k).val (u, delFace k t hk) := by
  obtain _ | n := n
  · have hjk : j = k := by
      have ht := t.total_of_fintype
      rw [Fin.sum_univ_two] at ht
      fin_cases j <;> fin_cases k
      · rfl
      · simp at hj hk
        simp [hj, hk] at ht
      · simp at hj hk
        simp [hj, hk] at ht
      · rfl
    subst hjk
    rfl
  · rcases lt_trichotomy j k with hjk | rfl | hkj
    · exact face_agree_of_lt φ hjk hj hk u
    · rfl
    · exact (face_agree_of_lt φ hkj hk hj u).symm

/-- The faces of a map from `∂Δⁿ⁺¹` into a relative singular set glue to a map on
`U × ∂Δⁿ⁺¹` over `X`. -/
private theorem exists_boundary_glue {p : Over X} {V : Opens X} {n : ℕ}
    (φ : (∂Δ[n + 1] : SSet.{u}) ⟶ relativeSingularSet p V) :
    ∃ G : C(V × RealizedSimplex.boundaryPoints (n + 1), p.left),
      (∀ z, p.hom (G z) = (z.1 : X)) ∧
      ∀ (j : Fin (n + 2)) (u : V) (t : Bary (n + 1))
        (ht : t.map j.succAbove ∈ RealizedSimplex.boundaryPoints (n + 1)),
        G (u, ⟨t.map j.succAbove, ht⟩) = (face φ j).val (u, t) := by
  classical
  have hcov (z : V × RealizedSimplex.boundaryPoints (n + 1)) : ∃ j, z.2.val.weights j = 0 :=
    (RealizedSimplex.mem_boundaryPoints _).1 z.2.2
  let glued (z : V × RealizedSimplex.boundaryPoints (n + 1)) : p.left :=
    (face φ (hcov z).choose).val (z.1, delFace _ z.2.val (hcov z).choose_spec)
  have glued_eq (j : Fin (n + 2)) (z : V × RealizedSimplex.boundaryPoints (n + 1))
      (hz : z.2.val.weights j = 0) : glued z = (face φ j).val (z.1, delFace j z.2.val hz) :=
    face_agree φ _ _ z.1
  let cover (j : Fin (n + 2)) : Set (V × RealizedSimplex.boundaryPoints (n + 1)) :=
    {z | z.2.val.weights j = 0}
  have hcont : Continuous glued := by
    apply (locallyFinite_of_finite cover).continuous
    · exact Set.eq_univ_of_forall fun z ↦ Set.mem_iUnion.2 (hcov z)
    · intro j
      exact isClosed_eq ((StdSimplex.continuous_weights_apply ℝ j).comp
        (continuous_subtype_val.comp continuous_snd)) continuous_const
    · intro j
      apply continuousOn_iff_continuous_domRestrict.2
      have hd : Continuous fun z : cover j ↦ (z.1.1, delFace j z.1.2.val z.2) :=
        (continuous_fst.comp continuous_subtype_val).prodMk ((continuous_delFace j).comp
          ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk
            fun z ↦ z.2))
      exact ((face φ j).val.continuous.comp hd).congr fun z ↦ (glued_eq j z.1 z.2).symm
  refine ⟨⟨glued, hcont⟩, fun z ↦ (face φ _).property _, fun j u t ht ↦ ?_⟩
  change glued (u, ⟨_, ht⟩) = _
  rw [glued_eq j _ (map_succAbove_zero j t)]
  exact congrArg (fun s ↦ (face φ j).val (u, s)) (delFace_map j t)

/-- The `k`-simplex of the relative singular set of `extensionOver A f₀` over `W` given by a map
`W × Δᵏ → Sᵐ` that restricts to `f₀` on `(A ∩ W) × Δᵏ`. -/
private def extensionSimplex {A : Set X} {m k : ℕ} (f₀ : C(A, Sph m)) (W : Opens X)
    (G : C(W × StdSimplex ℝ (Fin (k + 1)), Sph m))
    (hG : ∀ (w : W) t (hw : (w : X) ∈ A), G (w, t) = f₀ ⟨w, hw⟩) :
    RelativeSingularSimplex (extensionOver A f₀) W ⦋k⦌ :=
  ⟨⟨fun z ↦ ⟨((z.1 : X), G z), fun h ↦ hG z.1 z.2 h⟩,
    ((continuous_subtype_val.comp continuous_fst).prodMk G.continuous).subtype_mk _⟩,
    fun _ ↦ rfl⟩

/-- **Local boundary fillers for extensions into `Sᵐ` (HTT 7.2.3.7, the connectivity step).**
Let `X` be a normal space, `A ⊆ X` closed, `f₀ : A → Sᵐ` and `k ≤ m`. For every map `φ` from
`∂Δᵏ` to the relative singular set over `V` of the space `extensionOver A f₀` of extensions of
`f₀`, every point `x ∈ V` has an open neighbourhood `W ⊆ V` over which the restriction of `φ`
extends to `Δᵏ`. -/
theorem exists_local_boundary_filler_extensionSpace [NormalSpace X] {A : Set X}
    (hA : IsClosed A) {k m : ℕ} (hkm : k ≤ m) (f₀ : C(A, Sph m)) {V : Opens X}
    (φ : (∂Δ[k] : SSet.{u}) ⟶ relativeSingularSet (extensionOver A f₀) V) {x : X}
    (hx : x ∈ V) :
    ∃ (W : Opens X) (hWV : W ≤ V), x ∈ W ∧
      ∃ τ : (Δ[k] : SSet.{u}) ⟶ relativeSingularSet (extensionOver A f₀) W,
        (SSet.boundary k).ι ≫ τ =
          φ ≫ relativeSingularRestrict (extensionOver A f₀) (homOfLE hWV) := by
  obtain _ | n := k
  · have hempty (z : RealizedSimplex.boundaryPoints 0) : False := by
      obtain ⟨j, hj⟩ := (RealizedSimplex.mem_boundaryPoints _).1 z.2
      have ht := z.val.total_of_fintype
      rw [Fin.sum_univ_one, Subsingleton.elim (0 : Fin 1) j, hj] at ht
      exact zero_ne_one ht
    let g : C(V × RealizedSimplex.boundaryPoints 0, Sph m) :=
      ⟨fun z ↦ (hempty z.2).elim, continuous_of_const fun z ↦ (hempty z.2).elim⟩
    obtain ⟨W, hW, hxW, hWV, G, -, hGA⟩ := exists_local_simplex_extension_of_normalSpace hA hkm
      f₀ V.isOpen g (fun _ z _ ↦ (hempty z).elim) hx
    exact ⟨⟨W, hW⟩, hWV, hxW, SSet.yonedaEquiv.symm (extensionSimplex f₀ ⟨W, hW⟩ G hGA),
      SSet.boundary.hom_ext₀⟩
  obtain ⟨G₀, hG₀X, hG₀⟩ := exists_boundary_glue φ
  have hfst (z : V × RealizedSimplex.boundaryPoints (n + 1)) :
      (G₀ z).val.1 = (z.1 : X) := hG₀X z
  let g : C(V × RealizedSimplex.boundaryPoints (n + 1), Sph m) :=
    ⟨fun z ↦ (G₀ z).val.2, continuous_snd.comp (continuous_subtype_val.comp G₀.continuous)⟩
  have hgA (u : V) z (hu : (u : X) ∈ A) : g (u, z) = f₀ ⟨u, hu⟩ := by
    have h1 := hfst (u, z)
    exact ((G₀ (u, z)).2 (h1 ▸ hu)).trans (congrArg f₀ (Subtype.ext h1))
  obtain ⟨W, hW, hxW, hWV, G, hGb, hGA⟩ := exists_local_simplex_extension_of_normalSpace hA hkm
    f₀ V.isOpen g hgA hx
  refine ⟨⟨W, hW⟩, hWV, hxW, SSet.yonedaEquiv.symm (extensionSimplex f₀ ⟨W, hW⟩ G hGA), ?_⟩
  apply SSet.boundary.hom_ext
  intro j
  apply SSet.yonedaEquiv.injective
  rw [← Category.assoc, SSet.boundary.ι_ι,
    show SSet.stdSimplex.δ j = SSet.stdSimplex.map (SimplexCategory.δ j) from rfl,
    ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
  apply Subtype.ext
  refine ContinuousMap.ext fun z ↦ ?_
  have ht : z.2.map j.succAbove ∈ RealizedSimplex.boundaryPoints (n + 1) :=
    (RealizedSimplex.mem_boundaryPoints _).2 ⟨j, map_succAbove_zero j z.2⟩
  have hface := hG₀ j (inclusion hWV z.1) z.2 ht
  apply Subtype.ext
  change (((z.1 : X), G (z.1, z.2.map j.succAbove)) : X × Sph m) =
    ((face φ j).val (inclusion hWV z.1, z.2)).val
  refine Prod.ext ?_ ?_
  · exact ((face φ j).property (inclusion hWV z.1, z.2)).symm
  · change G (z.1, (⟨_, ht⟩ : RealizedSimplex.boundaryPoints (n + 1))) = _
    rw [hGb z.1 ⟨_, ht⟩]
    change (G₀ (inclusion hWV z.1, ⟨_, ht⟩)).val.2 = _
    rw [hface]

end Sheaf

end

end HigherToposTheory.SphereLocalExtension
