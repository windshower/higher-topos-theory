module

import HigherToposTheory.Chapter7.SphereLocalExtension
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Compactness.Paracompact

open CategoryTheory HigherToposTheory HigherToposTheory.SphereLocalExtension Metric Set
open TopologicalSpace
open scoped Simplicial

namespace SphereLocalExtensionExamples

noncomputable section

private abbrev E1 := EuclideanSpace ℝ (Fin 1)

-- The normality hypothesis of the sheaf form holds for paracompact Hausdorff spaces, the
-- spaces of HTT Corollary 7.2.3.7, so the local fillers exist there.
example (X : TopCat.{0}) [ParacompactSpace ↑X] [T2Space ↑X] {A : Set X} (hA : IsClosed A)
    (f₀ : C(A, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) {V : Opens X}
    (φ : (∂Δ[2] : SSet.{0}) ⟶ relativeSingularSet (extensionOver A f₀) V) {x : X} (hx : x ∈ V) :
    ∃ (W : Opens X) (hWV : W ≤ V), x ∈ W ∧
      ∃ τ : (Δ[2] : SSet.{0}) ⟶ relativeSingularSet (extensionOver A f₀) W,
        (SSet.boundary 2).ι ≫ τ = φ ≫ relativeSingularRestrict (extensionOver A f₀) (homOfLE hWV) :=
  exists_local_boundary_filler_extensionSpace (m := 2) hA (by norm_num) f₀ φ hx

private def pole : sphere (0 : E1) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩

private def antipole : sphere (0 : E1) 1 := ⟨-EuclideanSpace.single 0 1, by simp⟩

-- The bound `k ≤ m` cannot be dropped, even over a point: for `k = 1` and `m = 0` the family
-- `g (u, θ) = θ` over `X = Unit` has no extension over `D¹` on any neighbourhood of the point.
example : ¬ ∃ W : Set Unit, IsOpen W ∧ () ∈ W ∧
    ∃ G : C(W × closedBall (0 : E1) 1, sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1),
      ∀ w (θ : sphere (0 : E1) 1), G (w, ⟨θ, sphere_subset_closedBall θ.2⟩) = θ := by
  rintro ⟨W, -, hW, G, hG⟩
  have : PreconnectedSpace (closedBall (0 : E1) 1) :=
    Subtype.preconnectedSpace (convex_closedBall (0 : E1) 1).isPreconnected
  let φ : closedBall (0 : E1) 1 → ℝ := fun y ↦ (G (⟨(), hW⟩, y) : E1) 0
  have hφ : Continuous φ := by fun_prop
  have hI := (isPreconnected_range hφ).Icc_subset (a := -1) (b := 1)
    ⟨⟨antipole, sphere_subset_closedBall antipole.2⟩,
      (congrArg (fun c : sphere (0 : E1) 1 ↦ (c : E1) 0) (hG ⟨(), hW⟩ antipole)).trans
        (by simp [antipole])⟩
    ⟨⟨pole, sphere_subset_closedBall pole.2⟩,
      (congrArg (fun c : sphere (0 : E1) 1 ↦ (c : E1) 0) (hG ⟨(), hW⟩ pole)).trans
        (by simp [pole])⟩
  obtain ⟨y, hy⟩ := hI (show (0 : ℝ) ∈ Icc (-1) 1 from ⟨by norm_num, by norm_num⟩)
  have hn := mem_sphere_zero_iff_norm.1 (G (⟨(), hW⟩, y)).2
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one] at hn
  have h0 : (G (⟨(), hW⟩, y) : E1) 0 = 0 := hy
  rw [h0] at hn
  norm_num at hn

end

end SphereLocalExtensionExamples
