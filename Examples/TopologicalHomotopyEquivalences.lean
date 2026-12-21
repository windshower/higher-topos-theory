/-
The vertex charts and the proof that their source is the unit ball adapt
`Topology.CWComplex.OfDiscreteClosed` from
`Mathlib/Topology/CWComplex/Classical/Basic.lean` (lines 1083 and 1086) at
fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
Copyright (c) 2024 Floris van Doorn and Hannah Scholz. All rights reserved.
Used under Apache 2.0, see LICENSES/Mathlib-Apache-2.0.txt.
-/
module

import HigherToposTheory.Chapter1.TopologicalHomotopyEquivalences
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Separation.Connected

/-! The unit interval, with two vertices and one edge, is a CW complex equivalent to
a point in the topological category of CW complexes, although the two are not
homeomorphic. The same holds in the topological category of CG spaces. Two points
and one point are not equivalent. -/

open CategoryTheory HigherToposTheory HigherToposTheory.TopologicalCategory
open Metric Set Topology
open scoped ContinuousMap

namespace TopologicalHomotopyEquivalencesExample

-- The interval has two vertices and one edge.
private def cell : ℕ → Type
  | 0 => Bool
  | 1 => Unit
  | _ + 2 => PEmpty

private theorem mem_ball_one (x : Fin 1 → ℝ) : x ∈ ball (0 : Fin 1 → ℝ) 1 ↔ |x 0| < 1 := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos, Fin.forall_fin_one, Real.norm_eq_abs]

private theorem mem_closedBall_one (x : Fin 1 → ℝ) :
    x ∈ closedBall (0 : Fin 1 → ℝ) 1 ↔ |x 0| ≤ 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one, Fin.forall_fin_one,
    Real.norm_eq_abs]

private theorem mem_sphere_one (x : Fin 1 → ℝ) : x ∈ sphere (0 : Fin 1 → ℝ) 1 ↔ |x 0| = 1 := by
  rw [← closedBall_sdiff_ball, mem_sdiff, mem_closedBall_one, mem_ball_one, not_lt]
  exact ⟨fun h ↦ le_antisymm h.1 h.2, fun h ↦ ⟨h.le, h.ge⟩⟩

-- The edge chart sends `[-1, 1]` affinely onto the unit interval.
private noncomputable def edgeChart : PartialEquiv (Fin 1 → ℝ) unitInterval where
  toFun x := Set.projIcc 0 1 zero_le_one ((x 0 + 1) / 2)
  invFun t := fun _ ↦ 2 * t - 1
  source := ball 0 1
  target := {t | 0 < (t : ℝ) ∧ (t : ℝ) < 1}
  map_source' x hx := by
    rw [mem_ball_one, abs_lt] at hx
    rw [mem_ofPred_eq, Set.projIcc_of_mem _ ⟨by linarith, by linarith⟩]
    constructor <;> simp only <;> linarith
  map_target' t ht := by
    rw [mem_ball_one, abs_lt]
    obtain ⟨h₀, h₁⟩ := ht
    constructor <;> linarith
  left_inv' x hx := by
    rw [mem_ball_one, abs_lt] at hx
    funext i
    rw [Fin.fin_one_eq_zero i, Set.projIcc_of_mem _ ⟨by linarith, by linarith⟩]
    simp only
    ring
  right_inv' t _ := by
    apply Subtype.ext
    rw [Set.projIcc_of_mem _ ⟨by linarith [t.2.1], by linarith [t.2.2]⟩]
    simp only
    ring

private theorem continuous_edgeChart : Continuous edgeChart :=
  (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).comp
    (((continuous_apply 0).add continuous_const).div_const 2)

private def vertex : Bool → unitInterval
  | false => 0
  | true => 1

private theorem edgeChart_apply (x : Fin 1 → ℝ) (hx : |x 0| ≤ 1) :
    (edgeChart x : ℝ) = (x 0 + 1) / 2 := by
  rw [abs_le] at hx
  change ((Set.projIcc 0 1 zero_le_one ((x 0 + 1) / 2) : unitInterval) : ℝ) = _
  rw [Set.projIcc_of_mem _ ⟨by linarith, by linarith⟩]

-- The vertex charts and the `source_eq` case for them below are adapted from Mathlib's
-- `CWComplex.OfDiscreteClosed`; see the notice at the top of the file.
private noncomputable def map : (n : ℕ) → cell n → PartialEquiv (Fin n → ℝ) unitInterval
  | 0, b => PartialEquiv.single ![] (vertex b)
  | 1, _ => edgeChart
  | _ + 2, i => PEmpty.elim i

private theorem vertex_not_mem (b : Bool) :
    vertex b ∉ {t : unitInterval | 0 < (t : ℝ) ∧ (t : ℝ) < 1} := by
  cases b <;> simp [vertex]

private theorem vertex_injective : Function.Injective vertex := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd (congrArg Subtype.val h) (by norm_num [vertex])

private theorem image_map_zero (b : cell 0) : map 0 b '' ball 0 1 = {vertex b} := by
  ext t
  constructor
  · rintro ⟨x, -, rfl⟩
    rfl
  · rintro rfl
    exact ⟨![], by simp, rfl⟩

private theorem image_map_one (i : cell 1) :
    map 1 i '' ball 0 1 ⊆ {t : unitInterval | 0 < (t : ℝ) ∧ (t : ℝ) < 1} := by
  rintro t ⟨x, hx, rfl⟩
  exact edgeChart.map_source hx

private noncomputable instance : CWComplex (univ : Set unitInterval) :=
  CWComplex.mkFinite univ cell map
    (Filter.eventually_atTop.2 ⟨2, fun n hn ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      exact inferInstanceAs (IsEmpty PEmpty)⟩)
    (fun n ↦ match n with
      | 0 => inferInstanceAs (Finite Bool)
      | 1 => inferInstanceAs (Finite Unit)
      | _ + 2 => inferInstanceAs (Finite PEmpty))
    (fun n i ↦ match n, i with
      | 0, _ => by simp [map, ball, Matrix.empty_eq, eq_univ_iff_forall]
      | 1, _ => rfl
      | _ + 2, i => PEmpty.elim i)
    (fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => continuous_edgeChart.continuousOn
      | _ + 2, i => PEmpty.elim i)
    (fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => (Continuous.continuousOn (by
          exact continuous_pi fun _ ↦ (continuous_const.mul continuous_subtype_val).sub
            continuous_const))
      | _ + 2, i => PEmpty.elim i)
    (by
      rintro ⟨_ | _ | n, i⟩ - ⟨_ | _ | m, j⟩ - hne
      · change Disjoint (map 0 i '' ball 0 1) (map 0 j '' ball 0 1)
        rw [image_map_zero, image_map_zero, Set.disjoint_singleton]
        exact fun h ↦ hne (by rw [vertex_injective h])
      · change Disjoint (map 0 i '' ball 0 1) (map 1 j '' ball 0 1)
        rw [image_map_zero, Set.disjoint_singleton_left]
        exact fun h ↦ vertex_not_mem i (image_map_one j h)
      · exact PEmpty.elim j
      · change Disjoint (map 1 i '' ball 0 1) (map 0 j '' ball 0 1)
        rw [image_map_zero, Set.disjoint_singleton_right]
        exact fun h ↦ vertex_not_mem j (image_map_one i h)
      · exact absurd rfl hne
      · exact PEmpty.elim j
      · exact PEmpty.elim i
      · exact PEmpty.elim i
      · exact PEmpty.elim i)
    (fun n i ↦ match n, i with
      | 0, _ => by
        rw [sphere_eq_empty_of_subsingleton one_ne_zero]
        exact mapsTo_empty _ _
      | 1, i => by
        intro x hx
        rw [mem_sphere_one] at hx
        have hb : ∃ b, edgeChart x = vertex b := by
          rcases abs_eq (zero_le_one' ℝ) |>.1 hx with h | h
          · exact ⟨true, Subtype.ext (by rw [edgeChart_apply x hx.le, h]; norm_num [vertex])⟩
          · exact ⟨false, Subtype.ext (by rw [edgeChart_apply x hx.le, h]; norm_num [vertex])⟩
        obtain ⟨b, hb⟩ := hb
        simp only [mem_iUnion]
        exact ⟨0, zero_lt_one, b, ![], by simp, hb.symm⟩
      | _ + 2, i => PEmpty.elim i)
    (by
      refine eq_univ_of_forall fun t ↦ mem_iUnion₂.2 ⟨1, (), fun _ ↦ 2 * t - 1, ?_, ?_⟩
      · rw [mem_closedBall_one, abs_le]
        constructor <;> linarith [t.2.1, t.2.2]
      · apply Subtype.ext
        change ((Set.projIcc 0 1 zero_le_one ((2 * (t : ℝ) - 1 + 1) / 2) : unitInterval) : ℝ) = t
        rw [Set.projIcc_of_mem _ ⟨by linarith [t.2.1], by linarith [t.2.2]⟩]
        ring)

private instance : ContractibleSpace unitInterval :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, Set.left_mem_Icc.2 zero_le_one⟩

-- The interval contracts to a point, so it is equivalent to the one-point CW complex.
example : Nonempty (toHo (cwTopologicalCategory.of unitInterval) ≅
    toHo (cwTopologicalCategory.of PUnit.{1})) :=
  (cwTopologicalCategory.nonempty_iso_iff_homotopyEquiv _ _).2
    (ContractibleSpace.hequiv unitInterval PUnit)

-- The same statement in the topological category of all CG spaces.
example : Nonempty (toHo (C := cgTopologicalCategory.{0})
    ⟨CompactlyGenerated.of unitInterval, isWeakHausdorff_of_t2 unitInterval⟩ ≅ toHo cgPoint) :=
  (cgTopologicalCategory.nonempty_iso_iff_homotopyEquiv _ cgPoint).2
    (ContractibleSpace.hequiv unitInterval PUnit)

-- The interval is not homeomorphic to the point, so these isomorphisms do not come
-- from isomorphisms of spaces.
example : IsEmpty (unitInterval ≃ₜ PUnit.{1}) :=
  ⟨fun e ↦ zero_ne_one (e.injective (Subsingleton.elim _ _) : (0 : unitInterval) = 1)⟩

-- A homotopy equivalence would make the two-point discrete space path connected.
example : ¬ Nonempty (toHo (cwTopologicalCategory.of Bool) ≅
    toHo (cwTopologicalCategory.of PUnit.{1})) := by
  rw [cwTopologicalCategory.nonempty_iso_iff_homotopyEquiv]
  rintro ⟨e⟩
  have : ContractibleSpace Bool := ContinuousMap.HomotopyEquiv.contractibleSpace (Y := PUnit) e
  exact Bool.noConfusion (PreconnectedSpace.trivial_of_discrete.elim true false)

end TopologicalHomotopyEquivalencesExample
