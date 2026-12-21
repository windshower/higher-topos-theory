module

import HigherToposTheory.Chapter7.RelativeSingularSectionsSheaf
import all HigherToposTheory.Chapter7.RealizedCoveringNerve
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Relative singular sections on two overlapping opens

The opens are {0, 1} and {1, 2} in a discrete three-point space. A
partition supported on the cover sends the vertex of the first open
over point 1 towards the vertex of the second open. The section
simplex of the projection from the product with ℝ varies with both
the base point and the simplex parameter.
-/

open CategoryTheory Convexity Opposite TopologicalSpace SSet
open scoped Simplicial unitInterval

set_option backward.isDefEq.respectTransparency false

namespace HigherToposTheory.Examples.RelativeSingularSectionsSheaf

open RealizedCoveringNerve

noncomputable section

private abbrev X := TopCat.of (Fin 3)
private abbrev B : Set (Opens X) := Set.univ
private def U : B := ⟨⊤, trivial⟩

private def cover (i : Fin 2) : B :=
  ⟨⟨{x | x = 1 ∨ x.val = 2 * i.val}, isOpen_discrete _⟩, trivial⟩

private theorem cover_le (i : Fin 2) : cover i ≤ U := le_top (a := (cover i).1)

private theorem covers (x : U.1) : ∃ i, (x : X) ∈ (cover i).1 := by
  obtain ⟨x, _⟩ := x
  change ∃ i : Fin 2, x = 1 ∨ x.val = 2 * i.val
  fin_cases x
  · exact ⟨0, Or.inr rfl⟩
  · exact ⟨1, Or.inl rfl⟩
  · exact ⟨1, Or.inr rfl⟩

private def choice (x : U.1) : Fin 2 := if (x : X) = 0 then 0 else 1

private def partition : PartitionOfUnity (Fin 2) U.1 where
  toFun i := ⟨fun x ↦ if i = choice x then 1 else 0, continuous_of_discreteTopology⟩
  locallyFinite' := locallyFinite_of_finite _
  nonneg' i x := by change 0 ≤ if i = choice x then (1 : ℝ) else 0; split <;> norm_num
  sum_eq_one' x _ := by
    change ∑ᶠ i : Fin 2, (if i = choice x then (1 : ℝ) else 0) = 1
    rw [finsum_eq_sum_of_fintype]
    simp
  sum_le_one' x := by
    change ∑ᶠ i : Fin 2, (if i = choice x then (1 : ℝ) else 0) ≤ 1
    rw [finsum_eq_sum_of_fintype]
    simp

private theorem subordinate : partition.IsSubordinate (coverOn cover) := by
  intro i x hx
  change x ∈ closure (Function.support fun y : U.1 ↦ if i = choice y then (1 : ℝ) else 0) at hx
  rw [(isClosed_discrete _).closure_eq] at hx
  have hi : i = choice x := by by_contra h; exact hx (ite_eq_right h)
  subst i
  obtain ⟨x, _⟩ := x
  change x = 1 ∨ x.val = 2 * (choice ⟨x, by trivial⟩).val
  fin_cases x
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private def contraction : HasFiberwiseContraction cover cover_le :=
  contractionOfPartition cover partition (fun _ _ ↦ trivial) subordinate cover_le

private def vertex : Space cover :=
  RelativeRealization.ι _ (cover 0) ⦋0⦌
    (simplex cover ⦋0⦌ (OrderHom.const _ (0 : Fin 2)) (fun _ ↦ le_rfl))
    (⟨1, Or.inl rfl⟩, StdSimplex.single 0)

private def half : I := ⟨1 / 2, by constructor <;> norm_num⟩

/-- The cover is proper on both sides and the original slice homotopy moves
the vertex over the overlap at an interior time. -/
theorem movingCover :
    (∀ i, cover i < U) ∧ (∀ x : U.1, ∃ i, (x : X) ∈ (cover i).1) ∧
      (π cover cover_le).left (contraction.homotopyHom.left (vertex, half)) =
        (π cover cover_le).left vertex ∧
      contraction.homotopyHom.left (vertex, half) ≠ vertex := by
  refine ⟨?_, covers, projection_homotopy cover partition _ subordinate cover_le _ _, ?_⟩
  · intro i
    refine lt_of_le_of_ne (cover_le i) (fun h ↦ ?_)
    fin_cases i
    · have hx : (2 : X) ∈ U.1 := trivial
      rw [← h] at hx
      exact (show ¬ ((2 : Fin 3) = 1 ∨ (2 : Fin 3).val = 2 * (0 : Fin 2).val) by decide) hx
    · have hx : (0 : X) ∈ U.1 := trivial
      rw [← h] at hx
      exact (show ¬ ((0 : Fin 3) = 1 ∨ (0 : Fin 3).val = 2 * (1 : Fin 2).val) by decide) hx
  · intro h
    have hw : weights cover vertex = (StdSimplex.single (R := ℝ) (0 : Fin 1)).map
        (OrderHom.const _ (0 : Fin 2)) :=
      weights_ι cover (cover 0) ⦋0⦌ (OrderHom.const _ (0 : Fin 2))
        (fun _ ↦ le_rfl) (⟨1, Or.inl rfl⟩, StdSimplex.single 0)
    have hbase : (projection cover cover_le vertex : X) = 1 :=
      projection_ι cover cover_le _ _ _ _
    have hp : partition 0 (projection cover cover_le vertex) = 0 := by
      change (if (0 : Fin 2) = (if (projection cover cover_le vertex : X) = 0 then 0 else 1)
        then (1 : ℝ) else 0) = 0
      rw [hbase]
      rfl
    have hmove := congrArg (fun y ↦ (weights cover y).weights 0) h
    change (weights cover (homotopy cover partition _ subordinate cover_le (vertex, half))).weights 0 =
      (weights cover vertex).weights 0 at hmove
    rw [homotopy_weight, hp, hw, StdSimplex.map_single] at hmove
    norm_num [half] at hmove

private def target : Over X :=
  Over.mk (TopCat.ofHom (ContinuousMap.fst : C(Fin 3 × ℝ, Fin 3)))

private def sectionSimplex : RelativeSingularSimplex target U.1 ⦋1⦌ := by
  have hbase : Continuous (fun y : U.1 ↦ (y.val.val : ℝ)) := continuous_of_discreteTopology
  exact ⟨⟨fun z ↦ (z.1.val, (z.1.val.val : ℝ) + z.2.weights 1),
    (continuous_subtype_val.comp continuous_fst).prodMk
      ((hbase.comp continuous_fst).add
        ((StdSimplex.continuous_weights_apply ℝ (1 : Fin 2)).comp continuous_snd))⟩, fun _ ↦ rfl⟩

private def overlap : B := ⟨⟨{1}, isOpen_discrete _⟩, trivial⟩

private def edge : ((coveringNervePresheaf cover).obj (op overlap)).obj (op ⦋1⦌) :=
  simplex cover ⦋1⦌ (OrderHom.id : Fin 2 →o Fin 2) (fun _ _ hx ↦ Or.inl hx)

private def sectionOnEdge (t : StdSimplex ℝ (Fin 2)) : ℝ :=
  ((((coveringNerveRestriction (relativeSingularBasisPresheaf B target) cover_le).app (op ⦋1⦌)
    sectionSimplex).app (op overlap)).app (op ⦋1⦌) (edge, stdSimplex.objEquiv.symm (𝟙 _))).val
      (⟨1, rfl⟩, t) |>.2

/-- The literal restriction reads both ends of the section on the original
ordered edge in the overlap. -/
theorem restrictionOnOverlap :
    sectionOnEdge (StdSimplex.single 0) = 1 ∧ sectionOnEdge (StdSimplex.single 1) = 2 := by
  unfold sectionOnEdge
  rw [relativeSingular_coveringNerveRestriction_apply cover cover_le target,
    relativeSingular_coveringNerveRestriction_apply cover cover_le target]
  norm_num [sectionSimplex, StdSimplex.map_id]

/-- The same continuous map produces a sheaf on the basis used in this example. -/
theorem sheafOnDiscreteBasis :
    letI := basisOpensSemilatticeInf (B := B) (fun _ ↦ Set.mem_univ _)
    IsSimplicialPresheafSheaf basisOpensCover (relativeSingularBasisPresheaf B target) := by
  apply isSimplicialPresheafSheaf_relativeSingular (B := B) ?_ (fun _ ↦ Set.mem_univ _) ?_ target
  · convert isTopologicalBasis_opens (α := X) using 1
    ext W
    exact ⟨fun ⟨V, hV⟩ ↦ hV ▸ V.1.isOpen, fun hW ↦ ⟨⟨⟨W, hW⟩, trivial⟩, rfl⟩⟩
  · intro V
    let : Finite V.1 := Finite.of_injective _ Subtype.val_injective
    infer_instance

end
end HigherToposTheory.Examples.RelativeSingularSectionsSheaf
