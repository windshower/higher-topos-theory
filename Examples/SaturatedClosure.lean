module

import HigherToposTheory.Chapter5.SaturatedClosure

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

private def triangleGenerators : Set ((Δ[1] : SSet.{0}) ⟶ Δ[2]) :=
  {stdSimplex.δ (2 : Fin 3), stdSimplex.δ (0 : Fin 3)}

/-- The long edge is not among the original two edges. -/
example : stdSimplex.δ (1 : Fin 3) ∉ triangleGenerators := by
  simp only [triangleGenerators, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  constructor
  · intro h
    exact (by decide : (1 : Fin 3) ≠ 2)
      (SimplexCategory.δ_injective (SSet.stdSimplex.map_injective h))
  · intro h
    exact (by decide : (1 : Fin 3) ≠ 0)
      (SimplexCategory.δ_injective (SSet.stdSimplex.map_injective h))

/-- Composition adds the long edge, so this is a moving witness. -/
example : stdSimplex.δ (1 : Fin 3) ∈ saturatedClosure.{0,0} triangleGenerators := by
  have h₀ : stdSimplex.δ (0 : Fin 3) ∈ saturatedClosure.{0,0} triangleGenerators :=
    subset_saturatedClosure triangleGenerators (by simp [triangleGenerators])
  have h₂ : stdSimplex.δ (2 : Fin 3) ∈ saturatedClosure.{0,0} triangleGenerators :=
    subset_saturatedClosure triangleGenerators (by simp [triangleGenerators])
  have h := (isSaturated_saturatedClosure triangleGenerators).comp (𝟙 Δ[2])
  simpa only [Category.comp_id] using h (by simpa only [Category.comp_id] using h₂)
    (by simpa only [Category.comp_id] using h₀)

/-- The empty intersection is the universal saturated edge class. -/
example : IsSaturated.{0,0} (Set.univ : Set ((Δ[1] : SSet.{0}) ⟶ Δ[2])) := by
  simpa only [Set.sInter_empty] using
    (isSaturated_sInter (∅ : Set (Set ((Δ[1] : SSet.{0}) ⟶ Δ[2]))) (by simp))

/-- The comparison applies to the same original edges and a genuine target. -/
example : saturatedClosure.{0,0} triangleGenerators ⊆ Set.univ := by
  have h : IsSaturated.{0,0} (Set.univ : Set ((Δ[1] : SSet.{0}) ⟶ Δ[2])) := by
    simpa only [Set.sInter_empty] using
      (isSaturated_sInter (∅ : Set (Set ((Δ[1] : SSet.{0}) ⟶ Δ[2]))) (by simp))
  exact (saturatedClosure_subset_iff h).2 (Set.subset_univ _)

example : IsSmallGeneratedSaturated.{0,0} (saturatedClosure.{0,0} triangleGenerators) :=
  isSmallGeneratedSaturated_saturatedClosure _
