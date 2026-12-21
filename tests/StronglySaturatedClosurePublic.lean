module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet
open HigherToposTheory.LocalEquivalences
open scoped Simplicial

example : List Lean.Name :=
  [``isStronglySaturated_sInter, ``isLeast_stronglySaturatedClosure,
    ``stronglySaturatedClosure_subset_iff, ``IsSmallGeneratedStronglySaturated]

private def triangleGenerators : Set ((Δ[1] : SSet.{0}) ⟶ Δ[2]) :=
  {stdSimplex.δ (2 : Fin 3), stdSimplex.δ (0 : Fin 3)}

/-- The original two successive edges generate the long edge of Δ². -/
example : stdSimplex.δ (1 : Fin 3) ∈ stronglySaturatedClosure.{0,0} triangleGenerators := by
  have h₀ : stdSimplex.δ (0 : Fin 3) ∈ stronglySaturatedClosure.{0,0} triangleGenerators :=
    subset_stronglySaturatedClosure triangleGenerators (by simp [triangleGenerators])
  have h₂ : stdSimplex.δ (2 : Fin 3) ∈ stronglySaturatedClosure.{0,0} triangleGenerators :=
    subset_stronglySaturatedClosure triangleGenerators (by simp [triangleGenerators])
  have h := ((isStronglySaturated_stronglySaturatedClosure triangleGenerators).twoOfThree (𝟙 Δ[2])).1
  simpa only [Category.comp_id] using h (by simpa only [Category.comp_id] using h₂)
    (by simpa only [Category.comp_id] using h₀)

example : IsSmallGeneratedStronglySaturated.{0,0}
    (stronglySaturatedClosure.{0,0} triangleGenerators) :=
  isSmallGeneratedStronglySaturated_stronglySaturatedClosure _

universe u w

/-- The existing closed-complement class receives the least strongly
saturated class of its original generators. -/
example {C : SSet.{u}} (i U : C _⦋0⦌) :
    stronglySaturatedClosure.{u,w} (ClosedComplementLocality.awayGenerators i U) ⊆
      ClosedComplementLocality.awayClass.{u,w} i U :=
  (stronglySaturatedClosure_subset_iff (ClosedComplementLocality.isStronglySaturated_awayClass i U)).2
    (ClosedComplementLocality.awayGenerators_subset_awayClass i U)
