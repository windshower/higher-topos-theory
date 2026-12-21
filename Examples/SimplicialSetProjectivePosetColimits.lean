module

import HigherToposTheory.Chapter1.SimplicialSetProjectivePosetColimits

/-!
Attach the actual standard interval along its boundary to a single vertex.
The two distinct boundary vertices have equal images in the pushout.
-/

open CategoryTheory Limits HigherToposTheory SSet
open scoped Simplicial

noncomputable section

private abbrev point := (Δ[0] : SSet.{0})
private abbrev edge := (Δ[1] : SSet.{0})
private abbrev endpoints := (∂Δ[1] : SSet.{0})
private abbrev collapse : endpoints ⟶ point := stdSimplex.isTerminalObj₀.from _
private abbrev boundaryInclusion : endpoints ⟶ edge := (boundary 1).ι

private theorem distinctFaces :
    (stdSimplex.δ (0 : Fin 2) : point ⟶ edge) ≠ stdSimplex.δ (1 : Fin 2) := by
  intro h
  exact (by decide : (0 : Fin 2) ≠ 1)
    (SimplexCategory.δ_injective (stdSimplex.map_injective h))

example {P : SSet.{0} → Prop} (hW : IsStableUnderSimplicialWeakEquivalences P)
    (hcol : IsClosedUnderProjectivePosetColimits P)
    (hb : P endpoints) (hp : P point) (he : P edge) :
    P (pushout collapse boundaryInclusion) ∧
      (stdSimplex.δ (0 : Fin 2) : point ⟶ edge) ≠ stdSimplex.δ (1 : Fin 2) ∧
      (stdSimplex.δ (0 : Fin 2) : point ⟶ edge) ≫ pushout.inr collapse boundaryInclusion =
        stdSimplex.δ (1 : Fin 2) ≫ pushout.inr collapse boundaryInclusion := by
  refine ⟨hcol.mem_of_isPushout hW (IsPushout.of_hasPushout collapse boundaryInclusion)
    inferInstance hb hp he, distinctFaces, ?_⟩
  have face (k : Fin 2) :
      (stdSimplex.δ k : point ⟶ edge) ≫ pushout.inr collapse boundaryInclusion =
        pushout.inl collapse boundaryInclusion := by
    rw [← boundary.ι_ι, Category.assoc, ← pushout.condition]
    have h : boundary.ι k ≫ collapse = 𝟙 point := stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← Category.assoc, h, Category.id_comp]
  exact (face 0).trans (face 1).symm
