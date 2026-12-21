module

import HigherToposTheory.Chapter1.BisimplicialDiagonalHomotopyColimit

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory.BisimplicialDiagonal
open LeanFormalizations.Quasicategories (toKanHomotopyCategory)
open scoped Simplicial

noncomputable section

private abbrev externalProduct : Diagram.{0} :=
  (Δ[2] : SSet.{0}) ⋙ Functor.const SimplexCategoryᵒᵖ ⋙
    (curriedTensor SSet.{0}).flip.obj (Δ[1] : SSet.{0})

private abbrev twoSimplex : (Δ[2] : SSet.{0}).obj (op ⦋2⦌) :=
  SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)

private abbrev edge : (Δ[1] : SSet.{0}).obj (op ⦋1⦌) :=
  SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)

private abbrev face (i : Fin 3) : (Δ[2] : SSet.{0}).obj (op ⦋1⦌) :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ i)

private def representFace (i : Fin 3) : (diagonal.obj externalProduct).obj (op ⦋1⦌) :=
  ((coend.ι (realizationWeight externalProduct) ⦋2⦌ ≫
    (realizationIso externalProduct).hom).app (op ⦋1⦌)) ((twoSimplex, edge), face i)

private theorem representFace_eq (i : Fin 3) : representFace i = (face i, edge) := by
  refine (realizationIso_hom_representative externalProduct ⦋2⦌ (op ⦋1⦌)
    (twoSimplex, edge) (face i)).trans ?_
  change ((SSet.stdSimplex.obj ⦋2⦌).map (SSet.stdSimplex.objEquiv (face i)).op twoSimplex, edge) = _
  rw [Equiv.apply_symm_apply, SSet.stdSimplex.map_objEquiv_symm, Category.comp_id]
  rfl

/-- The weighted representative has outer degree two and inner degree one. The weight
restricts the outer identity simplex to the chosen coface and preserves the original inner
edge. -/
example (i : Fin 3) : representFace i = (face i, edge) :=
  representFace_eq i

/-- Distinct cofaces of the same off-diagonal bisimplex give distinct diagonal edges. -/
example : representFace 0 ≠ representFace 1 := by
  rw [representFace_eq 0, representFace_eq 1]
  intro eq
  have eq' := congrArg (fun (p : (Δ[2] : SSet.{0}).obj (op ⦋1⦌) ×
      (Δ[1] : SSet.{0}).obj (op ⦋1⦌)) ↦ SSet.stdSimplex.objEquiv p.1) eq
  simp only [face, Equiv.apply_symm_apply] at eq'
  exact (by decide : (SimplexCategory.δ (0 : Fin 3)) ≠ SimplexCategory.δ 1) eq'

/-- The same representative maps through the original degree-two colimit leg. -/
example (i : Fin 3) :
    ((coend.ι (realizationWeight externalProduct) ⦋2⦌ ≫
      realizationToColimit externalProduct).app (op ⦋1⦌)) ((twoSimplex, edge), face i) =
      (colimit.ι externalProduct (op ⦋2⦌)).app (op ⦋1⦌) (twoSimplex, edge) :=
  realizationToColimit_representative externalProduct ⦋2⦌ (op ⦋1⦌) (twoSimplex, edge) (face i)

/-- The comparison for this diagram is induced by the two original weighted maps. -/
example : IsIso (weightedGamma externalProduct) ∧ IsIso (gamma externalProduct) ∧
    toKanHomotopyCategory.map (realizationToColimit (projectiveResolution externalProduct)) ≫
      gamma externalProduct = toKanHomotopyCategory.map (realizationToDiagonal externalProduct) :=
  ⟨isIso_weightedGamma _, isIso_gamma _, gamma_fac _⟩
