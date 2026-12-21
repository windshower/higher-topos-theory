module

import HigherToposTheory.Chapter1.BisimplicialReedyInjective
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.Tactic.FinCases

/-!
# The relative matching and latching maps of a horizontal edge

The horizontal edge is constant in the inner direction. Its collapse
has two distinct proper-face restrictions in the first matching
projection and a constant value in the second projection.
-/

open CategoryTheory Limits Opposite HigherToposTheory HigherToposTheory.BisimplicialReedy
open scoped Simplicial

namespace HigherToposTheory.Examples.BisimplicialReedyInjective

private abbrev discreteRows : Type ⥤ SSet.{0} := Functor.const _
private abbrev edgeRows : SimplicialObject SSet.{0} := (Δ[1] : SSet.{0}) ⋙ discreteRows
private abbrev pointRows : SimplicialObject SSet.{0} := (Δ[0] : SSet.{0}) ⋙ discreteRows

private def collapse : edgeRows ⟶ pointRows :=
  Functor.whiskerRight (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) discreteRows

private def coface (i : Fin 2) : FaceIndex 1 :=
  ⟨Under.mk (SimplexCategory.δ i).op,
    (simplexReedyCategory_right_iff _).2
      (SimplexCategory.mono_iff_injective.1 (inferInstanceAs (Mono (SimplexCategory.δ i)))),
    fun h ↦ (by decide : (0 : ℕ) ≠ 1) (congrArg (fun a : SimplexCategoryᵒᵖ ↦ a.unop.len) h)⟩

private def edge : (edgeRows.obj (op ⦋1⦌)).obj (op ⦋0⦌) :=
  SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)

/-- The two distinct cofaces are read off the first literal matching
projection. The other projection gives the original collapsed edge. -/
example (i : Fin 2) :
    SSet.stdSimplex.obj₀Equiv
      ((literalRelativeMatchingMap collapse 1 ≫ pullback.fst _ _ ≫
        limit.π (literalMatchingDiagram edgeRows 1) (coface i)).app (op ⦋0⦌) edge) = i.rev ∧
    (literalRelativeMatchingMap collapse 1 ≫ pullback.snd _ _).app (op ⦋0⦌) edge =
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) := by
  constructor
  · erw [← Category.assoc, literalRelativeMatchingMap_fst, R.matchingMap_π]
    fin_cases i <;> rfl
  · erw [literalRelativeMatchingMap_snd]
    rfl

/-- The two comparison isomorphisms are used on the same nonidentity
bisimplicial map, including the evaluated degree-two latching pushout. -/
example :
    literalRelativeMatchingMap collapse 1 ≫ (literalRelativeMatchingIso collapse 1).hom =
      LeanFormalizations.CompleteSegalSpaces.relativeMatchingMap collapse 1 ∧
    (relativeLatchingEvaluationIso collapse 2 (op ⦋1⦌)).hom ≫
      ReedyCategory.relativeLatchingMap (Functor.whiskerRight collapse (innerEvaluation (op ⦋1⦌)))
        R (op ⦋2⦌) =
      (ReedyCategory.relativeLatchingMap collapse R (op ⦋2⦌)).app (op ⦋1⦌) :=
  ⟨literalRelativeMatchingMap_comp_iso collapse 1, relativeLatchingEvaluationIso_comp collapse 2 _⟩

end HigherToposTheory.Examples.BisimplicialReedyInjective
