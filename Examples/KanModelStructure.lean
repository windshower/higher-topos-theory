module

import HigherToposTheory.Chapter1.KanModelStructure
import HigherToposTheory.Chapter1.SimplicialLocalizedVertices
import LeanFormalizations.CompleteSegalSpaces.DiscreteFibrations
import LeanFormalizations.Quasicategories.KanPullbackCospans

/-! Base change of the actual ordinal degeneracy along a two-sheet Kan
fibration over the walking edge. -/

open CategoryTheory Category Limits SSet HomotopicalAlgebra Opposite
open HigherToposTheory
open LeanFormalizations.Quasicategories (kanFibration_pullback_snd)
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.KanModelStructure

noncomputable section

local instance exampleKanModel : ModelCategory (SSet.{0}) := kanQuillenModelCategory

private abbrev I := (Δ[1] : SSet.{0})
private abbrev sheets := (SimplicialObject.const (Type 0)).obj (Fin 2)
private abbrev singleton := (SimplicialObject.const (Type 0)).obj PUnit
private abbrev sheetMap : sheets ⟶ singleton := SSet.const PUnit.unit
private abbrev baseMap : I ⟶ singleton := SSet.const PUnit.unit
private abbrev projection : pullback sheetMap baseMap ⟶ I := pullback.snd sheetMap baseMap

private abbrev degeneracy : (Δ[2] : SSet.{0}) ⟶ I :=
  SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 2))

private abbrev baseVertex (j : Fin 2) : (Δ[0] : SSet.{0}) ⟶ I :=
  SSet.const (SSet.stdSimplex.obj₀Equiv.symm j)

private abbrev testVertex (sheet : Fin 2) (j : Fin 3) :
    (Δ[0] : SSet.{0}) ⟶ pullback degeneracy projection :=
  let v : (Δ[0] : SSet.{0}) ⟶ Δ[2] := SSet.const (SSet.stdSimplex.obj₀Equiv.symm j)
  let w := pullback.lift (SSet.const sheet : (Δ[0] : SSet.{0}) ⟶ sheets) (v ≫ degeneracy) (by
    exact (Functor.isTerminalConst _ Types.isTerminalPUnit).hom_ext _ _)
  pullback.lift v w (pullback.lift_snd _ _ _).symm

/-- The geometric horn notation includes degree zero, even though the
fibration test below uses a positive-dimensional horn. -/
example : Set.range (toTop.map (horn.{0} 0 0).ι) = ∅ := by
  rw [HigherToposTheory.KanModelStructure.range_realizedHorn]
  apply Set.eq_empty_iff_forall_notMem.2
  rintro z ⟨j, hj, _⟩
  exact hj (Fin.eq_zero j)

/-- The actual pullback of the noninjective ordinal degeneracy is a Kan weak
equivalence. The two different vertices over zero are identified on the base,
while the test at the other sheet still projects to the nondegenerate edge's
other endpoint. -/
example :
    HasLiftingProperty (horn 1 (0 : Fin 2)).ι projection ∧
      WeakEquivalence (pullback.snd degeneracy projection) ∧
      testVertex 0 0 ≫ pullback.snd degeneracy projection ≫ projection = baseVertex 0 ∧
      testVertex 0 1 ≫ pullback.snd degeneracy projection ≫ projection = baseVertex 0 ∧
      testVertex 1 2 ≫ pullback.snd degeneracy projection ≫ projection = baseVertex 1 ∧
      testVertex 0 0 ≫ pullback.snd degeneracy projection ≫ pullback.fst sheetMap baseMap =
        SSet.const (0 : Fin 2) ∧
      testVertex 1 2 ≫ pullback.snd degeneracy projection ≫ pullback.fst sheetMap baseMap =
        SSet.const (1 : Fin 2) ∧
      baseVertex 0 ≠ baseVertex 1 := by
  let : Fibration sheetMap := SSet.fibration_of_const sheetMap
  have hp : Fibration projection := kanFibration_pullback_snd sheetMap baseMap
  have hq : WeakEquivalence degeneracy :=
    (weakEquivalence_iff _).2 (simplicialGeometricWeakEquivalences_stdSimplex degeneracy)
  refine ⟨(HigherToposTheory.KanModelStructure.fibration_iff_horn projection).1 hp 0 0,
    (isRightProper_iff _).1 HigherToposTheory.KanModelStructure.rightProper
      (IsPullback.of_hasPullback degeneracy projection) hp hq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pullback.lift_snd_assoc, pullback.lift_snd, SSet.const_comp]
    rfl
  · rw [pullback.lift_snd_assoc, pullback.lift_snd, SSet.const_comp]
    rfl
  · rw [pullback.lift_snd_assoc, pullback.lift_snd, SSet.const_comp]
    rfl
  · rw [pullback.lift_snd_assoc, pullback.lift_fst]
  · rw [pullback.lift_snd_assoc, pullback.lift_fst]
  · intro h
    have hv := congrArg SSet.yonedaEquiv h
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hv
    exact (by decide : (0 : Fin 2) ≠ 1) (SSet.stdSimplex.obj₀Equiv.symm.injective hv)

end

end HigherToposTheory.Examples.KanModelStructure
