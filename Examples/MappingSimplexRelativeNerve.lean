module

import HigherToposTheory.Chapter3.MappingSimplexRelativeNerve
import HigherToposTheory.Chapter2.Bifibrations

open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

private abbrev P : SSet.{0} := Δ[0]
private abbrev I : SSet.{0} := Δ[1]
private abbrev A : Fin 2 ⥤ SSet.{0} := ComposableArrows.mk₁ (stdSimplex.δ (1 : Fin 2))
private abbrev v : P _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
private abbrev x : P _⦋1⦌ := SSet.yonedaEquiv (SSet.const (X := I) v)
private abbrev edge : I ⟶ covariantMappingSimplex A :=
  SSet.yonedaEquiv.symm ⟨𝟙 ⦋1⦌, x⟩

-- The diagram changes from the point to the walking arrow. Its marked edge
-- over the nondegenerate base arrow survives the comparison with its marking.
example :
    edge ≫ covariantMappingSimplexToRelativeNerve A ≫ relativeNerveOrdinalProjection A = 𝟙 I ∧
      let z := SSet.yonedaEquiv (edge ≫ covariantMappingSimplexToRelativeNerve A)
      SSet.yonedaEquiv (z.value (1 : Fin 2)) ∈
        ((relativeNerveOrdinalDiagram A).obj (z.base.obj 1)).degenerate 1 := by
  constructor
  · rw [covariantMappingSimplexToRelativeNerve_projection]
    apply SSet.yonedaEquiv.injective
    change stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) = SSet.yonedaEquiv (𝟙 I)
    rfl
  · apply covariantMappingSimplexToRelativeNerve_marked
    apply (covariantMappingSimplexMarkedEdges_yonedaEquiv_symm A (𝟙 ⦋1⦌) x).2
    exact (isDegenerateEdge_iff_mem_degenerate _).1 ⟨v, rfl⟩

example (i : Fin 2) :
    IsIso (covariantMappingSimplexFiberComparison A (relativeNerveOrdinalProjection A)
      (covariantMappingSimplexToRelativeNerve A) (covariantMappingSimplexToRelativeNerve_projection A) i) := by
  rw [covariantMappingSimplexToRelativeNerve_fiberComparison]
  infer_instance
