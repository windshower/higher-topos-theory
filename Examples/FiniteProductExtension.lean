module

import HigherToposTheory.Chapter5.FiniteProductExtension
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

open CategoryTheory Opposite HigherToposTheory HigherToposTheory.FiniteProductEnvelope
open scoped Simplicial

namespace FiniteProductExtensionExamples

noncomputable section

private abbrev source : FiniteProductEnvelope.{0} SimplexCategory :=
  ofFamily (Fin 2) (fun _ ↦ ⦋1⦌)

private abbrev target : FiniteProductEnvelope.{0} SimplexCategory :=
  ofFamily (Fin 3) (fun _ ↦ ⦋1⦌)

private abbrev emptyFamily : FiniteProductEnvelope.{0} SimplexCategory :=
  ofFamily PEmpty PEmpty.elim

private abbrev diagram := (extend.{0} SimplexCategory SSet.{0}).obj SSet.stdSimplex

private def collapse : ⦋1⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.σ 0 ≫ SimplexCategory.δ 1

-- Both first coordinates use source index 1, but only the first applies collapse.
private def duplicate : source ⟶ target :=
  homMk (fun i : Fin 3 ↦ if i = 2 then (0 : Fin 2) else (1 : Fin 2))
    (fun i : Fin 3 ↦ if i = 0 then collapse else 𝟙 _)

private def toEmpty : target ⟶ emptyFamily :=
  homMk PEmpty.elim (fun i ↦ nomatch i)

private def sourceVertex : (diagram.obj source).obj (op ⦋0⦌) :=
  (degreewiseEquiv SSet.stdSimplex source (op ⦋0⦌)).symm
    (fun i : Fin 2 ↦ SSet.stdSimplex.objEquiv.symm (if i = 0 then SimplexCategory.δ 1
      else SimplexCategory.δ 0))

private def vertexNumber (x : (SSet.stdSimplex.{0}.obj ⦋1⦌).obj (op ⦋0⦌)) : Fin 2 :=
  (SSet.stdSimplex.objEquiv x).toOrderHom 0

-- The three output vertices, in order, are (0, 1, 0).
example :
    let y := degreewiseEquiv SSet.stdSimplex target (op ⦋0⦌)
      ((diagram.map duplicate).app (op ⦋0⦌) sourceVertex)
    vertexNumber (y (0 : Fin 3)) = 0 ∧ vertexNumber (y (1 : Fin 3)) = 1 ∧
      vertexNumber (y (2 : Fin 3)) = 0 := by
  dsimp only
  have h (i : Fin 3) := degreewiseEquiv_map SSet.stdSimplex duplicate (op ⦋0⦌) sourceVertex i
  refine ⟨?_, ?_, ?_⟩
  · rw [h (0 : Fin 3)]
    unfold sourceVertex
    rw [Equiv.apply_symm_apply]
    rfl
  · rw [h (1 : Fin 3)]
    unfold sourceVertex
    rw [Equiv.apply_symm_apply]
    rfl
  · rw [h (2 : Fin 3)]
    unfold sourceVertex
    rw [Equiv.apply_symm_apply]
    rfl

-- The image of the nontrivial tuple at the empty family is the unique simplex there.
example (z : (diagram.obj emptyFamily).obj (op ⦋0⦌)) :
    (diagram.map (duplicate ≫ toEmpty)).app (op ⦋0⦌) sourceVertex = z := by
  apply (degreewiseEquiv SSet.stdSimplex emptyFamily (op ⦋0⦌)).injective
  funext i
  exact PEmpty.elim i

-- The empty product has a simplex in every degree.
example (n : SimplexCategoryᵒᵖ) : Nonempty ((diagram.obj emptyFamily).obj n) :=
  ⟨(degreewiseEquiv SSet.stdSimplex emptyFamily n).symm (fun i ↦ nomatch i)⟩

end

end FiniteProductExtensionExamples
