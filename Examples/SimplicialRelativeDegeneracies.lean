module

import HigherToposTheory.Chapter1.SimplicialRelativeDegeneracies
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.Tactic.FinCases

/-!
# The original latching maps of the standard edge

For the collapse of the standard edge to a vertex, the two constant
2-simplices at its endpoints have the same image. The relative pushout
identifies them with the unique degenerate 2-simplex of the target.
-/

open CategoryTheory Limits Opposite HigherToposTheory
  HigherToposTheory.SimplicialRelativeDegeneracies
open scoped Simplicial

namespace HigherToposTheory.Examples.SimplicialRelativeDegeneracies

private def collapse : (Δ[1] : SSet.{0}) ⟶ Δ[0] :=
  SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)

private theorem all_edge_two_simplices_degenerate (x : (Δ[1] : SSet.{0}) _⦋2⦌) :
    x ∈ (Δ[1] : SSet.{0}).degenerate 2 := by
  rw [SSet.degenerate_eq_univ_of_hasDimensionLT _ 2 2]
  exact Set.mem_univ x

/-- Injectivity of the degree-two comparison alone does not imply
injectivity of the degree-two component. -/
private theorem collapseDegreeTwo :
    Function.Injective (relativeMap collapse 2) ∧
      ¬ Function.Injective (collapse.app (op ⦋2⦌)) := by
  have : Subsingleton ((Δ[0] : SSet.{0}) _⦋2⦌) :=
    SSet.stdSimplex.objEquiv.injective.subsingleton
  constructor
  · have leftSurjective : Function.Surjective
        (pushout.inl (mapDegenerate collapse 2) (degenerateInclusion _ 2)) := by
      intro p
      obtain h | ⟨x, rfl⟩ := Types.eq_or_eq_of_isPushout
        (IsPushout.of_hasPushout (mapDegenerate collapse 2) (degenerateInclusion _ 2)) p
      · exact h
      · let z : (Δ[1] : SSet.{0}).degenerate 2 := ⟨x, all_edge_two_simplices_degenerate x⟩
        exact ⟨mapDegenerate collapse 2 z,
          ConcreteCategory.congr_hom (pushout.condition (f := mapDegenerate collapse 2)) z⟩
    intro p q _
    obtain ⟨a, rfl⟩ := leftSurjective p
    obtain ⟨b, rfl⟩ := leftSurjective q
    exact congrArg _ (Subsingleton.elim a b)
  · intro h
    let a := SimplexCategory.const ⦋2⦌ ⦋1⦌ 0
    let b := SimplexCategory.const ⦋2⦌ ⦋1⦌ 1
    have hab : a = b := SSet.stdSimplex.objEquiv.symm.injective
      (h (a₁ := SSet.stdSimplex.objEquiv.symm a) (a₂ := SSet.stdSimplex.objEquiv.symm b)
        (Subsingleton.elim _ _))
    have h01 : (0 : Fin 2) = 1 := SimplexCategory.congr_toOrderHom_apply hab 0
    exact (by decide : (0 : Fin 2) ≠ 1) h01

/-- The original relative latching map for the collapse is mono in degree two,
even though the original map of two-simplices identifies the endpoints. -/
example :
    Mono (ReedyCategory.relativeLatchingMap collapse simplexReedyCategory.op (op ⦋2⦌)) ∧
      ¬ Function.Injective (collapse.app (op ⦋2⦌)) := by
  let : Mono (relativeMap collapse 2) := (mono_iff_injective _).2 collapseDegreeTwo.1
  refine ⟨?_, collapseDegreeTwo.2⟩
  rw [← relativeLatchingIsoDegenerate_hom_comp]
  infer_instance

/-- At degree zero the actual latching colimit is empty. -/
example : IsEmpty (colimit (latchingDiagram (Δ[1] : SSet.{0}) 0)) :=
  ⟨fun x ↦ by
    have h := ((latchingIsoDegenerate (Δ[1] : SSet.{0}) 0).hom x).property
    simp only [SSet.degenerate_zero, Set.mem_empty_iff_false] at h⟩

private abbrev sigmaIndex (i : Fin 2) : LatchingIndex 2 :=
  degeneracyIndex (by decide : 1 < 2) (SimplexCategory.σ i)

private abbrev edge : (Δ[1] : SSet.{0}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)

private noncomputable def probe (i : Fin 2) : colimit (latchingDiagram (Δ[1] : SSet.{0}) 2) :=
  colimit.ι (latchingDiagram (Δ[1] : SSet.{0}) 2) (sigmaIndex i) edge

private theorem latching_middle (i : Fin 2) :
    (ReedyCategory.latchingMap (Δ[1] : SSet.{0}) simplexReedyCategory.op
      (op ⦋2⦌) (probe i)) (1 : Fin 3) = i := by
  have h := congrArg (fun f ↦ f edge)
    (ReedyCategory.latchingMap_ι (Δ[1] : SSet.{0}) simplexReedyCategory.op (op ⦋2⦌) (sigmaIndex i))
  change ReedyCategory.latchingMap (Δ[1] : SSet.{0}) simplexReedyCategory.op
    (op ⦋2⦌) (probe i) = (Δ[1] : SSet.{0}).σ i edge at h
  rw [h]
  fin_cases i <;> rfl

/-- The two degeneracies of the nondegenerate edge remain distinct in the
actual latching colimit and have distinct middle vertices. -/
example : probe 0 ≠ probe 1 := by
  intro h
  have e := congrArg (fun x ↦ (ReedyCategory.latchingMap (Δ[1] : SSet.{0}) simplexReedyCategory.op
    (op ⦋2⦌) x) (1 : Fin 3)) h
  rw [latching_middle, latching_middle] at e
  exact (by decide : (0 : Fin 2) ≠ 1) e

private abbrev endpointEdge : (Δ[1] : SSet.{0}) _⦋1⦌ :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)

/-- Applying the same two latching legs to a constant edge gives one colimit point. -/
example :
    colimit.ι (latchingDiagram (Δ[1] : SSet.{0}) 2) (sigmaIndex 0) endpointEdge =
      colimit.ι (latchingDiagram (Δ[1] : SSet.{0}) 2) (sigmaIndex 1) endpointEdge := by
  apply (mono_iff_injective _).1 (mono_latchingMap (Δ[1] : SSet.{0}) 2)
  have h (i : Fin 2) := congrArg (fun f ↦ f endpointEdge)
    (ReedyCategory.latchingMap_ι (Δ[1] : SSet.{0}) simplexReedyCategory.op (op ⦋2⦌) (sigmaIndex i))
  exact (h 0).trans ((rfl : (Δ[1] : SSet.{0}).σ 0 endpointEdge =
    (Δ[1] : SSet.{0}).σ 1 endpointEdge).trans (h 1).symm)

end HigherToposTheory.Examples.SimplicialRelativeDegeneracies
