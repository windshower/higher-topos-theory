import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter4.Cofinality
import HigherToposTheory.Chapter5.FilteredSpaceColimits

/-!
The cofinal map selecting the terminal endpoint of the walking arrow
restricts the empty-to-point diagram to the point. The two endpoint
restrictions differ, and the comparison of colimit functors uses the
terminal endpoint on the full parameter simplicial set.
-/

open CategoryTheory HigherToposTheory MonoidalClosed Opposite SSet
open scoped Simplicial

namespace FilteredSpaceColimitsExamples

noncomputable section

local instance smallSimplex (n : ℕ) : FunctorToTypes.Small.{0} (Δ[n] : SSet.{1}) :=
  fun _ ↦ small_of_injective (f := stdSimplex.objEquiv) stdSimplex.objEquiv.injective

private def emptyToUnit : (PEmpty : Type 0) ⟶ (PUnit : Type 0) := ↾fun _ ↦ PUnit.unit

private def emptyToPoint : (Δ[1] : SSet.{1}) ⟶ spaces.{0} :=
  SSet.yonedaEquiv.symm
    (discreteSpaces.app (op ⦋1⦌) (ComposableArrows.mk₁ emptyToUnit))

private abbrev terminalEndpoint := SSet.stdSimplex.{1}.δ (0 : Fin 2)

private theorem terminalEndpoint_value :
    SSet.yonedaEquiv (terminalEndpoint ≫ emptyToPoint) = spaces.ofKan (discreteKan PUnit) := by
  rw [stdSimplex.yonedaEquiv_δ_comp, emptyToPoint, Equiv.apply_symm_apply]
  have h : (nerve (Type 0)).δ 0 (ComposableArrows.mk₁ emptyToUnit) =
      nerveEquiv.symm (PUnit : Type 0) := ComposableArrows.ext₀ rfl
  exact ((discreteSpaces.naturality_apply (SimplexCategory.δ (0 : Fin 2)).op _).symm).trans
    ((congrArg (fun a ↦ discreteSpaces.app (op ⦋0⦌) a) h).trans (discreteSpaces_vertex PUnit))

private theorem initialEndpoint_value :
    SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ emptyToPoint) = spaces.ofKan (discreteKan PEmpty) := by
  rw [stdSimplex.yonedaEquiv_δ_comp, emptyToPoint, Equiv.apply_symm_apply]
  have h : (nerve (Type 0)).δ 1 (ComposableArrows.mk₁ emptyToUnit) =
      nerveEquiv.symm (PEmpty : Type 0) := ComposableArrows.ext₀ rfl
  exact ((discreteSpaces.naturality_apply (SimplexCategory.δ (1 : Fin 2)).op _).symm).trans
    ((congrArg (fun a ↦ discreteSpaces.app (op ⦋0⦌) a) h).trans (discreteSpaces_vertex PEmpty))

example : terminalEndpoint ≫ emptyToPoint ≠ stdSimplex.δ (1 : Fin 2) ≫ emptyToPoint := by
  intro h
  have hv := terminalEndpoint_value.symm.trans
    ((congrArg SSet.yonedaEquiv h).trans initialEndpoint_value)
  have he := congrArg (fun z ↦ (spaces.vertexEquiv z).obj _⦋0⦌) hv
  change PUnit = PEmpty at he
  exact PEmpty.elim (he ▸ PUnit.unit)

example :
    ((pre terminalEndpoint).app spaces.{0}).app (op ⦋0⦌)
      (SSet.functionSpaceVertexEquiv _ _ emptyToPoint) =
        SSet.functionSpaceVertexEquiv _ _ (SSet.const (spaces.ofKan (discreteKan PUnit))) ∧
    AreHomotopic (spaceColimitFunctor (Δ[1] : SSet.{1}))
      ((pre terminalEndpoint).app spaces.{0} ≫ spaceColimitFunctor Δ[0]) := by
  refine ⟨?_, areHomotopic_spaceColimitFunctor_cofinal isCofinal_terminalEndpoint⟩
  rw [SSet.functionSpaceVertexEquiv_pre]
  apply congrArg (SSet.functionSpaceVertexEquiv _ _)
  exact SSet.yonedaEquiv.injective (terminalEndpoint_value.trans (SSet.yonedaEquiv_const _).symm)

end

end FilteredSpaceColimitsExamples
