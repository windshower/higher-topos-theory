module

import HigherToposTheory.Chapter7.ClosedComplementLocality
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter4.QuillenTheoremA
import LeanFormalizations.Quasicategories.RightMappingSpaceFinality

open CategoryTheory Limits MorphismProperty Simplicial SSet
open HigherToposTheory HigherToposTheory.ClosedComplementLocality
open LeanFormalizations.Quasicategories hiding IsWeaklyContractible
open scoped Simplicial

namespace HigherToposTheory.Examples.ClosedComplementLocality

private abbrev C := (Δ[2] : SSet.{0})
local instance : C.Quasicategory := quasicategory_stdSimplex 2
private abbrev middle : C _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
private abbrev last : C _⦋0⦌ := stdSimplex.obj₀Equiv.symm 2

private def movingLeg : C.Edge middle last :=
  SSet.Edge.mk
    (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) : Δ[1] ⟶ C)) (by decide) (by decide)

private theorem contractibleAtLast (V : C _⦋0⦌) :
    IsWeaklyContractible (leftMappingSpace V last) := by
  rw [isWeaklyContractible_leftMappingSpace_iff_rightMappingSpace]
  have h := (isFinal_iff_rlp_monomorphisms_rightMappingSpace last).1 isFinal_stdSimplex_two_two V
  have ht : trivialKanFibrations
      (terminal.from (LeanFormalizations.Quasicategories.rightMappingSpace V last)) := by
    simpa only [SSet.rlp_monomorphisms] using h
  change simplicialGeometricWeakEquivalences (stdSimplex.isTerminalObj₀.from _)
  let e := terminalIsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀
  rw [show stdSimplex.isTerminalObj₀.from (LeanFormalizations.Quasicategories.rightMappingSpace V last) =
    terminal.from _ ≫ e.hom from stdSimplex.isTerminalObj₀.hom_ext _ _]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences_of_trivialKanFibrations ht)
    (simplicialGeometricWeakEquivalences.of_isIso _)

/-- The product of vertex 1 with the final vertex 2 retains the original
moving edge `1 → 2` as its second projection. -/
example : IsLimitDiagram (originalProductCone movingLeg) ∧
    pairLeg true ≫ originalProductCone movingLeg = (stdSimplex.δ (0 : Fin 3) : Δ[1] ⟶ C) ∧
    pairLeg false ≫ originalProductCone movingLeg ≠ pairLeg true ≫ originalProductCone movingLeg := by
  have hLeg : SSet.yonedaEquiv.symm movingLeg.edge =
      (stdSimplex.δ (0 : Fin 3) : Δ[1] ⟶ C) := by
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv _) = _
    exact Equiv.symm_apply_apply _ _
  refine ⟨(isLimitDiagram_originalProductCone_iff movingLeg).2 (fun V _ ↦ contractibleAtLast V),
    (originalProductCone_leg1 movingLeg).trans hLeg, ?_⟩
  intro h
  have h' := congrArg (fun f : (Δ[1] : SSet.{0}) ⟶ C ↦ SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ f)) h
  change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ (pairLeg false ≫ originalProductCone movingLeg)) =
    SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ (pairLeg true ≫ originalProductCone movingLeg)) at h'
  rw [originalProductCone_leg0, originalProductCone_leg1, SSet.comp_const, SSet.yonedaEquiv_const,
    stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, movingLeg.tgt_eq] at h'
  exact (by decide : middle ≠ last) h'

end HigherToposTheory.Examples.ClosedComplementLocality
