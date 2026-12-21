module

import HigherToposTheory.Chapter7.HomotopyDimension
import HigherToposTheory.Chapter2.InitialFinalObjects

/-!
The standard point satisfies the section test at degree −1. In the walking arrow,
the nonidentity arrow into the last vertex passes the connective test, but there
is no section back to its first vertex.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory HigherToposTheory.SimplicialMap
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

namespace HigherToposTheoryExamples

private abbrev pointVertex : (Δ[0] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

private theorem pointFinal : IsFinal (Δ[0] : SSet.{0}) pointVertex := by
  intro n f _
  exact ⟨stdSimplex.isTerminalObj₀.from _,
    stdSimplex.isTerminalObj₀.hom_ext _ f⟩

example : HasHomotopyDimensionLE (Δ[0] : SSet.{0}) pointVertex ⊥ := by
  apply hasHomotopyDimensionLE_bot_of_isCategoricalEquivalence pointFinal
  have hCollapse : stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{0}) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hCollapse]
  exact IsCategoricalEquivalence.id _

private abbrev first : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

private abbrev last : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1

private def walkingArrow : Edge first last :=
  Edge.mk (stdSimplex.edge 1 0 1 (by decide)) (by decide) (by decide)

private theorem lastFinal : IsFinal (Δ[1] : SSet.{0}) last := by
  have h := (isFinal_nerve_iff_nonempty_isTerminal (ULift.up 1 : ULift.{0} (Fin 2))).2
    ⟨IsTerminal.ofUniqueHom (fun a ↦ homOfLE (ULift.up_le.2 (Fin.le_last a.down)))
      (fun _ _ ↦ Subsingleton.elim _ _)⟩
  have hTransport := h.map_iso (stdSimplex.isoNerve 1).symm
  have hVertex : (stdSimplex.isoNerve 1).hom.app (op ⦋0⦌) last =
      nerveEquiv.symm (ULift.up 1 : ULift.{0} (Fin 2)) := ComposableArrows.ext₀ rfl
  rwa [← hVertex, Iso.symm_hom, Iso.hom_inv_id_app_apply] at hTransport

/-- Degree −1 tests the given arrow into the last vertex and fails on the
missing reverse arrow. Its actual collapse is also excluded. -/
example :
    IsFinal (Δ[1] : SSet.{0}) last ∧
      Nonempty (Edge first last) ∧
      ¬ HasHomotopyDimensionLE (Δ[1] : SSet.{0}) last ⊥ ∧
      ¬ IsCategoricalEquivalence (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{0})) := by
  refine ⟨lastFinal, ⟨walkingArrow⟩, ?_, not_isCategoricalEquivalence_stdSimplex_one_toPoint⟩
  intro h
  obtain ⟨sectionBack⟩ := h first walkingArrow (isNConnective_bot walkingArrow)
  have order := le_of_hom_homotopyCategory_stdSimplex (HomotopyCategory.homMk sectionBack)
  exact absurd order (by decide)

end HigherToposTheoryExamples
