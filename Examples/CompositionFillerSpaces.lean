module

import HigherToposTheory.Chapter2.CompositionFillerSpaces
import LeanFormalizations.Quasicategories.QuasicategoryReplacement
import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-! Gluing two triangles along the original middle horn gives two different
composite edges. The inner anodyne inclusion into a quasicategory preserves
both edges, so the contractible composite space has distinct vertices. -/

open CategoryTheory Limits MorphismProperty MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples

noncomputable section

private abbrev hornInclusion : (horn.{0} 2 1).toSSet ⟶ (Δ[2] : SSet.{0}) :=
  (horn.{0} 2 1).ι

private abbrev TwoTriangles : SSet.{0} := pushout hornInclusion hornInclusion

private abbrev outer : (Δ[1] : SSet.{0}) ⟶ (Δ[2] : SSet.{0}) :=
  stdSimplex.δ (1 : Fin 3)

private theorem differentOuterEdges :
    outer ≫ pushout.inl hornInclusion hornInclusion ≠
      outer ≫ pushout.inr hornInclusion hornInclusion := by
  intro h
  have he := congrArg SSet.yonedaEquiv h
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp] at he
  let ev := (evaluation SimplexCategoryᵒᵖ (Type 0)).obj (op ⦋1⦌)
  let po := ev.map_isPushout (IsPushout.of_hasPushout hornInclusion hornInclusion)
  have hMono : Function.Injective (hornInclusion.app (op ⦋1⦌)) := Subtype.val_injective
  obtain ⟨s, hs, _⟩ := (Types.pushoutCocone_inl_eq_inr_iff_of_isColimit po.isColimit
    hMono (SSet.yonedaEquiv outer) (SSet.yonedaEquiv outer)).1 he
  have hOuter : SSet.yonedaEquiv outer = (stdSimplex.objEquiv (m := op ⦋1⦌)).symm
      (SimplexCategory.δ (1 : Fin 3)) := rfl
  exact (objEquiv_symm_δ_notMem_horn_iff (1 : Fin 3) 1).2 rfl
    (hOuter ▸ hs ▸ s.property)

private def replacement :=
  factorizationData innerAnodyneExtensions innerFibrations (terminal.from TwoTriangles)

private abbrev Target : SSet.{0} := replacement.Z

private instance : Target.Quasicategory :=
  (quasicategory_iff_of_isTerminal replacement.p terminalIsTerminal).2 ⟨replacement.hp⟩

private abbrev leftTriangle : (Δ[2] : SSet.{0}) ⟶ Target :=
  pushout.inl hornInclusion hornInclusion ≫ replacement.i

private abbrev rightTriangle : (Δ[2] : SSet.{0}) ⟶ Target :=
  pushout.inr hornInclusion hornInclusion ≫ replacement.i

private abbrev pair : (horn.{0} 2 1).toSSet ⟶ Target := hornInclusion ≫ leftTriangle

private theorem rightTriangle_pair : hornInclusion ≫ rightTriangle = pair := by
  simpa only [rightTriangle, pair, leftTriangle, Category.assoc] using
    congrArg (· ≫ replacement.i) (pushout.condition (f := hornInclusion) (g := hornInclusion)).symm

private theorem genuinelyDifferentComposites : outer ≫ leftTriangle ≠ outer ≫ rightTriangle := by
  let : Mono replacement.i :=
    anodyneExtensions_le_monomorphisms _ (innerAnodyneExtensions_le _ replacement.hi)
  intro h
  apply differentOuterEdges
  exact (cancel_mono replacement.i).1 (by simpa only [Category.assoc] using h)

example : (compositionFillerSpace pair).KanComplex ∧
    HasSimplicialHomotopyInverse (terminal.from (compositionFillerSpace pair)) ∧
    ∃ a b : (Δ[0] : SSet.{0}) ⟶ compositionFillerSpace pair,
      a ≫ compositionFillerOuterEdge pair = functionSpaceDiagramPoint (outer ≫ leftTriangle) ∧
      b ≫ compositionFillerOuterEdge pair = functionSpaceDiagramPoint (outer ≫ rightTriangle) ∧
      a ≫ compositionFillerOuterEdge pair ≠ b ≫ compositionFillerOuterEdge pair := by
  obtain ⟨hKan, hContractible⟩ := compositionFillerSpace_contractible pair
  refine ⟨hKan, hContractible, compositionFillerPoint leftTriangle rfl,
    compositionFillerPoint rightTriangle rightTriangle_pair, compositionFillerPoint_outerEdge _ _,
    compositionFillerPoint_outerEdge _ _, ?_⟩
  rw [compositionFillerPoint_outerEdge, compositionFillerPoint_outerEdge]
  intro h
  exact genuinelyDifferentComposites
    ((SSet.yonedaEquiv.symm.injective.comp (functionSpaceVertexEquiv _ _).injective) h)

end

end HigherToposTheory.Examples
