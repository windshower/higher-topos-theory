module

import HigherToposTheory.Chapter3.MarkedStraighteningAnodyne
import all HigherToposTheory.Chapter3.MarkedHornSliceGenerators

open CategoryTheory Opposite SSet
open HigherToposTheory HigherToposTheory.MarkedSSet HigherToposTheory.MarkedSimplicialPresheafDiagram
open scoped Simplicial

namespace HigherToposTheory.Examples

private abbrev longEdge : (Δ[1] : SSet.{0}) ⟶ Δ[2] :=
  stdSimplex.δ (1 : Fin 3)

private noncomputable abbrev attachMarkedEdge :=
  sliceCell (lastHornInclusion 0) longEdge

-- Over the long edge of the triangle, the marked endpoint inclusion adds its
-- original marked edge. That edge has no preimage even as an unmarked edge.
example : finalEdge 0 ∈ (stdSimplexFinalEdgeMarked.{0} 0).marked ∧
    ¬ ∃ e, e ≫ attachMarkedEdge.left.hom = finalEdge 0 := by
  refine ⟨Or.inl rfl, ?_⟩
  rintro ⟨e, he⟩
  have h := congrArg (fun f ↦ SSet.yonedaEquiv f) he
  rw [SSet.yonedaEquiv_comp] at h
  have hm : SSet.yonedaEquiv (finalEdge.{0} 0) ∈
      (horn.{0} 1 (Fin.last 1)).obj (op ⦋1⦌) :=
    h ▸ (SSet.yonedaEquiv e).property
  obtain ⟨j, _, hj⟩ := (mem_horn_iff_notMem_range _ _).1 hm
  exact hj ⟨j, by fin_cases j <;> rfl⟩

example {B : SmallSimplicialCategory.{0}} (φ : coherentRealization.obj (Δ[2] : SSet.{0}) ⟶ B)
    {F G : MarkedSimplicialPresheafDiagram B} (p : F ⟶ G)
    (hp : ∀ b : B, (absoluteCartesianEquivalences ⊓ MarkedSSet.cofibrations).rlp
      (component p b)) :
    HasLiftingProperty ((coherentMarkedStraighteningFunctor φ).map attachMarkedEdge) p :=
  coherentMarkedStraightening_map_projectiveTrivialCofibration φ attachMarkedEdge
    (markedAnodyne_lastHornInclusion 0) p hp

end HigherToposTheory.Examples
