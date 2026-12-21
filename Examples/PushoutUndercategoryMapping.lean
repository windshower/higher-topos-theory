module

import HigherToposTheory.Chapter5.PushoutUndercategoryMapping
import HigherToposTheory.Chapter6.ZeroTopoiLocales

/-! The nerve of the diamond is a pushout with distinct nonconstant top and
left arrows and a nonidentity bottom arrow. -/

open CategoryTheory CartesianMonoidalCategory SSet
open HigherToposTheory (SquarePoset IsPushoutSquare squareIsoNerve squareCorner
  isPushoutSquare_nerve_iff)
open HigherToposTheory.PushoutUndercategoryMapping
open HigherToposTheory.UndercategoryMappingFiber
open scoped Simplicial MonoidalCategory

namespace HigherToposTheoryExamples.PushoutUndercategoryMapping

noncomputable section

private abbrev diamond : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ nerve SquarePoset.{0} :=
  squareIsoNerve.hom

private theorem diamondCorner (i j : Fin 2) : squareCorner diamond i j = ULift.up (i, j) := by
  apply ULift.ext
  rfl

private theorem diamondPushout : IsPushoutSquare diamond := by
  rw [isPushoutSquare_nerve_iff, diamondCorner, diamondCorner, diamondCorner]
  constructor
  · intro z hz
    rcases Set.mem_insert_iff.1 hz with rfl | hz
    · exact ⟨le_rfl, by decide⟩
    · rw [Set.mem_singleton_iff] at hz
      subst z
      exact ⟨by decide, le_rfl⟩
  · intro z hz
    exact ⟨(hz (Set.mem_insert _ _)).1, (hz (Set.mem_insert_of_mem _ rfl)).2⟩

private def endpoints (a : ArrowShape.{0} ⟶ nerve SquarePoset.{0}) :
    SquarePoset.{0} × SquarePoset.{0} :=
  (nerveEquiv (SSet.yonedaEquiv (sourcePoint ≫ a)),
    nerveEquiv (SSet.yonedaEquiv (targetPoint ≫ a)))

example :
    endpoints (top diamond) = (⟨(0, 0)⟩, ⟨(1, 0)⟩) ∧
      endpoints (left diamond) = (⟨(0, 0)⟩, ⟨(0, 1)⟩) ∧
      endpoints (bottom diamond) = (⟨(0, 1)⟩, ⟨(1, 1)⟩) := by
  rw [top_eq_arrowCone, left_eq_arrowCone, bottom_eq_arrowCone]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [endpoints, arrowCone, sourcePoint_arrowShapeIso_assoc, targetPoint_arrowShapeIso_assoc] <;>
    rfl

example : endpoints (identity diamond) = (⟨(0, 1)⟩, ⟨(0, 1)⟩) := by
  have ht : targetPoint ≫ identity diamond = targetPoint ≫ left diamond := by
    rw [identity, ← Category.assoc targetPoint,
      stdSimplex.isTerminalObj₀.hom_ext (targetPoint ≫ _) (𝟙 _), Category.id_comp]
  rw [endpoints, ht, identitySource, bottomSource, left_eq_arrowCone]
  simp only [arrowCone, targetPoint_arrowShapeIso_assoc]
  rfl

private def diamondComparison := mappingIso diamond diamondPushout

example : diamondComparison.hom ≫ diamondComparison.inv = 𝟙 _ :=
  diamondComparison.hom_inv_id

end

end HigherToposTheoryExamples.PushoutUndercategoryMapping
