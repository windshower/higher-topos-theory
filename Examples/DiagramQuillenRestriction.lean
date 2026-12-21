module

import HigherToposTheory.Chapter1.DiagramQuillenRestriction
import HigherToposTheory.Chapter2.SimplicialFactorizations
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type

/-! Both diagram adjunctions for selecting one point of a two-point diagram. -/

open CategoryTheory HomotopicalAlgebra HigherToposTheory Limits MorphismProperty SSet
open scoped SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples

private def selectTrue : Discrete PUnit.{1} ⥤ Discrete Bool :=
  (Functor.const _).obj ⟨true⟩

private local instance : IsLocallyPresentable.{0} SSet.{0} := by
  let : Fact Cardinal.aleph0.{0}.IsRegular := Cardinal.fact_isRegular_aleph0
  exact ⟨Cardinal.aleph0, inferInstance, inferInstance⟩

example :
    letI : HasLimitsOfSize.{0, 0} SSet.{0} := hasLimitsOfSize_of_isLocallyPresentable
    ∃ (PC : ModelCategory (Discrete PUnit.{1} ⥤ SSet.{0}))
      (PD : ModelCategory (Discrete Bool ⥤ SSet.{0}))
      (MC : ModelCategory (Discrete PUnit.{1} ⥤ SSet.{0}))
      (MD : ModelCategory (Discrete Bool ⥤ SSet.{0})),
      (letI := PC
       letI := PD
       IsQuillenAdjunction (selectTrue.lanAdjunction SSet.{0})) ∧
      (letI := MC
       letI := MD
       IsQuillenAdjunction (selectTrue.ranAdjunction SSet.{0})) := by
  let := kanQuillenModelCategory.{0}
  let : IsSmall.{0} modelCategoryQuillen.I.{0} := isSmall_ofHoms _
  have hI : weakSaturation.{0} modelCategoryQuillen.I = cofibrations SSet.{0} := by
    rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable]
    exact trivialKanFibrations_llp_eq_monomorphisms
  have hG : weakSaturation.{0} modelCategoryQuillen.J = trivialCofibrations SSet.{0} := by
    rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable, ← modelCategoryQuillen.fibrations_eq]
    exact fibrations_llp _
  obtain ⟨PC, PD, MC, MD, ⟨_, _, _, _, _, _, hlan⟩, ⟨_, _, _, _, _, _, hran⟩⟩ :=
    exists_diagramQuillenAdjunctions selectTrue modelCategoryQuillen.I modelCategoryQuillen.J hI hG
  exact ⟨PC, PD, MC, MD, hlan, hran⟩

private def twoPointDiagram : Discrete Bool ⥤ Type 0 :=
  Discrete.functor fun j ↦ if j then Bool else PUnit

example :
    (((Functor.whiskeringLeft _ _ (Type 0)).obj selectTrue).obj twoPointDiagram).obj
        ⟨PUnit.unit⟩ = Bool :=
  rfl

end HigherToposTheory.Examples
