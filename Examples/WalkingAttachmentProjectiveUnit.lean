module

import HigherToposTheory.Chapter3.EnrichedModel.WalkingAttachmentProjectiveUnit
import HigherToposTheory.Chapter1.TrivialModelStructure
import Mathlib.CategoryTheory.Monoidal.Closed.Types

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomotopicalAlgebra
open HigherToposTheory HigherToposTheory.EnrichedModel
open HigherToposTheory.EnrichedModel.WalkingRightModule
open HigherToposTheory.EnrichedModel.WalkingArrow (Obj)
open scoped MonoidalClosed

namespace HigherToposTheory.EnrichedModel.WalkingAttachmentProjectiveUnitExample

noncomputable section

attribute [local instance] enrichedCategory

local instance (K : Type) : PreservesColimitsOfSize.{0,0} (tensorRight K) where
  preservesColimitsOfShape := preservesColimitsOfShape_of_natIso
    (show tensorLeft K ≅ tensorRight K from
      NatIso.ofComponents (fun L => β_ K L) (by intros; ext; rfl))

local instance : ModelCategory (Type 0) := trivialModelStructure (Type 0)

private def includeFalse : PUnit ⟶ Bool := ↾fun _ => false

private abbrev C := (walkingArrow PUnit : EnrichedCat.{0,1,0} (Type 0))
private abbrev D := (walkingArrow Bool : EnrichedCat.{0,1,0} (Type 0))

private theorem square :
    IsPushout (walkingArrowMap includeFalse) (𝟙 C) (𝟙 D) (walkingArrowMap includeFalse) :=
  IsPushout.of_vert_isIso (by simp)

private abbrev u :=
  enrichedRepresentableUnit (toOver (walkingArrowMap includeFalse)) Obj.source

private abbrev homComponent : PUnit ⟶ Bool :=
  EnrichedFunctorCategory.component u Obj.target

/-- The actual walking attachment adds a second edge. The enriched unit is projectively
cofibrant and its component on the source-to-target hom is the proper inclusion. -/
example :
    EnrichedFunctorCategory.projectiveCofibrations u ∧
      homComponent PUnit.unit = false ∧ ¬ IsIso homComponent := by
  let : Cofibration includeFalse := trivialModelStructure_cofibration _ _
  have hcomp : homComponent = includeFalse :=
    enrichedRepresentableUnit_component (toOver (walkingArrowMap includeFalse)) Obj.source Obj.target
  refine ⟨enrichedProjectiveCofibration_walkingAttachmentUnit includeFalse
    (fun K => trivialModelStructure_cofibration _ (initial.to K))
    (fun _ _ _ _ => trivialModelStructure_cofibration _ _) (𝟙 C) square Obj.source, ?_, ?_⟩
  · exact congrArg (fun m : PUnit ⟶ Bool => m PUnit.unit) hcomp
  · rw [hcomp]
    intro hiso
    obtain ⟨x, hx⟩ := ((CategoryTheory.isIso_iff_bijective _).mp hiso).2 true
    change false = true at hx
    cases hx

end

end HigherToposTheory.EnrichedModel.WalkingAttachmentProjectiveUnitExample
