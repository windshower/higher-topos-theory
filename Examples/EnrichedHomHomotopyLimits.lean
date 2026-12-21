module

import HigherToposTheory.Chapter3.EnrichedModel.EnrichedHomHomotopyLimits
import Mathlib.CategoryTheory.Monoidal.Closed.Types

/-! The original Hom projections retain two distinct nonidentity transitions. -/

open CategoryTheory Category Limits MonoidalCategory
open HigherToposTheory.EnrichedModel

namespace HigherToposTheory.Examples.EnrichedHomHomotopyLimits

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] enrichedCategory

private abbrev u₀ : Bool ⟶ Fin 3 := ↾fun b ↦ if b then 2 else 0
private abbrev u₁ : Bool ⟶ Fin 3 := ↾fun b ↦ if b then 2 else 1
private abbrev coeff := parallelPair u₀ u₁
private abbrev diagram := coeff ⋙ walkingArrowFunctor

private abbrev x : LimitObjects diagram where
  val _ := WalkingArrow.Obj.source
  property {_ _} _ := rfl

private abbrev y : LimitObjects diagram where
  val _ := WalkingArrow.Obj.target
  property {_ _} _ := rfl

private abbrev H := limitHomDiagram diagram x y
private abbrev zero : WalkingParallelPair := .zero
private abbrev one : WalkingParallelPair := .one

private def chosenCone : Cone H where
  pt := PUnit
  π :=
    { app j := by
        cases j
        · exact ↾fun _ ↦ true
        · exact ↾fun _ ↦ (2 : Fin 3)
      naturality {j k} f := by
        change WalkingParallelPairHom j k at f
        cases f with
        | id j => simp
        | left => rfl
        | right => rfl }

/-- The two original transitions differ on the unused element, while the chosen
limit element has both of its actual cone projections given by the same
compatible pair. -/
example : (show Bool ⟶ Fin 3 from H.map WalkingParallelPairHom.left) false = 0 ∧
    (show Bool ⟶ Fin 3 from H.map WalkingParallelPairHom.right) false = 1 ∧
    (show PUnit ⟶ Bool from limit.lift H chosenCone ≫ ((limitEnrichedCone diagram).π.app zero).map x y)
      PUnit.unit = true ∧
    (show PUnit ⟶ Fin 3 from limit.lift H chosenCone ≫ ((limitEnrichedCone diagram).π.app one).map x y)
      PUnit.unit = 2 := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · exact congrArg (fun f : PUnit ⟶ Bool ↦ f PUnit.unit) (limit.lift_π chosenCone zero)
  · exact congrArg (fun f : PUnit ⟶ Fin 3 ↦ f PUnit.unit) (limit.lift_π chosenCone one)

end

end HigherToposTheory.Examples.EnrichedHomHomotopyLimits
