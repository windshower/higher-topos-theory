module

import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
import HigherToposTheory.Chapter2.JoyalNotRightProper
import HigherToposTheory.Chapter2.LocallyCartesianFibrations

/-!
Witnesses around HTT Remark 2.2.5.3, which shows that the Joyal model structure is not right
proper.

* In the counterexample the inner horn inclusion is a trivial cofibration, and its base change
  along the edge `{0, 2}` is a cofibration that is not trivial.
* By duality the opposite of the Joyal model structure is not left proper, although the Joyal
  model structure itself is left proper.
* The fibration criterion for maps into standard simplices also applies when the source has
  nonidentity isomorphisms: the walking isomorphism is fibrant. Both vertex inclusions
  `Δ[0] ⟶ Δ[1]` are fibrations, whereas the source inclusion into the walking isomorphism is
  not (`Examples/JoyalModelCategory.lean`).
* The edge `{0, 2}` passes the Book's lifting test for categorical fibrations from HTT
  Remark 2.2.5.5.
-/

open CategoryTheory Limits HomotopicalAlgebra HigherToposTheory SSet
open scoped Simplicial

noncomputable section

namespace JoyalNotRightProperExamples

local instance : ModelCategory SSet.{0} := joyalModelCategory

-- The inner horn inclusion is a trivial cofibration whose base change along the fibration
-- `{0, 2}` is a cofibration but not a trivial cofibration.
example : trivialCofibrations SSet.{0} (Λ[2, 1] : (Δ[2] : SSet.{0}).Subcomplex).ι ∧
    cofibrations SSet.{0} (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).ι ∧
    ¬ trivialCofibrations SSet.{0} (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).ι := by
  obtain ⟨-, -, hq, hq'⟩ := joyalModelCategory_rightProperness_counterexample.{0}
  have hc : cofibrations SSet.{0} (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).ι := by
    rw [joyalModelCategory_classes.{0}.1]
    exact MorphismProperty.monomorphisms.infer_property _
  refine ⟨⟨?_, (weakEquivalence_iff _).1 hq⟩, hc, fun h ↦ hq' ((weakEquivalence_iff _).2 h.2)⟩
  rw [joyalModelCategory_classes.{0}.1]
  exact MorphismProperty.monomorphisms.infer_property _

-- The opposite model structure is not left proper, while the Joyal model structure is.
example : IsLeftProper SSet.{0} ∧ ¬ IsLeftProper SSet.{0}ᵒᵖ := by
  rw [isLeftProper_op_iff]
  exact ⟨joyalModelCategory_isLeftProper, joyalModelCategory_not_isRightProper⟩

-- The walking isomorphism is a quasicategory with an invertible nonidentity edge, and its map
-- to `Δ[0]` is a fibration.
example : fibrations SSet.{0} (stdSimplex.isTerminalObj₀.from coherentIso.{0}) := by
  rw [joyalModelCategory_classes.{0}.2.2]
  exact categoricalFibrations_stdSimplex_of_quasicategory _

-- Both vertex inclusions into `Δ[1]` are fibrations.
example (i : Fin 2) : fibrations SSet.{0} (stdSimplex.δ i : (Δ[0] : SSet.{0}) ⟶ Δ[1]) := by
  rw [joyalModelCategory_classes.{0}.2.2]
  exact categoricalFibrations_stdSimplex_of_quasicategory _

-- The edge `{0, 2}` passes the lifting test of HTT Remark 2.2.5.5 against every monic
-- categorical equivalence.
example : SimplicialMap.IsCategoricalFibration (stdSimplex.{0}.δ (1 : Fin 3)) :=
  SimplicialMap.IsCategoricalFibration.of_categoricalFibrations
    categoricalFibrations_stdSimplex_δ_one

end JoyalNotRightProperExamples
