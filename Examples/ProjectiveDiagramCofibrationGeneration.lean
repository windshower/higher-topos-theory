module

import HigherToposTheory.Chapter1.ProjectiveDiagramCofibrationGeneration
import HigherToposTheory.Chapter1.TrivialModelStructure
import Mathlib.CategoryTheory.Limits.Types.Coproducts

/-! The free diagram on the walking parallel pair keeps the two coproduct
summands separate as it applies the same nonidentity map on each. -/

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty HigherToposTheory

namespace HigherToposTheory.Examples

noncomputable section

local instance : ModelCategory (Type 0) := trivialModelStructure (Type 0)

private abbrev Source : (WalkingParallelPair.zero ⟶ WalkingParallelPair.one) → Type :=
  fun _ ↦ Bool

private abbrev Target : (WalkingParallelPair.zero ⟶ WalkingParallelPair.one) → Type :=
  fun _ ↦ Option Bool

private def inclusion : Bool ⟶ Option Bool := ↾some

private abbrev freeMap :=
  (evaluationLeftAdjoint (Type 0) WalkingParallelPair.zero).map inclusion

private theorem freeMap_leg (g : WalkingParallelPair.zero ⟶ WalkingParallelPair.one) :
    Sigma.ι Source g ≫ freeMap.app WalkingParallelPair.one = inclusion ≫ Sigma.ι Target g := by
  exact Sigma.ι_comp_desc _ _

private theorem freeMap_value (g : WalkingParallelPair.zero ⟶ WalkingParallelPair.one) (x : Bool) :
    (Types.coproductIso Target).hom (freeMap.app WalkingParallelPair.one (Sigma.ι Source g x)) =
      ⟨g, some x⟩ := by
  have hg := congrArg (fun f : Bool ⟶ ∐ Target ↦ f x) (freeMap_leg g)
  change freeMap.app WalkingParallelPair.one (Sigma.ι Source g x) =
    Sigma.ι Target g (some x) at hg
  rw [hg]
  exact Types.coproductIso_ι_comp_hom_apply Target g (some x)

/-- The two actual coproduct legs remain distinct, and both carry the
supplied map `Bool → Option Bool`. The same natural transformation
belongs to the full free family and hence to its weak saturation. -/
example :
    (Types.coproductIso Target).hom
        (freeMap.app WalkingParallelPair.one (Sigma.ι Source WalkingParallelPairHom.left false)) =
      ⟨WalkingParallelPairHom.left, some false⟩ ∧
    (Types.coproductIso Target).hom
        (freeMap.app WalkingParallelPair.one (Sigma.ι Source WalkingParallelPairHom.right true)) =
      ⟨WalkingParallelPairHom.right, some true⟩ ∧
    Cofibration (freeMap.app WalkingParallelPair.one) ∧
    weakSaturation.{0} (projectiveGenerators WalkingParallelPair (cofibrations (Type 0))) freeMap := by
  let : Cofibration inclusion := trivialModelStructure_cofibration (Type 0) inclusion
  refine ⟨freeMap_value _ _, freeMap_value _ _,
    evaluationLeftAdjoint_map_component_cofibration _ _ inclusion, ?_⟩
  apply le_weakSaturation
  rw [projectiveGenerators_eq_ofHoms]
  exact ofHoms.mk ((WalkingParallelPair.zero, ⟨Arrow.mk inclusion, mem_cofibrations inclusion⟩) :
    WalkingParallelPair × (cofibrations (Type 0)).toSet)

end

end HigherToposTheory.Examples
