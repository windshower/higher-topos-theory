module

import HigherToposTheory.Chapter1.EnrichedDiagramCofibrationGeneration
import all HigherToposTheory.Chapter1.EnrichedDiagramModels
import HigherToposTheory.Chapter1.TrivialModelStructure
import Mathlib.CategoryTheory.Limits.Types.Limits

/-! A free enriched diagram over the walking parallel pair applies the
same nonidentity coefficient map in two different hom directions. -/

open CategoryTheory HomotopicalAlgebra HigherToposTheory Limits MonoidalCategory MorphismProperty
open HigherToposTheory.EnrichedFunctorCategory

namespace HigherToposTheory.Examples

noncomputable section

local instance : EnrichedOrdinaryCategory (Type 0) (Type 0) where
  toEnrichedCategory := enrichedCategoryTypeOfCategory (Type 0)
  homEquiv :=
    { toFun := fun f ↦ ↾fun _ ↦ f
      invFun := fun f ↦ f PUnit.unit
      left_inv := fun _ ↦ rfl
      right_inv g := by
        apply ConcreteCategory.hom_ext
        intro u
        cases u
        rfl }
  homEquiv_id := fun _ ↦ rfl
  homEquiv_comp := fun _ _ ↦ rfl

local instance : EnrichedCategory (Type 0) WalkingParallelPair :=
  enrichedCategoryTypeOfCategory WalkingParallelPair

local instance : ModelCategory (Type 0) := trivialModelStructure (Type 0)

private def tensors : EnrichedTensors (Type 0) (Type 0) where
  tensor X K := X × K
  unit X K := ↾fun k ↦ ↾fun x ↦ (x, k)
  represents X Y K L := by
    constructor
    · intro f g eq
      apply ConcreteCategory.hom_ext
      intro l
      apply ConcreteCategory.hom_ext
      rintro ⟨x, k⟩
      have hk := ConcreteCategory.congr_hom eq (show K ⊗ L from ⟨k, l⟩)
      let ι : X ⟶ X × K := ↾fun z ↦ (z, k)
      change ι ≫ f l = ι ≫ g l at hk
      exact ConcreteCategory.congr_hom hk x
    · intro f
      let F : K × L ⟶ (X ⟶ Y) := f
      refine ⟨↾fun l ↦ (show X × K ⟶ Y from ↾fun p ↦ F (p.2, l) p.1), ?_⟩
      apply ConcreteCategory.hom_ext
      rintro ⟨k, l⟩
      apply ConcreteCategory.hom_ext
      intro x
      rfl

private theorem tensorsModelCompatible : tensors.IsModelCompatible := by
  unfold EnrichedTensors.IsModelCompatible
  intro X Y K L i j P _ _
  refine ⟨(cofibration_iff _).1 (trivialModelStructure_cofibration (Type 0) P.ι), ?_⟩
  change _ → IsIso P.ι
  rintro (hi | hj)
  · let : IsIso i := hi
    have : IsIso ((tensors.tensorBifunctor.map i).app K) := inferInstance
    let : IsIso P.inr := P.isPushout.isIso_inr_of_isIso
    have h : IsIso (P.inr ≫ P.ι) := by rw [P.inr_ι]; infer_instance
    exact (isIso_comp_left_iff _ _).1 h
  · let : IsIso j := hj
    have : IsIso ((tensors.tensorBifunctor.obj X).map j) := inferInstance
    let : IsIso P.inl := P.isPushout.isIso_inl_of_isIso
    have h : IsIso (P.inl ≫ P.ι) := by rw [P.inl_ι]; infer_instance
    exact (isIso_comp_left_iff _ _).1 h

private def inclusion : Bool ⟶ Option Bool := ↾some

private abbrev freeMap :=
  (tensors.freeEvaluation WalkingParallelPair.zero).map inclusion

private theorem freeMap_value (b : Bool) (k : WalkingParallelPair.zero ⟶ WalkingParallelPair.one) :
    component freeMap WalkingParallelPair.one (b, k) = (some b, k) := by
  rw [tensors.freeEvaluation_map_component]
  have h := ConcreteCategory.congr_hom (tensors.unit_coefficientMap inclusion
    (WalkingParallelPair.zero ⟶[(Type 0)] WalkingParallelPair.one)) k
  exact ConcreteCategory.congr_hom h b

/-- Both enriched hom labels are retained and the original ambient
cofibration acts on the coefficient in each tensor. -/
example :
    component freeMap WalkingParallelPair.one (false, WalkingParallelPairHom.left) =
      (some false, WalkingParallelPairHom.left) ∧
    component freeMap WalkingParallelPair.one (true, WalkingParallelPairHom.right) =
      (some true, WalkingParallelPairHom.right) ∧
    Cofibration (component freeMap WalkingParallelPair.one) ∧
    weakSaturation.{0}
      (evaluationGenerators (fun x : WalkingParallelPair ↦ tensors.freeEvaluation x)
        (cofibrations (Type 0))) freeMap := by
  let : Cofibration inclusion := trivialModelStructure_cofibration (Type 0) inclusion
  let : IsCofibrant (WalkingParallelPair.zero ⟶[(Type 0)] WalkingParallelPair.one) :=
    trivialModelStructure_cofibration (Type 0) _
  refine ⟨freeMap_value _ _, freeMap_value _ _, ?_, ?_⟩
  · exact (cofibration_iff _).2
      (freeEvaluation_map_component_cofibration tensors tensorsModelCompatible
        WalkingParallelPair.zero WalkingParallelPair.one inclusion (mem_cofibrations _)).1
  · apply le_weakSaturation
    unfold evaluationGenerators
    exact ofHoms.mk ((WalkingParallelPair.zero, ⟨Arrow.mk inclusion, mem_cofibrations inclusion⟩) :
      WalkingParallelPair × (cofibrations (Type 0)).toSet)

end

end HigherToposTheory.Examples
