module

import HigherToposTheory.Chapter1.ProperDiagramModelCategories
import HigherToposTheory.Chapter1.TrivialModelStructure
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Limits.Types.Limits

/-! A square of moving walking-arrow diagrams of types exercises both
properness directions on the actual component maps. -/

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty HigherToposTheory

namespace HigherToposTheory.Examples

noncomputable section

private abbrev J := Fin 2
private abbrev Diagrams := J ⥤ Type

local instance : ModelCategory (Type 0) := trivialModelStructure (Type 0)
local instance : ModelCategory Diagrams := trivialModelStructure Diagrams

private def boolSwap : Bool ≃ Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

private abbrev constantBool : Diagrams := ComposableArrows.mk₁ (𝟙 Bool)
private abbrev optionalBool : Diagrams := ComposableArrows.mk₁ (↾some : Bool ⟶ Option Bool)

private def inclusion : constantBool ⟶ optionalBool :=
  ComposableArrows.homMk₁ (𝟙 Bool) (↾some) rfl

private def boolMove : constantBool ≅ constantBool :=
  ComposableArrows.isoMk₁ boolSwap.toIso boolSwap.toIso rfl

private def optionalMove : optionalBool ≅ optionalBool :=
  ComposableArrows.isoMk₁ boolSwap.toIso (Equiv.optionCongr boolSwap).toIso rfl

private theorem movingSquare : CommSq inclusion boolMove.hom optionalMove.hom inclusion := by
  constructor
  apply ComposableArrows.hom_ext₁ <;> rfl

private theorem iso_of_diagramWeakEquivalence {F G : Diagrams} {f : F ⟶ G}
    (hf : diagramWeakEquivalences J (Type 0) f) : IsIso f :=
  (NatTrans.isIso_iff_isIso_app f).2 fun j ↦
    (trivialModelStructure_weakEquivalence_iff (Type 0) (f.app j)).1
      ((diagramWeakEquivalences_iff f).1 hf j)

private theorem weakClasses :
    weakEquivalences Diagrams = diagramWeakEquivalences J (Type 0) := by
  ext F G f
  change IsIso f ↔ diagramWeakEquivalences J (Type 0) f
  exact ⟨fun h ↦ (diagramWeakEquivalences_iff f).2 fun j ↦
    (trivialModelStructure_weakEquivalence_iff (Type 0) (f.app j)).2
      ((NatTrans.isIso_iff_isIso_app f).1 h j), iso_of_diagramWeakEquivalence⟩

private theorem projectiveClasses :
    cofibrations Diagrams = projectiveCofibrations J (Type 0) ∧
      weakEquivalences Diagrams = diagramWeakEquivalences J (Type 0) ∧
      fibrations Diagrams = projectiveFibrations J (Type 0) := by
  refine ⟨?_, weakClasses, ?_⟩
  · ext F G f
    constructor
    · intro _
      refine (projectiveCofibrations_iff f).2 fun _ _ p _ hp ↦ ?_
      let : IsIso p := iso_of_diagramWeakEquivalence hp
      infer_instance
    · intro _
      exact (cofibration_iff f).1 (trivialModelStructure_cofibration Diagrams f)
  · ext F G f
    constructor
    · intro _
      exact (projectiveFibrations_iff (J := J) (A := Type 0) f).2 fun j ↦
        trivialModelStructure_fibration (Type 0) (f.app j)
    · intro _
      exact (fibration_iff f).1 (trivialModelStructure_fibration Diagrams f)

private theorem injectiveClasses :
    cofibrations Diagrams = injectiveCofibrations J (Type 0) ∧
      weakEquivalences Diagrams = diagramWeakEquivalences J (Type 0) ∧
      fibrations Diagrams = injectiveFibrations J (Type 0) := by
  refine ⟨?_, weakClasses, ?_⟩
  · ext F G f
    constructor
    · intro _
      exact (injectiveCofibrations_iff (J := J) (A := Type 0) f).2 fun j ↦
        trivialModelStructure_cofibration (Type 0) (f.app j)
    · intro _
      exact (cofibration_iff f).1 (trivialModelStructure_cofibration Diagrams f)
  · ext F G f
    constructor
    · intro _
      refine (injectiveFibrations_iff f).2 fun _ _ i _ hi ↦ ?_
      let : IsIso i := iso_of_diagramWeakEquivalence hi
      infer_instance
    · intro _
      exact (fibration_iff f).1 (trivialModelStructure_fibration Diagrams f)

private theorem leftProperTypes : IsLeftProper (Type 0) := by
  apply (isLeftProper_iff (Type 0)).2
  intro _ _ _ _ i j j' i' sq _ hj
  let : IsIso j := (trivialModelStructure_weakEquivalence_iff (Type 0) j).1 hj
  exact (trivialModelStructure_weakEquivalence_iff (Type 0) j').2 sq.isIso_inl_of_isIso

private theorem rightProperTypes : IsRightProper (Type 0) := by
  apply (isRightProper_iff (Type 0)).2
  intro _ _ _ _ p' q' q p sq _ hq
  let : IsIso q := (trivialModelStructure_weakEquivalence_iff (Type 0) q).1 hq
  exact (trivialModelStructure_weakEquivalence_iff (Type 0) q').2 sq.isIso_snd_of_isIso

/-- The two vertical maps move actual component elements. The horizontal
map is the identity at the first index and the inclusion at the second.
The square is tested as a projective pushout and an injective pullback. -/
example :
    boolMove.hom.app 0 false = true ∧
      optionalMove.hom.app 1 (some false) = some true ∧
      inclusion.app 1 false = some false ∧
      WeakEquivalence optionalMove.hom ∧ WeakEquivalence boolMove.hom := by
  let M := trivialModelStructure Diagrams
  have h := diagramModelStructures_proper M M projectiveClasses injectiveClasses
  have hPush := (isLeftProper_iff Diagrams).1 (h.1 leftProperTypes).1
    (IsPushout.of_vert_isIso movingSquare)
    (trivialModelStructure_cofibration Diagrams inclusion)
    ((trivialModelStructure_weakEquivalence_iff Diagrams boolMove.hom).2 inferInstance)
  have hPull := (isRightProper_iff Diagrams).1 (h.2 rightProperTypes).2
    (IsPullback.of_vert_isIso movingSquare)
    (trivialModelStructure_fibration Diagrams inclusion)
    ((trivialModelStructure_weakEquivalence_iff Diagrams optionalMove.hom).2 inferInstance)
  exact ⟨rfl, rfl, rfl, hPush, hPull⟩

end

end HigherToposTheory.Examples
