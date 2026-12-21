module

import HigherToposTheory.Chapter1.DiagramModelPostcomposition
import HigherToposTheory.Chapter1.TrivialModelStructure
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Limits.Types.Limits

/-! Postcomposition with a nonidentity left adjoint of types and its
literal transpose on a nonconstant walking-arrow diagram. -/

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty HigherToposTheory

namespace HigherToposTheory.Examples

noncomputable section

private abbrev J := Fin 2
private abbrev Diagrams := J ⥤ Type

local instance : ModelCategory (Type 0) := trivialModelStructure (Type 0)
local instance : ModelCategory Diagrams := trivialModelStructure Diagrams

private def padded : Type ⥤ Type where
  obj X := X × PUnit
  map f := ↾fun x ↦ (f x.1, x.2)

private def padding : 𝟭 (Type 0) ≅ padded :=
  NatIso.ofComponents (fun X ↦ (Equiv.prodPUnit X).symm.toIso) (fun _ ↦ rfl)

private def paddingAdjunction : padded ⊣ 𝟭 (Type 0) :=
  Adjunction.id.ofNatIsoLeft padding

private theorem paddingQuillen : IsQuillenAdjunction paddingAdjunction := by
  constructor
  · intro X Y f _
    exact (cofibration_iff _).1 (trivialModelStructure_cofibration (Type 0) (padded.map f))
  · intro X Y f hf
    have : IsIso f := hf.2
    exact ⟨(cofibration_iff _).1 (trivialModelStructure_cofibration (Type 0) (padded.map f)),
      (weakEquivalence_iff _).1
        ((trivialModelStructure_weakEquivalence_iff (Type 0) (padded.map f)).2 inferInstance)⟩

private theorem paddingEquivalence : paddingQuillen.leftDerived.IsEquivalence := by
  apply paddingQuillen.left_isEquivalence_iff_criterion.2
  intro X Y _ _ f
  rw [paddingAdjunction, Adjunction.homEquiv_ofNatIsoLeft_symm_apply, Adjunction.homEquiv_counit]
  rw [trivialModelStructure_weakEquivalence_iff, trivialModelStructure_weakEquivalence_iff]
  change IsIso f ↔ IsIso (padding.inv.app X ≫ (f ≫ 𝟙 Y))
  have hId : padding.inv.app X ≫ (f ≫ 𝟙 Y) = padding.inv.app X ≫ f := rfl
  rw [hId]
  exact (isIso_comp_left_iff _ _).symm

private theorem weakClasses :
    weakEquivalences Diagrams = diagramWeakEquivalences J (Type 0) := by
  ext F G f
  change IsIso f ↔ diagramWeakEquivalences J (Type 0) f
  rw [NatTrans.isIso_iff_isIso_app, diagramWeakEquivalences_iff]
  exact forall_congr' fun j ↦ (trivialModelStructure_weakEquivalence_iff (Type 0) (f.app j)).symm

private theorem projectiveClasses :
    weakEquivalences Diagrams = diagramWeakEquivalences J (Type 0) ∧
      fibrations Diagrams = projectiveFibrations J (Type 0) := by
  refine ⟨weakClasses, ?_⟩
  ext F G f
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
      let : IsIso i := (NatTrans.isIso_iff_isIso_app i).2 fun j ↦
        (trivialModelStructure_weakEquivalence_iff (Type 0) (i.app j)).1
          ((diagramWeakEquivalences_iff i).1 hi j)
      infer_instance
    · intro _
      exact (fibration_iff f).1 (trivialModelStructure_fibration Diagrams f)

private abbrev boolDiagram : Diagrams := ComposableArrows.mk₁ (𝟙 Bool)
private abbrev optionalDiagram : Diagrams := ComposableArrows.mk₁ (↾some : Bool ⟶ Option Bool)

private def moving : boolDiagram ⟶ optionalDiagram :=
  ComposableArrows.homMk₁ (↾Bool.not) (↾fun x ↦ some (!x)) rfl

private abbrev transpose :=
  ((paddingAdjunction.whiskerRight J).homEquiv boolDiagram optionalDiagram).symm moving

/-- The actual transpose drops the extra coordinate, moving `false` to
`true` at the first object and to `some true` at the second. Both diagram
structures and the comparison identity have derived equivalences. -/
example :
    transpose.app 0 (false, PUnit.unit) = true ∧
      transpose.app 1 (false, PUnit.unit) = some true ∧
      (∃ qP : IsQuillenAdjunction (paddingAdjunction.whiskerRight J),
        qP.leftDerived.IsEquivalence) ∧
      (∃ qI : IsQuillenAdjunction (paddingAdjunction.whiskerRight J),
        qI.rightDerived.IsEquivalence) ∧
      (∃ q₀ : IsQuillenAdjunction (Adjunction.id (C := Diagrams)),
        q₀.leftDerived.IsEquivalence) := by
  let M := trivialModelStructure Diagrams
  obtain ⟨⟨qP, hP⟩, ⟨qI, hI⟩⟩ := diagramModelPostcomposition paddingQuillen M M M M
    projectiveClasses projectiveClasses injectiveClasses injectiveClasses
  refine ⟨?_, ?_, ⟨qP, hP paddingEquivalence⟩,
    ⟨qI, qI.left_isEquivalence_iff_right.1 (hI paddingEquivalence)⟩,
    identity_quillenEquivalence_diagramModels M M projectiveClasses injectiveClasses⟩
  · change (((paddingAdjunction.whiskerRight J).homEquiv boolDiagram optionalDiagram).symm
      moving).app 0 (false, PUnit.unit) = true
    rw [postcomposition_homEquiv_symm_app]
    rfl
  · change (((paddingAdjunction.whiskerRight J).homEquiv boolDiagram optionalDiagram).symm
      moving).app 1 (false, PUnit.unit) = some true
    rw [postcomposition_homEquiv_symm_app]
    rfl

end

end HigherToposTheory.Examples
