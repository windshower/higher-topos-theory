module

import HigherToposTheory.Chapter1.EnrichedDiagramQuillenPostcomposition
import HigherToposTheory.Chapter1.TrivialModelStructure

/-! The actual product–exponential unit on an enriched diagram with a Boolean flip. -/

open CategoryTheory Category MonoidalCategory HomotopicalAlgebra MorphismProperty
open HigherToposTheory HigherToposTheory.EnrichedFunctorCategory

namespace HigherToposTheory.Examples.EnrichedDiagramQuillenPostcomposition

noncomputable section

set_option backward.isDefEq.respectTransparency false

private local instance : EnrichedOrdinaryCategory (Type 0) (Type 0) where
  toEnrichedCategory := enrichedCategoryTypeOfCategory (Type 0)
  homEquiv :=
    { toFun := fun f ↦ ↾fun _ ↦ f
      invFun := fun f ↦ f PUnit.unit
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ by ext ⟨⟩; rfl }
  homEquiv_id _ := rfl
  homEquiv_comp _ _ := rfl

private local instance : EnrichedCategory (Type 0) (Fin 2) :=
  enrichedCategoryTypeOfCategory (Fin 2)

private local instance : ModelCategory (Type 0) := trivialModelStructure (Type 0)

private abbrev diagram : EnrichedFunctor (Type 0) (Fin 2) (Type 0) where
  obj _ := Bool
  map x y := ↾fun _ ↦ ↾fun b ↦ if x = y then b else !b
  map_id x := by
    apply ConcreteCategory.hom_ext
    intro u
    change (↾fun b ↦ if x = x then b else !b : Bool ⟶ Bool) = 𝟙 Bool
    apply ConcreteCategory.hom_ext
    intro b
    change (if x = x then b else !b) = b
    simp
  map_comp x y z := by
    apply ConcreteCategory.hom_ext
    intro p
    let fg : (x ⟶ y) × (y ⟶ z) := p
    apply congrArg (fun f : Bool → Bool ↦ (↾f : Bool ⟶ Bool))
    funext b
    have h₀ := leOfHom fg.1
    have h₁ := leOfHom fg.2
    change (if x = z then b else !b) =
      (if y = z then (if x = y then b else !b) else !(if x = y then b else !b))
    fin_cases x <;> fin_cases y <;> fin_cases z <;> first | rfl | exact ((by decide : ¬ ((1 : Fin 2) ≤ 0)) h₀).elim | exact ((by decide : ¬ ((1 : Fin 2) ≤ 0)) h₁).elim

private abbrev prodF : EnrichedFunctor (Type 0) (Type 0) (Type 0) where
  obj X := Bool × X
  map X Y := ↾fun (f : X ⟶ Y) ↦ (show (Bool × X) ⟶ (Bool × Y) from
    ↾fun bx ↦ (bx.1, f bx.2))
  map_id _ := rfl
  map_comp _ _ _ := rfl

private abbrev expF : EnrichedFunctor (Type 0) (Type 0) (Type 0) where
  obj X := Bool → X
  map X Y := ↾fun (f : X ⟶ Y) ↦ (show (Bool → X) ⟶ (Bool → Y) from
    ↾fun g b ↦ f (g b))
  map_id _ := rfl
  map_comp _ _ _ := rfl

private abbrev expAdj : enrichedUnderlying prodF ⊣ enrichedUnderlying expF :=
  Adjunction.mkOfUnitCounit {
    unit :=
      { app := fun X ↦ (show X ⟶ (Bool → Bool × X) from ↾fun x b ↦ (b, x))
        naturality := fun _ _ _ ↦ rfl }
    counit :=
      { app := fun X ↦ (show Bool × (Bool → X) ⟶ X from ↾fun bg ↦ bg.2 bg.1)
        naturality := fun _ _ _ ↦ rfl }
    left_triangle := by apply NatTrans.ext; funext X; rfl
    right_triangle := by apply NatTrans.ext; funext X; rfl }

private theorem expAdj_enriched : HasEnrichedUnitCounit expAdj where
  unit_naturality _ _ := rfl
  counit_naturality _ _ := rfl

private theorem expAdj_isQuillen : IsQuillenAdjunction expAdj where
  map_cofibration := by intros; trivial
  map_trivialCofibration := by
    intro X Y f h
    have : IsIso f := h.2
    exact ⟨trivial, (enrichedUnderlying prodF).map_isIso f⟩

private abbrev D := of diagram
private abbrev step : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)

/-- The postcomposed transition keeps the product coordinate and flips the
diagram coordinate. The original adjunction unit works on this moving edge. -/
example :
    (show (Bool × Bool) ⟶ (Bool × Bool) from
      (((postcompose prodF).obj D).toEnrichedFunctor.map 0 1) step) (true, false) = (true, true) ∧
      (show Bool ⟶ (Bool → Bool × Bool) from
        component ((postcomposeAdjunction expAdj expAdj_enriched).unit.app D) (1 : Fin 2)) true false =
          (false, true) ∧ IsQuillenAdjunction expAdj := by
  refine ⟨rfl, ?_, expAdj_isQuillen⟩
  rw [postcomposeAdjunction_unit_app]
  rfl

private abbrev productDiagram := ((postcompose prodF).obj D).toEnrichedFunctor

private def productDiagramIdentity :
    GradedNatTrans ((Center.ofBraided (Type 0)).obj Bool) productDiagram productDiagram where
  app _ := ↾fun _ ↦ 𝟙 (Bool × Bool : Type)
  naturality _ _ := by
    apply ConcreteCategory.hom_ext
    intro p
    rfl

private def representingProbe :
    Bool ⟶ diagramEnrichedHom productDiagram productDiagram :=
  (diagramEnrichedHomEquiv productDiagram productDiagram Bool).symm productDiagramIdentity

/-- The actual enriched Hom-object isomorphism sends the represented identity
family to the original unit, evaluated at a chosen grade and input. -/
example :
    (show Bool ⟶ (Bool ⟶ (Bool → Bool × Bool)) from
      representingProbe ≫ (postcomposeEnrichedHomObjectIso expAdj expAdj_enriched
        D (of productDiagram)).hom ≫ diagramEnrichedHomProjection _ _ (1 : Fin 2)) true true false =
        (false, true) := by
  rw [postcomposeEnrichedHomObjectIso_hom_projection]
  have hp₀ : representingProbe ≫ diagramEnrichedHomProjection productDiagram productDiagram (1 : Fin 2) =
      productDiagramIdentity.app (1 : Fin 2) := by
    rw [← diagramEnrichedHomEquiv_app]
    exact congrArg (fun t : GradedNatTrans _ productDiagram productDiagram ↦ t.app (1 : Fin 2))
      ((diagramEnrichedHomEquiv productDiagram productDiagram Bool).apply_symm_apply productDiagramIdentity)
  have hp : representingProbe ≫ diagramEnrichedHomProjection
      ((postcompose prodF).obj D).toEnrichedFunctor (of productDiagram).toEnrichedFunctor (1 : Fin 2) =
      productDiagramIdentity.app (1 : Fin 2) := hp₀
  rw [← Category.assoc, ← Category.assoc, hp]
  rfl


end

end HigherToposTheory.Examples.EnrichedDiagramQuillenPostcomposition
