module

public import HigherToposTheory.Chapter1.EnrichedNaturalTransformations
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# The enriched Hom object of diagrams

The equalizer of the two maps imposing enriched naturality represents
Mathlib's graded transformations. This supplies the Hom objects for the
enriched adjunction on diagrams in HTT Proposition A.3.3.6.
-/

public section

open CategoryTheory Category MonoidalCategory MonoidalClosed Limits

namespace HigherToposTheory.EnrichedFunctorCategory

universe u v c a

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [BraidedCategory V]
  [MonoidalClosed V] {C : Type c} [EnrichedCategory V C]
  {A : Type a} [EnrichedCategory V A]
  [HasLimitsOfShape (Discrete C) V] [HasLimitsOfShape (Discrete (C × C)) V]
  [HasEqualizers V]

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev components (P Q : EnrichedFunctor V C A) :=
  ∏ᶜ fun x : C ↦ P.obj x ⟶[V] Q.obj x

private abbrev componentProjection (P Q : EnrichedFunctor V C A) (x : C) :
    components P Q ⟶ (P.obj x ⟶[V] Q.obj x) :=
  Pi.π _ x

private abbrev naturalityTests (P Q : EnrichedFunctor V C A) :=
  ∏ᶜ fun p : C × C ↦ (ihom (p.1 ⟶[V] p.2)).obj (P.obj p.1 ⟶[V] Q.obj p.2)

private def naturalitySource (P Q : EnrichedFunctor V C A) :
    components P Q ⟶ naturalityTests P Q :=
  Pi.lift fun p ↦ curry
    ((P.map p.1 p.2 ⊗ₘ componentProjection P Q p.2) ≫ eComp V _ _ _)

private def naturalityTarget (P Q : EnrichedFunctor V C A) :
    components P Q ⟶ naturalityTests P Q :=
  Pi.lift fun p ↦ curry
    ((β_ (components P Q) (p.1 ⟶[V] p.2)).inv ≫
      (componentProjection P Q p.1 ⊗ₘ Q.map p.1 p.2) ≫ eComp V _ _ _)

/-- The enriched Hom object of the original diagrams is the end given by
the equalizer of the two enriched naturality tests. -/
def diagramEnrichedHom (P Q : EnrichedFunctor V C A) : V :=
  equalizer (naturalitySource P Q) (naturalityTarget P Q)

/-- The literal projection to the component Hom at an object of the index. -/
def diagramEnrichedHomProjection (P Q : EnrichedFunctor V C A) (x : C) :
    diagramEnrichedHom P Q ⟶ (P.obj x ⟶[V] Q.obj x) :=
  equalizer.ι _ _ ≫ componentProjection P Q x

omit [HasEqualizers V] in
private theorem naturalityCondition {K : V} {P Q : EnrichedFunctor V C A}
    (f : K ⟶ components P Q) :
    f ≫ naturalitySource P Q = f ≫ naturalityTarget P Q ↔
      ∀ x y : C, (β_ K (x ⟶[V] y)).hom ≫
          (P.map x y ⊗ₘ (f ≫ componentProjection P Q y)) ≫ eComp V _ _ _ =
        ((f ≫ componentProjection P Q x) ⊗ₘ Q.map x y) ≫ eComp V _ _ _ := by
  let testProjection := fun (p : C × C) ↦ Pi.π
    (fun p : C × C ↦ (ihom (p.1 ⟶[V] p.2)).obj (P.obj p.1 ⟶[V] Q.obj p.2)) p
  have lhs (x y : C) :
      (β_ K (x ⟶[V] y)).hom ≫ uncurry ((f ≫ naturalitySource P Q) ≫ testProjection (x,y)) =
        (β_ K (x ⟶[V] y)).hom ≫
          (P.map x y ⊗ₘ (f ≫ componentProjection P Q y)) ≫ eComp V _ _ _ := by
    simp only [testProjection, Category.assoc, naturalitySource, Pi.lift_comp_π,
      uncurry_natural_left, uncurry_curry]
    rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp]
  have rhs (x y : C) :
      (β_ K (x ⟶[V] y)).hom ≫ uncurry ((f ≫ naturalityTarget P Q) ≫ testProjection (x,y)) =
        ((f ≫ componentProjection P Q x) ⊗ₘ Q.map x y) ≫ eComp V _ _ _ := by
    simp only [testProjection, Category.assoc, naturalityTarget, Pi.lift_comp_π,
      uncurry_natural_left, uncurry_curry]
    rw [← id_tensorHom, ← BraidedCategory.braiding_naturality_assoc f (𝟙 _), Iso.hom_inv_id_assoc,
      tensorHom_comp_tensorHom_assoc, Category.id_comp]
  constructor
  · intro h x y
    rw [← lhs, ← rhs, h]
  · intro h
    apply Pi.hom_ext
    rintro ⟨x, y⟩
    apply uncurry_injective
    apply (cancel_epi (β_ K (x ⟶[V] y)).hom).1
    rw [lhs, rhs]
    exact h x y

/-- Maps into the end consist of the original graded natural transformations. -/
def diagramEnrichedHomEquiv (P Q : EnrichedFunctor V C A) (K : V) :
    (K ⟶ diagramEnrichedHom P Q) ≃ GradedNatTrans ((Center.ofBraided V).obj K) P Q where
  toFun f := ⟨fun x ↦ f ≫ diagramEnrichedHomProjection P Q x, fun x y ↦ by
    have h := (naturalityCondition (f ≫ equalizer.ι (naturalitySource P Q)
      (naturalityTarget P Q))).1 (by rw [Category.assoc, Category.assoc, equalizer.condition])
    change (β_ K (x ⟶[V] y)).hom ≫
      (P.map x y ⊗ₘ (f ≫ diagramEnrichedHomProjection P Q y)) ≫ eComp V _ _ _ =
      ((f ≫ diagramEnrichedHomProjection P Q x) ⊗ₘ Q.map x y) ≫ eComp V _ _ _
    simpa only [diagramEnrichedHomProjection, Category.assoc] using h x y⟩
  invFun η := equalizer.lift (Pi.lift η.app) ((naturalityCondition (Pi.lift η.app)).2 (by
    intro x y
    simp only [componentProjection, Pi.lift_comp_π]
    exact η.naturality x y))
  left_inv f := by
    apply equalizer.hom_ext
    rw [equalizer.lift_ι]
    apply Pi.hom_ext
    intro x
    simp only [Pi.lift_comp_π, diagramEnrichedHomProjection, Category.assoc]
  right_inv η := by
    apply GradedNatTrans.ext
    funext x
    simp only [diagramEnrichedHomProjection, equalizer.lift_ι_assoc, componentProjection,
      Pi.lift_comp_π]

/-- The grade comparison is induced by the literal component projection. -/
@[simp]
theorem diagramEnrichedHomEquiv_app (P Q : EnrichedFunctor V C A) {K : V}
    (f : K ⟶ diagramEnrichedHom P Q) (x : C) :
    (diagramEnrichedHomEquiv P Q K f).app x = f ≫ diagramEnrichedHomProjection P Q x := by
  rfl

end

end HigherToposTheory.EnrichedFunctorCategory
