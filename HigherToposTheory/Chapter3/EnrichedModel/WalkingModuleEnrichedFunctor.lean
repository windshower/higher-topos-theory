module

public import HigherToposTheory.Chapter1.EnrichedDiagramMorphismClasses
public import HigherToposTheory.Chapter3.EnrichedModel.WalkingModuleRestriction
public import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed
open HigherToposTheory.EnrichedModel.EnrichedReflexiveCoequalizers

namespace HigherToposTheory.EnrichedModel.WalkingRightModule

universe w u

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V]
  {X : Type w} [E : EnrichedCategory V X]

local notation "Dg" => EnrichedFunctorCategory V X V

set_option backward.isDefEq.respectTransparency false

private theorem uncurry_tensor_comp {A B C K L : V}
    (f : K ⟶ (ihom A).obj B) (g : L ⟶ (ihom B).obj C) :
    uncurry ((f ⊗ₘ g) ≫ MonoidalClosed.comp A B C) =
      (α_ A K L).inv ≫ uncurry f ▷ L ≫ uncurry g := by
  rw [uncurry_natural_left, comp_eq, uncurry_curry, compTranspose_eq,
    ← id_tensorHom, associator_inv_naturality_assoc, id_tensorHom,
    tensorHom_def, Category.assoc, whisker_exchange_assoc, ← comp_whiskerRight_assoc,
    ← uncurry_eq]
  rfl

/-- Curry the action on every original enriched hom object. -/
def enrichedDiagram (M : WalkingRightModule E) : Dg :=
  EnrichedFunctorCategory.of
    { obj := M.obj
      map := fun y z => curry (M.act y z)
      map_id := fun y => by
        apply uncurry_injective
        change uncurry (E.id y ≫ curry (M.act y y)) = uncurry (MonoidalClosed.id (M.obj y))
        rw [uncurry_natural_left, MonoidalClosed.id_eq, uncurry_curry, uncurry_curry, M.unit]
      map_comp := fun x y z => by
        apply uncurry_injective
        change uncurry (E.comp x y z ≫ curry (M.act x z)) =
          uncurry ((curry (M.act x y) ⊗ₘ curry (M.act y z)) ≫
            MonoidalClosed.comp (M.obj x) (M.obj y) (M.obj z))
        rw [uncurry_natural_left, uncurry_tensor_comp, uncurry_curry, uncurry_curry,
          uncurry_curry, ← M.assoc, Iso.inv_hom_id_assoc] }

/-- Uncurry the hom maps of an enriched diagram to recover its action. -/
def ofEnrichedDiagram (F : Dg) : WalkingRightModule E where
  obj := F.toEnrichedFunctor.obj
  act := fun x y => uncurry (F.toEnrichedFunctor.map x y)
  unit x := by
    have h := congrArg (fun t => uncurry t) (F.toEnrichedFunctor.map_id x)
    change uncurry (E.id x ≫ F.toEnrichedFunctor.map x x) = uncurry (MonoidalClosed.id _) at h
    rwa [uncurry_natural_left, MonoidalClosed.id_eq, uncurry_curry] at h
  assoc x y z := by
    have h := congrArg (fun t => uncurry t) (F.toEnrichedFunctor.map_comp x y z)
    change uncurry (E.comp x y z ≫ F.toEnrichedFunctor.map x z) =
      uncurry ((F.toEnrichedFunctor.map x y ⊗ₘ F.toEnrichedFunctor.map y z) ≫
        MonoidalClosed.comp _ _ _) at h
    rw [uncurry_natural_left, uncurry_tensor_comp] at h
    rw [h, Iso.hom_inv_id_assoc]

theorem enrichedNaturality_iff (F G : Dg)
    (f : ∀ y, F.toEnrichedFunctor.obj y ⟶ G.toEnrichedFunctor.obj y) (y z : X) :
    F.toEnrichedFunctor.map y z ≫ eHomWhiskerLeft V (F.toEnrichedFunctor.obj y) (f z) =
        G.toEnrichedFunctor.map y z ≫ eHomWhiskerRight V (f y) (G.toEnrichedFunctor.obj z) ↔
      (f y ▷ E.Hom y z) ≫ (ofEnrichedDiagram G).act y z =
        (ofEnrichedDiagram F).act y z ≫ f z := by
  simp only [enrichedOrdinaryCategorySelf_eHomWhiskerLeft, enrichedOrdinaryCategorySelf_eHomWhiskerRight]
  constructor
  · intro h
    have h' := congrArg (fun t => uncurry t) h
    rw [uncurry_natural_right, uncurry_pre_app] at h'
    exact h'.symm
  · intro h
    apply uncurry_injective
    rw [uncurry_natural_right, uncurry_pre_app]
    exact h.symm

/-- The conversion has the same component maps at every object. -/
def diagramToModule : Dg ⥤ WalkingRightModule E where
  obj := ofEnrichedDiagram
  map f :=
    { app := EnrichedFunctorCategory.component f
      comm := fun y z => (enrichedNaturality_iff _ _ _ y z).mp
        (EnrichedFunctorCategory.component_naturality f y z) }
  map_id F := Hom.ext (funext (EnrichedFunctorCategory.component_id F))
  map_comp f g := Hom.ext (funext (EnrichedFunctorCategory.component_comp f g))

instance diagramToModule_full : (diagramToModule (E := E)).Full where
  map_surjective f := ⟨EnrichedFunctorCategory.homOfOrdinaryComponents f.app
    (fun y z => (enrichedNaturality_iff _ _ _ y z).mpr (f.comm y z)), by
      apply Hom.ext
      funext y
      exact EnrichedFunctorCategory.component_homOfOrdinaryComponents _ _ y⟩

instance diagramToModule_faithful : (diagramToModule (E := E)).Faithful where
  map_injective h := EnrichedFunctorCategory.ordinaryComponent_ext
    (fun y => congrArg (fun g => Hom.app g y) h)

variable {Y : Type w} [E' : EnrichedCategory V Y] {k : X → Y} (F : Over E E' k)

/-- Precomposition of an enriched diagram on objects and Hom maps. -/
def restrictEnrichedObj (G : EnrichedFunctorCategory V Y V) : Dg :=
  EnrichedFunctorCategory.of
    ((show EnrichedFunctor V X Y from ⟨k, F.map, F.id, F.comp⟩).comp V G.toEnrichedFunctor)

/-- Precomposition on transformations restricts the original components. -/
def restrictEnrichedMap {G H : EnrichedFunctorCategory V Y V} (f : G ⟶ H) :
    restrictEnrichedObj F G ⟶ restrictEnrichedObj F H :=
  EnrichedFunctorCategory.homOfOrdinaryComponents
    (fun y => EnrichedFunctorCategory.component f (k y)) (by
      intro y z
      change (F.map y z ≫ G.toEnrichedFunctor.map (k y) (k z)) ≫
          eHomWhiskerLeft V (G.toEnrichedFunctor.obj (k y))
            (EnrichedFunctorCategory.component f (k z)) =
        (F.map y z ≫ H.toEnrichedFunctor.map (k y) (k z)) ≫
          eHomWhiskerRight V (EnrichedFunctorCategory.component f (k y))
            (H.toEnrichedFunctor.obj (k z))
      simp only [Category.assoc, EnrichedFunctorCategory.component_naturality])

/-- Restriction along an enriched functor uses the original precomposition on hom objects. -/
def restrictEnrichedDiagram : EnrichedFunctorCategory V Y V ⥤ Dg where
  obj := restrictEnrichedObj F
  map := restrictEnrichedMap F
  map_id G := EnrichedFunctorCategory.ordinaryComponent_ext (fun y => by
    simp only [restrictEnrichedMap, EnrichedFunctorCategory.component_homOfOrdinaryComponents,
      EnrichedFunctorCategory.component_id]
    rfl)
  map_comp f g := EnrichedFunctorCategory.ordinaryComponent_ext (fun y => by
    simp only [restrictEnrichedMap, EnrichedFunctorCategory.component_homOfOrdinaryComponents,
      EnrichedFunctorCategory.component_comp])

@[simp] theorem restrictEnrichedDiagram_component
    {G H : EnrichedFunctorCategory V Y V} (m : G ⟶ H) (y : X) :
    EnrichedFunctorCategory.component ((restrictEnrichedDiagram F).map m) y =
      EnrichedFunctorCategory.component m (k y) :=
  by simp only [restrictEnrichedDiagram, restrictEnrichedMap,
    EnrichedFunctorCategory.component_homOfOrdinaryComponents]

/-- Uncurrying a restricted diagram gives the usual restricted tensor action. -/
theorem ofEnrichedDiagram_restrict_act (G : EnrichedFunctorCategory V Y V) (y z : X) :
    (ofEnrichedDiagram ((restrictEnrichedDiagram F).obj G)).act y z =
      ((restrict F).obj (ofEnrichedDiagram G)).act y z :=
  uncurry_natural_left _ _

/-- The original enriched hom maps form the transformation to the restricted representable. -/
def enrichedRepresentableUnit (x : X) :
    enrichedDiagram (representable E x) ⟶
      (restrictEnrichedDiagram F).obj (enrichedDiagram (representable E' (k x))) :=
  EnrichedFunctorCategory.homOfOrdinaryComponents (F.map x) (by
    intro y z
    apply (enrichedNaturality_iff _ _ _ y z).mpr
    change (F.map x y ▷ E.Hom y z) ≫
        uncurry (F.map y z ≫ curry (E'.comp (k x) (k y) (k z))) =
      uncurry (curry (E.comp x y z)) ≫ F.map x z
    rw [uncurry_natural_left, uncurry_curry, uncurry_curry]
    exact (oldMap F x).comm y z)

@[simp] theorem enrichedRepresentableUnit_component (x y : X) :
    EnrichedFunctorCategory.component (enrichedRepresentableUnit F x) y = F.map x y :=
  by simp only [enrichedRepresentableUnit, EnrichedFunctorCategory.component_homOfOrdinaryComponents]

end HigherToposTheory.EnrichedModel.WalkingRightModule
