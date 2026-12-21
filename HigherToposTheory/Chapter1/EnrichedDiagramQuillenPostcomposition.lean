module

public import HigherToposTheory.Chapter1.EnrichedDiagramCofibrationGeneration
public import HigherToposTheory.Chapter1.EnrichedDiagramHomObjects
public import HigherToposTheory.Chapter1.EnrichedQuillenEquivalence
import Mathlib.CategoryTheory.LiftingProperties.Adjunction

/-!
# Postcomposition of enriched diagram Quillen adjunctions

HTT Proposition A.3.3.6 (April 9, 2017, printed p. 871, PDF p. 889).
The two assignments send each original diagram and each graded transformation
to its postcomposition with the corresponding enriched functor.
-/

public section

open CategoryTheory Category MonoidalCategory MorphismProperty HomotopicalAlgebra Limits

namespace HigherToposTheory.EnrichedFunctorCategory

universe u v c a b ha hb

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {C : Type c} [EnrichedCategory V C]
  {A : Type a} [Category.{ha} A] [EnrichedOrdinaryCategory V A]
  {B : Type b} [Category.{hb} B] [EnrichedOrdinaryCategory V B]

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Postcomposition acts on transformations of every grade, including the tensor unit. -/
def postcomposeGraded (F : EnrichedFunctor V A B) {K : Center V}
    {P Q : EnrichedFunctor V C A} (f : GradedNatTrans K P Q) :
    GradedNatTrans K (P.comp V F) (Q.comp V F) where
  app x := f.app x ≫ F.map _ _
  naturality x y := by
    change (K.2.β (x ⟶[V] y)).hom ≫
        ((P.map x y ≫ F.map _ _) ⊗ₘ (f.app y ≫ F.map _ _)) ≫ eComp V _ _ _ =
      ((f.app x ≫ F.map _ _) ⊗ₘ (Q.map x y ≫ F.map _ _)) ≫ eComp V _ _ _
    rw [← tensorHom_comp_tensorHom_assoc, ← tensorHom_comp_tensorHom_assoc,
      ← F.map_comp, ← F.map_comp, reassoc_of% (f.naturality x y)]

@[reassoc]
private theorem map_eHomWhiskerLeft (F : EnrichedFunctor V A B) (X : A) {Y Y' : A} (f : Y ⟶ Y') :
    eHomWhiskerLeft V X f ≫ F.map X Y' =
      F.map X Y ≫ eHomWhiskerLeft V (F.obj X) ((enrichedUnderlying F).map f) := by
  simp only [eHomWhiskerLeft, Category.assoc, F.map_comp, tensorHom_def']
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, whisker_exchange_assoc]
  simp only [rightUnitor_inv_naturality_assoc, Equiv.apply_symm_apply]

@[reassoc]
private theorem map_eHomWhiskerRight (F : EnrichedFunctor V A B) {X X' : A} (f : X ⟶ X') (Y : A) :
    eHomWhiskerRight V f Y ≫ F.map X Y =
      F.map X' Y ≫ eHomWhiskerRight V ((enrichedUnderlying F).map f) (F.obj Y) := by
  simp only [eHomWhiskerRight, Category.assoc, F.map_comp, tensorHom_def]
  rw [← comp_whiskerRight_assoc, ← whisker_exchange_assoc]
  simp only [leftUnitor_inv_naturality_assoc, Equiv.apply_symm_apply]

@[expose] def postcomposeMap (F : EnrichedFunctor V A B) {P Q : EnrichedFunctorCategory V C A}
    (f : P ⟶ Q) : of (P.toEnrichedFunctor.comp V F) ⟶ of (Q.toEnrichedFunctor.comp V F) :=
  homOfOrdinaryComponents (fun x ↦ (enrichedUnderlying F).map (component f x)) (by
    intro x y
    change (P.toEnrichedFunctor.map x y ≫ F.map _ _) ≫ eHomWhiskerLeft V _ _ =
      (Q.toEnrichedFunctor.map x y ≫ F.map _ _) ≫ eHomWhiskerRight V _ _
    rw [assoc, assoc, ← map_eHomWhiskerLeft, ← map_eHomWhiskerRight, ← assoc, ← assoc,
      component_naturality])

private theorem postcomposeMap_component (F : EnrichedFunctor V A B)
    {P Q : EnrichedFunctorCategory V C A} (f : P ⟶ Q) (x : C) :
    component (postcomposeMap F f) x = (enrichedUnderlying F).map (component f x) :=
  component_homOfOrdinaryComponents _ _ _

/-- The ordinary functor on the original category of enriched diagrams. -/
@[expose] def postcompose (F : EnrichedFunctor V A B) :
    EnrichedFunctorCategory V C A ⥤ EnrichedFunctorCategory V C B where
  obj P := of (P.toEnrichedFunctor.comp V F)
  map f := postcomposeMap F f
  map_id P := by
    apply ordinaryComponent_ext
    intro x
    rw [postcomposeMap_component, component_id, component_id]
    exact (enrichedUnderlying F).map_id _
  map_comp f g := by
    apply ordinaryComponent_ext
    intro x
    simp only [postcomposeMap_component, component_comp]
    exact (enrichedUnderlying F).map_comp _ _

/-- The map of a postcomposed transformation is the original map at each object. -/
@[simp]
theorem postcompose_map_component (F : EnrichedFunctor V A B) {P Q : EnrichedFunctorCategory V C A}
    (f : P ⟶ Q) (x : C) :
    component ((postcompose F).map f) x = (enrichedUnderlying F).map (component f x) :=
  postcomposeMap_component F f x

/-- Composition with a diagram map on the target side preserves every grade. -/
private def gradedPostWhisker {K : Center V} {P Q T : EnrichedFunctorCategory V C A}
    (f : GradedNatTrans K P.toEnrichedFunctor Q.toEnrichedFunctor) (g : Q ⟶ T) :
    GradedNatTrans K P.toEnrichedFunctor T.toEnrichedFunctor where
  app x := f.app x ≫ eHomWhiskerLeft V (P.toEnrichedFunctor.obj x) (component g x)
  naturality x y := by
    rw [← comp_id (P.toEnrichedFunctor.map x y), ← tensorHom_comp_tensorHom_assoc,
      id_tensorHom, ← eComp_eHomWhiskerLeft, reassoc_of% (f.naturality x y),
      eComp_eHomWhiskerLeft, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, comp_id,
      component_naturality]
    conv_lhs =>
      rw [← comp_id (f.app x), ← tensorHom_comp_tensorHom_assoc, id_tensorHom,
        ← eComp_middle, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, comp_id]

/-- Composition with a diagram map on the source side preserves every grade. -/
private def gradedPreWhisker {K : Center V} {P Q T : EnrichedFunctorCategory V C A}
    (g : P ⟶ Q) (f : GradedNatTrans K Q.toEnrichedFunctor T.toEnrichedFunctor) :
    GradedNatTrans K P.toEnrichedFunctor T.toEnrichedFunctor where
  app x := f.app x ≫ eHomWhiskerRight V (component g x) (T.toEnrichedFunctor.obj x)
  naturality x y := by
    rw [← comp_id (P.toEnrichedFunctor.map x y), ← tensorHom_comp_tensorHom_assoc,
      id_tensorHom, ← eComp_middle, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, comp_id,
      component_naturality, ← comp_id (f.app y), ← tensorHom_comp_tensorHom_assoc, tensorHom_id,
      ← eComp_eHomWhiskerRight, reassoc_of% (f.naturality x y),
      eComp_eHomWhiskerRight, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, comp_id]

variable {L : EnrichedFunctor V A B} {R : EnrichedFunctor V B A}
  (adj : enrichedUnderlying L ⊣ enrichedUnderlying R)

/-- Enriched naturality of the unit and counit of the given ordinary adjunction.
These are the naturality equations of an enriched adjunction. -/
structure HasEnrichedUnitCounit : Prop where
  unit_naturality (x y : A) :
    eHomWhiskerLeft V x (adj.unit.app y) =
      (L.map x y ≫ R.map _ _) ≫ eHomWhiskerRight V (adj.unit.app x) (R.obj (L.obj y))
  counit_naturality (x y : B) :
    (R.map x y ≫ L.map _ _) ≫ eHomWhiskerLeft V (L.obj (R.obj x)) (adj.counit.app y) =
      eHomWhiskerRight V (adj.counit.app x) y

variable (h : HasEnrichedUnitCounit adj)

include adj h in
private def diagramUnit :
    𝟭 (EnrichedFunctorCategory V C A) ⟶ postcompose L ⋙ postcompose R where
  app P := homOfOrdinaryComponents (fun x ↦ adj.unit.app (P.toEnrichedFunctor.obj x)) (by
    intro x y
    change P.toEnrichedFunctor.map x y ≫ eHomWhiskerLeft V _ _ =
      ((P.toEnrichedFunctor.map x y ≫ L.map _ _) ≫ R.map _ _) ≫ eHomWhiskerRight V _ _
    rw [assoc, assoc, ← assoc (L.map _ _) (R.map _ _), ← h.unit_naturality])
  naturality P Q f := by
    apply ordinaryComponent_ext
    intro x
    simp only [component_comp, component_homOfOrdinaryComponents, Functor.id_map,
      Functor.comp_map, postcompose_map_component]
    exact adj.unit.naturality (component f x)

include adj h in
private def diagramCounit :
    postcompose R ⋙ postcompose L ⟶ 𝟭 (EnrichedFunctorCategory V C B) where
  app Q := homOfOrdinaryComponents (fun x ↦ adj.counit.app (Q.toEnrichedFunctor.obj x)) (by
    intro x y
    change ((Q.toEnrichedFunctor.map x y ≫ R.map _ _) ≫ L.map _ _) ≫ eHomWhiskerLeft V _ _ =
      Q.toEnrichedFunctor.map x y ≫ eHomWhiskerRight V _ _
    rw [assoc, assoc, ← assoc (R.map _ _) (L.map _ _), h.counit_naturality])
  naturality P Q f := by
    apply ordinaryComponent_ext
    intro x
    simp only [component_comp, component_homOfOrdinaryComponents, Functor.id_map,
      Functor.comp_map, postcompose_map_component]
    exact adj.counit.naturality (component f x)

include adj h in
/-- The pointwise unit and counit give an adjunction between the original postcomposition functors. -/
def postcomposeAdjunction :
    postcompose (C := C) L ⊣ postcompose (C := C) R :=
  Adjunction.mkOfUnitCounit {
    unit := diagramUnit adj h
    counit := diagramCounit adj h
    left_triangle := by
      apply NatTrans.ext
      funext P
      apply ordinaryComponent_ext
      intro x
      simp [diagramUnit, diagramCounit]
      exact adj.left_triangle_components (P.toEnrichedFunctor.obj x)
    right_triangle := by
      apply NatTrans.ext
      funext Q
      apply ordinaryComponent_ext
      intro x
      simp [diagramUnit, diagramCounit]
      exact adj.right_triangle_components (Q.toEnrichedFunctor.obj x) }

/-- The unit is the supplied unit at every original index object. -/
@[simp]
theorem postcomposeAdjunction_unit_app (P : EnrichedFunctorCategory V C A) (x : C) :
    component ((postcomposeAdjunction adj h).unit.app P) x =
      adj.unit.app (P.toEnrichedFunctor.obj x) := by
  change component ((diagramUnit adj h).app P) x = _
  simp only [diagramUnit, component_homOfOrdinaryComponents]

/-- The counit is the supplied counit at every original index object. -/
@[simp]
theorem postcomposeAdjunction_counit_app (Q : EnrichedFunctorCategory V C B) (x : C) :
    component ((postcomposeAdjunction adj h).counit.app Q) x =
      adj.counit.app (Q.toEnrichedFunctor.obj x) := by
  change component ((diagramCounit adj h).app Q) x = _
  simp only [diagramCounit, component_homOfOrdinaryComponents]

/-- The induced inverse adjunction mate is computed by the original mate at each object. -/
theorem postcomposeAdjunction_homEquiv_symm_component
    (P : EnrichedFunctorCategory V C A) (Q : EnrichedFunctorCategory V C B)
    (f : P ⟶ (postcompose R).obj Q) (x : C) :
    component (((postcomposeAdjunction adj h).homEquiv P Q).symm f) x =
      (adj.homEquiv (P.toEnrichedFunctor.obj x) (Q.toEnrichedFunctor.obj x)).symm (component f x) := by
  simp only [Adjunction.homEquiv_counit, component_comp, postcompose_map_component,
    postcomposeAdjunction_counit_app]
  exact (Adjunction.homEquiv_counit adj _ _ _).symm

include adj h in
/-- The enriched Hom adjunction in every grade. Its component is the original
mate obtained by the right functor and precomposition with the original unit. -/
def postcomposeGradedHomEquiv {K : Center V} (P : EnrichedFunctorCategory V C A)
    (Q : EnrichedFunctorCategory V C B) :
    GradedNatTrans K ((postcompose L).obj P).toEnrichedFunctor Q.toEnrichedFunctor ≃
      GradedNatTrans K P.toEnrichedFunctor ((postcompose R).obj Q).toEnrichedFunctor where
  toFun f := gradedPreWhisker ((diagramUnit adj h).app P) (postcomposeGraded R f)
  invFun f := gradedPostWhisker (postcomposeGraded L f) ((diagramCounit adj h).app Q)
  left_inv f := by
    apply GradedNatTrans.ext
    funext x
    change (((f.app x ≫ R.map _ _) ≫ eHomWhiskerRight V (component ((diagramUnit adj h).app P) x) _) ≫
      L.map _ _) ≫ eHomWhiskerLeft V _ (component ((diagramCounit adj h).app Q) x) = _
    simp only [diagramUnit, diagramCounit, component_homOfOrdinaryComponents, Category.assoc]
    rw [map_eHomWhiskerRight_assoc, ← eHom_whisker_exchange]
    let X := P.toEnrichedFunctor.obj x
    let Y := Q.toEnrichedFunctor.obj x
    change f.app x ≫ R.map (L.obj X) Y ≫ L.map (R.obj (L.obj X)) (R.obj Y) ≫
      eHomWhiskerLeft V _ (adj.counit.app Y) ≫
        eHomWhiskerRight V ((enrichedUnderlying L).map (adj.unit.app X)) Y = f.app x
    rw [reassoc_of% (h.counit_naturality (L.obj X) Y),
      ← eHomWhiskerRight_comp,
      show (enrichedUnderlying L).map (adj.unit.app X) ≫ adj.counit.app (L.obj X) = 𝟙 _ from
        adj.left_triangle_components X, eHomWhiskerRight_id]
    exact Category.comp_id _
  right_inv f := by
    apply GradedNatTrans.ext
    funext x
    change (((f.app x ≫ L.map _ _) ≫ eHomWhiskerLeft V _ (component ((diagramCounit adj h).app Q) x)) ≫
      R.map _ _) ≫ eHomWhiskerRight V (component ((diagramUnit adj h).app P) x) _ = _
    simp only [diagramUnit, diagramCounit, component_homOfOrdinaryComponents, Category.assoc]
    rw [map_eHomWhiskerLeft_assoc, eHom_whisker_exchange]
    let X := P.toEnrichedFunctor.obj x
    let Y := Q.toEnrichedFunctor.obj x
    change f.app x ≫ L.map X (R.obj Y) ≫ R.map (L.obj X) (L.obj (R.obj Y)) ≫
      eHomWhiskerRight V (adj.unit.app X) _ ≫
        eHomWhiskerLeft V X ((enrichedUnderlying R).map (adj.counit.app Y)) = f.app x
    rw [← reassoc_of% (h.unit_naturality X (R.obj Y)),
      ← eHomWhiskerLeft_comp,
      show adj.unit.app (R.obj Y) ≫ (enrichedUnderlying R).map (adj.counit.app Y) = 𝟙 (R.obj Y) from
        adj.right_triangle_components Y, eHomWhiskerLeft_id]
    exact Category.comp_id _

/-- Naturality in the grade parameter gives the enriched Hom comparison as an isomorphism
of the represented transformation probes. -/
def postcomposeEnrichedHomIso [BraidedCategory V] (P : EnrichedFunctorCategory V C A)
    (Q : EnrichedFunctorCategory V C B) :
    CategoryTheory.enrichedNatTransYoneda ((postcompose L).obj P).toEnrichedFunctor
        Q.toEnrichedFunctor ≅
      CategoryTheory.enrichedNatTransYoneda P.toEnrichedFunctor ((postcompose R).obj Q).toEnrichedFunctor :=
  NatIso.ofComponents (fun _ ↦ (postcomposeGradedHomEquiv adj h P Q).toIso) (by
    intro K T k
    apply ConcreteCategory.hom_ext
    intro f
    apply GradedNatTrans.ext
    funext x
    change ((k.unop ≫ f.app x) ≫ R.map _ _) ≫ eHomWhiskerRight V _ _ =
      k.unop ≫ (f.app x ≫ R.map _ _) ≫ eHomWhiskerRight V _ _
    simp only [Category.assoc])

/-- The literal component of the enriched Hom comparison. -/
theorem postcomposeGradedHomEquiv_app {K : Center V} (P : EnrichedFunctorCategory V C A)
    (Q : EnrichedFunctorCategory V C B)
    (f : GradedNatTrans K ((postcompose L).obj P).toEnrichedFunctor Q.toEnrichedFunctor) (x : C) :
    (postcomposeGradedHomEquiv adj h P Q f).app x =
      f.app x ≫ R.map _ _ ≫ eHomWhiskerRight V (adj.unit.app (P.toEnrichedFunctor.obj x)) _ := by
  change (f.app x ≫ R.map _ _) ≫
    eHomWhiskerRight V (component ((diagramUnit adj h).app P) x) _ = _
  simp only [diagramUnit, component_homOfOrdinaryComponents, assoc]


section Represented

variable [BraidedCategory V] [MonoidalClosed V]
  [HasLimitsOfShape (Discrete C) V] [HasLimitsOfShape (Discrete (C × C)) V] [HasEqualizers V]

private abbrev homLeft (P : EnrichedFunctorCategory V C A) (Q : EnrichedFunctorCategory V C B) :=
  diagramEnrichedHom ((postcompose L).obj P).toEnrichedFunctor Q.toEnrichedFunctor

private abbrev homRight (P : EnrichedFunctorCategory V C A) (Q : EnrichedFunctorCategory V C B) :=
  diagramEnrichedHom P.toEnrichedFunctor ((postcompose R).obj Q).toEnrichedFunctor

private def representedMate (P : EnrichedFunctorCategory V C A) (Q : EnrichedFunctorCategory V C B)
    (K : V) : (K ⟶ homLeft (L := L) P Q) ≃ (K ⟶ homRight (R := R) P Q) :=
  (diagramEnrichedHomEquiv _ _ K).trans ((postcomposeGradedHomEquiv adj h P Q).trans
    (diagramEnrichedHomEquiv _ _ K).symm)

private theorem representedMate_projection
    (P : EnrichedFunctorCategory V C A) (Q : EnrichedFunctorCategory V C B)
    {K : V} (f : K ⟶ homLeft (L := L) P Q) (x : C) :
    representedMate adj h P Q K f ≫ diagramEnrichedHomProjection _ _ x =
      (f ≫ diagramEnrichedHomProjection _ _ x) ≫ R.map _ _ ≫
        eHomWhiskerRight V (adj.unit.app (P.toEnrichedFunctor.obj x)) _ := by
  rw [← diagramEnrichedHomEquiv_app]
  simp only [representedMate, Equiv.trans_apply, Equiv.apply_symm_apply,
    postcomposeGradedHomEquiv_app, diagramEnrichedHomEquiv_app]

private theorem representedMate_comp
    (P : EnrichedFunctorCategory V C A) (Q : EnrichedFunctorCategory V C B)
    {J K : V} (k : J ⟶ K) (f : K ⟶ homLeft (L := L) P Q) :
    representedMate adj h P Q J (k ≫ f) = k ≫ representedMate adj h P Q K f := by
  apply (diagramEnrichedHomEquiv _ _ J).injective
  apply GradedNatTrans.ext
  funext x
  simp only [diagramEnrichedHomEquiv_app, representedMate_projection, assoc]

/-- The actual enriched Hom objects of the original postcomposition functors
are related by the isomorphism induced by the original adjunction mate. -/
def postcomposeEnrichedHomObjectIso
    (P : EnrichedFunctorCategory V C A) (Q : EnrichedFunctorCategory V C B) :
    diagramEnrichedHom ((postcompose L).obj P).toEnrichedFunctor Q.toEnrichedFunctor ≅
      diagramEnrichedHom P.toEnrichedFunctor ((postcompose R).obj Q).toEnrichedFunctor := by
  let e := representedMate adj h P Q
  let i := e _ (𝟙 _)
  let j := (e _).symm (𝟙 _)
  have he {K : V} (f : K ⟶ homLeft (L := L) P Q) : e K f = f ≫ i := by
    simpa only [comp_id] using representedMate_comp adj h P Q f (𝟙 _)
  have hji : j ≫ i = 𝟙 _ := (he j).symm.trans ((e _).apply_symm_apply _)
  refine ⟨i, j, (e _).injective ?_, hji⟩
  rw [he (i ≫ j), assoc, hji, comp_id]

/-- The enriched Hom-object isomorphism is the supplied mate on the original
projection to each component. -/
theorem postcomposeEnrichedHomObjectIso_hom_projection
    (P : EnrichedFunctorCategory V C A) (Q : EnrichedFunctorCategory V C B) (x : C) :
    (postcomposeEnrichedHomObjectIso adj h P Q).hom ≫ diagramEnrichedHomProjection _ _ x =
      diagramEnrichedHomProjection _ _ x ≫ R.map _ _ ≫
        eHomWhiskerRight V (adj.unit.app (P.toEnrichedFunctor.obj x)) _ := by
  change representedMate adj h P Q _ (𝟙 _) ≫ diagramEnrichedHomProjection _ _ x = _
  simp only [representedMate_projection, id_comp]

end Represented


section Model

variable [ModelCategory A] [ModelCategory B]

private theorem isQuillenAdjunction_of_right_test
    {D E : Type*} [Category* D] [Category* E] [ModelCategory D] [ModelCategory E]
    {F : D ⥤ E} {G : E ⥤ D} {a : F ⊣ G}
    (hFib : ∀ {X Y : E} (f : X ⟶ Y), fibrations E f → fibrations D (G.map f))
    (hTriv : ∀ {X Y : E} (f : X ⟶ Y), trivialFibrations E f → trivialFibrations D (G.map f)) :
    IsQuillenAdjunction a where
  map_cofibration := by
    intro X Y f hf
    rw [← trivialFibrations_llp] at hf ⊢
    intro Z W p hp
    exact (a.hasLiftingProperty_iff f p).2 (hf _ (hTriv p hp))
  map_trivialCofibration := by
    intro X Y f hf
    rw [← fibrations_llp] at hf ⊢
    intro Z W p hp
    exact (a.hasLiftingProperty_iff f p).2 (hf _ (hFib p hp))

private theorem IsQuillenAdjunction.map_fibrations
    (qa : IsQuillenAdjunction adj) {X Y : B} (f : X ⟶ Y) (hf : fibrations B f) :
    fibrations A ((enrichedUnderlying R).map f) := by
  rw [← trivialCofibrations_rlp] at hf ⊢
  intro X Y i hi
  exact (adj.hasLiftingProperty_iff i f).1 (hf _ (qa.map_trivialCofibration i hi))

private theorem IsQuillenAdjunction.map_trivialFibrations
    (qa : IsQuillenAdjunction adj) {X Y : B} (f : X ⟶ Y) (hf : trivialFibrations B f) :
    trivialFibrations A ((enrichedUnderlying R).map f) := by
  rw [← cofibrations_rlp] at hf ⊢
  intro X Y i hi
  exact (adj.hasLiftingProperty_iff i f).1 (hf _ (qa.map_cofibration i hi))

local notation "Dₐ" => EnrichedFunctorCategory V C A
local notation "Dᵦ" => EnrichedFunctorCategory V C B

variable [ModelCategory (EnrichedFunctorCategory V C A)]
  [ModelCategory (EnrichedFunctorCategory V C B)]

/-- The given enriched Quillen adjunction induces a Quillen adjunction on the
original projective diagram structures. -/
theorem isQuillenAdjunction_postcompose_projective (qa : IsQuillenAdjunction adj)
    (hfₐ : fibrations Dₐ = projectiveFibrations) (hfᵦ : fibrations Dᵦ = projectiveFibrations)
    (hwₐ : weakEquivalences Dₐ = diagramWeakEquivalences)
    (hwᵦ : weakEquivalences Dᵦ = diagramWeakEquivalences) :
    IsQuillenAdjunction (postcomposeAdjunction (C := C) adj h) := by
  apply isQuillenAdjunction_of_right_test
  · intro P Q f
    rw [hfₐ, hfᵦ]
    exact fun hf x ↦ by
      rw [postcompose_map_component]
      exact IsQuillenAdjunction.map_fibrations adj qa _ (hf x)
  · intro P Q f
    change (fibrations Dᵦ ⊓ weakEquivalences Dᵦ) f →
      (fibrations Dₐ ⊓ weakEquivalences Dₐ) ((postcompose R).map f)
    rw [hfₐ, hfᵦ, hwₐ, hwᵦ,
      ← componentwise_inf, ← componentwise_inf]
    exact fun hf x ↦ by
      rw [postcompose_map_component]
      exact IsQuillenAdjunction.map_trivialFibrations adj qa _ (hf x)

/-- The given enriched Quillen adjunction induces a Quillen adjunction on the
original injective diagram structures. -/
theorem isQuillenAdjunction_postcompose_injective (qa : IsQuillenAdjunction adj)
    (hcₐ : cofibrations Dₐ = injectiveCofibrations) (hcᵦ : cofibrations Dᵦ = injectiveCofibrations)
    (hwₐ : weakEquivalences Dₐ = diagramWeakEquivalences)
    (hwᵦ : weakEquivalences Dᵦ = diagramWeakEquivalences) :
    IsQuillenAdjunction (postcomposeAdjunction (C := C) adj h) where
  map_cofibration := by
    intro X Y f
    rw [hcₐ, hcᵦ]
    exact fun hf x ↦ by
      rw [postcompose_map_component]
      exact qa.map_cofibration _ (hf x)
  map_trivialCofibration := by
    intro X Y f
    change (cofibrations Dₐ ⊓ weakEquivalences Dₐ) f →
      (cofibrations Dᵦ ⊓ weakEquivalences Dᵦ) ((postcompose L).map f)
    rw [hcₐ, hcᵦ, hwₐ, hwᵦ,
      ← componentwise_inf, ← componentwise_inf]
    exact fun hf x ↦ by
      rw [postcompose_map_component]
      exact qa.map_trivialCofibration _ (hf x)

private theorem isCofibrant_obj_of_componentwise
    (S : EnrichedCotensors V A) (hcof : cofibrations Dₐ ≤ injectiveCofibrations)
    (P : Dₐ) [IsCofibrant P] (x : C) : IsCofibrant (P.toEnrichedFunctor.obj x) := by
  let (X : A) : ((eHomFunctor V A).flip.obj X).IsRightAdjoint :=
    (S.cotensorParameterAdjunction X).isRightAdjoint
  let := evaluation_preservesColimitsOfShape (J := Discrete PEmpty.{1}) (V := V) (A := A) x
  let E := evaluation (V := V) (A := A) x
  have hi := IsInitial.isInitialObj E (⊥_ Dₐ) initialIsInitial
  rw [isCofibrant_iff_of_isInitial (E.map (initial.to P)) hi]
  exact (cofibration_iff _).2 (hcof _ ((cofibration_iff _).1 inferInstance) x)

private theorem isFibrant_obj_of_componentwise
    (T : EnrichedTensors V B) (hfib : fibrations Dᵦ ≤ projectiveFibrations)
    (Q : Dᵦ) [IsFibrant Q] (x : C) : IsFibrant (Q.toEnrichedFunctor.obj x) := by
  let E := evaluation (V := V) (A := B) x
  let : E.IsRightAdjoint := (T.freeEvaluationAdjunction x).isRightAdjoint
  have ht := IsTerminal.isTerminalObj E (⊤_ Dᵦ) terminalIsTerminal
  rw [isFibrant_iff_of_isTerminal (E.map (terminal.from Q)) ht]
  exact (fibration_iff _).2 (hfib _ ((fibration_iff _).1 inferInstance) x)

/-- The point-set Quillen equivalence criterion is inherited from the original
adjunction whenever the diagram model structures have pointwise weak equivalences
and their cofibrant and fibrant objects satisfy the respective pointwise conditions. -/
theorem weakEquivalenceCriterion_postcompose_of_components
    (S : EnrichedCotensors V A) (T : EnrichedTensors V B)
    (qa : IsQuillenAdjunction adj) (qd : IsQuillenAdjunction (postcomposeAdjunction (C := C) adj h))
    (he : qa.WeakEquivalenceCriterion)
    (hcₐ : cofibrations Dₐ ≤ injectiveCofibrations) (hfᵦ : fibrations Dᵦ ≤ projectiveFibrations)
    (hwₐ : weakEquivalences Dₐ = diagramWeakEquivalences)
    (hwᵦ : weakEquivalences Dᵦ = diagramWeakEquivalences) :
    qd.WeakEquivalenceCriterion := by
  intro P Q _ _ f
  rw [weakEquivalence_iff, weakEquivalence_iff, hwₐ, hwᵦ]
  apply forall_congr'
  intro x
  let := isCofibrant_obj_of_componentwise S hcₐ P x
  let := isFibrant_obj_of_componentwise T hfᵦ Q x
  rw [postcomposeAdjunction_homEquiv_symm_component]
  exact (weakEquivalence_iff _).symm.trans ((he _ _ _).trans (weakEquivalence_iff _))

end Model

section Combinatorial

variable [ModelCategory V] [ModelCategory A] [ModelCategory B]
  [IsLocallyPresentable.{c} A] [IsLocallyPresentable.{c} B]
  (Tₐ : EnrichedTensors V A) (Sₐ : EnrichedCotensors V A)
  (Tᵦ : EnrichedTensors V B) (Sᵦ : EnrichedCotensors V B)
  (hTₐ : Tₐ.IsModelCompatible) (hTᵦ : Tᵦ.IsModelCompatible)
  (hV : ∀ K : V, IsCofibrant K)
  (Iₐ Jₐ : MorphismProperty A) [IsSmall.{c} Iₐ] [IsSmall.{c} Jₐ]
  (Iᵦ Jᵦ : MorphismProperty B) [IsSmall.{c} Iᵦ] [IsSmall.{c} Jᵦ]

local notation "Eₐ" => EnrichedFunctorCategory V C A
local notation "Eᵦ" => EnrichedFunctorCategory V C B

/-- The source and target diagram structures of a Quillen adjunction, with
their original pointwise weak equivalences. -/
structure PostcompositionQuillenModels (qa : IsQuillenAdjunction adj) where
  source : ModelCategory Eₐ
  target : ModelCategory Eᵦ
  source_weakEquivalences : letI := source; weakEquivalences Eₐ = diagramWeakEquivalences
  target_weakEquivalences : letI := target; weakEquivalences Eᵦ = diagramWeakEquivalences
  isQuillen : letI := source; letI := target;
    IsQuillenAdjunction (postcomposeAdjunction (C := C) adj h)
  isQuillenEquivalence : letI := source; letI := target;
    qa.leftDerived.IsEquivalence → isQuillen.leftDerived.IsEquivalence

include Tₐ Sₐ Tᵦ Sᵦ hTₐ hTᵦ hV in
/-- HTT Proposition A.3.3.6. The original postcomposition adjunction is Quillen
for both original enriched diagram models, and it is a Quillen equivalence
for each when the supplied adjunction is one. -/
theorem exists_postcompositionQuillenModels (qa : IsQuillenAdjunction adj)
    (hIₐ : Iₐ.rlp = trivialFibrations A) (hJₐ : Jₐ.rlp = fibrations A)
    (hIᵦ : Iᵦ.rlp = trivialFibrations B) (hJᵦ : Jᵦ.rlp = fibrations B) :
    ∃ (P M : PostcompositionQuillenModels (C := C) adj h qa),
      (letI := P.source; fibrations Eₐ = projectiveFibrations) ∧
      (letI := P.target; fibrations Eᵦ = projectiveFibrations) ∧
      (letI := M.source; cofibrations Eₐ = injectiveCofibrations) ∧
      (letI := M.target; cofibrations Eᵦ = injectiveCofibrations) := by
  obtain ⟨Pₐ, Mₐ, _, _, _, _, _, hPₐ, hMₐ⟩ :=
    exists_enrichedDiagramModelStructures (C := C) Tₐ Sₐ hV hTₐ Iₐ Jₐ hIₐ hJₐ
  obtain ⟨Pᵦ, Mᵦ, _, _, _, _, _, hPᵦ, hMᵦ⟩ :=
    exists_enrichedDiagramModelStructures (C := C) Tᵦ Sᵦ hV hTᵦ Iᵦ Jᵦ hIᵦ hJᵦ
  have hcPₐ := (enrichedDiagramCofibrationGeneration (C := C)
    Tₐ Sₐ hV hTₐ Pₐ hPₐ.1 Iₐ hIₐ).2.1
  have hfMᵦ := injectiveFibrations_le_projectiveFibrations (C := C) Tᵦ hV hTᵦ
  let P : PostcompositionQuillenModels (C := C) adj h qa := by
    letI := Pₐ
    letI := Pᵦ
    let q := isQuillenAdjunction_postcompose_projective adj h qa
      hPₐ.2.2.1 hPᵦ.2.2.1 hPₐ.2.1 hPᵦ.2.1
    refine ⟨Pₐ, Pᵦ, hPₐ.2.1, hPᵦ.2.1, q, fun e ↦ q.left_isEquivalence_iff_criterion.2 ?_⟩
    exact weakEquivalenceCriterion_postcompose_of_components adj h Sₐ Tᵦ qa q
      (qa.left_isEquivalence_iff_criterion.1 e) (hPₐ.1 ▸ hcPₐ)
      (hPᵦ.2.2.1 ▸ le_rfl) hPₐ.2.1 hPᵦ.2.1
  let M : PostcompositionQuillenModels (C := C) adj h qa := by
    letI := Mₐ
    letI := Mᵦ
    let q := isQuillenAdjunction_postcompose_injective adj h qa hMₐ.1 hMᵦ.1 hMₐ.2.1 hMᵦ.2.1
    refine ⟨Mₐ, Mᵦ, hMₐ.2.1, hMᵦ.2.1, q, fun e ↦ q.left_isEquivalence_iff_criterion.2 ?_⟩
    exact weakEquivalenceCriterion_postcompose_of_components adj h Sₐ Tᵦ qa q
      (qa.left_isEquivalence_iff_criterion.1 e) (hMₐ.1 ▸ le_rfl)
      (hMᵦ.2.2.1 ▸ hfMᵦ) hMₐ.2.1 hMᵦ.2.1
  exact ⟨P, M, hPₐ.2.2.1, hPᵦ.2.2.1, hMₐ.1, hMᵦ.1⟩

end Combinatorial


end

end HigherToposTheory.EnrichedFunctorCategory
