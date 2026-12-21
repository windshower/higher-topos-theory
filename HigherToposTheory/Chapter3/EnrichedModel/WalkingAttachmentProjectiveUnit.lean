module

public import HigherToposTheory.Chapter3.EnrichedModel.WalkingAttachmentPushout
public import HigherToposTheory.Chapter3.EnrichedModel.WalkingModuleEnrichedFunctor
public import HigherToposTheory.Chapter3.EnrichedModel.WalkingStageWeakEquivalence
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedColimitUniversal
public import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomotopicalAlgebra MorphismProperty
open HigherToposTheory.EnrichedModel.RelativeWordStages
open HigherToposTheory.EnrichedModel.EnrichedReflexiveCoequalizers
open HigherToposTheory.EnrichedModel.FilteredEnrichedColimits (mapHom mapHom_comp mapHom_rfl)

namespace HigherToposTheory.EnrichedModel.WalkingRightModule

universe w u

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]
  {X : Type w} {E : EnrichedCategory V X}

set_option backward.isDefEq.respectTransparency false

/-- The free module is left adjoint to evaluation at its generating object. -/
def freeAdjunction (b : X) : free E b ⊣ ev b :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ =>
        { toFun := fun f => freeIn b _ ≫ f.app b
          invFun := extend
          left_inv := extend_freeIn
          right_inv := freeIn_extend }
      homEquiv_naturality_left_symm := by
        intro K L M f g
        apply Hom.ext
        funext y
        change ((f ≫ g) ▷ E.Hom b y) ≫ M.act b y =
          (f ▷ E.Hom b y) ≫ (g ▷ E.Hom b y) ≫ M.act b y
        rw [comp_whiskerRight_assoc]
      homEquiv_naturality_right := by
        intros
        exact (Category.assoc _ _ _).symm }

/-- Projective cofibrations are the maps lifting against all pointwise trivial fibrations. -/
abbrev projectiveCofibrations [CategoryWithFibrations V] [CategoryWithWeakEquivalences V] :
    MorphismProperty (WalkingRightModule E) :=
  (show MorphismProperty (WalkingRightModule E) from
    fun _ _ p => ∀ y, trivialFibrations V (p.app y)).llp

theorem free_map_projectiveCofibration [ModelCategory V] {K L : V} (f : K ⟶ L)
    (hf : Cofibration f) (b : X) : projectiveCofibrations ((free E b).map f) := by
  intro M N p hp
  apply ((freeAdjunction b).hasLiftingProperty_iff f p).mpr
  exact (trivialFibrations_llp V ▸ (cofibration_iff f).mp hf) _ (hp b)

/-- The enriched Yoneda bijection, evaluated at the actual enriched identity. -/
def representableHomEquiv (x : X) (M : WalkingRightModule E) :
    (representable E x ⟶ M) ≃ (𝟙_ V ⟶ M.obj x) where
  toFun f := E.id x ≫ f.app x
  invFun t :=
    { app := fun y => (λ_ (E.Hom x y)).inv ≫ (t ▷ E.Hom x y) ≫ M.act x y
      comm := fun y z => by
        change (((λ_ (E.Hom x y)).inv ≫ (t ▷ E.Hom x y) ≫ M.act x y) ▷ E.Hom y z) ≫ M.act y z =
          E.comp x y z ≫ (λ_ (E.Hom x z)).inv ≫ (t ▷ E.Hom x z) ≫ M.act x z
        rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc, ← M.assoc,
          associator_naturality_left_assoc, ← whisker_exchange_assoc,
          ← leftUnitor_tensor_inv_assoc, ← leftUnitor_inv_naturality_assoc] }
  left_inv f := by
    apply Hom.ext
    funext y
    change (λ_ (E.Hom x y)).inv ≫ ((E.id x ≫ f.app x) ▷ E.Hom x y) ≫
      M.act x y = f.app y
    rw [comp_whiskerRight_assoc, f.comm]
    exact (reassoc_of% (E.id_comp x y)) (f.app y)
  right_inv t := by
    change E.id x ≫ (λ_ (E.Hom x x)).inv ≫ (t ▷ E.Hom x x) ≫ M.act x x = t
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, M.unit,
      rightUnitor_naturality, unitors_inv_equal, Iso.inv_hom_id_assoc]

variable {Y : Type w} {D : EnrichedCategory V Y} {k : X → Y}

set_option backward.isDefEq.respectTransparency false in
/-- The actual hom maps are the universal arrow from the old representable to
restriction along the enriched functor. This identifies the unit on representables. -/
def representableUnitHomEquiv (F : Over E D k) (x : X) (M : WalkingRightModule D) :
    (representable D (k x) ⟶ M) ≃ (representable E x ⟶ (restrict F).obj M) :=
  (representableHomEquiv (k x) M).trans
    (representableHomEquiv x ((restrict F).obj M)).symm

theorem representableUnitHomEquiv_apply (F : Over E D k) (x : X)
    (M : WalkingRightModule D) (f : representable D (k x) ⟶ M) :
    representableUnitHomEquiv F x M f = oldMap F x ≫ (restrict F).map f := by
  apply (representableHomEquiv x ((restrict F).obj M)).injective
  change (representableHomEquiv x ((restrict F).obj M))
      ((representableHomEquiv x ((restrict F).obj M)).symm
        (representableHomEquiv (k x) M f)) = _
  rw [Equiv.apply_symm_apply]
  change D.id (k x) ≫ f.app (k x) = E.id x ≫ F.map x x ≫ f.app (k x)
  exact ((reassoc_of% (F.id x)) (f.app (k x))).symm

section EnrichedYoneda

open MonoidalClosed

variable [MonoidalClosed V]

/-- Passage from a transformation out of the enriched representable to its action map. -/
def representableDiagramHomEquivAction (x : X) (M : EnrichedFunctorCategory V X V) :
    (enrichedDiagram (representable E x) ⟶ M) ≃ (representable E x ⟶ ofEnrichedDiagram M) where
  toFun f :=
    { app := EnrichedFunctorCategory.component f
      comm := fun y z => by
        have h := (enrichedNaturality_iff _ _ _ y z).mp
          (EnrichedFunctorCategory.component_naturality f y z)
        change (_ ▷ _) ≫ _ = uncurry (curry (E.comp x y z)) ≫ _ at h
        rw [uncurry_curry] at h
        exact h }
  invFun f := EnrichedFunctorCategory.homOfOrdinaryComponents f.app (by
    intro y z
    apply (enrichedNaturality_iff _ _ _ y z).mpr
    change (_ ▷ _) ≫ _ = uncurry (curry (E.comp x y z)) ≫ _
    rw [uncurry_curry]
    exact f.comm y z)
  left_inv f := EnrichedFunctorCategory.ordinaryComponent_ext (fun y =>
    EnrichedFunctorCategory.component_homOfOrdinaryComponents _ _ y)
  right_inv f := Hom.ext (funext fun y => by
    simp only [EnrichedFunctorCategory.component_homOfOrdinaryComponents])

/-- Enriched Yoneda is evaluation at the original identity hom. -/
def enrichedRepresentableHomEquiv (x : X) (M : EnrichedFunctorCategory V X V) :
    (enrichedDiagram (representable E x) ⟶ M) ≃ (𝟙_ V ⟶ M.toEnrichedFunctor.obj x) :=
  (representableDiagramHomEquivAction x M).trans (representableHomEquiv x (ofEnrichedDiagram M))

@[simp] theorem enrichedRepresentableHomEquiv_apply (x : X)
    (M : EnrichedFunctorCategory V X V) (f : enrichedDiagram (representable E x) ⟶ M) :
    enrichedRepresentableHomEquiv x M f = E.id x ≫ EnrichedFunctorCategory.component f x :=
  rfl

/-- The canonical representable extension is left adjoint to actual restriction at this
object, through precomposition with the original enriched unit. -/
def enrichedRepresentableUnitHomEquiv (F : Over E D k) (x : X)
    (M : EnrichedFunctorCategory V Y V) :
    (enrichedDiagram (representable D (k x)) ⟶ M) ≃
      (enrichedDiagram (representable E x) ⟶ (restrictEnrichedDiagram F).obj M) :=
  (enrichedRepresentableHomEquiv (k x) M).trans
    (enrichedRepresentableHomEquiv x ((restrictEnrichedDiagram F).obj M)).symm

theorem enrichedRepresentableUnitHomEquiv_apply (F : Over E D k) (x : X)
    (M : EnrichedFunctorCategory V Y V) (m : enrichedDiagram (representable D (k x)) ⟶ M) :
    enrichedRepresentableUnitHomEquiv F x M m =
      enrichedRepresentableUnit F x ≫ (restrictEnrichedDiagram F).map m := by
  apply (enrichedRepresentableHomEquiv x ((restrictEnrichedDiagram F).obj M)).injective
  change enrichedRepresentableHomEquiv x ((restrictEnrichedDiagram F).obj M)
      ((enrichedRepresentableHomEquiv x ((restrictEnrichedDiagram F).obj M)).symm
        (enrichedRepresentableHomEquiv (k x) M m)) = _
  rw [Equiv.apply_symm_apply]
  simp only [enrichedRepresentableHomEquiv_apply, EnrichedFunctorCategory.component_comp,
    enrichedRepresentableUnit_component, restrictEnrichedDiagram_component]
  rw [← Category.assoc, F.id]

end EnrichedYoneda

noncomputable section

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]
  {X : Type w} {E : EnrichedCategory V X}
  {a b : X} {S T : V} (i : S ⟶ T) (h : S ⟶ E.Hom a b)
  [HasColimitsOfSize.{w,w} V]
  [∀ K : V, PreservesColimitsOfSize.{w,w} (tensorRight K)]

local instance (K : V) : PreservesColimitsOfSize.{0,0} (tensorRight K) :=
  preservesSmallestColimits_of_preservesColimits (tensorRight K)

/-- As a morphism of modules, the next boundary is freely generated by the pushout-product
of the preceding boundary at the source of the new letter and the attaching cofibration. -/
private def nextBoundaryFreeIso (s : Stage (letters i h)) :
    Arrow.mk s.next.boundary ≅
      Arrow.mk ((free E b).map (evalBoundary i h s a □ Arrow.mk i).hom) := by
  let p := IsPushout.of_hasPushout ((letters i h).inclusion.app s.B)
    ((letters i h).restricted.map s.boundary)
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor V) (evalBoundary i h s a).hom i
  let q := (free E b).map_isPushout sq.isPushout.flip
  let e := p.isoIsPushout _ _ q
  have hp : s.prefixFace ≫ e.hom = (free E b).map sq.inr :=
    IsPushout.inl_isoIsPushout_hom _ _ p q
  have hl : s.lastFace ≫ e.hom = (free E b).map sq.inl :=
    IsPushout.inr_isoIsPushout_hom _ _ p q
  refine Arrow.isoMk e (Iso.refl _) ?_
  apply p.hom_ext
  · erw [reassoc_of% hp]
    change (free E b).map sq.inr ≫ (free E b).map sq.ι =
      s.prefixFace ≫ s.nextBoundary ≫ 𝟙 _
    erw [← Functor.map_comp, sq.inr_ι, Category.comp_id, s.prefixFace_nextBoundary]
    rfl
  · erw [reassoc_of% hl]
    change (free E b).map sq.inl ≫ (free E b).map sq.ι =
      s.lastFace ≫ s.nextBoundary ≫ 𝟙 _
    erw [← Functor.map_comp, sq.inl_ι, Category.comp_id, s.lastFace_nextBoundary]
    rfl

variable [ModelCategory V] [∀ K : V, PreservesColimitsOfSize.{w,w} (tensorLeft K)]
  (allCofibrant : ∀ K : V, IsCofibrant K)
  (productCof : ∀ (P Q : Arrow V), Cofibration P.hom → Cofibration Q.hom →
    Cofibration (P □ Q).hom) [Cofibration i]

include allCofibrant productCof in
private theorem rowOld_projective (x : X) :
    projectiveCofibrations (rowOld i h x) := by
  let W : MorphismProperty (WalkingRightModule E) := projectiveCofibrations
  let : W.IsStableUnderTransfiniteComposition.{0} := inferInstance
  let F := diagram (L := letters i h) (representable E x)
  let tc : W.TransfiniteCompositionOfShape ℕ (rowOld i h x) :=
    { F := F
      isoBot := Iso.refl _
      incl := (colimit.cocone F).ι
      isColimit := colimit.isColimit F
      fac := Category.id_comp (rowOld i h x)
      map_mem := by
        intro n _
        change W (F.map (homOfLE (Nat.le_succ n)))
        rw [Functor.ofSequence_map_homOfLE_succ]
        apply W.of_isPushout (homStage i h x (n + 1)).square.flip
        let s := homStage i h x n
        apply (W.arrow_mk_iso_iff (nextBoundaryFreeIso i h s)).mpr
        exact free_map_projectiveCofibration _ (productCof _ _
          (evalBoundary_cofibration i h allCofibrant productCof x a n)
          (show Cofibration i from inferInstance)) b }
  exact W.transfiniteCompositionsOfShape_le ℕ _ tc.mem

section Attachment

attribute [local instance] enrichedCategory

variable {C D B : EnrichedCat.{w,u,w} V}

omit [HasColimitsOfSize.{w,w} V] [∀ K : V, PreservesColimitsOfSize.{w,w} (tensorRight K)]
  [ModelCategory V] [∀ K : V, PreservesColimitsOfSize.{w,w} (tensorLeft K)] in
/-- An isomorphism of enriched categories is an isomorphism on the original hom objects. -/
private theorem isIso_enrichedIso_map (e : D ≅ B) (x y : D) :
    IsIso (e.hom.map x y) := by
  let eq (z : D) : e.inv.obj (e.hom.obj z) = z :=
    congrArg (fun f : D ⟶ D => f.obj z) e.hom_inv_id
  refine ⟨mapHom e.inv (eq x) (eq y), ?_, ?_⟩
  · have comp := mapHom_comp e.hom_inv_id (a := x) (b := y) rfl rfl (eq x) (eq y) rfl rfl
    rwa [mapHom_rfl, mapHom_rfl] at comp
  · have comp := mapHom_comp e.inv_hom_id (eq x) (eq y) rfl rfl rfl rfl
    rwa [mapHom_rfl, mapHom_rfl] at comp

/-- Pointwise inversion of a module map respects the actual old action. -/
private def isoOfInvertibleComponents {M N : WalkingRightModule E} (f : M ⟶ N)
    (hf : ∀ y, IsIso (f.app y)) : M ≅ N where
  hom := f
  inv :=
    { app := fun y => inv (f.app y)
      comm := fun y z => by
        have : IsIso (f.app y ▷ E.Hom y z) := (tensorRight (E.Hom y z)).map_isIso _
        apply (cancel_epi (f.app y ▷ E.Hom y z)).mp
        rw [← comp_whiskerRight_assoc, IsIso.hom_inv_id, id_whiskerRight,
          Category.id_comp, f.comm_assoc, IsIso.hom_inv_id, Category.comp_id] }
  hom_inv_id := by
    apply Hom.ext
    funext y
    exact IsIso.hom_inv_id (f.app y)
  inv_hom_id := by
    apply Hom.ext
    funext y
    exact IsIso.inv_hom_id (f.app y)

private def rowRestrictionIso (p : walkingArrow S ⟶ C) (x : C) :
    row i (attaching p) x ≅
      (restrict (toOver (attachmentOld i p))).obj
        (representable (enrichment i (attaching p)) x) :=
  isoOfInvertibleComponents
    { app := fun _ => 𝟙 _
      comm := fun y z => by
        change (𝟙 _ ▷ _) ≫ (_ ◁ _ ≫ _) = _ ≫ 𝟙 _
        rw [id_whiskerRight, Category.id_comp, Category.comp_id]
        exact comp_old_right i (attaching p) x y z }
    (fun _ => inferInstance)

private def restrictRepresentableIso (f : C ⟶ D) (e : D ≅ B) (x : C) :
    (restrict (toOver f)).obj (representable (inferInstance : EnrichedCategory V D) (f.obj x)) ≅
      (restrict (toOver (f ≫ e.hom))).obj
        (representable (inferInstance : EnrichedCategory V B) ((f ≫ e.hom).obj x)) :=
  isoOfInvertibleComponents
    { app := fun y => e.hom.map (f.obj x) (f.obj y)
      comm := fun y z => by
        dsimp only [restrict, restrictObj, representable]
        simp only [Category.assoc]
        change (e.hom.map (f.obj x) (f.obj y) ▷ _) ≫
            _ ◁ (f.map y z ≫ e.hom.map (f.obj y) (f.obj z)) ≫ _ =
          _ ◁ f.map y z ≫ _ ≫ e.hom.map (f.obj x) (f.obj z)
        erw [e.hom.map_comp, tensorHom_def, whiskerLeft_comp, Category.assoc,
          Category.assoc, ← whisker_exchange_assoc]
        rfl }
    (fun y => isIso_enrichedIso_map e (f.obj x) (f.obj y))

variable (p : walkingArrow S ⟶ C) {f : C ⟶ D} {g : walkingArrow T ⟶ D}

include allCofibrant productCof in
/-- HTT A.3.3.10. For the given enriched pushout square the actual unit on the
representable at `x` is a projective cofibration. The unit is `oldMap`, whose
universal property is `representableUnitHomEquiv_apply`. -/
theorem projectiveCofibration_walkingAttachmentUnit
    (sq : IsPushout (walkingArrowMap i) p g f) (x : C) :
    projectiveCofibrations (oldMap (toOver f) x) := by
  let e := (attachment_isPushout i p).isoIsPushout _ _ sq
  have he : attachmentOld i p ≫ e.hom = f :=
    IsPushout.inr_isoIsPushout_hom _ _ (attachment_isPushout i p) sq
  have ht : projectiveCofibrations (oldMap (toOver (attachmentOld i p ≫ e.hom)) x) := by
    apply (projectiveCofibrations.arrow_mk_iso_iff
      (f := rowOld i (attaching p) x)
      (g := oldMap (toOver (attachmentOld i p ≫ e.hom)) x) ?_).mp
    · exact rowOld_projective i (attaching p) allCofibrant productCof x
    · refine Arrow.isoMk (Iso.refl _) (rowRestrictionIso i p x ≪≫
        restrictRepresentableIso (attachmentOld i p) e x) ?_
      apply Hom.ext
      funext y
      change 𝟙 _ ≫ (oldHom i (attaching p) x y ≫ e.hom.map x y) =
        oldHom i (attaching p) x y ≫ 𝟙 _ ≫ e.hom.map x y
      rw [Category.id_comp, Category.id_comp]
  exact he ▸ ht

section EnrichedUnit

open MonoidalClosed

variable [MonoidalClosed V]

omit [HasColimitsOfSize.{w,w} V] [∀ K : V, PreservesColimitsOfSize.{w,w} (tensorRight K)]
  [∀ K : V, PreservesColimitsOfSize.{w,w} (tensorLeft K)] in
private theorem moduleProjective_implies_enrichedProjective
    {U W : EnrichedFunctorCategory V X V} (f : U ⟶ W)
    (hf : projectiveCofibrations ((diagramToModule (E := E)).map f)) :
    EnrichedFunctorCategory.projectiveCofibrations f := by
  let F := diagramToModule (E := E)
  intro M N p hp
  have hl : HasLiftingProperty (F.map f) (F.map p) :=
    hf (F.map p) (fun y => ⟨hp.1 y, hp.2 y⟩)
  constructor
  intro a b s
  obtain ⟨l⟩ := (hl.sq_hasLift (F.map_commSq s)).exists_lift
  refine CommSq.HasLift.mk' ⟨F.preimage l.l, ?_, ?_⟩
  · apply F.map_injective
    rw [Functor.map_comp, Functor.map_preimage]
    exact l.fac_left
  · apply F.map_injective
    rw [Functor.map_comp, Functor.map_preimage]
    exact l.fac_right

private def enrichedUnitArrowIso (f : C ⟶ D) (x : C) :
    Arrow.mk (oldMap (toOver f) x) ≅
      Arrow.mk (diagramToModule.map (enrichedRepresentableUnit (toOver f) x)) := by
  let F := toOver f
  let M := representable (inferInstance : EnrichedCategory V C) x
  let N := representable (inferInstance : EnrichedCategory V D) (f.obj x)
  let e : M ≅ ofEnrichedDiagram (enrichedDiagram M) :=
    isoOfInvertibleComponents
      { app := fun y => 𝟙 _
        comm := fun y z => by
          change (𝟙 _ ▷ _) ≫ uncurry (curry (M.act y z)) = M.act y z ≫ 𝟙 _
          rw [id_whiskerRight, Category.id_comp, Category.comp_id, uncurry_curry] }
      (fun _ => inferInstance)
  let e' : (restrict F).obj N ≅ ofEnrichedDiagram ((restrictEnrichedDiagram F).obj
      (enrichedDiagram N)) :=
    isoOfInvertibleComponents
      { app := fun y => 𝟙 _
        comm := fun y z => by
          change (𝟙 _ ▷ _) ≫ (ofEnrichedDiagram ((restrictEnrichedDiagram F).obj
            (enrichedDiagram N))).act y z = ((restrict F).obj N).act y z ≫ 𝟙 _
          rw [id_whiskerRight, Category.id_comp, Category.comp_id,
            ofEnrichedDiagram_restrict_act]
          change _ ◁ F.map y z ≫ uncurry (curry (N.act (f.obj y) (f.obj z))) =
            _ ◁ F.map y z ≫ N.act (f.obj y) (f.obj z)
          rw [uncurry_curry] }
      (fun _ => inferInstance)
  refine Arrow.isoMk e e' ?_
  apply Hom.ext
  funext y
  change 𝟙 _ ≫ EnrichedFunctorCategory.component (enrichedRepresentableUnit F x) y =
    F.map x y ≫ 𝟙 _
  rw [enrichedRepresentableUnit_component, Category.id_comp, Category.comp_id]

include allCofibrant productCof in
/-- HTT A.3.3.10 in the category of enriched diagrams, with the original
representable and precomposition. -/
theorem enrichedProjectiveCofibration_walkingAttachmentUnit
    (sq : IsPushout (walkingArrowMap i) p g f) (x : C) :
    EnrichedFunctorCategory.projectiveCofibrations (enrichedRepresentableUnit (toOver f) x) := by
  apply moduleProjective_implies_enrichedProjective
  exact (projectiveCofibrations.arrow_mk_iso_iff (enrichedUnitArrowIso f x)).mp
    (projectiveCofibration_walkingAttachmentUnit i allCofibrant productCof p sq x)

include allCofibrant productCof in
/-- For any chosen enriched left Kan extension adjunction, its literal unit at the
representable has the same projective cofibration property. -/
theorem enrichedProjectiveCofibration_walkingAttachmentAdjunctionUnit
    (sq : IsPushout (walkingArrowMap i) p g f)
    {L : EnrichedFunctorCategory V C V ⥤ EnrichedFunctorCategory V D V}
    (adj : L ⊣ restrictEnrichedDiagram (toOver f)) (x : C) :
    EnrichedFunctorCategory.projectiveCofibrations
      (adj.unit.app (enrichedDiagram (representable inferInstance x))) := by
  let F := toOver f
  let G := restrictEnrichedDiagram F
  let R := enrichedDiagram (representable (inferInstance : EnrichedCategory V C) x)
  let R' := enrichedDiagram (representable (inferInstance : EnrichedCategory V D) (f.obj x))
  let u := enrichedRepresentableUnit F x
  let η := adj.unit.app R
  let a : L.obj R ⟶ R' := (adj.homEquiv R R').symm u
  let b : R' ⟶ L.obj R := (enrichedRepresentableUnitHomEquiv F x (L.obj R)).symm η
  have ha : η ≫ G.map a = u := by
    exact (adj.homEquiv_unit R R' a).symm.trans (Equiv.apply_symm_apply _ _)
  have hb : u ≫ G.map b = η := by
    change enrichedRepresentableUnit F x ≫ _ = _
    rw [← enrichedRepresentableUnitHomEquiv_apply]
    exact Equiv.apply_symm_apply _ _
  let e : L.obj R ≅ R' :=
    { hom := a
      inv := b
      hom_inv_id := (adj.homEquiv R _).injective (by
        rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
        change η ≫ G.map (a ≫ b) = η ≫ G.map (𝟙 _)
        rw [G.map_comp, ← Category.assoc, ha, hb, G.map_id]
        exact (Category.comp_id η).symm)
      inv_hom_id := (enrichedRepresentableUnitHomEquiv F x R').injective (by
        rw [enrichedRepresentableUnitHomEquiv_apply, enrichedRepresentableUnitHomEquiv_apply]
        change u ≫ G.map (b ≫ a) = u ≫ G.map (𝟙 _)
        rw [G.map_comp, ← Category.assoc, hb, ha, G.map_id, Category.comp_id]) }
  let eu : Arrow.mk η ≅ Arrow.mk u :=
    Arrow.isoMk (Iso.refl _) (G.mapIso e) (by exact (Category.id_comp u).trans ha.symm)
  have : (EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C) (A := V)).RespectsIso := by
    unfold EnrichedFunctorCategory.projectiveCofibrations
    infer_instance
  exact (EnrichedFunctorCategory.projectiveCofibrations.arrow_mk_iso_iff eu).mpr
    (enrichedProjectiveCofibration_walkingAttachmentUnit i allCofibrant productCof p sq x)

end EnrichedUnit

end Attachment

end

end HigherToposTheory.EnrichedModel.WalkingRightModule
