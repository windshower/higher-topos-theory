module

public import HigherToposTheory.Chapter3.EnrichedModel.FullModel
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedHomLimits
public import HigherToposTheory.Chapter1.HomotopyLimitRestriction

/-!
# Original enriched Homs of homotopy limits

HTT Proposition A.3.2.27. The endpoints of each Hom come from the original
cone and move along its given enriched functors.
-/

@[expose] public section

open CategoryTheory Category Limits MonoidalCategory HomotopicalAlgebra MorphismProperty
open HigherToposTheory.EnrichedModel.FilteredEnrichedColimits
  (castHom mapHom mapHom_rfl mapHom_comp)

universe w u

namespace HigherToposTheory.EnrichedModel

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] enrichedCategory

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]
  {J : Type w} [SmallCategory J] (D : J ⥤ Enr (V := V))

private theorem castHom_cancel {B : Enr (V := V)} {a b x y : B} (hx : a = x) (hy : b = y) :
    castHom hx hy ≫ castHom hx.symm hy.symm = 𝟙 (a ⟶[V] b) := by
  subst x y
  simp [castHom]


section WalkingArrow

open WalkingArrow (Obj desc)

variable [HasInitial V]
  [∀ K : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft K)]
  [∀ K : V, PreservesColimit (Functor.empty.{0} V) (tensorRight K)]

/-- The walking-arrow construction is functorial in its original forward Hom. -/
def walkingArrowFunctor : V ⥤ Enr (V := V) where
  obj K := walkingArrow K
  map := walkingArrowMap
  map_id K := by
    apply WalkingArrow.ext K (F := walkingArrowMap (𝟙 K)) (G := 𝟙 (walkingArrow K)) rfl rfl
    exact comp_id _
  map_comp {K L M} f g := by
    apply WalkingArrow.ext K (F := walkingArrowMap (f ≫ g))
      (G := walkingArrowMap f ≫ walkingArrowMap g) rfl rfl
    exact comp_id _


private theorem walkingArrow_lifting_of_hom_lifting {K L : V} (i : K ⟶ L)
    {B C : Enr (V := V)} (p : B ⟶ C)
    (hp : ∀ x y : B, HasLiftingProperty i (p.map x y)) : HasLiftingProperty (walkingArrowMap i) p where
  sq_hasLift {a b} s := by
    let x := a.obj Obj.source
    let y := a.obj Obj.target
    have hx : b.obj Obj.source = p.obj x :=
      (congrArg (fun h : walkingArrow K ⟶ C ↦ h.obj Obj.source) s.w).symm
    have hy : b.obj Obj.target = p.obj y :=
      (congrArg (fun h : walkingArrow K ⟶ C ↦ h.obj Obj.target) s.w).symm
    let top := a.map Obj.source Obj.target
    let bot := mapHom b hx hy
    have hs : CommSq top i (p.map x y) bot := by
      constructor
      have hl := mapHom_comp (rfl : a ≫ p = _) (a := Obj.source) (b := Obj.target)
        rfl rfl rfl rfl (Eq.refl (p.obj x)) (Eq.refl (p.obj y))
      have hr := mapHom_comp (rfl : walkingArrowMap i ≫ b = _) (a := Obj.source) (b := Obj.target)
        rfl rfl hx hy hx hy
      have he := mapHom_congr s.w (x := Obj.source) (y := Obj.target) rfl rfl hx hy
      exact (by simpa only [mapHom_rfl, top, bot, walkingArrowMap, desc] using hl.trans (he.trans hr.symm))
    obtain ⟨m⟩ := ((hp x y).sq_hasLift hs).exists_lift
    let l : walkingArrow L ⟶ B := desc L x y m.l
    refine CommSq.HasLift.mk' { l := l, fac_left := ?_, fac_right := ?_ }
    · apply WalkingArrow.ext K (F := walkingArrowMap i ≫ l) (G := a) rfl rfl
      exact (comp_id _).trans m.fac_left
    · apply WalkingArrow.ext L (F := l ≫ p) (G := b) hx.symm hy.symm
      change (m.l ≫ p.map x y) ≫ castHom hx.symm hy.symm = b.map Obj.source Obj.target
      erw [m.fac_right]
      change (b.map Obj.source Obj.target ≫ castHom hx hy) ≫ _ = _
      erw [assoc, castHom_cancel, comp_id]

private theorem walkingArrowMap_cofibration [ModelCategory V] [ModelCategory (Enr (V := V))]
    {I : Type w} {S T : I → V} {g : ∀ k, S k ⟶ T k}
    (hV : weakSaturation.{w} (ofHoms g) = cofibrations V)
    (hE : weakSaturation.{w} (ofHoms (enrichedGenerator.{w,w,u} S T g)) = cofibrations (Enr (V := V)))
    {K L : V} (i : K ⟶ L) (hi : cofibrations V i) : cofibrations (Enr (V := V)) (walkingArrowMap i) := by
  rw [← trivialFibrations_llp]
  intro C D p hp
  apply walkingArrow_lifting_of_hom_lifting i p
  intro x y
  have hrlp : (ofHoms (enrichedGenerator.{w,w,u} S T g)).rlp p := by
    rw [← rlp_weakSaturation.{w}, hE, cofibrations_rlp]
    exact hp
  have hpHom : (ofHoms g).rlp (p.map x y) := by
    intro X Y j hj
    obtain ⟨t, ht⟩ := (ofHoms_iff g j).mp hj
    have h := lifts_on_hom_of_lifts_walkingArrow p (g t) (hrlp _ ⟨some t⟩) x y
    exact (HasLiftingProperty.iff_of_arrow_iso_left (eqToIso ht.symm) _).1 h
  rw [← rlp_weakSaturation.{w}, hV] at hpHom
  exact hpHom i hi

private theorem walkingArrowMap_weakEquivalence [ModelCategory V]
    [(weakEquivalences V).IsMonoidal] [ModelCategory (Enr (V := V))]
    (hE : weakEquivalences (Enr (V := V)) = enrichedWeakEquivalences V)
    {K L : V} (i : K ⟶ L) (hi : weakEquivalences V i) :
    weakEquivalences (Enr (V := V)) (walkingArrowMap i) := by
  rw [hE]
  apply enrichedWeakEquivalences_of_surjective V (walkingArrowMap i)
  · rintro (_ | _)
    · exact ⟨Obj.source, rfl⟩
    · exact ⟨Obj.target, rfl⟩
  · rintro (_ | _) (_ | _)
    · exact (weakEquivalence_iff _).2 ((weakEquivalences V).id_mem (𝟙_ V))
    · exact (weakEquivalence_iff _).2 hi
    · change WeakEquivalence (initial.to (⊥_ V))
      rw [initialIsInitial.hom_ext (initial.to _) (𝟙 _)]
      infer_instance
    · exact (weakEquivalence_iff _).2 ((weakEquivalences V).id_mem (𝟙_ V))

/-- The compatible Hom maps define the prescribed walking-arrow diagram map. -/
def walkingDiagramMap {F : J ⥤ V} {D : J ⥤ Enr (V := V)}
    {x y : LimitObjects D} (a : F ⟶ limitHomDiagram D x y) : F ⋙ walkingArrowFunctor ⟶ D where
  app j := desc (F.obj j) (x.val j) (y.val j) (a.app j)
  naturality {j k} f := by
    apply WalkingArrow.ext (F.obj j) (x.property f).symm (y.property f).symm
    change (F.map f ≫ a.app k) ≫ castHom (x.property f).symm (y.property f).symm =
      a.app j ≫ (D.map f).map _ _
    erw [a.naturality f]
    change (a.app j ≫ (D.map f).map _ _ ≫ castHom (x.property f) (y.property f)) ≫ _ = _
    erw [assoc, assoc, castHom_cancel, comp_id]

/-- Read the forward Hom maps back using their specified endpoints. -/
def homDiagramMapOfWalking {F : J ⥤ V} {D : J ⥤ Enr (V := V)}
    {x y : LimitObjects D} (a : F ⋙ walkingArrowFunctor ⟶ D)
    (hx : ∀ j, (a.app j).obj Obj.source = x.val j)
    (hy : ∀ j, (a.app j).obj Obj.target = y.val j) : F ⟶ limitHomDiagram D x y where
  app j := mapHom (a.app j) (hx j) (hy j)
  naturality {j k} f := by
    let ex := (congrArg (D.map f).obj (hx j)).trans (x.property f)
    let ey := (congrArg (D.map f).obj (hy j)).trans (y.property f)
    have h := mapHom_comp (a.naturality f) (a := Obj.source) (b := Obj.target)
      rfl rfl (hx k) (hy k) ex ey
    have h' := mapHom_comp (rfl : a.app j ≫ D.map f = _) (hx j) (hy j)
      (x.property f) (y.property f) ex ey
    change F.map f ≫ mapHom (a.app k) (hx k) (hy k) =
      mapHom (a.app j) (hx j) (hy j) ≫ mapHom (D.map f) (x.property f) (y.property f)
    have e := h.trans h'.symm
    erw [mapHom_rfl] at e
    exact e

/-- The actual varying Hom diagram is injectively fibrant whenever the diagram
of enriched categories is. The lift's endpoints are forced by its original
walking-arrow top map. -/
theorem limitHomDiagram_injectivelyFibrant [ModelCategory V]
    [(weakEquivalences V).IsMonoidal] [ModelCategory (Enr (V := V))]
    {I : Type w} {S T : I → V} {g : ∀ k, S k ⟶ T k}
    (hV : weakSaturation.{w} (ofHoms g) = cofibrations V)
    (hcof : weakSaturation.{w} (ofHoms (enrichedGenerator.{w,w,u} S T g)) = cofibrations (Enr (V := V)))
    (hweak : weakEquivalences (Enr (V := V)) = enrichedWeakEquivalences V)
    {D : J ⥤ Enr (V := V)} (hD : IsInjectivelyFibrant D) (x y : LimitObjects D) :
    IsInjectivelyFibrant (limitHomDiagram D x y) := by
  intro F G i hi
  constructor
  intro a b s
  let i' := Functor.whiskerRight i walkingArrowFunctor
  have hi' : (injectiveCofibrations J (Enr (V := V)) ⊓ diagramWeakEquivalences J (Enr (V := V))) i' := by
    exact ⟨fun j ↦ walkingArrowMap_cofibration hV hcof (i.app j) (hi.1 j),
      fun j ↦ walkingArrowMap_weakEquivalence hweak (i.app j) (hi.2 j)⟩
  let a' := walkingDiagramMap a
  let term := Functor.isTerminalConst J (terminalIsTerminal (C := Enr (V := V)))
  let s' : CommSq a' i' (term.from D) (term.from _) := ⟨term.hom_ext _ _⟩
  obtain ⟨m⟩ := ((hD i' hi').sq_hasLift s').exists_lift
  have hx (j : J) : (m.l.app j).obj Obj.source = x.val j :=
    congrArg (fun n : F ⋙ walkingArrowFunctor ⟶ D ↦ (n.app j).obj Obj.source) m.fac_left
  have hy (j : J) : (m.l.app j).obj Obj.target = y.val j :=
    congrArg (fun n : F ⋙ walkingArrowFunctor ⟶ D ↦ (n.app j).obj Obj.target) m.fac_left
  refine CommSq.HasLift.mk' {
    l := homDiagramMapOfWalking m.l hx hy
    fac_left := ?_
    fac_right := (Functor.isTerminalConst J terminalIsTerminal).hom_ext _ _ }
  ext j
  have hj := congrArg (fun n : F ⋙ walkingArrowFunctor ⟶ D ↦ n.app j) m.fac_left
  change i.app j ≫ mapHom (m.l.app j) (hx j) (hy j) = a.app j
  have h := (mapHom_comp hj (a := Obj.source) (b := Obj.target) rfl rfl (hx j) (hy j) rfl rfl).trans
    (mapHom_rfl _ _ _)
  erw [mapHom_rfl] at h
  exact h

end WalkingArrow

section HomotopyLimit

variable {D' : J ⥤ Enr (V := V)}

/-- The compatible objects obtained by applying the actual diagram transformation. -/
def imageLimitObject (α : D ⟶ D') (x : LimitObjects D) : LimitObjects D' where
  val j := (α.app j).obj (x.val j)
  property {_j k} f :=
    (congrArg (fun g : D.obj _ ⟶ D'.obj k ↦ g.obj (x.val _)) (α.naturality f)).symm.trans
      (congrArg (α.app k).obj (x.property f))

/-- The original Hom maps induced by a transformation of the enriched diagram. -/
def imageLimitHom (α : D ⟶ D') (x y : LimitObjects D) :
    limitHomDiagram D x y ⟶
      limitHomDiagram D' (imageLimitObject D α x) (imageLimitObject D α y) where
  app j := (α.app j).map (x.val j) (y.val j)
  naturality {j k} f := by
    let ex := (imageLimitObject D α x).property f
    let ey := (imageLimitObject D α y).property f
    have h := mapHom_comp (α.naturality f) (x.property f) (y.property f) rfl rfl ex ey
    have h' := mapHom_comp (rfl : α.app j ≫ D'.map f = _) rfl rfl ex ey ex ey
    change mapHom (D.map f) (x.property f) (y.property f) ≫ (α.app k).map (x.val k) (y.val k) =
      (α.app j).map (x.val j) (y.val j) ≫ mapHom (D'.map f) ex ey
    simpa only [mapHom_rfl] using h.trans h'.symm

variable [HasInitial V] [HasLimitsOfShape J V]
  [∀ K : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft K)]
  [∀ K : V, PreservesColimit (Functor.empty.{0} V) (tensorRight K)]
  [ModelCategory V] [(weakEquivalences V).IsMonoidal] [ModelCategory (Enr (V := V))]

/-- HTT Proposition A.3.2.27. Every literal Hom cone of a supplied homotopy
limit cone in the original enriched model is a homotopy limit in the base.
The two model-class equalities are supplied by `exists_enrichedModelCategory`. -/
theorem originalHomCone_isHomotopyLimit
    {I : Type w} {S T : I → V} {g : ∀ k, S k ⟶ T k}
    (hV : weakSaturation.{w} (ofHoms g) = cofibrations V)
    (hcof : weakSaturation.{w} (ofHoms (enrichedGenerator.{w,w,u} S T g)) = cofibrations (Enr (V := V)))
    (hweak : weakEquivalences (Enr (V := V)) = enrichedWeakEquivalences V)
    {D : J ⥤ Enr (V := V)} (c : Cone D) (x y : c.pt) :
    letI := hasLimitsOfShape_enrichedCat (J := J) (V := V)
    IsHomotopyLimit c → IsHomotopyLimit (originalHomCone c x y) := by
  let := hasLimitsOfShape_enrichedCat (J := J) (V := V)
  intro hc
  obtain ⟨R, hR⟩ := hc
  let a := imageLimitHom D R.hom (coneObject c x) (coneObject c y)
  let c' := (Cone.postcompose R.hom).obj c
  let RH : InjectiveFibrantReplacement (limitHomDiagram D (coneObject c x) (coneObject c y)) :=
    { diagram := limitHomDiagram R.diagram (coneObject c' x) (coneObject c' y)
      hom := a
      weakEquivalence := fun j ↦ by
        have h := R.weakEquivalence j
        rw [hweak] at h
        exact (weakEquivalence_iff _).1 (h.1 (coneObject c x |>.val j) (coneObject c y |>.val j))
      fibrant := limitHomDiagram_injectivelyFibrant hV hcof hweak R.fibrant
        (coneObject c' x) (coneObject c' y) }
  refine ⟨RH, ?_⟩
  let i := (limit.isLimit R.diagram).conePointUniqueUpToIso (limitEnrichedIsLimit R.diagram)
  have hm : R.comparison c ≫ i.hom = limitEnrichedLift R.diagram c' := by
    apply (limitEnrichedIsLimit R.diagram).hom_ext
    intro j
    rw [assoc, IsLimit.conePointUniqueUpToIso_hom_comp]
    exact (limit.lift_π c' j).trans ((limitEnrichedIsLimit R.diagram).fac c' j).symm
  let : WeakEquivalence (R.comparison c) := hR
  have hh : weakEquivalences (Enr (V := V)) (limitEnrichedLift R.diagram c') := by
    rw [← hm]
    exact mem_weakEquivalences _
  rw [hweak] at hh
  change WeakEquivalence ((limitEnrichedLift R.diagram c').map x y)
  exact hh.1 x y

end HomotopyLimit

section OriginalModel

variable [ModelCategory V] [HasLimitsOfSize.{w, w} V] [IsLocallyPresentable.{w} V]
  [∀ K : V, PreservesColimitsOfSize.{w, w} (tensorLeft K)]
  [∀ K : V, PreservesColimitsOfSize.{w, w} (tensorRight K)]
  [(weakEquivalences V).IsStableUnderFilteredColimits.{w, w}]

/-- The model of A.3.2.4 supplies the original model-class equalities in
A.3.2.27 under the hypotheses on the excellent enriching model category. -/
theorem exists_enrichedModelCategory_with_homotopyLimitHoms
    {I : Type w} {S T : I → V} (g : ∀ k, S k ⟶ T k)
    (F : MorphismProperty V) [IsSmall.{w} F]
    (hV : weakSaturation.{w} (ofHoms g) = cofibrations V)
    (hF : F.rlp = fibrations V)
    (hcofibrant : ∀ K : V, IsCofibrant K)
    (hpush : ∀ P Q : Arrow V, Cofibration P.hom → Cofibration Q.hom → Cofibration (P □ Q).hom)
    (hleft : ∀ P Q : Arrow V, Cofibration P.hom → Cofibration Q.hom →
      WeakEquivalence P.hom → WeakEquivalence (P □ Q).hom)
    (hright : ∀ P Q : Arrow V, Cofibration P.hom → Cofibration Q.hom →
      WeakEquivalence Q.hom → WeakEquivalence (P □ Q).hom) :
    letI := weakEquivalences_isMonoidal_of_pushoutProduct hcofibrant hleft hright
    ∃ M : ModelCategory (Enr (V := V)), letI := M
      cofibrations (Enr (V := V)) = weakSaturation.{w} (sourceCofibrationGenerators g) ∧
      weakEquivalences (Enr (V := V)) = enrichedWeakEquivalences V ∧
      ∀ {K : Type w} [SmallCategory K] {D : K ⥤ Enr (V := V)} (c : Cone D) (x y : c.pt),
        letI := hasLimitsOfShape_enrichedCat (J := K) (V := V)
        IsHomotopyLimit c → IsHomotopyLimit (originalHomCone c x y) := by
  let := weakEquivalences_isMonoidal_of_pushoutProduct hcofibrant hleft hright
  obtain ⟨_, _, M, _, hcof, hweak, _⟩ := exists_enrichedModelCategory g F hV hF
    hcofibrant hpush hleft hright
  let := M
  exact ⟨M, hcof, hweak, fun c x y ↦ originalHomCone_isHomotopyLimit hV hcof.symm hweak c x y⟩

end OriginalModel

end

end HigherToposTheory.EnrichedModel
