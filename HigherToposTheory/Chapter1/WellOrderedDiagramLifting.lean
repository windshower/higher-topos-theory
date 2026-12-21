module

public import HigherToposTheory.Chapter1.DiagramModelMorphismClasses
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj
import Mathlib.AlgebraicTopology.ModelCategory.Opposite
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
import Mathlib.Order.Zorn

/-!
# Latching and matching maps for well-ordered direct categories

[HTT Corollary A.2.9.24](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=863).
The relative maps use the incoming slice with the identity object deleted.
This remembers each incoming arrow, including distinct arrows from the same object.
-/

@[expose] public section

open CategoryTheory Limits Opposite HomotopicalAlgebra

universe w u v

namespace HigherToposTheory.WellOrderedDiagram

noncomputable section

variable {J : Type w} [SmallCategory J] {A : Type u} [Category.{v} A]

/-- Morphisms respect the order and all endomorphisms are identities. -/
structure HasForwardArrows (J : Type w) [SmallCategory J] [LE J] : Prop where
  le_of_hom {a b : J} (f : a ⟶ b) : a ≤ b
  endomorphism_eq_id {a : J} (f : a ⟶ a) : f = 𝟙 a

variable (j : J)

/-- The full subcategory of the slice consisting of the proper incoming arrows. -/
abbrev properIncoming : ObjectProperty (Over j) := fun a ↦ a.left ≠ j

/-- The original source projection of the proper incoming slice. -/
abbrev incomingSource : (properIncoming j).FullSubcategory ⥤ J :=
  (properIncoming j).ι ⋙ Over.forget j

/-- Each object of the incoming slice retains its original arrow to `j`. -/
abbrev incomingArrow (a : (properIncoming j).FullSubcategory) :
    (incomingSource j).obj a ⟶ j := a.obj.hom

@[reassoc (attr := simp)]
theorem incomingSource_map_arrow {a b : (properIncoming j).FullSubcategory} (f : a ⟶ b) :
    (incomingSource j).map f ≫ incomingArrow j b = incomingArrow j a :=
  Over.w f.hom

section Latching

variable [HasColimitsOfSize.{w, w} A] (F : J ⥤ A)

/-- The original diagram of the sources of the proper incoming arrows. -/
abbrev latchingDiagram : (properIncoming j).FullSubcategory ⥤ A := incomingSource j ⋙ F

/-- The latching object, indexed by the proper arrows and their factorizations. -/
abbrev latchingObject : A := colimit (latchingDiagram j F)

/-- The original latching cocone map. -/
def latchingMap : latchingObject j F ⟶ F.obj j :=
  colimit.desc (latchingDiagram j F) {
    pt := F.obj j
    ι := {
      app a := F.map (incomingArrow j a)
      naturality a b f := by
        change F.map ((incomingSource j).map f) ≫ F.map (incomingArrow j b) = _
        rw [← F.map_comp, incomingSource_map_arrow]
        simp } }

@[reassoc (attr := simp)]
theorem ι_latchingMap (a : (properIncoming j).FullSubcategory) :
    colimit.ι (latchingDiagram j F) a ≫ latchingMap j F = F.map (incomingArrow j a) :=
  colimit.ι_desc _ _

/-- Latching objects and their maps on natural transformations. -/
abbrev latchingFunctor : (J ⥤ A) ⥤ A :=
  (Functor.whiskeringLeft _ _ _).obj (incomingSource j) ⋙ colim

@[reassoc (attr := simp)]
theorem ι_latchingFunctor_map {F G : J ⥤ A} (f : F ⟶ G)
    (a : (properIncoming j).FullSubcategory) :
    colimit.ι (latchingDiagram j F) a ≫ (latchingFunctor j).map f =
      f.app ((incomingSource j).obj a) ≫ colimit.ι (latchingDiagram j G) a :=
  ι_colimMap _ _

/-- The latching maps form a natural transformation to evaluation at the same vertex. -/
def latchingToEvaluation : latchingFunctor (A := A) j ⟶ (evaluation J A).obj j where
  app := latchingMap j
  naturality F G f := by
    apply colimit.hom_ext
    intro a
    change colimit.ι (latchingDiagram j F) a ≫ (latchingFunctor j).map f ≫ latchingMap j G =
      colimit.ι (latchingDiagram j F) a ≫ latchingMap j F ≫ f.app j
    rw [← Category.assoc, ι_latchingFunctor_map j f a, Category.assoc,
      ι_latchingMap j G a, ι_latchingMap_assoc j F a]
    exact (f.naturality (incomingArrow j a)).symm

/-- The latching-to-evaluation transformation, viewed as a parametrized functor. -/
abbrev latchingPair : WalkingParallelPair ⥤ (J ⥤ A) ⥤ A :=
  parallelPair (latchingToEvaluation (A := A) j) (latchingToEvaluation j)

variable {F} {G : J ⥤ A} (f : F ⟶ G)

/-- The original relative latching pushout, with the component first and the target
latching object second. -/
abbrev relativeLatchingPushout : (latchingPair (A := A) j).PushoutObjObj
    WalkingParallelPairHom.left f :=
  Functor.PushoutObjObj.ofHasPushout _ _ _

/-- The comparison from the original relative latching pushout to `G(j)`. -/
abbrev relativeLatchingMap :
    pushout (latchingMap j F) ((latchingFunctor j).map f) ⟶ G.obj j :=
  (relativeLatchingPushout j f).ι

@[reassoc (attr := simp)]
theorem inl_relativeLatchingMap : pushout.inl _ _ ≫ relativeLatchingMap j f = f.app j :=
  (relativeLatchingPushout j f).inl_ι

@[reassoc (attr := simp)]
theorem inr_relativeLatchingMap : pushout.inr _ _ ≫ relativeLatchingMap j f = latchingMap j G :=
  (relativeLatchingPushout j f).inr_ι

end Latching

section Matching

variable [HasLimitsOfSize.{w, w} A] (F : Jᵒᵖ ⥤ A)

/-- The opposite of the proper incoming slice indexes the original matching diagram. -/
abbrev matchingDiagram : (properIncoming j).FullSubcategoryᵒᵖ ⥤ A :=
  (incomingSource j).op ⋙ F

/-- The original matching map at the vertex `op j`. -/
def matchingMap : F.obj (op j) ⟶ limit (matchingDiagram j F) :=
  limit.lift (matchingDiagram j F) {
    pt := F.obj (op j)
    π := {
      app a := F.map (incomingArrow j a.unop).op
      naturality a b f := by
        change (𝟙 _) ≫ F.map (incomingArrow j b.unop).op =
          F.map (incomingArrow j a.unop).op ≫ F.map ((incomingSource j).map f.unop).op
        rw [Category.id_comp, ← F.map_comp, ← op_comp, incomingSource_map_arrow] } }

@[reassoc (attr := simp)]
theorem matchingMap_π (a : (properIncoming j).FullSubcategoryᵒᵖ) :
    matchingMap j F ≫ limit.π (matchingDiagram j F) a =
      F.map (incomingArrow j a.unop).op :=
  limit.lift_π _ _

/-- Matching objects and their maps on natural transformations. -/
abbrev matchingFunctor : (Jᵒᵖ ⥤ A) ⥤ A :=
  (Functor.whiskeringLeft _ _ _).obj (incomingSource j).op ⋙ lim

@[reassoc (attr := simp)]
theorem matchingFunctor_map_π {F G : Jᵒᵖ ⥤ A} (f : F ⟶ G)
    (a : (properIncoming j).FullSubcategoryᵒᵖ) :
    (matchingFunctor j).map f ≫ limit.π (matchingDiagram j G) a =
      limit.π (matchingDiagram j F) a ≫ f.app (op ((incomingSource j).obj a.unop)) :=
  limMap_π _ _

variable {F} {G : Jᵒᵖ ⥤ A} (f : F ⟶ G)

/-- The comparison from `F(j)` to the original relative matching pullback. -/
def relativeMatchingMap : F.obj (op j) ⟶
    pullback (matchingMap j G) ((matchingFunctor j).map f) :=
  pullback.lift (f.app (op j)) (matchingMap j F) (by
    apply limit.hom_ext
    intro a
    simpa only [Category.assoc, matchingMap_π, matchingFunctor_map_π, matchingMap_π_assoc]
      using (f.naturality (incomingArrow j a.unop).op).symm)

@[reassoc (attr := simp)]
theorem relativeMatchingMap_fst : relativeMatchingMap j f ≫ pullback.fst _ _ = f.app (op j) :=
  pullback.lift_fst ..

@[reassoc (attr := simp)]
theorem relativeMatchingMap_snd : relativeMatchingMap j f ≫ pullback.snd _ _ = matchingMap j F :=
  pullback.lift_snd ..

end Matching

section GlobalLift

variable [LinearOrder J]
  (hJ : HasForwardArrows J) {F G X Y : J ⥤ A}
  {i : F ⟶ G} {p : X ⟶ Y} {f : F ⟶ X} {g : G ⟶ Y}

private structure PartialLift (i : F ⟶ G) (p : X ⟶ Y) (f : F ⟶ X) (g : G ⟶ Y) where
  domain : Set J
  lower {a b : J} : a < b → b ∈ domain → a ∈ domain
  app (a : J) : a ∈ domain → (G.obj a ⟶ X.obj a)
  naturality {a b : J} (k : a ⟶ b) (ha : a ∈ domain) (hb : b ∈ domain) :
    G.map k ≫ app b hb = app a ha ≫ X.map k
  fac_left (a : J) (ha : a ∈ domain) : i.app a ≫ app a ha = f.app a
  fac_right (a : J) (ha : a ∈ domain) : app a ha ≫ p.app a = g.app a

namespace PartialLift

private instance : Nonempty (PartialLift i p f g) :=
  ⟨{ domain := ∅
     lower := fun _ h ↦ h.elim
     app := fun _ h ↦ h.elim
     naturality := fun _ h _ ↦ h.elim
     fac_left := fun _ h ↦ h.elim
     fac_right := fun _ h ↦ h.elim }⟩

private def Extends (s t : PartialLift i p f g) : Prop :=
  ∃ h : s.domain ⊆ t.domain, ∀ a ha, s.app a ha = t.app a (h ha)

private instance : Preorder (PartialLift i p f g) where
  le := Extends
  le_refl s := ⟨Set.Subset.rfl, fun _ _ ↦ rfl⟩
  le_trans s t u hst htu :=
    ⟨hst.choose.trans htu.choose, fun a ha ↦ (hst.choose_spec a ha).trans (htu.choose_spec a _)⟩

private theorem chain_bddAbove (c : Set (PartialLift i p f g)) (hc : IsChain (· ≤ ·) c) :
    BddAbove c := by
  classical
  let D : Set J := {a | ∃ s ∈ c, a ∈ s.domain}
  let pick (a : J) (ha : a ∈ D) := ha.choose
  let maps (a : J) (ha : a ∈ D) : G.obj a ⟶ X.obj a :=
    (pick a ha).app a ha.choose_spec.2
  have agree (s : PartialLift i p f g) (hs : s ∈ c) (a : J) (ha : a ∈ s.domain) :
      maps a ⟨s, hs, ha⟩ = s.app a ha := by
    obtain hs' | hs' := hc.total (show pick a ⟨s, hs, ha⟩ ∈ c from (show a ∈ D from ⟨s, hs, ha⟩).choose_spec.1) hs
    · exact hs'.choose_spec a _
    · exact (hs'.choose_spec a ha).symm
  refine ⟨{
    domain := D
    lower := ?_
    app := maps
    naturality := ?_
    fac_left := ?_
    fac_right := ?_ }, ?_⟩
  · rintro a b hab ⟨s, hs, hb⟩
    exact ⟨s, hs, s.lower hab hb⟩
  · intro a b k ha hb
    obtain ⟨s, hs, ha'⟩ := ha
    obtain ⟨t, ht, hb'⟩ := hb
    cases hc.total hs ht with
    | inl h =>
      rw [agree t ht a (h.choose ha'), agree t ht b hb']
      exact t.naturality k _ _
    | inr h =>
      rw [agree s hs a ha', agree s hs b (h.choose hb')]
      exact s.naturality k _ _
  · rintro a ⟨s, hs, ha⟩
    rw [agree s hs a ha]
    exact s.fac_left a ha
  · rintro a ⟨s, hs, ha⟩
    rw [agree s hs a ha]
    exact s.fac_right a ha
  · intro s hs
    exact ⟨fun _ ha ↦ ⟨s, hs, ha⟩, fun a ha ↦ (agree s hs a ha).symm⟩

private theorem strict_of_hom (hJ : HasForwardArrows J) {a b : J} (k : a ⟶ b) (h : a ≠ b) : a < b :=
  lt_of_le_of_ne (hJ.le_of_hom k) h

variable [HasColimitsOfSize.{w, w} A]

private def fromLatching (s : PartialLift i p f g) (j : J)
    (below : ∀ a < j, a ∈ s.domain) : latchingObject j G ⟶ X.obj j :=
  colimit.desc (latchingDiagram j G) {
    pt := X.obj j
    ι := {
      app a := s.app _ (below _ (strict_of_hom hJ (incomingArrow j a) a.property)) ≫
        X.map (incomingArrow j a)
      naturality a b k := by
        change G.map ((incomingSource j).map k) ≫ (_ ≫ _) = (_ ≫ _) ≫ 𝟙 _
        simp only [Category.comp_id]
        rw [← Category.assoc, s.naturality, Category.assoc, ← X.map_comp, incomingSource_map_arrow] } }

@[reassoc (attr := simp)]
private theorem ι_fromLatching (s : PartialLift i p f g) (j : J)
    (below : ∀ a < j, a ∈ s.domain) (a : (properIncoming j).FullSubcategory) :
    colimit.ι (latchingDiagram j G) a ≫ s.fromLatching hJ j below =
      s.app _ (below _ (strict_of_hom hJ (incomingArrow j a) a.property)) ≫
        X.map (incomingArrow j a) :=
  colimit.ι_desc _ _

private def fromPushout (s : PartialLift i p f g) (j : J)
    (below : ∀ a < j, a ∈ s.domain) :
    pushout (latchingMap j F) ((latchingFunctor j).map i) ⟶ X.obj j :=
  pushout.desc (f.app j) (s.fromLatching hJ j below) (by
    apply colimit.hom_ext
    intro a
    rw [ι_latchingMap_assoc j F a, ← Category.assoc, ι_latchingFunctor_map j i a,
      Category.assoc, ι_fromLatching hJ s j below a, ← Category.assoc, s.fac_left]
    exact f.naturality (incomingArrow j a))

private theorem localSquare (s : PartialLift i p f g) (j : J)
    (below : ∀ a < j, a ∈ s.domain) (sq : CommSq f i p g) :
    CommSq (s.fromPushout hJ j below) (relativeLatchingMap j i) (p.app j) (g.app j) := by
  constructor
  apply pushout.hom_ext
  · rw [← Category.assoc, ← Category.assoc, inl_relativeLatchingMap, fromPushout, pushout.inl_desc]
    exact NatTrans.congr_app sq.w j
  · rw [← Category.assoc, ← Category.assoc, inr_relativeLatchingMap, fromPushout, pushout.inr_desc]
    apply colimit.hom_ext
    intro a
    change colimit.ι (latchingDiagram j G) a ≫ s.fromLatching hJ j below ≫ p.app j =
      colimit.ι (latchingDiagram j G) a ≫ latchingMap j G ≫ g.app j
    rw [← Category.assoc, ι_fromLatching hJ s j below a, Category.assoc,
      ι_latchingMap_assoc j G a, p.naturality, ← Category.assoc, s.fac_right]
    exact (g.naturality (incomingArrow j a)).symm

include hJ in
private theorem extend (s : PartialLift i p f g) (j : J)
    (below : ∀ a < j, a ∈ s.domain) (hj : j ∉ s.domain) (sq : CommSq f i p g)
    (hlift : HasLiftingProperty (relativeLatchingMap j i) (p.app j)) :
    ∃ t : PartialLift i p f g, s ≤ t ∧ j ∈ t.domain := by
  classical
  let D := insert j s.domain
  let localSq := s.localSquare hJ j below sq
  let t := localSq.lift
  have fac_left : i.app j ≫ t = f.app j := calc
    _ = (pushout.inl (latchingMap j F) ((latchingFunctor j).map i) ≫ relativeLatchingMap j i) ≫ t :=
      congrArg (fun k ↦ k ≫ t) (inl_relativeLatchingMap j i).symm
    _ = pushout.inl _ _ ≫ (relativeLatchingMap j i ≫ t) := Category.assoc ..
    _ = pushout.inl _ _ ≫ s.fromPushout hJ j below :=
      congrArg (fun k ↦ pushout.inl _ _ ≫ k) localSq.fac_left
    _ = f.app j := pushout.inl_desc ..
  have fac_right : t ≫ p.app j = g.app j := localSq.fac_right
  have incoming (a : (properIncoming j).FullSubcategory) :
      G.map (incomingArrow j a) ≫ t =
        s.app _ (below _ (strict_of_hom hJ (incomingArrow j a) a.property)) ≫
          X.map (incomingArrow j a) := calc
    _ = colimit.ι (latchingDiagram j G) a ≫ (latchingMap j G ≫ t) :=
      (ι_latchingMap_assoc j G a t).symm
    _ = colimit.ι (latchingDiagram j G) a ≫ (pushout.inr _ _ ≫ relativeLatchingMap j i) ≫ t :=
      congrArg (fun k ↦ colimit.ι (latchingDiagram j G) a ≫ k ≫ t)
        (inr_relativeLatchingMap j i).symm
    _ = colimit.ι (latchingDiagram j G) a ≫ pushout.inr _ _ ≫ relativeLatchingMap j i ≫ t := by
      rw [Category.assoc (pushout.inr _ _)]
    _ = colimit.ι (latchingDiagram j G) a ≫ pushout.inr _ _ ≫ s.fromPushout hJ j below :=
      congrArg (fun k ↦ colimit.ι (latchingDiagram j G) a ≫ pushout.inr _ _ ≫ k) localSq.fac_left
    _ = colimit.ι (latchingDiagram j G) a ≫ s.fromLatching hJ j below :=
      congrArg (fun k ↦ colimit.ι (latchingDiagram j G) a ≫ k) (pushout.inr_desc ..)
    _ = _ := ι_fromLatching hJ s j below a
  let app (a : J) (ha : a ∈ D) : G.obj a ⟶ X.obj a :=
    if h : a ∈ s.domain then s.app a h else (Set.eq_of_mem_insert_of_notMem ha h).symm ▸ t
  have app_old (a : J) (ha : a ∈ s.domain) : app a (Set.mem_insert_of_mem _ ha) = s.app a ha := by
    simp [app, ha]
  have app_new : app j (Set.mem_insert _ _) = t := by simp [app, hj]
  refine ⟨{ domain := D, lower := ?_, app := app, naturality := ?_, fac_left := ?_, fac_right := ?_ },
    ⟨fun _ ↦ Set.mem_insert_of_mem _, fun a ha ↦ (app_old a ha).symm⟩, Set.mem_insert _ _⟩
  · intro a b hab hb
    rcases hb with rfl | hb
    · exact Set.mem_insert_of_mem _ (below _ hab)
    · exact Set.mem_insert_of_mem _ (s.lower hab hb)
  · intro a b k ha hb
    by_cases hab : a = b
    · subst b
      rw [hJ.endomorphism_eq_id k, G.map_id, X.map_id, Category.id_comp, Category.comp_id]
    rcases Set.mem_insert_iff.mp hb with heq | hb
    · subst b
      let ar : (properIncoming j).FullSubcategory := ⟨Over.mk k, hab⟩
      rw [app_new, app_old _ (below _ (strict_of_hom hJ k hab))]
      exact incoming ar
    · have ha' := s.lower (strict_of_hom hJ k hab) hb
      rw [app_old _ ha', app_old _ hb]
      exact s.naturality k ha' hb
  · rintro a (rfl | ha)
    · simpa only [app_new] using fac_left
    · simpa only [app_old _ ha] using s.fac_left a ha
  · rintro a (rfl | ha)
    · simpa only [app_new] using fac_right
    · simpa only [app_old _ ha] using s.fac_right a ha

end PartialLift

variable [WellFoundedLT J] [HasColimitsOfSize.{w, w} A]

include hJ in
/-- Compatible lifts against all relative latching maps assemble into a lift of the
original natural-transformation square. -/
theorem hasLiftingProperty_of_relativeLatchingMap (i : F ⟶ G) (p : X ⟶ Y)
    (h : ∀ j, HasLiftingProperty (relativeLatchingMap j i) (p.app j)) :
    HasLiftingProperty i p where
  sq_hasLift {f g} sq := by
    obtain ⟨s, hs⟩ := zorn_le (PartialLift.chain_bddAbove (i := i) (p := p) (f := f) (g := g))
    have hall (j : J) : j ∈ s.domain := by
      by_contra hj
      obtain ⟨a, ha, hmin⟩ := wellFounded_lt.has_min s.domainᶜ ⟨j, hj⟩
      have below (b : J) (hb : b < a) : b ∈ s.domain := by
        by_contra hbs
        exact hmin b hbs hb
      obtain ⟨t, hst, ht⟩ := s.extend hJ a below ha sq (h a)
      exact ha ((hs hst).choose ht)
    apply CommSq.HasLift.mk'
    refine {
      l := { app j := s.app j (hall j), naturality a b k := s.naturality k (hall a) (hall b) }
      fac_left := ?_
      fac_right := ?_ }
    · ext j
      exact s.fac_left j (hall j)
    · ext j
      exact s.fac_right j (hall j)

end GlobalLift

section RightAdjoints

variable [HasColimitsOfSize.{w, w} A] [HasLimitsOfSize.{w, w} A]
variable [LinearOrder J]

private abbrev Weight (P : J → Prop) (j a : J) := {_k : a ⟶ j // P a}

private abbrev productDiagram (j : J) (P : J → Prop)
    (closed : ∀ {a b : J}, (a ⟶ b) → (b ⟶ j) → P b → P a) (B : A) : J ⥤ A where
  obj a := ∏ᶜ fun _ : Weight P j a ↦ B
  map k := Pi.lift fun x ↦ Pi.π _ ⟨k ≫ x.val, closed k x.val x.property⟩
  map_id a := by
    apply Pi.hom_ext
    intro x
    simp
  map_comp k l := by
    apply Pi.hom_ext
    intro x
    simp [Category.assoc]

omit [HasColimitsOfSize.{w, w} A] [LinearOrder J] in
@[reassoc (attr := simp)]
private theorem productDiagram_map_π (j : J) (P : J → Prop)
    (closed : ∀ {a b : J}, (a ⟶ b) → (b ⟶ j) → P b → P a) (B : A) {a b : J} (k : a ⟶ b)
    (x : Weight P j b) :
    (productDiagram j P closed B).map k ≫ Pi.π (fun _ : Weight P j b ↦ B) x =
      Pi.π _ ⟨k ≫ x.val, closed k x.val x.property⟩ :=
  Pi.lift_comp_π _ _

private abbrev productFunctor (j : J) (P : J → Prop)
    (closed : ∀ {a b : J}, (a ⟶ b) → (b ⟶ j) → P b → P a) : A ⥤ J ⥤ A where
  obj := productDiagram j P closed
  map m := {
    app a := Pi.lift fun x ↦ Pi.π (fun _ : Weight P j a ↦ _) x ≫ m
    naturality a b k := by
      apply Pi.hom_ext
      intro x
      simp [Category.assoc] }
  map_id B := by
    apply NatTrans.ext
    funext a
    apply Pi.hom_ext
    intro x
    simp
  map_comp m n := by
    apply NatTrans.ext
    funext a
    apply Pi.hom_ext
    intro x
    simp [Category.assoc]

omit [HasColimitsOfSize.{w, w} A] [LinearOrder J] in
@[reassoc (attr := simp)]
private theorem productFunctor_map_app_π (j : J) (P : J → Prop)
    (closed : ∀ {a b : J}, (a ⟶ b) → (b ⟶ j) → P b → P a) {B C : A} (m : B ⟶ C)
    (a : J) (x : Weight P j a) :
    ((productFunctor j P closed).map m).app a ≫ Pi.π (fun _ : Weight P j a ↦ C) x =
      Pi.π (fun _ : Weight P j a ↦ B) x ≫ m :=
  Pi.lift_comp_π _ _

private theorem properClosed (hJ : HasForwardArrows J) {j a b : J} (f : a ⟶ b) (k : b ⟶ j)
    (h : b ≠ j) : a ≠ j := by
  rintro rfl
  exact h (le_antisymm (hJ.le_of_hom k) (hJ.le_of_hom f))

private abbrev allProducts (j : J) : A ⥤ J ⥤ A :=
  productFunctor j (fun _ ↦ True) (fun _ _ _ ↦ trivial)

private abbrev properProducts (hJ : HasForwardArrows J) (j : J) : A ⥤ J ⥤ A :=
  productFunctor j (· ≠ j) (properClosed hJ)

private abbrev properIndex {a j : J} (k : Weight (· ≠ j) j a) :
    (properIncoming j).FullSubcategory := ⟨Over.mk k.val, k.property⟩

private def productRestriction (hJ : HasForwardArrows J) (j : J) :
    allProducts (A := A) j ⟶ properProducts hJ j where
  app B := {
    app a := Pi.lift fun x ↦ Pi.π (fun _ : Weight (fun _ ↦ True) j a ↦ B) ⟨x.val, trivial⟩
    naturality a b k := by
      apply Pi.hom_ext
      intro x
      simp [Category.assoc] }
  naturality B C m := by
    apply NatTrans.ext
    funext a
    apply Pi.hom_ext
    intro x
    simp [Category.assoc]

omit [HasColimitsOfSize.{w, w} A] in
@[reassoc (attr := simp)]
private theorem productRestriction_app_π (hJ : HasForwardArrows J) (j : J) (B : A)
    (a : J) (x : Weight (· ≠ j) j a) :
    ((productRestriction hJ j).app B).app a ≫ Pi.π (fun _ : Weight (· ≠ j) j a ↦ B) x =
      Pi.π (fun _ : Weight (fun _ ↦ True) j a ↦ B) ⟨x.val, trivial⟩ :=
  Pi.lift_comp_π _ _

private def evalTranspose (j : J) {F : J ⥤ A} {B : A} (f : F.obj j ⟶ B) :
    F ⟶ (allProducts j).obj B where
  app a := Pi.lift fun x ↦ F.map x.val ≫ f
  naturality a b k := by
    apply Pi.hom_ext
    intro x
    simp [Category.assoc, F.map_comp]

omit [HasColimitsOfSize.{w, w} A] [LinearOrder J] in
@[reassoc (attr := simp)]
private theorem evalTranspose_app_π (j : J) {F : J ⥤ A} {B : A} (f : F.obj j ⟶ B)
    (a : J) (x : Weight (fun _ ↦ True) j a) :
    (evalTranspose j f).app a ≫ Pi.π (fun _ : Weight (fun _ ↦ True) j a ↦ B) x =
      F.map x.val ≫ f :=
  Pi.lift_comp_π _ _

private def evalHomEquiv (j : J) (F : J ⥤ A) (B : A) :
    (F.obj j ⟶ B) ≃ (F ⟶ (allProducts j).obj B) where
  toFun := evalTranspose j
  invFun n := n.app j ≫ Pi.π (fun _ : Weight (fun _ ↦ True) j j ↦ B) ⟨𝟙 j, trivial⟩
  left_inv f := by simp [evalTranspose_app_π]
  right_inv n := by
    apply NatTrans.ext
    funext a
    apply Pi.hom_ext
    intro x
    rw [evalTranspose_app_π, ← Category.assoc, n.naturality, Category.assoc,
      productDiagram_map_π j (fun _ ↦ True) (fun _ _ _ ↦ trivial) B, Category.comp_id]

private def evaluationAdjunction (j : J) : (evaluation J A).obj j ⊣ allProducts j :=
  Adjunction.mkOfHomEquiv {
    homEquiv := evalHomEquiv j
    homEquiv_naturality_left_symm := by
      intros
      exact Category.assoc ..
    homEquiv_naturality_right := by
      intro F B C f m
      apply NatTrans.ext
      funext a
      apply Pi.hom_ext
      intro x
      change (evalTranspose j (f ≫ m)).app a ≫ Pi.π _ x =
        ((evalTranspose j f).app a ≫ ((allProducts j).map m).app a) ≫ Pi.π _ x
      simp [Category.assoc] }

private def latchingTranspose (hJ : HasForwardArrows J) (j : J) {F : J ⥤ A} {B : A}
    (f : latchingObject j F ⟶ B) : F ⟶ (properProducts hJ j).obj B where
  app a := Pi.lift fun x ↦ colimit.ι (latchingDiagram j F) (properIndex x) ≫ f
  naturality a b k := by
    apply Pi.hom_ext
    intro x
    simp only [Category.assoc, Pi.lift_comp_π]
    let y : Weight (· ≠ j) j a := ⟨k ≫ x.val, properClosed hJ k x.val x.property⟩
    let u : properIndex y ⟶ properIndex x := ObjectProperty.homMk (Over.homMk k rfl)
    exact colimit.w_assoc _ u f

@[reassoc (attr := simp)]
private theorem latchingTranspose_app_π (hJ : HasForwardArrows J) (j : J) {F : J ⥤ A} {B : A}
    (f : latchingObject j F ⟶ B) (a : J) (x : Weight (· ≠ j) j a) :
    (latchingTranspose hJ j f).app a ≫ Pi.π (fun _ : Weight (· ≠ j) j a ↦ B) x =
      colimit.ι (latchingDiagram j F) (properIndex x) ≫ f :=
  Pi.lift_comp_π _ _

private def latchingUntranspose (hJ : HasForwardArrows J) (j : J) {F : J ⥤ A} {B : A}
    (n : F ⟶ (properProducts hJ j).obj B) : latchingObject j F ⟶ B :=
  colimit.desc (latchingDiagram j F) {
    pt := B
    ι := {
      app a := n.app _ ≫ Pi.π (fun _ : Weight (· ≠ j) j ((incomingSource j).obj a) ↦ B)
        ⟨incomingArrow j a, a.property⟩
      naturality a b k := by
        change F.map ((incomingSource j).map k) ≫ (_ ≫ _) = (_ ≫ _) ≫ 𝟙 _
        rw [Category.comp_id, ← Category.assoc, n.naturality, Category.assoc]
        rw [productDiagram_map_π j (· ≠ j) (properClosed hJ) B, incomingSource_map_arrow] } }

@[reassoc (attr := simp)]
private theorem ι_latchingUntranspose (hJ : HasForwardArrows J) (j : J) {F : J ⥤ A} {B : A}
    (n : F ⟶ (properProducts hJ j).obj B) (a : (properIncoming j).FullSubcategory) :
    colimit.ι (latchingDiagram j F) a ≫ latchingUntranspose hJ j n =
      n.app _ ≫ Pi.π (fun _ : Weight (· ≠ j) j ((incomingSource j).obj a) ↦ B)
        ⟨incomingArrow j a, a.property⟩ :=
  colimit.ι_desc _ _

private def latchingHomEquiv (hJ : HasForwardArrows J) (j : J) (F : J ⥤ A) (B : A) :
    (latchingObject j F ⟶ B) ≃ (F ⟶ (properProducts hJ j).obj B) where
  toFun := latchingTranspose hJ j
  invFun := latchingUntranspose hJ j
  left_inv f := by
    apply colimit.hom_ext
    rintro ⟨a, ha⟩
    rw [ι_latchingUntranspose, latchingTranspose_app_π]
    rfl
  right_inv n := by
    apply NatTrans.ext
    funext a
    apply Pi.hom_ext
    intro x
    rw [latchingTranspose_app_π, ι_latchingUntranspose]
    rfl

private def latchingAdjunction (hJ : HasForwardArrows J) (j : J) :
    latchingFunctor (A := A) j ⊣ properProducts hJ j :=
  Adjunction.mkOfHomEquiv {
    homEquiv := latchingHomEquiv hJ j
    homEquiv_naturality_left_symm := by
      intro F G B f n
      apply colimit.hom_ext
      intro a
      change colimit.ι (latchingDiagram j F) a ≫ latchingUntranspose hJ j (f ≫ n) =
        colimit.ι (latchingDiagram j F) a ≫ (latchingFunctor j).map f ≫ latchingUntranspose hJ j n
      rw [ι_latchingUntranspose, ← Category.assoc, ι_latchingFunctor_map j f a,
        Category.assoc, ι_latchingUntranspose]
      exact Category.assoc ..
    homEquiv_naturality_right := by
      intro F B C f m
      apply NatTrans.ext
      funext a
      apply Pi.hom_ext
      intro x
      change (latchingTranspose hJ j (f ≫ m)).app a ≫ Pi.π _ x =
        ((latchingTranspose hJ j f).app a ≫ ((properProducts hJ j).map m).app a) ≫ Pi.π _ x
      simp [Category.assoc] }

private abbrev productPair (hJ : HasForwardArrows J) (j : J) :
    WalkingParallelPairᵒᵖ ⥤ A ⥤ J ⥤ A :=
  (parallelPair (Quiver.Hom.op (productRestriction hJ j)) (Quiver.Hom.op (productRestriction hJ j))).leftOp

private def relativeLatchingAdjunction (hJ : HasForwardArrows J) (j : J) :
    latchingPair (A := A) j ⊣₂ productPair hJ j := by
  let adj (d : WalkingParallelPair) : (latchingPair (A := A) j).obj d ⊣
      (productPair hJ j).obj (op d) := by
    cases d
    · exact latchingAdjunction hJ j
    · exact evaluationAdjunction j
  refine ParametrizedAdjunction.mk' adj ?_
  have step {F : J ⥤ A} {B : A} (f : F.obj j ⟶ B) :
      (latchingAdjunction hJ j).homEquiv F B (latchingMap j F ≫ f) =
        (evaluationAdjunction j).homEquiv F B f ≫ (productRestriction hJ j).app B := by
    apply NatTrans.ext
    funext a
    apply Pi.hom_ext
    intro x
    simp only [latchingAdjunction, evaluationAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
    change (latchingTranspose hJ j (latchingMap j F ≫ f)).app a ≫ Pi.π _ x =
      ((evalTranspose j f).app a ≫ ((productRestriction hJ j).app B).app a) ≫ Pi.π _ x
    rw [latchingTranspose_app_π, ι_latchingMap_assoc, Category.assoc,
      productRestriction_app_π, evalTranspose_app_π]
    rfl
  intro d e k F B f
  cases k with
  | left => exact step f
  | right => exact step f
  | id d => simp

end RightAdjoints

section RecoverLocalLift

variable [HasColimitsOfSize.{w, w} A] [HasLimitsOfSize.{w, w} A]
  [LinearOrder J] (hJ : HasForwardArrows J) (j : J)

omit [HasColimitsOfSize.{w, w} A] in
private theorem restriction_isIso_of_ne (B : A) (a : J) (ha : a ≠ j) :
    IsIso (((productRestriction hJ j).app B).app a) := by
  refine ⟨⟨Pi.lift (fun x ↦ Pi.π (fun _ : Weight (· ≠ j) j a ↦ B) ⟨x.val, ha⟩), ?_, ?_⟩⟩
  · apply Pi.hom_ext
    intro x
    simp [Category.assoc, productRestriction_app_π]
  · apply Pi.hom_ext
    intro x
    simp [Category.assoc, productRestriction_app_π]

private abbrev evalProjection (B : A) : ((allProducts j).obj B).obj j ⟶ B :=
  Pi.π (fun _ : Weight (fun _ ↦ True) j j ↦ B) ⟨𝟙 j, trivial⟩

omit [HasColimitsOfSize.{w, w} A] in
include hJ in
private theorem evalProjection_isIso (B : A) : IsIso (evalProjection j B) := by
  refine ⟨⟨Pi.lift (fun _ ↦ 𝟙 B), ?_, by simp [evalProjection]⟩⟩
  apply Pi.hom_ext
  intro x
  have hx : x = (⟨𝟙 j, trivial⟩ : Weight (fun _ ↦ True) j j) :=
    Subtype.ext (hJ.endomorphism_eq_id x.val)
  subst x
  simp [evalProjection, Category.assoc]

private def properProductTerminal (B : A) : IsTerminal (((properProducts hJ j).obj B).obj j) :=
  IsTerminal.ofUniqueHom (fun _ ↦ Pi.lift fun x ↦ (x.property rfl).elim) (fun X f ↦ by
    apply Pi.hom_ext
    intro x
    exact (x.property rfl).elim)

private abbrev liftingTest {B C : A} (r : B ⟶ C) :
    (productPair hJ j).PullbackObjObj WalkingParallelPairHom.left r :=
  Functor.PullbackObjObj.ofHasPullback _ _ _

variable {B C : A} (r : B ⟶ C)

omit [HasColimitsOfSize.{w, w} A] in
private theorem liftingTest_isIso_of_ne (a : J) (ha : a ≠ j) :
    IsIso ((liftingTest hJ j r).π.app a) := by
  let t := liftingTest hJ j r
  have h := t.isPullback.map ((evaluation J A).obj a)
  let : IsIso (((productRestriction hJ j).app C).app a) := restriction_isIso_of_ne hJ j C a ha
  have hfst : IsIso (t.fst.app a) := h.isIso_fst_of_isIso
    (inst := restriction_isIso_of_ne hJ j C a ha)
  have hcomp : IsIso (t.π.app a ≫ t.fst.app a) := by
    rw [← NatTrans.comp_app, t.π_fst]
    exact restriction_isIso_of_ne hJ j B a ha
  exact IsIso.of_isIso_comp_right _ (t.fst.app a)

private def liftingTestCompIso : Arrow.mk ((liftingTest hJ j r).π.app j) ≅ Arrow.mk r := by
  let t := liftingTest hJ j r
  have h := t.isPullback.map ((evaluation J A).obj j)
  let : IsIso (((properProducts hJ j).map r).app j) :=
    isIso_of_isTerminal (properProductTerminal hJ j B) (properProductTerminal hJ j C) _
  have hsnd : IsIso (t.snd.app j) := h.isIso_snd_of_isIso
    (inst := isIso_of_isTerminal (properProductTerminal hJ j B) (properProductTerminal hJ j C) _)
  let := evalProjection_isIso hJ j B
  let := evalProjection_isIso hJ j C
  refine Arrow.isoMk' _ _ (asIso (evalProjection j B))
    (asIso (t.snd.app j ≫ evalProjection j C)) ?_
  change evalProjection j B ≫ r = t.π.app j ≫ t.snd.app j ≫ evalProjection j C
  rw [← Category.assoc, ← NatTrans.comp_app, t.π_snd]
  exact (productFunctor_map_app_π j (fun _ ↦ True) (fun _ _ _ ↦ trivial) r j ⟨𝟙 j, trivial⟩).symm

include hJ in
/-- A lift against the diagram test for a given map supplies the corresponding lift
against the original relative latching map. -/
private theorem relativeLatchingMap_llp {F G : J ⥤ A} (f : F ⟶ G)
    (W : MorphismProperty A) [W.ContainsIdentities] [W.RespectsIso]
    (hf : (W.functorCategory J).llp f) : W.llp (relativeLatchingMap j f) := by
  intro B C r hr
  let t := liftingTest hJ j r
  have ht : W.functorCategory J t.π := by
    intro a
    by_cases ha : a = j
    · subst a
      exact (W.arrow_mk_iso_iff (liftingTestCompIso hJ j r)).2 hr
    · let := liftingTest_isIso_of_ne hJ j r a ha
      exact W.of_isIso (t.π.app a)
  exact ((relativeLatchingAdjunction hJ j).hasLiftingProperty_iff (relativeLatchingPushout j f) t).2
    (hf t.π ht)

end RecoverLocalLift

section ProjectiveCofibrations

variable [ModelCategory A] [HasColimitsOfSize.{w, w} A] [HasLimitsOfSize.{w, w} A]
  [LinearOrder J] [WellFoundedLT J] (hJ : HasForwardArrows J)
  {F G : J ⥤ A} (f : F ⟶ G)

omit [ModelCategory A] in
include hJ in
private theorem diagram_llp_iff (W : MorphismProperty A) [W.ContainsIdentities] [W.RespectsIso] :
    (W.functorCategory J).llp f ↔ ∀ j, W.llp (relativeLatchingMap j f) := by
  refine ⟨fun hf j ↦ relativeLatchingMap_llp hJ j f W hf, ?_⟩
  intro hf X Y p hp
  exact hasLiftingProperty_of_relativeLatchingMap hJ f p (fun j ↦ hf j (p.app j) (hp j))

include hJ in
/-- HTT A.2.9.24(i). A projective cofibration is detected by the original
relative latching pushout maps. -/
theorem projectiveCofibrations_iff_relativeLatchingMap :
    projectiveCofibrations J A f ↔ ∀ j, Cofibration (relativeLatchingMap j f) := by
  unfold projectiveCofibrations projectiveFibrations diagramWeakEquivalences
  change ((fibrations A).functorCategory J ⊓ (weakEquivalences A).functorCategory J).llp f ↔ _
  have heq : (fibrations A).functorCategory J ⊓ (weakEquivalences A).functorCategory J =
      (trivialFibrations A).functorCategory J := by
    ext X Y p
    exact ⟨fun h j ↦ ⟨h.1 j, h.2 j⟩, fun h ↦ ⟨fun j ↦ (h j).1, fun j ↦ (h j).2⟩⟩
  rw [heq, diagram_llp_iff hJ]
  simp only [trivialFibrations_llp, cofibration_iff]

include hJ in
/-- The trivial projective cofibration criterion of HTT A.2.9.24(i), expressed
as the lifting class against all projective fibrations. -/
theorem projectiveFibrations_llp_iff_relativeLatchingMap :
    (projectiveFibrations J A).llp f ↔ ∀ j,
      Cofibration (relativeLatchingMap j f) ∧ WeakEquivalence (relativeLatchingMap j f) := by
  rw [projectiveFibrations, diagram_llp_iff hJ]
  simp only [fibrations_llp, cofibration_iff, weakEquivalence_iff]
  rfl

end ProjectiveCofibrations

section MatchingComparison

variable [HasLimitsOfSize.{w, w} A] (j : J) {F G : Jᵒᵖ ⥤ A}

/-- The latching object of an opposite diagram is opposite to the matching object. -/
abbrev latchingMatchingIso (F : Jᵒᵖ ⥤ A) :
    latchingObject j F.rightOp ≅ op (limit (matchingDiagram j F)) :=
  colimitRightOpIsoUnopLimit (matchingDiagram j F)

@[reassoc]
private theorem ι_latchingMatchingIso (F : Jᵒᵖ ⥤ A) (a : (properIncoming j).FullSubcategory) :
    colimit.ι (latchingDiagram j F.rightOp) a ≫ (latchingMatchingIso j F).hom =
      (limit.π (matchingDiagram j F) (op a)).op :=
  ι_comp_colimitRightOpIsoUnopLimit_hom (matchingDiagram j F) a

/-- The colimit–limit comparison sends the original matching map to the latching map. -/
theorem latchingMatchingIso_hom_map (F : Jᵒᵖ ⥤ A) :
    (latchingMatchingIso j F).hom ≫ (matchingMap j F).op = latchingMap j F.rightOp := by
  apply colimit.hom_ext
  intro a
  rw [ι_latchingMatchingIso_assoc, ← op_comp, matchingMap_π, ι_latchingMap]
  rfl

private theorem latchingMatchingIso_natural (f : F ⟶ G) :
    (latchingFunctor j).map f.rightOp ≫ (latchingMatchingIso j F).hom =
      (latchingMatchingIso j G).hom ≫ ((matchingFunctor j).map f).op := by
  apply colimit.hom_ext
  intro a
  change colimit.ι (latchingDiagram j G.rightOp) a ≫
      (latchingFunctor j).map f.rightOp ≫ (latchingMatchingIso j F).hom =
    colimit.ι (latchingDiagram j G.rightOp) a ≫ (latchingMatchingIso j G).hom ≫
      ((matchingFunctor j).map f).op
  rw [← Category.assoc, ι_latchingFunctor_map j f.rightOp a, Category.assoc, ι_latchingMatchingIso,
    ι_latchingMatchingIso_assoc, ← op_comp, matchingFunctor_map_π, op_comp]
  rfl

/-- The original matching pullback, taken opposite, supplies the designated latching pushout. -/
theorem matchingPullback_op (f : F ⟶ G) :
    IsPushout (latchingMap j G.rightOp) ((latchingFunctor j).map f.rightOp)
      (pullback.fst (matchingMap j G) ((matchingFunctor j).map f)).op
      ((latchingMatchingIso j F).hom ≫ (pullback.snd (matchingMap j G) ((matchingFunctor j).map f)).op) := by
  have h := IsPushout.op_iff.mpr
    (IsPullback.of_hasPullback (matchingMap j G) ((matchingFunctor j).map f))
  apply h.flip.of_iso' (latchingMatchingIso j G) (Iso.refl _) (latchingMatchingIso j F) (Iso.refl _)
  · simpa only [Iso.refl_hom, Category.comp_id] using latchingMatchingIso_hom_map j G
  · exact (latchingMatchingIso_natural j f).symm
  · simp
  · simp

/-- The opposite of the original matching map is the relative latching map of the
opposite transformation. The source isomorphism preserves both labelled legs. -/
def latchingIsoOppositeMatching (f : F ⟶ G) :
    Arrow.mk (relativeLatchingMap j f.rightOp) ≅ Arrow.mk ((relativeMatchingMap j f).op) := by
  let h := matchingPullback_op j f
  refine Arrow.isoMk' _ _ h.isoPushout.symm (Iso.refl _) ?_
  simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom]
  apply pushout.hom_ext
  · rw [← Category.assoc, h.inl_isoPushout_inv, ← op_comp, relativeMatchingMap_fst,
      inl_relativeLatchingMap]
    rfl
  · rw [← Category.assoc, h.inr_isoPushout_inv, Category.assoc, ← op_comp, relativeMatchingMap_snd,
      latchingMatchingIso_hom_map, inr_relativeLatchingMap]

end MatchingComparison

section InjectiveFibrations

variable [ModelCategory A] [HasColimitsOfSize.{w, w} A] [HasLimitsOfSize.{w, w} A]
  [LinearOrder J] [WellFoundedLT J] (hJ : HasForwardArrows J)
  {F G : Jᵒᵖ ⥤ A} (f : F ⟶ G)

omit [ModelCategory A] [HasColimitsOfSize.{w, w} A] [HasLimitsOfSize.{w, w} A]
  [LinearOrder J] [WellFoundedLT J] in
private theorem diagramLifting_rightOp_iff {P Q : Jᵒᵖ ⥤ A} (p : P ⟶ Q) :
    HasLiftingProperty p f ↔ HasLiftingProperty f.rightOp p.rightOp := by
  let e := Functor.leftOpRightOpEquiv (C := J) (D := A)
  have ep : Arrow.mk (e.inverse.map (e.functor.map p.op)) ≅ Arrow.mk p.op :=
    Arrow.isoMk' _ _ (e.unitIso.app (op Q)).symm (e.unitIso.app (op P)).symm
      (e.unitIso.inv.naturality p.op).symm
  exact (HasLiftingProperty.iff_op (i := p) (p := f)).trans
    (((e.toAdjunction.hasLiftingProperty_iff f.op (e.functor.map p.op))).trans
      (HasLiftingProperty.iff_of_arrow_iso_right f.op ep)).symm

omit [ModelCategory A] [HasColimitsOfSize.{w, w} A] [HasLimitsOfSize.{w, w} A]
  [LinearOrder J] [WellFoundedLT J] in
private theorem diagram_rlp_iff_op_llp (W : MorphismProperty A) :
    (W.functorCategory Jᵒᵖ).rlp f ↔ ((W.op).functorCategory J).llp f.rightOp := by
  constructor
  · intro hf X Y p hp
    have h := (diagramLifting_rightOp_iff f p.leftOp).1 (hf p.leftOp (fun a ↦ hp a.unop))
    let e := Functor.leftOpRightOpEquiv (C := J) (D := A)
    let ep : Arrow.mk p.leftOp.rightOp ≅ Arrow.mk p :=
      Arrow.isoMk' _ _ (e.counitIso.app X) (e.counitIso.app Y)
        (e.counitIso.hom.naturality p).symm
    exact (HasLiftingProperty.iff_of_arrow_iso_right _ ep).1 h
  · intro hf X Y p hp
    exact (diagramLifting_rightOp_iff f p).2 (hf p.rightOp (fun a ↦ hp (op a)))

include hJ in
omit [ModelCategory A] in
private theorem diagram_rlp_iff (W : MorphismProperty A) [W.ContainsIdentities] [W.RespectsIso] :
    (W.functorCategory Jᵒᵖ).rlp f ↔ ∀ j, W.rlp (relativeMatchingMap j f) := by
  rw [diagram_rlp_iff_op_llp, diagram_llp_iff hJ]
  apply forall_congr'
  intro j
  constructor
  · intro hf X Y p hp
    exact (HasLiftingProperty.iff_op (i := p) (p := relativeMatchingMap j f)).2
      ((HasLiftingProperty.iff_of_arrow_iso_left (latchingIsoOppositeMatching j f) _).1 (hf p.op hp))
  · intro hf X Y p hp
    exact (HasLiftingProperty.iff_of_arrow_iso_left (latchingIsoOppositeMatching j f) _).2
      ((HasLiftingProperty.iff_unop ((relativeMatchingMap j f).op) p).2 (hf p.unop hp))

include hJ in
/-- HTT A.2.9.24(ii). An injective fibration is detected by the original relative
matching pullback maps. -/
theorem injectiveFibrations_iff_relativeMatchingMap :
    injectiveFibrations Jᵒᵖ A f ↔ ∀ j, Fibration (relativeMatchingMap j f) := by
  unfold injectiveFibrations injectiveCofibrations diagramWeakEquivalences
  have heq : (cofibrations A).functorCategory Jᵒᵖ ⊓ (weakEquivalences A).functorCategory Jᵒᵖ =
      (trivialCofibrations A).functorCategory Jᵒᵖ := by
    ext X Y p
    exact ⟨fun h j ↦ ⟨h.1 j, h.2 j⟩, fun h ↦ ⟨fun j ↦ (h j).1, fun j ↦ (h j).2⟩⟩
  rw [heq, diagram_rlp_iff hJ]
  simp only [trivialCofibrations_rlp, fibration_iff]

include hJ in
/-- The trivial injective fibration criterion of HTT A.2.9.24(ii), expressed
as the lifting class against all injective cofibrations. -/
theorem injectiveCofibrations_rlp_iff_relativeMatchingMap :
    (injectiveCofibrations Jᵒᵖ A).rlp f ↔ ∀ j,
      Fibration (relativeMatchingMap j f) ∧ WeakEquivalence (relativeMatchingMap j f) := by
  rw [injectiveCofibrations, diagram_rlp_iff hJ]
  simp only [cofibrations_rlp, fibration_iff, weakEquivalence_iff]
  rfl

end InjectiveFibrations

end
end HigherToposTheory.WellOrderedDiagram
