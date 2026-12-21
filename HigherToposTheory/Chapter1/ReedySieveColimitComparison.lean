module

public import HigherToposTheory.Chapter1.ReedyCategory
public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Widesubcategory

import Mathlib.Order.Zorn

/-!
# Relative latching maps on sieves of a right Reedy slice

[HTT Lemma A.2.9.20](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=859),
April 2017, printed pp. 841–842. The corrected statement assumes that all
distinguished right endomorphisms are identities. Under the printed definition
of a Reedy category this additional assumption is necessary, as shown in
`Examples/ReedyModelCounterexample.lean`.
-/

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra

universe u v w z

namespace HigherToposTheory.ReedyCategory

variable {J : Type u} [Category.{v} J]

instance rightIsMultiplicative (R : ReedyCategory J) : R.right.IsMultiplicative where
  id_mem a := (R.factorizationSystem.right_iff _).2 fun _ _ i _ ↦
    hasUniqueLiftingProperty_iff.mpr fun {f g} sq ↦
      ⟨g, ⟨by simpa using sq.w.symm, Category.comp_id _⟩,
        fun k hk ↦ (Category.comp_id k).symm.trans hk.2⟩
  comp_mem p q hp hq := (R.factorizationSystem.right_iff _).2 fun _ _ i hi ↦
    hasUniqueLiftingProperty_iff.mpr fun {f g} sq ↦ by
      obtain ⟨d, hd, hdUnique⟩ := hasUniqueLiftingProperty_iff.mp
        ((R.factorizationSystem.right_iff q).mp hq i hi)
        (show CommSq (f ≫ p) i q g from ⟨by simpa only [Category.assoc] using sq.w⟩)
      obtain ⟨e, he, heUnique⟩ := hasUniqueLiftingProperty_iff.mp
        ((R.factorizationSystem.right_iff p).mp hp i hi)
        (show CommSq f i p d from ⟨hd.1.symm⟩)
      refine ⟨e, ⟨he.1, by rw [← Category.assoc, he.2, hd.2]⟩, ?_⟩
      intro k hk
      apply heUnique
      exact ⟨hk.1, hdUnique (k ≫ p)
        ⟨by rw [← Category.assoc, hk.1], by simpa only [Category.assoc] using hk.2⟩⟩

/-- The original slice in the wide subcategory of distinguished right maps. -/
abbrev RightSlice (R : ReedyCategory J) (j : J) :=
  Over (T := WideSubcategory R.right) ⟨j⟩

/-- The domain of each distinguished arrow in the original category. -/
abbrev rightSliceDomain (R : ReedyCategory J) (j : J) : R.RightSlice j ⥤ J :=
  Over.forget _ ⋙ wideSubcategoryInclusion R.right

/-- The latching index of A.2.9.7 excludes arrows whose domain equals the
object, including distinguished endomorphisms under the printed definition. -/
def latchingObjects (R : ReedyCategory J) (j : J) : ObjectProperty (R.RightSlice j) :=
  fun a ↦ a.left.obj ≠ j

/-- A predecessor-closed full subcategory of the original right slice. -/
def IsRightSieve {R : ReedyCategory J} {j : J} (I : ObjectProperty (R.RightSlice j)) : Prop :=
  ∀ ⦃a b⦄, (a ⟶ b) → I b → I a

variable {A : Type w} [Category.{z} A]
variable {R : ReedyCategory J} {j : J}
variable (F G : J ⥤ A)

/-- Restriction along the actual domains of the objects in a right sieve. -/
abbrev rightSieveDiagram (I : ObjectProperty (R.RightSlice j)) : I.FullSubcategory ⥤ A :=
  (I.ι ⋙ R.rightSliceDomain j) ⋙ F

section Maps

variable [HasColimitsOfSize.{v, max u v} A]

/-- The actual leg on colimits induced by inclusion of two right sieves. -/
noncomputable def rightSieveInclusionMap {I' I : ObjectProperty (R.RightSlice j)}
    (h : ∀ a, I' a → I a) :
    colimit (rightSieveDiagram F I') ⟶ colimit (rightSieveDiagram F I) :=
  colimit.pre (rightSieveDiagram F I) (ObjectProperty.ιOfLE h)

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
theorem rightSieveInclusionMap_ι {I' I : ObjectProperty (R.RightSlice j)}
    (h : ∀ a, I' a → I a) (a : I'.FullSubcategory) :
    colimit.ι (rightSieveDiagram F I') a ≫ rightSieveInclusionMap F h =
      colimit.ι (rightSieveDiagram F I) ⟨a.obj, h _ a.property⟩ :=
  by
    unfold rightSieveInclusionMap
    exact colimit.ι_pre (rightSieveDiagram F I) (ObjectProperty.ιOfLE h) a

variable {F G}

/-- The map on colimits of right sieve diagrams supplied by the given
natural transformation. -/
noncomputable def rightSieveColimitMap (f : F ⟶ G)
    (I : ObjectProperty (R.RightSlice j)) :
    colimit (rightSieveDiagram F I) ⟶ colimit (rightSieveDiagram G I) :=
  colimMap (Functor.whiskerLeft (I.ι ⋙ R.rightSliceDomain j) f)

@[reassoc (attr := simp)]
theorem rightSieveColimitMap_ι (f : F ⟶ G)
    (I : ObjectProperty (R.RightSlice j)) (a : I.FullSubcategory) :
    colimit.ι (rightSieveDiagram F I) a ≫ rightSieveColimitMap f I =
      f.app a.obj.left.obj ≫ colimit.ι (rightSieveDiagram G I) a :=
  by
    unfold rightSieveColimitMap
    exact colimit.ι_map _ _

/-- The inclusion of the two right sieve diagrams commutes with the given map. -/
theorem rightSieveSquare (f : F ⟶ G)
    {I' I : ObjectProperty (R.RightSlice j)} (h : ∀ a, I' a → I a) :
    rightSieveInclusionMap F h ≫ rightSieveColimitMap f I =
      rightSieveColimitMap f I' ≫ rightSieveInclusionMap G h := by
  apply colimit.hom_ext
  intro a
  rw [rightSieveInclusionMap_ι_assoc, rightSieveColimitMap_ι, rightSieveColimitMap_ι_assoc]
  calc
    _ = f.app _ ≫ (colimit.ι (rightSieveDiagram G I') a ≫ rightSieveInclusionMap G h) :=
      congrArg (fun k ↦ f.app _ ≫ k) (rightSieveInclusionMap_ι G h a).symm
    _ = _ := (Category.assoc _ _ _).symm

/-- The original comparison `χ` from the pushout of the restricted
diagram colimits to the colimit of the larger restriction of `G`. -/
noncomputable def rightSieveComparison [HasPushouts A] (f : F ⟶ G)
    {I' I : ObjectProperty (R.RightSlice j)} (h : ∀ a, I' a → I a) :
    pushout (rightSieveInclusionMap F h) (rightSieveColimitMap f I') ⟶
      colimit (rightSieveDiagram G I) :=
  pushout.desc (rightSieveColimitMap f I) (rightSieveInclusionMap G h) (rightSieveSquare f h)

/-- The latching map induced by applying a diagram to the distinguished
right arrows into the given object. -/
noncomputable def latchingMap (F : J ⥤ A) (R : ReedyCategory J) (j : J) :
    colimit (rightSieveDiagram F (R.latchingObjects j)) ⟶ F.obj j :=
  colimit.desc (rightSieveDiagram F (R.latchingObjects j))
    { pt := F.obj j
      ι :=
        { app := fun a ↦ F.map a.obj.hom.hom
          naturality := fun a b g ↦ by
            change F.map g.hom.left.hom ≫ F.map b.obj.hom.hom =
              F.map a.obj.hom.hom ≫ 𝟙 (F.obj j)
            rw [Category.comp_id, ← Functor.map_comp]
            exact congrArg (fun t ↦ F.map t.hom) (Over.w g.hom) } }

@[reassoc (attr := simp)]
theorem latchingMap_ι (F : J ⥤ A) (R : ReedyCategory J) (j : J)
    (a : (R.latchingObjects j).FullSubcategory) :
    colimit.ι (rightSieveDiagram F (R.latchingObjects j)) a ≫ latchingMap F R j = F.map a.obj.hom.hom :=
  colimit.ι_desc _ _

/-- The given map acts naturally on each original latching map. -/
theorem latchingSquare (f : F ⟶ G) (R : ReedyCategory J) (j : J) :
    latchingMap F R j ≫ f.app j =
      rightSieveColimitMap f (R.latchingObjects j) ≫ latchingMap G R j := by
  apply colimit.hom_ext
  intro a
  rw [latchingMap_ι_assoc, rightSieveColimitMap_ι_assoc]
  have he := (Category.assoc (f.app a.obj.left.obj)
    (colimit.ι (rightSieveDiagram G (R.latchingObjects j)) a) (latchingMap G R j)).trans
      (congrArg (fun k ↦ f.app a.obj.left.obj ≫ k) (latchingMap_ι G R j a))
  exact (f.naturality a.obj.hom.hom).trans he.symm

/-- The original relative latching map at an object of the Reedy category. -/
noncomputable def relativeLatchingMap [HasPushouts A] (f : F ⟶ G) (R : ReedyCategory J) (j : J) :
    pushout (latchingMap F R j) (rightSieveColimitMap f (R.latchingObjects j)) ⟶ G.obj j :=
  pushout.desc (f.app j) (latchingMap G R j) (latchingSquare f R j)

end Maps

private theorem over_eq_of_eq_domain
    (hend : ∀ (x : J) (e : x ⟶ x), R.right e → e = 𝟙 x)
    {a b : R.RightSlice j} (g : a ⟶ b) (h : a.left.obj = b.left.obj) :
    a = b := by
  obtain ⟨wa, fa, rfl⟩ := Over.mk_surjective a
  obtain ⟨wb, fb, rfl⟩ := Over.mk_surjective b
  have e : wa = wb := WideSubcategory.ext h
  subst wb
  have hg : g.left = 𝟙 wa := WideSubcategory.hom_ext R.right (hend _ _ g.left.2)
  have hfac := Over.w g
  change g.left ≫ fb = fa at hfac
  rw [hg] at hfac
  exact congrArg Over.mk ((Category.id_comp fb).symm.trans hfac).symm

private theorem id_of_over_endomorphism
    (hend : ∀ (x : J) (e : x ⟶ x), R.right e → e = 𝟙 x)
    (a : R.RightSlice j) (g : a ⟶ a) : g = 𝟙 a :=
  Over.OverMorphism.ext (WideSubcategory.hom_ext R.right (hend _ _ g.left.2))

section LiftExtension

variable {D : Type*} [Category D] {P Q : D ⥤ A}
  {X Y : A} (f : P ⟶ Q) (p : X ⟶ Y)
  (top : P ⟶ (Functor.const D).obj X) (bottom : Q ⟶ (Functor.const D).obj Y)

private structure PartialLift where
  dom : Set D
  closed {a b : D} (k : a ⟶ b) (hb : b ∈ dom) : a ∈ dom
  value (a : D) (ha : a ∈ dom) : Q.obj a ⟶ X
  left (a : D) (ha : a ∈ dom) : f.app a ≫ value a ha = top.app a
  right (a : D) (ha : a ∈ dom) : value a ha ≫ p = bottom.app a
  natural {a b : D} (k : a ⟶ b) (hb : b ∈ dom) :
    Q.map k ≫ value b hb = value a (closed k hb)

namespace PartialLift

variable {f p top bottom}

private def Extends (s t : PartialLift f p top bottom) : Prop :=
  ∃ hsub : s.dom ⊆ t.dom, ∀ a ha, s.value a ha = t.value a (hsub ha)

private theorem Extends.refl (s : PartialLift f p top bottom) : s.Extends s :=
  ⟨fun _ h ↦ h, fun _ _ ↦ rfl⟩

private theorem Extends.trans {s t u : PartialLift f p top bottom}
    (hst : s.Extends t) (htu : t.Extends u) : s.Extends u :=
  ⟨fun _ h ↦ htu.1 (hst.1 h), fun a ha ↦ (hst.2 a ha).trans (htu.2 a _)⟩

private theorem exists_maximal_extension (initial : PartialLift f p top bottom) :
    ∃ s, initial.Extends s ∧ ∀ t, s.Extends t → t.dom ⊆ s.dom := by
  classical
  let B := {s : PartialLift f p top bottom // initial.Extends s}
  let : Nonempty B := ⟨⟨initial, Extends.refl initial⟩⟩
  let le (s t : B) := s.val.Extends t.val
  let : Std.Refl le := ⟨fun s ↦ Extends.refl s.val⟩
  have upper (c : Set B) (hc : IsChain le c) (hne : c.Nonempty) :
      ∃ u, ∀ t ∈ c, le t u := by
    -- A chain of compatible lifts has the union of its domains as an upper bound.
    let dom : Set D := {a | ∃ s ∈ c, a ∈ s.val.dom}
    let select (a : D) (ha : a ∈ dom) : B := ha.choose
    let value (a : D) (ha : a ∈ dom) : Q.obj a ⟶ X :=
      (select a ha).val.value a ha.choose_spec.2
    have value_eq (s : B) (hs : s ∈ c) (a : D) (ha : a ∈ s.val.dom) (hd : a ∈ dom) :
        value a hd = s.val.value a ha := by
      let x : B := select a hd
      have hx : x ∈ c := hd.choose_spec.1
      have hax : a ∈ x.val.dom := hd.choose_spec.2
      change x.val.value a hax = _
      rcases hc.total hx hs with e | e
      · exact e.2 a hax
      · exact (e.2 a ha).symm
    let u : PartialLift f p top bottom :=
      { dom := dom
        closed := fun k ⟨s, hs, hb⟩ ↦ ⟨s, hs, s.val.closed k hb⟩
        value := value
        left := fun a ⟨s, hs, ha⟩ ↦ by
          rw [value_eq s hs a ha _, s.val.left]
        right := fun a ⟨s, hs, ha⟩ ↦ by
          rw [value_eq s hs a ha _, s.val.right]
        natural := fun {a b} k ⟨s, hs, hb⟩ ↦ by
          rw [value_eq s hs b hb _, value_eq s hs a (s.val.closed k hb) _, s.val.natural] }
    have le_u (s : B) (hs : s ∈ c) : s.val.Extends u :=
      ⟨fun _ ha ↦ ⟨s, hs, ha⟩, fun a ha ↦ (value_eq s hs a ha _).symm⟩
    obtain ⟨x, hx⟩ := hne
    exact ⟨⟨u, x.property.trans (le_u x hx)⟩, le_u⟩
  obtain ⟨s, hmax⟩ := exists_maximal_of_nonempty_chains_bounded upper (fun h k ↦ Extends.trans h k)
  exact ⟨s.val, s.property, fun t ht ↦ (hmax (⟨t, s.property.trans ht⟩ : B) ht).1⟩

end PartialLift

end LiftExtension

section SieveLifting

variable {F G} [HasColimitsOfSize.{v, max u v} A] [HasPushouts A]

private abbrev alongSieve (I : ObjectProperty (R.RightSlice j)) (f : F ⟶ G) :
    rightSieveDiagram F I ⟶ rightSieveDiagram G I :=
  Functor.whiskerLeft (I.ι ⋙ R.rightSliceDomain j) f

set_option backward.isDefEq.respectTransparency false in
private theorem exists_extend_at
    {I : ObjectProperty (R.RightSlice j)} (hI : IsRightSieve I)
    (hend : ∀ (x : J) (e : x ⟶ x), R.right e → e = 𝟙 x)
    (f : F ⟶ G) {X Y : A} (p : X ⟶ Y)
    (top : rightSieveDiagram F I ⟶ (Functor.const I.FullSubcategory).obj X)
    (bottom : rightSieveDiagram G I ⟶ (Functor.const I.FullSubcategory).obj Y)
    (hcomm : ∀ a, top.app a ≫ p = f.app a.obj.left.obj ≫ bottom.app a)
    (s : PartialLift (alongSieve I f) p top bottom)
    (a : I.FullSubcategory) (ha : a ∉ s.dom)
    (hpre : ∀ {b : I.FullSubcategory}, b ≠ a → (b ⟶ a) → b ∈ s.dom)
    (hlift : HasLiftingProperty (relativeLatchingMap f R a.obj.left.obj) p) :
    ∃ t, s.Extends t ∧ a ∈ t.dom := by
  classical
  let x := a.obj.left.obj
  let L := (R.latchingObjects x).FullSubcategory
  let intoBase (k : L) : ((Over.map a.obj.hom).obj k.obj) ⟶ a.obj :=
    Over.homMk k.obj.hom rfl
  let reach : L ⥤ I.FullSubcategory :=
    I.lift ((R.latchingObjects x).ι ⋙ Over.map a.obj.hom) (fun k ↦ hI (intoBase k) a.property)
  let into (k : L) : reach.obj k ⟶ a := ObjectProperty.homMk (intoBase k)
  have past (k : L) : reach.obj k ∈ s.dom :=
    hpre (fun e ↦ k.property (congrArg (fun b : I.FullSubcategory ↦ b.obj.left.obj) e))
      (into k)
  let gL : colimit (rightSieveDiagram G (R.latchingObjects x)) ⟶ X :=
    colimit.desc _
      { pt := X
        ι :=
          { app := fun k ↦ s.value (reach.obj k) (past k)
            naturality := fun b c g ↦ by
              exact (s.natural (reach.map g) (past c)).trans (Category.comp_id _).symm } }
  have gL_ι (k : L) :
      colimit.ι (rightSieveDiagram G (R.latchingObjects x)) k ≫ gL = s.value (reach.obj k) (past k) :=
    colimit.ι_desc _ _
  have top_natur {b c : I.FullSubcategory} (g : b ⟶ c) :
      F.map g.hom.left.hom ≫ top.app c = top.app b := by
    exact (top.naturality g).trans (Category.comp_id _)
  have bottom_natur {b c : I.FullSubcategory} (g : b ⟶ c) :
      G.map g.hom.left.hom ≫ bottom.app c = bottom.app b := by
    exact (bottom.naturality g).trans (Category.comp_id _)
  have htop :
      latchingMap F R x ≫ top.app a =
        rightSieveColimitMap f (R.latchingObjects x) ≫ gL := by
    apply colimit.hom_ext
    intro k
    rw [latchingMap_ι_assoc, rightSieveColimitMap_ι_assoc]
    have he := (Category.assoc (f.app k.obj.left.obj)
      (colimit.ι (rightSieveDiagram G (R.latchingObjects x)) k) gL).trans
        (congrArg (fun t ↦ f.app k.obj.left.obj ≫ t) (gL_ι k))
    exact (top_natur (into k)).trans
      ((he.trans (s.left (reach.obj k) (past k))).symm)
  let ltop := pushout.desc (top.app a) gL htop
  let sq : CommSq ltop (relativeLatchingMap f R x) p (bottom.app a) :=
    ⟨by
      apply pushout.hom_ext
      · simpa only [ltop, relativeLatchingMap, pushout.inl_desc_assoc] using hcomm a
      · simp only [ltop, relativeLatchingMap, pushout.inr_desc_assoc]
        apply colimit.hom_ext
        intro k
        rw [← Category.assoc, gL_ι, latchingMap_ι_assoc, s.right (reach.obj k) (past k)]
        exact (bottom_natur (into k)).symm⟩
  let : sq.HasLift := hlift.sq_hasLift sq
  let l : G.obj x ⟶ X := sq.lift
  have left_l : f.app x ≫ l = top.app a := by
    have h := pushout.inl _ _ ≫= sq.fac_left
    simpa only [← Category.assoc, relativeLatchingMap, pushout.inl_desc, ltop, l] using h
  have right_l : l ≫ p = bottom.app a := sq.fac_right
  have latching_l (k : L) :
      G.map k.obj.hom.hom ≫ l = s.value (reach.obj k) (past k) := by
    have h := pushout.inr _ _ ≫= sq.fac_left
    have he : latchingMap G R x ≫ l = gL := by
      simpa only [← Category.assoc, relativeLatchingMap, pushout.inr_desc, ltop, l] using h
    exact (latchingMap_ι_assoc G R x k l).symm.trans
      ((congrArg (fun t ↦ colimit.ι (rightSieveDiagram G (R.latchingObjects x)) k ≫ t) he).trans (gL_ι k))
  have incoming_l {b : I.FullSubcategory} (g : b ⟶ a) (hb : b ∈ s.dom) :
      G.map g.hom.left.hom ≫ l = s.value b hb := by
    have hne : b.obj.left.obj ≠ x := fun h ↦
      ha (show a ∈ s.dom from (ObjectProperty.FullSubcategory.ext (over_eq_of_eq_domain hend g.hom h)) ▸ hb)
    let k : L := ⟨Over.mk g.hom.left, hne⟩
    let e : reach.obj k ⟶ b :=
      ObjectProperty.homMk (Over.homMk (𝟙 _) (by
        change 𝟙 _ ≫ b.obj.hom = g.hom.left ≫ a.obj.hom
        rw [Category.id_comp, Over.w]))
    have he := s.natural e hb
    change G.map (𝟙 _) ≫ s.value b hb = s.value (reach.obj k) _ at he
    rw [G.map_id, Category.id_comp] at he
    exact (latching_l k).trans he.symm
  let dom := insert a s.dom
  let value (b : I.FullSubcategory) (hb : b ∈ dom) : G.obj b.obj.left.obj ⟶ X :=
    if h : b = a then eqToHom (congrArg (fun k : I.FullSubcategory ↦ G.obj k.obj.left.obj) h) ≫ l
    else s.value b ((Set.mem_insert_iff.1 hb).resolve_left h)
  have same (b : I.FullSubcategory) (hb : b ∈ s.dom) : value b (Set.mem_insert_of_mem _ hb) = s.value b hb := by
    have h : b ≠ a := fun e ↦ ha (e ▸ hb)
    simp only [value, dite_eq_right h]
  have at_a : value a (Set.mem_insert a _) = l := by
    simp only [value, dite_eq_left rfl, eqToHom_refl, Category.id_comp]
  let t : PartialLift (alongSieve I f) p top bottom :=
    { dom := dom
      closed := fun {b c} g hc ↦ by
        rcases Set.mem_insert_iff.1 hc with e | hc
        · subst c
          by_cases h : b = a
          · exact Set.mem_insert_iff.2 (Or.inl h)
          · exact Set.mem_insert_of_mem _ (hpre h g)
        · exact Set.mem_insert_of_mem _ (s.closed g hc)
      value := value
      left := fun b hb ↦ by
        rcases Set.mem_insert_iff.1 hb with e | hb
        · subst b
          rw [at_a]
          exact left_l
        · rw [same b hb]
          exact s.left b hb
      right := fun b hb ↦ by
        rcases Set.mem_insert_iff.1 hb with e | hb
        · subst b
          rw [at_a]
          exact right_l
        · rw [same b hb]
          exact s.right b hb
      natural := fun {b c} g hc ↦ by
        rcases Set.mem_insert_iff.1 hc with e | hc
        · subst c
          rw [at_a]
          by_cases h : b = a
          · subst b
            have hg : g = 𝟙 _ := by
              apply ObjectProperty.hom_ext _
              exact id_of_over_endomorphism hend _ g.hom
            subst g
            exact (congrArg (· ≫ l) ((rightSieveDiagram G I).map_id a)).trans
              ((Category.id_comp l).trans at_a.symm)
          · rw [same b (hpre h g)]
            exact incoming_l g (hpre h g)
        · rw [same c hc, same b (s.closed g hc)]
          exact s.natural g hc }
  exact ⟨t, ⟨fun _ h ↦ Set.mem_insert_of_mem _ h, fun b hb ↦ (same b hb).symm⟩,
    Set.mem_insert a _⟩

set_option backward.isDefEq.respectTransparency false in
/-- A lift against the target map for every original relative latching
comparison gives a lift against the actual sieve comparison. -/
theorem hasLiftingProperty_rightSieveComparison
    {I' I : ObjectProperty (R.RightSlice j)} (h' : IsRightSieve I') (hI : IsRightSieve I)
    (h : ∀ a, I' a → I a)
    (hend : ∀ (x : J) (e : x ⟶ x), R.right e → e = 𝟙 x)
    (f : F ⟶ G) {X Y : A} (p : X ⟶ Y)
    (hL : ∀ a, I a → HasLiftingProperty (relativeLatchingMap f R a.left.obj) p) :
    HasLiftingProperty (rightSieveComparison f h) p := by
  classical
  refine ⟨fun {α β} sq ↦ ?_⟩
  let top : rightSieveDiagram F I ⟶ (Functor.const I.FullSubcategory).obj X :=
    (colimit.cocone _).ι ≫ (Functor.const _).map (pushout.inl _ _ ≫ α)
  let bottom : rightSieveDiagram G I ⟶ (Functor.const I.FullSubcategory).obj Y :=
    (colimit.cocone _).ι ≫ (Functor.const _).map β
  let initialValue (b : I.FullSubcategory) (hb : I' b.obj) : G.obj b.obj.left.obj ⟶ X :=
    colimit.ι (rightSieveDiagram G I') ⟨b.obj, hb⟩ ≫ pushout.inr _ _ ≫ α
  have ht (a : I.FullSubcategory) : top.app a =
      colimit.ι (rightSieveDiagram F I) a ≫ pushout.inl _ _ ≫ α := rfl
  have hb (a : I.FullSubcategory) : bottom.app a =
      colimit.ι (rightSieveDiagram G I) a ≫ β := rfl
  have hcomm (a : I.FullSubcategory) : top.app a ≫ p = f.app a.obj.left.obj ≫ bottom.app a := by
    rw [ht, hb, Category.assoc, Category.assoc, sq.w]
    rw [rightSieveComparison, pushout.inl_desc_assoc, rightSieveColimitMap_ι_assoc]
    exact Category.assoc _ _ _
  let initial : PartialLift (alongSieve I f) p top bottom :=
    { dom := {b | I' b.obj}
      closed := fun g hc ↦ h' g.hom hc
      value := initialValue
      left := fun a ha ↦ by
        change f.app a.obj.left.obj ≫ initialValue a ha = top.app a
        rw [ht, show initialValue a ha =
          colimit.ι (rightSieveDiagram G I') ⟨a.obj, ha⟩ ≫ pushout.inr _ _ ≫ α from rfl]
        rw [← Category.assoc (f.app a.obj.left.obj)
          (colimit.ι (rightSieveDiagram G I') ⟨a.obj, ha⟩)]
        have e := rightSieveColimitMap_ι f I' ⟨a.obj, ha⟩
        refine (congrArg (fun k ↦ k ≫ pushout.inr _ _ ≫ α) e.symm).trans ?_
        rw [Category.assoc, ← pushout.condition_assoc, rightSieveInclusionMap_ι_assoc]
      right := fun a ha ↦ by
        change initialValue a ha ≫ p = bottom.app a
        rw [hb, show initialValue a ha =
          colimit.ι (rightSieveDiagram G I') ⟨a.obj, ha⟩ ≫ pushout.inr _ _ ≫ α from rfl]
        rw [Category.assoc, Category.assoc, sq.w, rightSieveComparison, pushout.inr_desc_assoc,
          rightSieveInclusionMap_ι_assoc]
      natural := fun {b c} g hc ↦ by
        let g' : (⟨b.obj, h' g.hom hc⟩ : I'.FullSubcategory) ⟶ ⟨c.obj, hc⟩ :=
          ObjectProperty.homMk g.hom
        change (rightSieveDiagram G I').map g' ≫
          colimit.ι (rightSieveDiagram G I') ⟨c.obj, hc⟩ ≫ pushout.inr _ _ ≫ α =
            colimit.ι (rightSieveDiagram G I') ⟨b.obj, h' g.hom hc⟩ ≫ pushout.inr _ _ ≫ α
        rw [colimit.w_assoc] }
  obtain ⟨s, hs, hmax⟩ := initial.exists_maximal_extension
  have all (a : I.FullSubcategory) : a ∈ s.dom := by
    by_contra ha
    let ord := InvImage (reedyStep R.left R.right) (fun b : I.FullSubcategory ↦ b.obj.left.obj)
    have wf : WellFounded ord := InvImage.wf _ R.wellFounded_step
    obtain ⟨b, hb', hmin⟩ := wf.has_min s.domᶜ ⟨a, ha⟩
    have hpred {c : I.FullSubcategory} (hne : c ≠ b) (g : c ⟶ b) : c ∈ s.dom := by
      by_contra hc
      apply hmin c hc
      apply (reedyStep_iff).2
      exact ⟨fun he ↦ hne (ObjectProperty.FullSubcategory.ext (over_eq_of_eq_domain hend g.hom he)),
          Or.inl ⟨g.hom.left.hom, g.hom.left.property⟩⟩
    obtain ⟨t, ht, htb⟩ := exists_extend_at hI hend f p top bottom hcomm s b hb' hpred
      (hL b.obj b.property)
    exact hb' (hmax t ht htb)
  let d : colimit (rightSieveDiagram G I) ⟶ X :=
    colimit.desc _
      { pt := X
        ι :=
          { app := fun a ↦ s.value a (all a)
            naturality := fun a b g ↦ (s.natural g (all b)).trans (Category.comp_id _).symm } }
  have d_ι (a : I.FullSubcategory) :
      colimit.ι (rightSieveDiagram G I) a ≫ d = s.value a (all a) := colimit.ι_desc _ _
  refine CommSq.HasLift.mk' ⟨d, ?_, ?_⟩
  · apply pushout.hom_ext
    · rw [rightSieveComparison, pushout.inl_desc_assoc]
      apply colimit.hom_ext
      intro a
      rw [rightSieveColimitMap_ι_assoc, Category.assoc (f.app a.obj.left.obj), d_ι]
      exact s.left a (all a)
    · rw [rightSieveComparison, pushout.inr_desc_assoc]
      apply colimit.hom_ext
      intro a
      rw [rightSieveInclusionMap_ι_assoc, d_ι]
      exact (hs.2 ⟨a.obj, h _ a.property⟩ a.property).symm
  · apply colimit.hom_ext
    intro a
    rw [← Category.assoc, d_ι]
    exact s.right a (all a)

variable [ModelCategory A]

/-- Corrected HTT Lemma A.2.9.20(a). Cofibration relative latching maps
give a cofibration on the original comparison of the two sieve colimits. -/
theorem cofibration_rightSieveComparison
    {I' I : ObjectProperty (R.RightSlice j)} (h' : IsRightSieve I') (hI : IsRightSieve I)
    (h : ∀ a, I' a → I a)
    (hend : ∀ (x : J) (e : x ⟶ x), R.right e → e = 𝟙 x) (f : F ⟶ G)
    (hL : ∀ a, I a → cofibrations A (relativeLatchingMap f R a.left.obj)) :
    cofibrations A (rightSieveComparison f h) := by
  rw [← trivialFibrations_llp]
  intro X Y p hp
  apply hasLiftingProperty_rightSieveComparison h' hI h hend f p
  intro a ha
  have hlocal := hL a ha
  rw [← trivialFibrations_llp] at hlocal
  exact hlocal _ hp

/-- Corrected HTT Lemma A.2.9.20(b), on the same original diagrams and map
as the cofibration clause. -/
theorem trivialCofibration_rightSieveComparison
    {I' I : ObjectProperty (R.RightSlice j)} (h' : IsRightSieve I') (hI : IsRightSieve I)
    (h : ∀ a, I' a → I a)
    (hend : ∀ (x : J) (e : x ⟶ x), R.right e → e = 𝟙 x) (f : F ⟶ G)
    (hL : ∀ a, I a → trivialCofibrations A (relativeLatchingMap f R a.left.obj)) :
    trivialCofibrations A (rightSieveComparison f h) := by
  rw [← fibrations_llp]
  intro X Y p hp
  apply hasLiftingProperty_rightSieveComparison h' hI h hend f p
  intro a ha
  have hlocal := hL a ha
  rw [← fibrations_llp] at hlocal
  exact hlocal _ hp

end SieveLifting

end HigherToposTheory.ReedyCategory
