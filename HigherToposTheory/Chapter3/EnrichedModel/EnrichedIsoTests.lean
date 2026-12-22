module

public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedHomTests
public import HigherToposTheory.Chapter3.EnrichedModel.FilteredEnrichedWeakEquivalences
public import HigherToposTheory.Chapter3.EnrichedModel.LocalizedPoints
public import HigherToposTheory.Chapter3.EnrichedModel.TypeTests

@[expose] public section

open CategoryTheory Limits ConcreteCategory MonoidalCategory HomotopicalAlgebra MorphismProperty

universe w u

namespace HigherToposTheory.EnrichedModel

noncomputable section

attribute [local instance] enrichedCategory

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [ModelCategory V]

abbrev forwardPoints : Pairs V ⥤ Type w :=
  pairHoms ⋙ localizedPoints (𝟙_ V)

def swapPair : pairs (V := V) ⟶ pairs where
  app _ := ↾fun x ↦ (x.2,x.1)
  naturality _ _ _ := rfl

def diagPair (fst : Bool) : pairs (V := V) ⟶ pairs where
  app _ := ↾fun x ↦ match fst with
    | true => (x.1,x.1)
    | false => (x.2,x.2)
  naturality _ _ _ := by cases fst <;> rfl

abbrev swapped : Pairs V ⥤ Pairs V :=
  elementTransform (F := 𝟭 _) swapPair

abbrev diagonal (fst : Bool) : Pairs V ⥤ Pairs V :=
  elementTransform (F := 𝟭 _) (diagPair fst)

abbrev backwardPoints : Pairs V ⥤ Type w := swapped ⋙ forwardPoints

abbrev endPoints (fst : Bool) : Pairs V ⥤ Type w := diagonal fst ⋙ forwardPoints

abbrev inversePairCandidates : Pairs V ⥤ Type w :=
  testProduct forwardPoints backwardPoints

/-- The unit-shaped maps after change of enrichment, compared to the ordinary
model-localization points. The equality also compares the original maps. -/
structure LocalizedUnitComparison {H : Type*} [Category* H] [MonoidalCategory H]
    (L : V ⥤ H) where
  homEquiv (X : V) : (𝟙_ H ⟶ L.obj X) ≃ smallLocalizedHom (𝟙_ V) X
  map_homEquiv {X Y : V} (f : X ⟶ Y) (a : 𝟙_ H ⟶ L.obj X) :
    (localizedPoints (𝟙_ V)).map f (homEquiv X a) = homEquiv Y (a ≫ L.map f)

namespace LocalizedIsoTests

variable {H : Type*} [Category* H] [MonoidalCategory H]
  (L : V ⥤ H) [L.LaxMonoidal]

abbrev HoEnr (C : Enr (V := V)) := ForgetEnrichment H (TransportEnrichment L C)

abbrev toHo (C : Enr (V := V)) (a : C) : HoEnr L C :=
  ForgetEnrichment.of H (C := TransportEnrichment L C) a

variable {L} (S : LocalizedUnitComparison L)

def hoHomEquiv (C : Enr (V := V)) (x y : C) :
    (toHo L C x ⟶ toHo L C y) ≃ smallLocalizedHom (𝟙_ V) (x ⟶[V] y) :=
  S.homEquiv (x ⟶[V] y)

set_option backward.isDefEq.respectTransparency false in
theorem forwardPoints_map {C D : Enr (V := V)} (F : C ⟶ D) (a b : C) (c d : D)
    (e : F.obj a = c) (e' : F.obj b = d) (x : toHo L C a ⟶ toHo L C b) :
    forwardPoints.map (onPair F (a,b) (c,d) (Prod.ext e e')) (hoHomEquiv S C a b x) =
      hoHomEquiv S D c d
        (eqToHom (C := HoEnr L D) e.symm ≫ (forgetAlong L F).map x ≫ eqToHom (C := HoEnr L D) e') := by
  subst c d
  change (localizedPoints (𝟙_ V)).map
      (pairHoms.map (onPair F (a,b) (F.obj a,F.obj b) rfl)) (hoHomEquiv S C a b x) = _
  rw [pairHoms_map_rfl]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact S.map_homEquiv (F.map a b) (ForgetEnrichment.homTo H x)

private theorem forwardPoints_map_hom {p q : Pairs V} (m : p ⟶ q)
    (x : toHo L p.obj p.val.1 ⟶ toHo L p.obj p.val.2) :
    forwardPoints.map m (hoHomEquiv S p.obj p.val.1 p.val.2 x) =
      hoHomEquiv S q.obj q.val.1 q.val.2
        (eqToHom (C := HoEnr L q.obj) (congrArg Prod.fst m.map_val).symm ≫
          (forgetAlong L m.hom).map x ≫ eqToHom (C := HoEnr L q.obj) (congrArg Prod.snd m.map_val)) :=
  forwardPoints_map S m.hom p.val.1 p.val.2 q.val.1 q.val.2
    (congrArg Prod.fst m.map_val) (congrArg Prod.snd m.map_val) x

set_option backward.isDefEq.respectTransparency false in
omit [ModelCategory V] in
private theorem compose_map_pair {C D : Enr (V := V)} (F : C ⟶ D) {a b : C} {c d : D}
    (e : F.obj a = c) (e' : F.obj b = d)
    (x : toHo L C a ⟶ toHo L C b) (y : toHo L C b ⟶ toHo L C a) :
    (eqToHom (C := HoEnr L D) e.symm ≫ (forgetAlong L F).map x ≫ eqToHom (C := HoEnr L D) e') ≫
      (eqToHom (C := HoEnr L D) e'.symm ≫ (forgetAlong L F).map y ≫ eqToHom (C := HoEnr L D) e) =
    eqToHom (C := HoEnr L D) e.symm ≫ (forgetAlong L F).map (x ≫ y) ≫ eqToHom (C := HoEnr L D) e := by
  subst c d
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Functor.map_comp]

set_option backward.isDefEq.respectTransparency false in
def composeCandidates (fst : Bool) : inversePairCandidates (V := V) ⟶ endPoints fst where
  app p := ↾fun z ↦
    let f := (hoHomEquiv S p.obj p.val.1 p.val.2).symm z.1
    let g := (hoHomEquiv S p.obj p.val.2 p.val.1).symm z.2
    match fst with
    | true => hoHomEquiv S p.obj p.val.1 p.val.1 (f ≫ g)
    | false => hoHomEquiv S p.obj p.val.2 p.val.2 (g ≫ f)
  naturality p q m := by
    ext z
    let e := congrArg Prod.fst m.map_val
    let e' := congrArg Prod.snd m.map_val
    let x := (hoHomEquiv S p.obj p.val.1 p.val.2).symm z.1
    let y := (hoHomEquiv S p.obj p.val.2 p.val.1).symm z.2
    have h₀ := forwardPoints_map_hom S m x
    have h₁ : forwardPoints.map (swapped.map m) (hoHomEquiv S p.obj p.val.2 p.val.1 y) =
        hoHomEquiv S q.obj q.val.2 q.val.1
          (eqToHom (C := HoEnr L q.obj) e'.symm ≫ (forgetAlong L m.hom).map y ≫
            eqToHom (C := HoEnr L q.obj) e) := forwardPoints_map_hom S (swapped.map m) y
    rw [show hoHomEquiv S p.obj p.val.1 p.val.2 x = z.1 from Equiv.apply_symm_apply _ _] at h₀
    rw [show hoHomEquiv S p.obj p.val.2 p.val.1 y = z.2 from Equiv.apply_symm_apply _ _] at h₁
    cases fst
    · change hoHomEquiv S q.obj q.val.2 q.val.2
        ((hoHomEquiv S q.obj q.val.2 q.val.1).symm
          (forwardPoints.map (swapped.map m) z.2) ≫
          (hoHomEquiv S q.obj q.val.1 q.val.2).symm
            (forwardPoints.map m z.1)) =
        forwardPoints.map ((diagonal false).map m) (hoHomEquiv S p.obj p.val.2 p.val.2 (y ≫ x))
      have hcomp := compose_map_pair m.hom e' e y x
      have ha := forwardPoints_map_hom S ((diagonal false).map m) (y ≫ x)
      exact (congrArg (hoHomEquiv S q.obj q.val.2 q.val.2)
        ((congrArg₂ (· ≫ ·)
          ((congrArg (hoHomEquiv S q.obj q.val.2 q.val.1).symm h₁).trans
            (Equiv.symm_apply_apply _ _))
          ((congrArg (hoHomEquiv S q.obj q.val.1 q.val.2).symm h₀).trans
            (Equiv.symm_apply_apply _ _))).trans hcomp)).trans ha.symm
    · change hoHomEquiv S q.obj q.val.1 q.val.1
        ((hoHomEquiv S q.obj q.val.1 q.val.2).symm
          (forwardPoints.map m z.1) ≫
          (hoHomEquiv S q.obj q.val.2 q.val.1).symm
            (forwardPoints.map (swapped.map m) z.2)) =
        forwardPoints.map ((diagonal true).map m) (hoHomEquiv S p.obj p.val.1 p.val.1 (x ≫ y))
      have hcomp := compose_map_pair m.hom e e' x y
      have ha := forwardPoints_map_hom S ((diagonal true).map m) (x ≫ y)
      exact (congrArg (hoHomEquiv S q.obj q.val.1 q.val.1)
        ((congrArg₂ (· ≫ ·)
          ((congrArg (hoHomEquiv S q.obj q.val.1 q.val.2).symm h₀).trans
            (Equiv.symm_apply_apply _ _))
          ((congrArg (hoHomEquiv S q.obj q.val.2 q.val.1).symm h₁).trans
            (Equiv.symm_apply_apply _ _))).trans hcomp)).trans ha.symm

private theorem map_id_conjugated {A B : Type*} [Category* A] [Category* B]
    (F : A ⥤ B) {x : A} {y : B} (e : F.obj x = y) :
    𝟙 y = eqToHom e.symm ≫ F.map (𝟙 x) ≫ eqToHom e := by
  subst y
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (F.map_id x).symm

set_option backward.isDefEq.respectTransparency false in
def identityCandidates (fst : Bool) : inversePairCandidates (V := V) ⟶ endPoints fst where
  app p := ↾fun _ ↦ match fst with
    | true => hoHomEquiv S p.obj p.val.1 p.val.1 (𝟙 _)
    | false => hoHomEquiv S p.obj p.val.2 p.val.2 (𝟙 _)
  naturality p q m := by
    ext z
    cases fst
    · change hoHomEquiv S q.obj q.val.2 q.val.2 (𝟙 _) =
        forwardPoints.map ((diagonal false).map m) (hoHomEquiv S p.obj p.val.2 p.val.2 (𝟙 _))
      have h := forwardPoints_map_hom S ((diagonal false).map m) (𝟙 (toHo L p.obj p.val.2))
      let e : (forgetAlong L m.hom).obj (toHo L p.obj p.val.2) = toHo L q.obj q.val.2 :=
        congrArg Prod.snd m.map_val
      have h' := map_id_conjugated (forgetAlong L m.hom) e
      exact (congrArg (hoHomEquiv S q.obj q.val.2 q.val.2) h').trans h.symm
    · change hoHomEquiv S q.obj q.val.1 q.val.1 (𝟙 _) =
        forwardPoints.map ((diagonal true).map m) (hoHomEquiv S p.obj p.val.1 p.val.1 (𝟙 _))
      have h := forwardPoints_map_hom S ((diagonal true).map m) (𝟙 (toHo L p.obj p.val.1))
      let e : (forgetAlong L m.hom).obj (toHo L p.obj p.val.1) = toHo L q.obj q.val.1 :=
        congrArg Prod.fst m.map_val
      have h' := map_id_conjugated (forgetAlong L m.hom) e
      exact (congrArg (hoHomEquiv S q.obj q.val.1 q.val.1) h').trans h.symm

/-- An actual isomorphism between the given endpoints in the ordinary
category underlying the localized enrichment. -/
abbrev isoWitnesses : Pairs V ⥤ Type w :=
  testEqualities (composeCandidates S true) (identityCandidates S true)
    (composeCandidates S false) (identityCandidates S false)

def localizedIsoEquiv (C : Enr (V := V)) (a b : C) :
    (isoWitnesses S).obj (pairs.elementsMk C (a,b)) ≃
      (toHo L C a ≅ toHo L C b) where
  toFun x :=
    { hom := (hoHomEquiv S C a b).symm x.val.1
      inv := (hoHomEquiv S C b a).symm x.val.2
      hom_inv_id := (hoHomEquiv S C a a).injective x.prop.1
      inv_hom_id := (hoHomEquiv S C b b).injective x.prop.2 }
  invFun i :=
    ⟨(hoHomEquiv S C a b i.hom, hoHomEquiv S C b a i.inv),
      by change hoHomEquiv S C a a (_ ≫ _) = hoHomEquiv S C a a (𝟙 _)
         simp only [Equiv.symm_apply_apply, i.hom_inv_id],
      by change hoHomEquiv S C b b (_ ≫ _) = hoHomEquiv S C b b (𝟙 _)
         simp only [Equiv.symm_apply_apply, i.inv_hom_id]⟩
  left_inv x := Subtype.ext (Prod.ext (Equiv.apply_symm_apply _ _) (Equiv.apply_symm_apply _ _))
  right_inv i := Iso.ext (Equiv.symm_apply_apply _ _)


end LocalizedIsoTests

variable [(weakEquivalences V).IsMonoidal]

abbrev HoBase := LocalizedMonoidal (weakEquivalences V).Q
  (weakEquivalences V) (Iso.refl _)

abbrev HoEnr (C : Enr (V := V)) :=
  LocalizedIsoTests.HoEnr (homotopyBase V) C

abbrev toHo (C : Enr (V := V)) (a : C) : HoEnr C :=
  LocalizedIsoTests.toHo (homotopyBase V) C a

/-- For the strong localization the comparison is the original shrinking
equivalence, without any change to the localized Hom maps. -/
def strongLocalizedUnitComparison : LocalizedUnitComparison (homotopyBase V) where
  homEquiv X := shrinkLocalizedHom (𝟙_ V) X
  map_homEquiv {X Y} f a := by
    change localizedHom (𝟙_ V) X at a
    let eX := shrinkLocalizedHom (𝟙_ V) X
    let eY := shrinkLocalizedHom (𝟙_ V) Y
    change eY (eX.symm (eX a) ≫ (weakEquivalences V).Q.map f) =
      eY (a ≫ (weakEquivalences V).Q.map f)
    exact congrArg (fun g ↦ eY (g ≫ (weakEquivalences V).Q.map f)) (eX.symm_apply_apply a)

def hoHomEquiv (C : Enr (V := V)) (x y : C) :
    (toHo C x ⟶ toHo C y) ≃ smallLocalizedHom (𝟙_ V) (x ⟶[V] y) :=
  LocalizedIsoTests.hoHomEquiv strongLocalizedUnitComparison C x y

theorem forwardPoints_map {C D : Enr (V := V)} (F : C ⟶ D) (a b : C) (c d : D)
    (e : F.obj a = c) (e' : F.obj b = d) (x : toHo C a ⟶ toHo C b) :
    forwardPoints.map (onPair F (a,b) (c,d) (Prod.ext e e')) (hoHomEquiv C a b x) =
      hoHomEquiv D c d
        (eqToHom (C := HoEnr D) e.symm ≫ (forgetHo F).map x ≫ eqToHom (C := HoEnr D) e') :=
  LocalizedIsoTests.forwardPoints_map strongLocalizedUnitComparison F a b c d e e' x

def composeCandidates (fst : Bool) : inversePairCandidates (V := V) ⟶ endPoints fst :=
  LocalizedIsoTests.composeCandidates strongLocalizedUnitComparison fst

def identityCandidates (fst : Bool) : inversePairCandidates (V := V) ⟶ endPoints fst :=
  LocalizedIsoTests.identityCandidates strongLocalizedUnitComparison fst

abbrev isoWitnesses : Pairs V ⥤ Type w :=
  LocalizedIsoTests.isoWitnesses strongLocalizedUnitComparison

def localizedIsoEquiv (C : Enr (V := V)) (a b : C) :
    isoWitnesses.obj (pairs.elementsMk C (a,b)) ≃ (toHo C a ≅ toHo C b) :=
  LocalizedIsoTests.localizedIsoEquiv strongLocalizedUnitComparison C a b

end

end HigherToposTheory.EnrichedModel
