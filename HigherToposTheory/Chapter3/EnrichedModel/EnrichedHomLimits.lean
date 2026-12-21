module

public import HigherToposTheory.Chapter3.EnrichedModel.PairHoms

/-!
# Strict enriched limits and their original Hom diagrams

For the strict comparison in HTT Proposition A.3.2.27, the endpoints of each Hom come from the original
cone and move along its given enriched functors.
-/

@[expose] public section

open CategoryTheory Category Limits MonoidalCategory HomotopicalAlgebra MorphismProperty
open HigherToposTheory.EnrichedModel.FilteredEnrichedColimits
  (mapHom mapHom_rfl mapHom_id mapHom_eComp mapHom_comp)

universe w u

namespace HigherToposTheory.EnrichedModel

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] enrichedCategory

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]
  {J : Type w} [SmallCategory J] (D : J ⥤ Enr (V := V))

/-- Compatible choices of objects in the original enriched diagram. -/
@[ext]
structure LimitObjects where
  val (j : J) : D.obj j
  property ⦃j k : J⦄ (f : j ⟶ k) : (D.map f).obj (val j) = val k

/-- Equality of enriched functors identifies their Hom maps with any chosen endpoint transports. -/
theorem mapHom_congr {B C : Enr (V := V)} {f g : B ⟶ C}
    (e : f = g) {x y : B} {a b : C} (hx : f.obj x = a) (hy : f.obj y = b)
    (hx' : g.obj x = a) (hy' : g.obj y = b) : mapHom f hx hy = mapHom g hx' hy' := by
  subst g
  rfl

/-- The diagram of the original Hom objects between two compatible choices. -/
def limitHomDiagram (x y : LimitObjects D) : J ⥤ V where
  obj j := x.val j ⟶[V] y.val j
  map k := mapHom (D.map k) (x.property k) (y.property k)
  map_id j := by
    exact (mapHom_congr (D.map_id j) (x.property (𝟙 j)) (y.property (𝟙 j)) rfl rfl).trans
      (mapHom_rfl (𝟙 (D.obj j)) (x.val j) (y.val j))
  map_comp k l := (mapHom_comp (D.map_comp k l).symm (x.property k) (y.property k)
    (x.property l) (y.property l) (x.property (k ≫ l)) (y.property (k ≫ l))).symm

/-- An object of a cone vertex gives a compatible choice via its original cone legs. -/
def coneObject {D : J ⥤ Enr (V := V)} (c : Cone D) (x : c.pt) : LimitObjects D where
  val j := (c.π.app j).obj x
  property {_j k} f := congrArg (fun g : c.pt ⟶ D.obj k ↦ g.obj x) (c.w f)

/-- The Hom cone uses exactly the Hom maps of the original cone. -/
def originalHomCone {D : J ⥤ Enr (V := V)} (c : Cone D) (x y : c.pt) :
    Cone (limitHomDiagram D (coneObject c x) (coneObject c y)) where
  pt := x ⟶[V] y
  π :=
    { app := fun j ↦ (c.π.app j).map x y
      naturality := fun j k f ↦ by
        simp only [Functor.const_obj_map]
        erw [id_comp]
        exact ((mapHom_rfl (c.π.app k) x y).symm.trans
          (mapHom_comp (c.w f) rfl rfl ((coneObject c x).property f)
            ((coneObject c y).property f) rfl rfl).symm).trans
          (by rw [mapHom_rfl]; rfl) }

section StrictLimit

variable [HasLimitsOfShape J V]

/-- The compatible identities in the enrichment on the limit. -/
def limitIdentities (x : LimitObjects D) : Cone (limitHomDiagram D x x) where
  pt := 𝟙_ V
  π :=
    { app := fun j ↦ eId V (x.val j)
      naturality := fun j k f ↦ by
        simp only [Functor.const_obj_map]
        erw [id_comp]
        exact (mapHom_id (D.map f) (x.property f)).symm }

/-- The compatible compositions in the enrichment on the limit. -/
def limitCompositions (x y z : LimitObjects D) : Cone (limitHomDiagram D x z) where
  pt := limit (limitHomDiagram D x y) ⊗ limit (limitHomDiagram D y z)
  π :=
    { app := fun j ↦ (limit.π (limitHomDiagram D x y) j ⊗ₘ limit.π (limitHomDiagram D y z) j) ≫
        eComp V (x.val j) (y.val j) (z.val j)
      naturality := fun j k f ↦ by
        simp only [Functor.const_obj_map]
        erw [id_comp]
        change _ = ((_ ⊗ₘ _) ≫ eComp V _ _ _) ≫ mapHom (D.map f) (x.property f) (z.property f)
        erw [assoc, mapHom_eComp (D.map f) (x.property f) (y.property f) (z.property f),
          tensorHom_comp_tensorHom_assoc, limit.w, limit.w] }

/-- The ordinary enriched limit has compatible object tuples and the limits
of the original, transported Hom diagrams. -/
@[instance_reducible]
def limitEnrichment : EnrichedCategory V (LimitObjects D) where
  Hom x y := limit (limitHomDiagram D x y)
  id x := limit.lift _ (limitIdentities D x)
  comp x y z := limit.lift _ (limitCompositions D x y z)
  id_comp x y := by
    apply limit.hom_ext
    intro j
    simp only [assoc, limit.lift_π, limitIdentities, limitCompositions, id_comp]
    erw [whiskerRight_comp_tensorHom_assoc, limit.lift_π]
    change (λ_ _).inv ≫ (eId V (x.val j) ⊗ₘ limit.π (limitHomDiagram D x y) j) ≫ _ = _
    erw [tensorHom_def'_assoc, ← leftUnitor_inv_naturality_assoc]
    exact (congrArg (fun k ↦ limit.π (limitHomDiagram D x y) j ≫ k)
      (e_id_comp V (x.val j) (y.val j))).trans (comp_id _)
  comp_id x y := by
    apply limit.hom_ext
    intro j
    simp only [assoc, limit.lift_π, limitIdentities, limitCompositions, id_comp]
    erw [whiskerLeft_comp_tensorHom_assoc, limit.lift_π]
    change (ρ_ _).inv ≫ (limit.π (limitHomDiagram D x y) j ⊗ₘ eId V (y.val j)) ≫ _ = _
    erw [tensorHom_def_assoc, ← rightUnitor_inv_naturality_assoc]
    exact (congrArg (fun k ↦ limit.π (limitHomDiagram D x y) j ≫ k)
      (e_comp_id V (x.val j) (y.val j))).trans (comp_id _)
  assoc a b c d := by
    apply limit.hom_ext
    intro j
    simp only [assoc, limit.lift_π, limitCompositions]
    erw [whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom_assoc,
      limit.lift_π, limit.lift_π]
    let p := limit.π (limitHomDiagram D a b) j
    let q := limit.π (limitHomDiagram D b c) j
    let r := limit.π (limitHomDiagram D c d) j
    let m := eComp V (a.val j) (b.val j) (c.val j)
    let n := eComp V (b.val j) (c.val j) (d.val j)
    change (α_ _ _ _).inv ≫ (((p ⊗ₘ q) ≫ m) ⊗ₘ r) ≫ _ = (p ⊗ₘ ((q ⊗ₘ r) ≫ n)) ≫ _
    have hl : ((p ⊗ₘ q) ≫ m) ⊗ₘ r = ((p ⊗ₘ q) ⊗ₘ r) ≫ m ▷ _ := by
      erw [← tensorHom_id, tensorHom_comp_tensorHom, comp_id]
    have hr : p ⊗ₘ ((q ⊗ₘ r) ≫ n) = (p ⊗ₘ (q ⊗ₘ r)) ≫ _ ◁ n := by
      erw [← id_tensorHom, tensorHom_comp_tensorHom, comp_id]
    erw [hl, hr, Category.assoc, Category.assoc, ← associator_inv_naturality_assoc, e_assoc]
    rfl

/-- The explicit strict limit enriched category. -/
def limitEnriched : Enr (V := V) :=
  @EnrichedCat.of V _ _ (LimitObjects D) (limitEnrichment D)

/-- The strict limit's evaluated projection is pointwise on both objects and Homs. -/
def limitEnrichedProjection (j : J) : limitEnriched D ⟶ D.obj j where
  obj x := x.val j
  map x y := limit.π (limitHomDiagram D x y) j
  map_id x := limit.lift_π (limitIdentities D x) j
  map_comp x y z := limit.lift_π (limitCompositions D x y z) j

/-- The explicit ordinary limit cone on the original enriched diagram. -/
def limitEnrichedCone : Cone D where
  pt := limitEnriched D
  π :=
    { app := limitEnrichedProjection D
      naturality := fun j k f ↦ by
        simp only [Functor.const_obj_map]
        erw [id_comp]
        symm
        apply EnrichedFunctor.ext V (fun x ↦ show (D.map f).obj (x.val j) = x.val k from x.property f)
        intro x y
        exact (assoc _ _ _).trans (limit.w (limitHomDiagram D x y) f) }

/-- The map from a cone into the strict enriched limit. -/
def limitEnrichedLift (c : Cone D) : c.pt ⟶ limitEnriched D where
  obj := coneObject c
  map x y := limit.lift _ (originalHomCone c x y)
  map_id x := by
    apply limit.hom_ext
    intro j
    simp only [Category.assoc]
    change eId V x ≫ limit.lift _ (originalHomCone c x x) ≫ limit.π _ j =
      limit.lift _ (limitIdentities D (coneObject c x)) ≫ limit.π _ j
    erw [limit.lift_π, limit.lift_π]
    exact (c.π.app j).map_id x
  map_comp x y z := by
    apply limit.hom_ext
    intro j
    let X := coneObject c x
    let Y := coneObject c y
    let Z := coneObject c z
    simp only [Category.assoc]
    change eComp V x y z ≫ limit.lift _ (originalHomCone c x z) ≫ limit.π _ j =
      (limit.lift _ (originalHomCone c x y) ⊗ₘ limit.lift _ (originalHomCone c y z)) ≫
        limit.lift _ (limitCompositions D X Y Z) ≫ limit.π _ j
    erw [limit.lift_π, limit.lift_π]
    change _ = (_ ⊗ₘ _) ≫ (_ ⊗ₘ _) ≫ eComp V (X.val j) (Y.val j) (Z.val j)
    erw [tensorHom_comp_tensorHom_assoc, limit.lift_π, limit.lift_π]
    exact (c.π.app j).map_comp x y z

open FilteredEnrichedColimits (castHom) in
private theorem castHom_limitProjection (j : J) {x x' y y' : limitEnriched D}
    (hx : x = x') (hy : y = y') :
    castHom hx hy ≫ (limitEnrichedProjection D j).map x' y' =
      mapHom (limitEnrichedProjection D j) (a := x) (b := y) (congrArg (limitEnrichedProjection D j).obj hx)
        (congrArg (limitEnrichedProjection D j).obj hy) := by
  subst x' y'
  simp [castHom, mapHom_rfl]

/-- The cone with compatible objects and pointwise Hom objects is an enriched limit. -/
def limitEnrichedIsLimit : IsLimit (limitEnrichedCone D) where
  lift := limitEnrichedLift D
  fac c j := by
    apply EnrichedFunctor.ext V (F := limitEnrichedLift D c ≫ limitEnrichedProjection D j)
      (G := c.π.app j) (fun _ ↦ rfl)
    intro x y
    change (limit.lift _ (originalHomCone c x y) ≫ limit.π _ j) ≫ 𝟙 _ = _
    rw [comp_id, limit.lift_π]
    rfl
  uniq c f hf := by
    have ho (x : c.pt) : f.obj x = (limitEnrichedLift D c).obj x := by
      apply LimitObjects.ext
      funext j
      exact congrArg (fun g : c.pt ⟶ D.obj j ↦ g.obj x) (hf j)
    apply EnrichedFunctor.ext V ho
    intro x y
    apply limit.hom_ext
    intro j
    let jπ := limitEnrichedProjection D j
    change (f.map x y ≫ FilteredEnrichedColimits.castHom (ho x) (ho y)) ≫
      jπ.map ((limitEnrichedLift D c).obj x) ((limitEnrichedLift D c).obj y) =
      limit.lift _ (originalHomCone c x y) ≫ limit.π _ j
    rw [assoc, castHom_limitProjection, limit.lift_π]
    have hh := mapHom_comp (hf j) (a := x) (b := y) rfl rfl
      (congrArg jπ.obj (ho x)) (congrArg jπ.obj (ho y)) rfl rfl
    erw [← mapHom_rfl f x y, hh, mapHom_rfl]
    rfl

/-- The strict enriched limit exists whenever the corresponding ordinary limits
exist in the enriching category. -/
theorem hasLimitsOfShape_enrichedCat : HasLimitsOfShape J (Enr (V := V)) where
  has_limit F := ⟨⟨limitEnrichedCone F, limitEnrichedIsLimit F⟩⟩

/-- For any strict limiting cone, the original Hom cone is limiting in the base. -/
def originalHomConeIsLimit {D : J ⥤ Enr (V := V)} {c : Cone D} (hc : IsLimit c) (x y : c.pt) :
    IsLimit (originalHomCone c x y) := by
  let i := hc.conePointUniqueUpToIso (limitEnrichedIsLimit D)
  have hi (j : J) : i.hom ≫ limitEnrichedProjection D j = c.π.app j :=
    IsLimit.conePointUniqueUpToIso_hom_comp hc (limitEnrichedIsLimit D) j
  let X := coneObject c x
  let Y := coneObject c y
  have hx : i.hom.obj x = X := by
    apply LimitObjects.ext
    funext j
    have h := congrArg (fun g : c.pt ⟶ D.obj j ↦ g.obj x) (hi j)
    exact h
  have hy : i.hom.obj y = Y := by
    apply LimitObjects.ext
    funext j
    have h := congrArg (fun g : c.pt ⟶ D.obj j ↦ g.obj y) (hi j)
    exact h
  let e : (x ⟶[V] y) ≅ limit (limitHomDiagram D X Y) := pairHoms.mapIso (Functor.Elements.isoMk (F := pairs) (x := pairs.elementsMk c.pt (x, y))
    (y := pairs.elementsMk (limitEnriched D) (X, Y)) i (Prod.ext hx hy))
  refine (limit.isLimit (limitHomDiagram D X Y)).ofIsoLimit (Cone.ext e.symm (fun j ↦ ?_))
  symm
  apply (Iso.inv_comp_eq (α := e)).2
  change (c.π.app j).map x y = mapHom i.hom hx hy ≫ limit.π (limitHomDiagram D X Y) j
  have hh := mapHom_comp (hi j) hx hy rfl rfl rfl rfl
  exact ((mapHom_rfl (c.π.app j) x y).symm.trans hh.symm).trans
    (congrArg (fun k ↦ mapHom i.hom hx hy ≫ k) (mapHom_rfl (limitEnrichedProjection D j) X Y))

end StrictLimit

end

end HigherToposTheory.EnrichedModel
