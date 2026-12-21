module

public import HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase
public import HigherToposTheory.Chapter2.CoherentUnstraighteningProducts
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase
import Mathlib.Data.Fintype.EquivFin

/-!
# Enriched finite-product reflection

[HTT Lemma 5.5.9.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=536).

The Book's simplicial presheaf diagrams are contravariant. In this module their
indexing simplicial category is the opposite of the category in HTT Lemma 5.5.9.6.
Thus the products of the source are written as coproducts in the indexing
category. The finite-family model uses `Fin k` for the index sets.

For product preservation, concatenate the families indexing coend representatives
of the coordinate simplices. The balancing relation checks independence from
the representatives, and the fold of a repeated family recovers the original
simplex. For the mapping comparison, extend a parametrized transformation by the
product universal property on each family, then descend along the coend.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.EnrichedCategory Opposite
open scoped MonoidalCategory Simplicial

universe u

namespace HigherToposTheory.EnrichedProductReflection

abbrev H {C : SmallSimplicialCategory.{u}} (x y : C) (n : SimplexCategoryᵒᵖ) :=
  (x ⟶[SSet.{u}] y).obj n

abbrev identity {C : SmallSimplicialCategory.{u}} (x : C) (n : SimplexCategoryᵒᵖ) :
    H x x n := (eId SSet.{u} x).app n PUnit.unit

abbrev comp {C : SmallSimplicialCategory.{u}} {x y z : C} {n : SimplexCategoryᵒᵖ}
    (f : H x y n) (g : H y z n) : H x z n :=
  (eComp SSet.{u} x y z).app n ⟨f, g⟩

theorem identity_comp {C : SmallSimplicialCategory.{u}} {x y : C}
    {n : SimplexCategoryᵒᵖ} (f : H x y n) : comp (identity x n) f = f :=
  (homCategoryAtDegree C n).id_comp f

theorem comp_identity {C : SmallSimplicialCategory.{u}} {x y : C}
    {n : SimplexCategoryᵒᵖ} (f : H x y n) : comp f (identity y n) = f :=
  (homCategoryAtDegree C n).comp_id f

private theorem comp_assoc {C : SmallSimplicialCategory.{u}} {w x y z : C}
    {n : SimplexCategoryᵒᵖ} (f : H w x n) (g : H x y n) (h : H y z n) :
    comp (comp f g) h = comp f (comp g h) :=
  (homCategoryAtDegree C n).assoc f g h

private theorem map_identity {C : SmallSimplicialCategory.{u}} (x : C)
    {m n : SimplexCategoryᵒᵖ} (a : m ⟶ n) :
    (x ⟶[SSet.{u}] x).map a (identity x m) = identity x n :=
  ((eId SSet.{u} x).naturality_apply a PUnit.unit).symm

private theorem map_comp {C : SmallSimplicialCategory.{u}} {x y z : C}
    {m n : SimplexCategoryᵒᵖ} (a : m ⟶ n) (f : H x y m) (g : H y z m) :
    (x ⟶[SSet.{u}] z).map a (comp f g) =
      comp ((x ⟶[SSet.{u}] y).map a f) ((y ⟶[SSet.{u}] z).map a g) :=
  ((eComp SSet.{u} x y z).naturality_apply a ⟨f, g⟩).symm

/-- A finite family of objects. -/
structure Family (C : SmallSimplicialCategory.{u}) where
  size : ℕ
  obj : Fin size → C

namespace Family

variable {C : SmallSimplicialCategory.{u}}

/-- The singleton family of an original object. -/
abbrev single (x : C) : Family C := ⟨1, fun _ ↦ x⟩

/-- An arrow in the opposite of the finite-product envelope. -/
structure Arrow (X Y : Family C) (n : SimplexCategoryᵒᵖ) where
  index : Fin X.size → Fin Y.size
  hom : ∀ i, (X.obj i ⟶[SSet.{u}] Y.obj (index i)).obj n

private theorem Arrow.ext_same_index {X Y : Family C} {n : SimplexCategoryᵒᵖ}
    {a b : Arrow X Y n} (h : a.index = b.index)
    (hh : h ▸ a.hom = b.hom) : a = b := by
  cases a
  cases b
  cases h
  cases hh
  rfl

abbrev arrowId (X : Family C) (n : SimplexCategoryᵒᵖ) : Arrow X X n :=
  ⟨id, fun i ↦ identity (X.obj i) n⟩

abbrev arrowComp {X Y Z : Family C} {n : SimplexCategoryᵒᵖ}
    (a : Arrow X Y n) (b : Arrow Y Z n) : Arrow X Z n :=
  ⟨b.index ∘ a.index, fun i ↦ comp (a.hom i) (b.hom (a.index i))⟩

abbrev arrowMap {X Y : Family C} {m n : SimplexCategoryᵒᵖ}
    (a : m ⟶ n) (f : Arrow X Y m) : Arrow X Y n :=
  ⟨f.index, fun i ↦ (X.obj i ⟶[SSet.{u}] Y.obj (f.index i)).map a (f.hom i)⟩

/-- The actual simplicial mapping objects between finite families. -/
def mapping (X Y : Family C) : SSet.{u} where
  obj n := Arrow X Y n
  map a := ↾(arrowMap a)
  map_id n := by
    ext f
    change arrowMap (𝟙 n) f = f
    refine Arrow.ext_same_index rfl ?_
    funext i
    exact Functor.map_id_apply (X.obj i ⟶[SSet.{u}] Y.obj (f.index i)) n (f.hom i)
  map_comp a b := by
    ext f
    change arrowMap (a ≫ b) f = arrowMap b (arrowMap a f)
    refine Arrow.ext_same_index rfl ?_
    funext i
    exact Functor.map_comp_apply (X.obj i ⟶[SSet.{u}] Y.obj (f.index i)) a b (f.hom i)

instance enrichment : EnrichedCategory SSet.{u} (Family C) where
  Hom := mapping
  id X := {
    app n := ↾fun _ ↦ arrowId X n
    naturality m n a := by
      ext t
      exact Arrow.ext_same_index rfl (funext fun i ↦ (map_identity (X.obj i) a).symm) }
  comp X Y Z := {
    app n := ↾fun p ↦ arrowComp p.1 p.2
    naturality m n a := by
      ext ⟨f, g⟩
      exact Arrow.ext_same_index rfl (funext fun i ↦ (map_comp a (f.hom i) (g.hom _)).symm) }
  id_comp X Y := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro f
    exact Arrow.ext_same_index rfl (funext fun i ↦ identity_comp (f.hom i))
  comp_id X Y := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro f
    exact Arrow.ext_same_index rfl (funext fun i ↦ comp_identity (f.hom i))
  assoc W X Y Z := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro p
    exact Arrow.ext_same_index rfl
      (funext fun i ↦ comp_assoc (p.1.hom i) (p.2.1.hom _) (p.2.2.hom _))

/-- The opposite of the enriched envelope with empty families allowed. -/
abbrev envelope (C : SmallSimplicialCategory.{u}) : SmallSimplicialCategory.{u} :=
  EnrichedCat.of SSet.{u} (Family C)

/-- The enriched singleton embedding into the envelope allowing empty families. -/
def singleton (C : SmallSimplicialCategory.{u}) : C ⟶ envelope C where
  obj := single
  map x y := {
    app n := ↾fun f ↦ (⟨id, fun _ ↦ f⟩ : Arrow (single x) (single y) n)
    naturality _ _ _ := rfl }
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- The opposite of the restricted envelope has nonempty objects and surjective index maps. -/
def NonemptyFamily (C : SmallSimplicialCategory.{u}) := {X : Family C // 0 < X.size}

abbrev SurjArrow (X Y : NonemptyFamily C) (n : SimplexCategoryᵒᵖ) :=
  {f : Arrow X.val Y.val n // Function.Surjective f.index}

def surjMapping (X Y : NonemptyFamily C) : SSet.{u} where
  obj n := SurjArrow X Y n
  map a := ↾fun f ↦ ⟨arrowMap a f.val, f.property⟩
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro f
    apply Subtype.ext
    change arrowMap (𝟙 n) f.val = f.val
    refine Arrow.ext_same_index rfl ?_
    funext i
    exact Functor.map_id_apply (X.val.obj i ⟶[SSet.{u}] Y.val.obj (f.val.index i)) n (f.val.hom i)
  map_comp a b := by
    apply ConcreteCategory.hom_ext
    intro f
    apply Subtype.ext
    change arrowMap (a ≫ b) f.val = arrowMap b (arrowMap a f.val)
    refine Arrow.ext_same_index rfl ?_
    funext i
    exact Functor.map_comp_apply (X.val.obj i ⟶[SSet.{u}] Y.val.obj (f.val.index i)) a b (f.val.hom i)

instance surjEnrichment : EnrichedCategory SSet.{u} (NonemptyFamily C) where
  Hom := surjMapping
  id X := {
    app n := ↾fun _ ↦ ⟨arrowId X.val n, Function.surjective_id⟩
    naturality m n a := by
      apply ConcreteCategory.hom_ext
      intro t
      exact Subtype.ext (Arrow.ext_same_index rfl (funext fun i ↦ (map_identity (X.val.obj i) a).symm)) }
  comp X Y Z := {
    app n := ↾fun p ↦ ⟨arrowComp p.1.val p.2.val, p.2.property.comp p.1.property⟩
    naturality m n a := by
      apply ConcreteCategory.hom_ext
      rintro ⟨f, g⟩
      exact Subtype.ext (Arrow.ext_same_index rfl
        (funext fun i ↦ (map_comp a (f.val.hom i) (g.val.hom _)).symm)) }
  id_comp X Y := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro f
    exact Subtype.ext (Arrow.ext_same_index rfl (funext fun i ↦ identity_comp (f.val.hom i)))
  comp_id X Y := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro f
    exact Subtype.ext (Arrow.ext_same_index rfl (funext fun i ↦ comp_identity (f.val.hom i)))
  assoc W X Y Z := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro p
    exact Subtype.ext (Arrow.ext_same_index rfl
      (funext fun i ↦ comp_assoc (p.1.val.hom i) (p.2.1.val.hom _) (p.2.2.val.hom _)))

/-- The opposite of the original restricted envelope. -/
abbrev envelopeNonempty (C : SmallSimplicialCategory.{u}) : SmallSimplicialCategory.{u} :=
  EnrichedCat.of SSet.{u} (NonemptyFamily C)

/-- The original inclusion of the restricted envelope into the larger envelope. -/
def inclusion (C : SmallSimplicialCategory.{u}) : envelopeNonempty C ⟶ envelope C where
  obj := Subtype.val
  map _ _ := {
    app _ := ↾Subtype.val
    naturality _ _ _ := rfl }
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- The original singleton embedding into the restricted envelope. -/
def singletonNonempty (C : SmallSimplicialCategory.{u}) : C ⟶ envelopeNonempty C where
  obj x := ⟨single x, Nat.zero_lt_one⟩
  map x y := {
    app n := ↾fun f ↦ ⟨((singleton C).map x y).app n f, Function.surjective_id⟩
    naturality _ _ _ := rfl }
  map_id _ := rfl
  map_comp _ _ _ := rfl

end Family
end HigherToposTheory.EnrichedProductReflection

namespace HigherToposTheory.EnrichedProductReflection

variable {C : SmallSimplicialCategory.{u}}

/-- The product of a tuple of simplicial sets acts on simplices coordinatewise. -/
def tuple {k : ℕ} (A : Fin k → SSet.{u}) : SSet.{u} where
  obj n := ∀ i, (A i).obj n
  map a := ↾fun v i ↦ (A i).map a (v i)
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro v
    exact funext fun i ↦ Functor.map_id_apply (A i) n (v i)
  map_comp a b := by
    apply ConcreteCategory.hom_ext
    intro v
    exact funext fun i ↦ Functor.map_comp_apply (A i) a b (v i)

/-- The coordinate projection of the simplicial product. -/
def tupleProjection {k : ℕ} (A : Fin k → SSet.{u}) (i : Fin k) : tuple A ⟶ A i where
  app _ := ↾fun v ↦ v i
  naturality _ _ _ := rfl

/-- The pairing of maps to the coordinate objects. -/
def tupleLift {k : ℕ} {A : Fin k → SSet.{u}} {S : SSet.{u}}
    (f : ∀ i, S ⟶ A i) : S ⟶ tuple A where
  app n := ↾fun v i ↦ (f i).app n v
  naturality m n a := by
    apply ConcreteCategory.hom_ext
    intro v
    exact funext fun i ↦ (f i).naturality_apply a v

/-- The tuple presentation is a categorical product, also for `Fin 0`. -/
def tupleIsLimit {k : ℕ} (A : Fin k → SSet.{u}) :
    Limits.IsLimit (Limits.Fan.mk (tuple A) (tupleProjection A)) :=
  Limits.Fan.IsLimit.mk _ (fun s ↦ tupleLift fun i ↦ s.π.app ⟨i⟩)
    (fun _ _ ↦ rfl) (fun s g hg ↦ by
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      intro v
      exact funext fun i ↦ (ConcreteCategory.congr_hom (NatTrans.congr_app (hg i) n) v))

/-- A choice of enriched products in the original category. The structural maps are
injections because the indexing category of simplicial presheaves is opposite. -/
structure Products (C : SmallSimplicialCategory.{u}) where
  obj : Family C → C
  ι : ∀ (X : Family C) (i : Fin X.size), (𝟙_ SSet.{u}) ⟶ (X.obj i ⟶[SSet.{u}] obj X)
  bijective : ∀ (X : Family C) (d : C) (n : SimplexCategoryᵒᵖ),
    Function.Bijective (fun h : H (obj X) d n ↦ fun i ↦ comp ((ι X i).app n PUnit.unit) h)

namespace Products

variable (P : Products C)

abbrev leg (X : Family C) (i : Fin X.size) (n : SimplexCategoryᵒᵖ) :
    H (X.obj i) (P.obj X) n := (P.ι X i).app n PUnit.unit

/-- The degreewise universal property at the literal projections. -/
def homEquiv (X : Family C) (d : C) (n : SimplexCategoryᵒᵖ) :
    H (P.obj X) d n ≃ (∀ i, H (X.obj i) d n) :=
  Equiv.ofBijective _ (P.bijective X d n)

abbrev desc {X : Family C} {d : C} {n : SimplexCategoryᵒᵖ}
    (f : ∀ i, H (X.obj i) d n) : H (P.obj X) d n := (P.homEquiv X d n).symm f

theorem leg_desc {X : Family C} {d : C} {n : SimplexCategoryᵒᵖ}
    (f : ∀ i, H (X.obj i) d n) (i : Fin X.size) :
    comp (P.leg X i n) (P.desc f) = f i :=
  congrFun ((P.homEquiv X d n).apply_symm_apply f) i

theorem hom_ext {X : Family C} {d : C} {n : SimplexCategoryᵒᵖ} {f g : H (P.obj X) d n}
    (h : ∀ i, comp (P.leg X i n) f = comp (P.leg X i n) g) : f = g :=
  (P.bijective X d n).injective (funext h)

theorem map_leg (X : Family C) (i : Fin X.size) {m n : SimplexCategoryᵒᵖ} (a : m ⟶ n) :
    (X.obj i ⟶[SSet.{u}] P.obj X).map a (P.leg X i m) = P.leg X i n :=
  ((P.ι X i).naturality_apply a PUnit.unit).symm

/-- Applying the product functor to a simplex of a family mapping object. -/
def mapArrow {X Y : Family C} {n : SimplexCategoryᵒᵖ} (f : Family.Arrow X Y n) :
    H (P.obj X) (P.obj Y) n :=
  P.desc (fun i ↦ comp (f.hom i) (P.leg Y (f.index i) n))

theorem leg_mapArrow {X Y : Family C} {n : SimplexCategoryᵒᵖ} (f : Family.Arrow X Y n)
    (i : Fin X.size) :
    comp (P.leg X i n) (P.mapArrow f) = comp (f.hom i) (P.leg Y (f.index i) n) :=
  P.leg_desc _ i

theorem mapArrow_naturality {X Y : Family C} {m n : SimplexCategoryᵒᵖ}
    (a : m ⟶ n) (f : Family.Arrow X Y m) :
    (P.obj X ⟶[SSet.{u}] P.obj Y).map a (P.mapArrow f) = P.mapArrow (Family.arrowMap a f) := by
  apply P.hom_ext
  intro i
  calc
    _ = (X.obj i ⟶[SSet.{u}] P.obj Y).map a (comp (P.leg X i m) (P.mapArrow f)) := by
      rw [map_comp, P.map_leg]
    _ = _ := by
      rw [P.leg_mapArrow, P.leg_mapArrow, map_comp, P.map_leg]

/-- The actual product functor on finite families, written in the opposite variance. -/
def product : Family.envelope C ⟶ C where
  obj := P.obj
  map X Y := {
    app _ := ↾P.mapArrow
    naturality m n a := by
      apply ConcreteCategory.hom_ext
      intro f
      exact (P.mapArrow_naturality a f).symm }
  map_id X := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro t
    change P.mapArrow (Family.arrowId X n) = identity (P.obj X) n
    apply P.hom_ext
    intro i
    rw [P.leg_mapArrow, comp_identity]
    exact identity_comp _
  map_comp X Y Z := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro p
    rcases p with ⟨f, g⟩
    change P.mapArrow (Family.arrowComp f g) = comp (P.mapArrow f) (P.mapArrow g)
    apply P.hom_ext
    intro i
    rw [P.leg_mapArrow, ← comp_assoc, P.leg_mapArrow]
    rw [comp_assoc (f.hom i) (P.leg Y (f.index i) n) (P.mapArrow g), P.leg_mapArrow]
    exact comp_assoc _ _ _

/-- The product functor restricted to the nonempty, surjective envelope. -/
def productNonempty : Family.envelopeNonempty C ⟶ C :=
  Family.inclusion C ≫ P.product

end Products

namespace Diagram

abbrev act {D : SmallSimplicialCategory.{u}} (F : SimplicialPresheafDiagram D)
    {x y : D} {n : SimplexCategoryᵒᵖ} (f : H x y n) (v : (F.presheaf.value y).obj n) :
    (F.presheaf.value x).obj n := (F.presheaf.action x y).app n ⟨f, v⟩

theorem act_id {D : SmallSimplicialCategory.{u}} (F : SimplicialPresheafDiagram D) (x : D)
    {n : SimplexCategoryᵒᵖ} (v : (F.presheaf.value x).obj n) :
    act F (identity x n) v = v :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (F.presheaf.action_id x) n) v

theorem act_comp {D : SmallSimplicialCategory.{u}} (F : SimplicialPresheafDiagram D)
    {x y z : D} {n : SimplexCategoryᵒᵖ} (f : H x y n) (g : H y z n)
    (v : (F.presheaf.value z).obj n) : act F (comp f g) v = act F f (act F g v) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (F.presheaf.action_comp x y z) n) ⟨f, g, v⟩

theorem act_map {D : SmallSimplicialCategory.{u}} (F : SimplicialPresheafDiagram D)
    {x y : D} {m n : SimplexCategoryᵒᵖ} (a : m ⟶ n) (f : H x y m)
    (v : (F.presheaf.value y).obj m) :
    (F.presheaf.value x).map a (act F f v) =
      act F ((x ⟶[SSet.{u}] y).map a f) ((F.presheaf.value y).map a v) :=
  ((F.presheaf.action x y).naturality_apply a ⟨f, v⟩).symm

/-- The action of the finite-family extension reindexes the tuple and acts on its entries. -/
def familyAction (F : SimplicialPresheafDiagram C) (X Y : Family C) :
    Family.mapping X Y ⊗ tuple (fun i ↦ F.presheaf.value (Y.obj i)) ⟶
      tuple (fun i ↦ F.presheaf.value (X.obj i)) where
  app n := ↾fun p i ↦ act F (p.1.hom i) (p.2 (p.1.index i))
  naturality m n a := by
    apply ConcreteCategory.hom_ext
    rintro ⟨f, v⟩
    exact funext fun i ↦ (act_map F a (f.hom i) (v (f.index i))).symm

/-- The actual enriched finite-family extension (E⁺F). -/
def EPlus (F : SimplicialPresheafDiagram C) : SimplicialPresheafDiagram (Family.envelope C) :=
  ⟨SimplicialPresheaf.ofAction (fun X ↦ tuple (fun i ↦ F.presheaf.value (X.obj i)))
    (familyAction F)
    (fun X ↦ by
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      intro v
      exact funext fun i ↦ act_id F (X.obj i) (v i))
    (fun X Y Z ↦ by
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      intro p
      rcases p with ⟨f, g, v⟩
      exact funext fun i ↦ act_comp F (f.hom i) (g.hom (f.index i)) (v (g.index (f.index i))))⟩

theorem EPlus_action (F : SimplicialPresheafDiagram C) (X Y : Family C) :
    (EPlus F).presheaf.action X Y = familyAction F X Y := by
  unfold EPlus
  rw [SimplicialPresheaf.ofAction_action]

theorem EPlus_act (F : SimplicialPresheafDiagram C) {X Y : Family C}
    {n : SimplexCategoryᵒᵖ} (f : Family.Arrow X Y n)
    (v : ((EPlus F).presheaf.value Y).obj n) (i : Fin X.size) :
    act (EPlus F) f v i = act F (f.hom i) (v (f.index i)) := by
  change ((EPlus F).presheaf.action X Y).app n ⟨f, v⟩ i = _
  rw [EPlus_action]
  rfl

/-- The enriched left Kan extension of the finite-family extension. -/
def LPlus (P : Products C) (F : SimplicialPresheafDiagram C) : SimplicialPresheafDiagram C :=
  (SimplicialPresheafDiagram.extend P.product).obj (EPlus F)

/-- The restriction of (E⁺F) to the original nonempty, surjective envelope. -/
def E (F : SimplicialPresheafDiagram C) : SimplicialPresheafDiagram (Family.envelopeNonempty C) :=
  (SimplicialPresheafDiagram.restrict (Family.inclusion C)).obj (EPlus F)

/-- The enriched left Kan extension from the original restricted envelope. -/
def L (P : Products C) (F : SimplicialPresheafDiagram C) : SimplicialPresheafDiagram C :=
  (SimplicialPresheafDiagram.extend P.productNonempty).obj (E F)

open SimplicialPresheafDiagram

/-- Insert a representative into the degreewise enriched coend for `L⁺`. -/
@[no_expose] def plusMk (P : Products C) (F : SimplicialPresheafDiagram C)
    {d : C} {n : SimplexCategoryᵒᵖ} (X : Family C) (h : H d (P.obj X) n)
    (v : ∀ i, (F.presheaf.value (X.obj i)).obj n) :
    ((LPlus P F).presheaf.value d).obj n :=
  Quot.mk (Balance P.product (EPlus F).presheaf d n) ⟨X, h, v⟩

theorem plusMk_surjective (P : Products C) (F : SimplicialPresheafDiagram C)
    {d : C} {n : SimplexCategoryᵒᵖ} (z : ((LPlus P F).presheaf.value d).obj n) :
    ∃ (X : Family C) (h : H d (P.obj X) n)
      (v : ∀ i, (F.presheaf.value (X.obj i)).obj n), plusMk P F X h v = z := by
  refine Quot.inductionOn z ?_
  rintro ⟨X, h, v⟩
  exact ⟨X, h, v, rfl⟩

theorem plusMk_act (P : Products C) (F : SimplicialPresheafDiagram C)
    {d e : C} {n : SimplexCategoryᵒᵖ} (a : H d e n)
    (X : Family C) (h : H e (P.obj X) n) (v : ∀ i, (F.presheaf.value (X.obj i)).obj n) :
    act (LPlus P F) a (plusMk P F X h v) = plusMk P F X (comp a h) v :=
  extend_act P.product (EPlus F) a _

theorem plusMk_map (P : Products C) (F : SimplicialPresheafDiagram C)
    {d : C} {m n : SimplexCategoryᵒᵖ} (a : m ⟶ n)
    (X : Family C) (h : H d (P.obj X) m) (v : ∀ i, (F.presheaf.value (X.obj i)).obj m) :
    ((LPlus P F).presheaf.value d).map a (plusMk P F X h v) =
      plusMk P F X ((d ⟶[SSet.{u}] P.obj X).map a h) (fun i ↦ (F.presheaf.value (X.obj i)).map a (v i)) := by
  unfold plusMk
  rfl

theorem EPlus_act_tuple (F : SimplicialPresheafDiagram C) {X Y : Family C}
    {n : SimplexCategoryᵒᵖ} (f : Family.Arrow X Y n)
    (v : ((EPlus F).presheaf.value Y).obj n) :
    act (EPlus F) f v = fun i ↦ act F (f.hom i) (v (f.index i)) :=
  funext (EPlus_act F f v)

/-- The balancing equation of the enriched coend, in family coordinates. -/
theorem plusMk_balance (P : Products C) (F : SimplicialPresheafDiagram C)
    {d : C} {n : SimplexCategoryᵒᵖ} {X Y : Family C} (h : H d (P.obj X) n)
    (f : Family.Arrow X Y n) (v : ∀ i, (F.presheaf.value (Y.obj i)).obj n) :
    plusMk P F X h (fun i ↦ act F (f.hom i) (v (f.index i))) =
      plusMk P F Y (comp h (P.mapArrow f)) v := by
  have eq := Quot.sound (Balance.step (i := P.product) (F := (EPlus F).presheaf) h f v)
  change plusMk P F X h (act (EPlus F) f v) = plusMk P F Y (comp h (P.mapArrow f)) v at eq
  rwa [EPlus_act_tuple] at eq

/-- The canonical product projection map, expressed by the actual enriched actions. -/
def productComparison (P : Products C) (G : SimplicialPresheafDiagram C) (X : Family C) :
    G.presheaf.value (P.obj X) ⟶ tuple (fun i ↦ G.presheaf.value (X.obj i)) where
  app n := ↾fun v i ↦ act G (P.leg X i n) v
  naturality m n a := by
    apply ConcreteCategory.hom_ext
    intro v
    funext i
    change act G (P.leg X i n) ((G.presheaf.value (P.obj X)).map a v) =
      (G.presheaf.value (X.obj i)).map a (act G (P.leg X i m) v)
    rw [act_map, P.map_leg]

/-- Preservation of the chosen enriched products by a diagram. -/
def PreservesProducts (P : Products C) (G : SimplicialPresheafDiagram C) : Prop :=
  ∀ X : Family C, IsIso (productComparison P G X)

theorem preservesProducts_iff (P : Products C) (G : SimplicialPresheafDiagram C) :
    PreservesProducts P G ↔ ∀ (X : Family C) (n : SimplexCategoryᵒᵖ),
      Function.Bijective (fun v : (G.presheaf.value (P.obj X)).obj n ↦
        fun i ↦ act G (P.leg X i n) v) := by
  simp only [PreservesProducts, NatTrans.isIso_iff_isIso_app, isIso_iff_bijective]
  rfl

/-- Insert a representative for the restricted enriched left Kan extension. -/
@[no_expose] def restrictedMk (P : Products C) (F : SimplicialPresheafDiagram C)
    {d : C} {n : SimplexCategoryᵒᵖ} (X : Family.NonemptyFamily C) (h : H d (P.obj X.val) n)
    (v : ∀ i, (F.presheaf.value (X.val.obj i)).obj n) :
    ((L P F).presheaf.value d).obj n :=
  Quot.mk (Balance P.productNonempty (E F).presheaf d n) ⟨X, h, v⟩

private theorem restrictedMk_act (P : Products C) (F : SimplicialPresheafDiagram C)
    {d e : C} {n : SimplexCategoryᵒᵖ} (a : H d e n)
    (X : Family.NonemptyFamily C) (h : H e (P.obj X.val) n)
    (v : ∀ i, (F.presheaf.value (X.val.obj i)).obj n) :
    act (L P F) a (restrictedMk P F X h v) = restrictedMk P F X (comp a h) v :=
  extend_act P.productNonempty (E F) a _

private theorem restrictedMk_map (P : Products C) (F : SimplicialPresheafDiagram C)
    {d : C} {m n : SimplexCategoryᵒᵖ} (a : m ⟶ n)
    (X : Family.NonemptyFamily C) (h : H d (P.obj X.val) m)
    (v : ∀ i, (F.presheaf.value (X.val.obj i)).obj m) :
    ((L P F).presheaf.value d).map a (restrictedMk P F X h v) =
      restrictedMk P F X ((d ⟶[SSet.{u}] P.obj X.val).map a h)
        (fun i ↦ (F.presheaf.value (X.val.obj i)).map a (v i)) := rfl

private theorem restrictedMk_balance (P : Products C) (F : SimplicialPresheafDiagram C)
    {d : C} {n : SimplexCategoryᵒᵖ} {X Y : Family.NonemptyFamily C} (h : H d (P.obj X.val) n)
    (f : Family.SurjArrow X Y n) (v : ∀ i, (F.presheaf.value (Y.val.obj i)).obj n) :
    restrictedMk P F X h (act (EPlus F) f.val v) =
      restrictedMk P F Y (comp h (P.mapArrow f.val)) v := by
  have eq := Quot.sound (Balance.step (i := P.productNonempty) (F := (E F).presheaf) h f v)
  change restrictedMk P F X h (act (E F) f v) =
    restrictedMk P F Y (comp h (P.mapArrow f.val)) v at eq
  rw [show act (E F) f v = act (EPlus F) f.val v from
    restrict_act (Family.inclusion C) (EPlus F) f v] at eq
  exact eq

private def alphaComponent (P : Products C) (F : SimplicialPresheafDiagram C) (d : C) :
    F.presheaf.value d ⟶ (L P F).presheaf.value d where
  app n := ↾fun v ↦ restrictedMk P F ((Family.singletonNonempty C).obj d)
    (P.leg (Family.single d) 0 n) (fun _ ↦ v)
  naturality m n a := by
    apply ConcreteCategory.hom_ext
    intro v
    change restrictedMk P F ((Family.singletonNonempty C).obj d)
        (P.leg (Family.single d) 0 n) (fun _ ↦ (F.presheaf.value d).map a v) =
      ((L P F).presheaf.value d).map a (restrictedMk P F ((Family.singletonNonempty C).obj d)
        (P.leg (Family.single d) 0 m) (fun _ ↦ v))
    rw [restrictedMk_map]
    exact congrArg (fun h ↦ restrictedMk P F ((Family.singletonNonempty C).obj d) h
      (fun _ ↦ (F.presheaf.value d).map a v)) (P.map_leg (Family.single d) 0 a).symm

/-- The original map `α`, induced by the singleton identity for `E` and the Kan unit. -/
@[no_expose] def alpha (P : Products C) (F : SimplicialPresheafDiagram C) : F ⟶ L P F :=
  SimplicialPresheaf.Transformation.ofAction (alphaComponent P F) (fun x y ↦ by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    rintro ⟨f, v⟩
    let X := (Family.singletonNonempty C).obj x
    let Y := (Family.singletonNonempty C).obj y
    let g : Family.SurjArrow X Y n := ((Family.singletonNonempty C).map x y).app n f
    change restrictedMk P F X (P.leg X.val (0 : Fin 1) n) (fun _ ↦ act F f v) =
      act (L P F) f (restrictedMk P F Y (P.leg Y.val (0 : Fin 1) n) (fun _ ↦ v))
    rw [restrictedMk_act]
    have hg : comp (P.leg X.val (0 : Fin 1) n) (P.mapArrow g.val) =
        comp f (P.leg Y.val (0 : Fin 1) n) := P.leg_mapArrow g.val (0 : Fin 1)
    rw [← hg, ← restrictedMk_balance P F _ g]
    exact congrArg (restrictedMk P F X (P.leg X.val (0 : Fin 1) n))
      (funext fun i ↦ (EPlus_act F g.val (fun _ ↦ v) i).symm))

private def betaAt (P : Products C) (F : SimplicialPresheafDiagram C) (d : C)
    (n : SimplexCategoryᵒᵖ) : ((L P F).presheaf.value d).obj n → ((LPlus P F).presheaf.value d).obj n :=
  Quot.lift (fun z ↦ plusMk P F z.1.val z.2.1 z.2.2) (by
    intro a b r
    cases r with
    | step h f v =>
      change plusMk P F _ h (act (E F) f v) = plusMk P F _ (comp h (P.mapArrow f.val)) v
      rw [show act (E F) f v = act (EPlus F) f.val v from
        restrict_act (Family.inclusion C) (EPlus F) f v, EPlus_act_tuple]
      exact plusMk_balance P F h f.val v)

private def betaComponent (P : Products C) (F : SimplicialPresheafDiagram C) (d : C) :
    (L P F).presheaf.value d ⟶ (LPlus P F).presheaf.value d where
  app n := ↾betaAt P F d n
  naturality m n a := by
    apply ConcreteCategory.hom_ext
    intro z
    refine Quot.inductionOn z ?_
    rintro ⟨X, h, v⟩
    change betaAt P F d n (((L P F).presheaf.value d).map a (restrictedMk P F X h v)) =
      ((LPlus P F).presheaf.value d).map a (plusMk P F X.val h v)
    rw [restrictedMk_map, plusMk_map]
    rfl

/-- The original map `β` induced by inclusion of the restricted envelope. -/
@[no_expose] def beta (P : Products C) (F : SimplicialPresheafDiagram C) : L P F ⟶ LPlus P F :=
  SimplicialPresheaf.Transformation.ofAction (betaComponent P F) (fun d e ↦ by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    rintro ⟨f, z⟩
    refine Quot.inductionOn z ?_
    rintro ⟨X, h, v⟩
    change betaAt P F d n (act (L P F) f (restrictedMk P F X h v)) =
      act (LPlus P F) f (plusMk P F X.val h v)
    rw [restrictedMk_act, plusMk_act]
    rfl)

/-- The canonical map used by HTT Lemma 5.5.9.6. -/
def unit (P : Products C) (F : SimplicialPresheafDiagram C) : F ⟶ LPlus P F :=
  alpha P F ≫ beta P F

theorem unit_app (P : Products C) (F : SimplicialPresheafDiagram C) (d : C)
    (n : SimplexCategoryᵒᵖ) (v : (F.presheaf.value d).obj n) :
    (component (unit P F) d).app n v =
      plusMk P F (Family.single d) (P.leg (Family.single d) 0 n) (fun _ ↦ v) := by
  rw [unit, component_comp, alpha, beta]
  simp only [component, SimplicialPresheaf.Transformation.mapValue_ofAction]
  rfl

end Diagram
end HigherToposTheory.EnrichedProductReflection

namespace HigherToposTheory.EnrichedProductReflection.Diagram

variable {C : SmallSimplicialCategory.{u}}

/-- The Book's existing parametrized enriched transformations. -/
abbrev Param (K : SSet.{u}) (F G : SimplicialPresheafDiagram C) :=
  SimplicialPresheaf.ParameterizedTransformation F.presheaf G.presheaf K

namespace Param

variable {K : SSet.{u}} {F G : SimplicialPresheafDiagram C}

/-- Evaluate the actual tensor component on a diagram simplex and a parameter. -/
abbrev evaluate (t : Param K F G) (d : C) (n : SimplexCategoryᵒᵖ)
    (k : K.obj n) (v : (F.presheaf.value d).obj n) : (G.presheaf.value d).obj n :=
  (t.app d).app n ⟨v, k⟩

theorem simplicial (t : Param K F G) (d : C) {m n : SimplexCategoryᵒᵖ} (a : m ⟶ n)
    (k : K.obj m) (v : (F.presheaf.value d).obj m) :
    (G.presheaf.value d).map a (evaluate t d m k v) =
      evaluate t d n (K.map a k) ((F.presheaf.value d).map a v) :=
  ((t.app d).naturality_apply a ⟨v, k⟩).symm

theorem action_naturality (t : Param K F G) {x y : C} (n : SimplexCategoryᵒᵖ)
    (h : H x y n) (k : K.obj n) (v : (F.presheaf.value y).obj n) :
    act G h (evaluate t y n k v) = evaluate t x n k (act F h v) :=
  (t.naturality_app x y n h v k).symm

theorem ext {s t : Param K F G}
    (h : ∀ d n k v, evaluate s d n k v = evaluate t d n k v) : s = t := by
  apply SimplicialPresheaf.ParameterizedTransformation.ext
  funext d
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  rintro ⟨v, k⟩
  exact h d n k v

/-- Construct an actual parametrized transformation from its degreewise
components and the simplicial and action naturality equations. -/
def ofDegreewise
    (f : ∀ (d : C) (n : SimplexCategoryᵒᵖ), K.obj n → (F.presheaf.value d).obj n →
      (G.presheaf.value d).obj n)
    (hs : ∀ (d : C) {m n : SimplexCategoryᵒᵖ} (a : m ⟶ n)
      (k : K.obj m) (v : (F.presheaf.value d).obj m),
      (G.presheaf.value d).map a (f d m k v) =
        f d n (K.map a k) ((F.presheaf.value d).map a v))
    (hn : ∀ {x y : C} (n : SimplexCategoryᵒᵖ) (h : H x y n)
      (k : K.obj n) (v : (F.presheaf.value y).obj n),
      act G h (f y n k v) = f x n k (act F h v)) : Param K F G where
  app d := {
    app n := ↾fun p ↦ f d n p.2 p.1
    naturality _ _ a := by
      apply ConcreteCategory.hom_ext
      rintro ⟨v, k⟩
      exact (hs d a k v).symm }
  naturality x y := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    rintro ⟨h, v, k⟩
    exact (hn n h k v).symm

/-- Precomposition uses the original parameter-independent transformation and
the Book's composition with a common parameter. -/
def precomp {F' : SimplicialPresheafDiagram C}
    (a : F' ⟶ F) (s : Param K F G) : Param K F' G :=
  (SimplicialPresheaf.ParameterizedTransformation.ofTransformation F'.presheaf K a).comp s

end Param

/-- The original simplicial mapping object of the Book's enriched diagrams. -/
abbrev mapping (F G : SimplicialPresheafDiagram C) : SSet.{u} :=
  SimplicialPresheaf.enrichedMapping F.presheaf G.presheaf

/-- Precomposition as a map of the original simplicial mapping objects. -/
def mappingPrecomp {F F' G : SimplicialPresheafDiagram C} (a : F' ⟶ F) :
    mapping F G ⟶ mapping F' G where
  app _ := ↾(Param.precomp a)
  naturality _ _ _ := rfl

/-- Precomposition evaluates the original transformation on the input simplex
and leaves the parameter untouched. -/
theorem mappingPrecomp_evaluate {F F' G : SimplicialPresheafDiagram C} (a : F' ⟶ F)
    (n : SimplexCategoryᵒᵖ) (t : (mapping F G).obj n) (d : C) (m : SimplexCategoryᵒᵖ)
    (k : (SSet.stdSimplex.obj n.unop : SSet.{u}).obj m) (v : (F'.presheaf.value d).obj m) :
    Param.evaluate ((mappingPrecomp a).app n t) d m k v =
      Param.evaluate t d m k ((SimplicialPresheafDiagram.component a d).app m v) := rfl

variable (P : Products C) {F G : SimplicialPresheafDiagram C}

private def productValues (pres : PreservesProducts P G) (X : Family C) (n : SimplexCategoryᵒᵖ) :
    (G.presheaf.value (P.obj X)).obj n ≃ (∀ i, (G.presheaf.value (X.obj i)).obj n) :=
  Equiv.ofBijective _ ((preservesProducts_iff P G).mp pres X n)

private theorem productValues_apply (pres : PreservesProducts P G) (X : Family C)
    (n : SimplexCategoryᵒᵖ) (v : (G.presheaf.value (P.obj X)).obj n) (i : Fin X.size) :
    productValues P pres X n v i = act G (P.leg X i n) v := rfl

private def extendParamTuple {K : SSet.{u}} (pres : PreservesProducts P G)
    (t : Param K F G) (X : Family C) (n : SimplexCategoryᵒᵖ)
    (k : K.obj n) (v : ∀ i, (F.presheaf.value (X.obj i)).obj n) :
    (G.presheaf.value (P.obj X)).obj n :=
  (productValues P pres X n).symm (fun i ↦ Param.evaluate t (X.obj i) n k (v i))

private theorem extendParamTuple_coord {K : SSet.{u}} (pres : PreservesProducts P G)
    (t : Param K F G) (X : Family C) (n : SimplexCategoryᵒᵖ)
    (k : K.obj n) (v : ∀ i, (F.presheaf.value (X.obj i)).obj n) (i : Fin X.size) :
    act G (P.leg X i n) (extendParamTuple P pres t X n k v) = Param.evaluate t (X.obj i) n k (v i) :=
  congrFun ((productValues P pres X n).apply_symm_apply _) i

private theorem extendParamTuple_map {K : SSet.{u}} (pres : PreservesProducts P G)
    (t : Param K F G) (X : Family C) {m n : SimplexCategoryᵒᵖ} (a : m ⟶ n)
    (k : K.obj m) (v : ∀ i, (F.presheaf.value (X.obj i)).obj m) :
    (G.presheaf.value (P.obj X)).map a (extendParamTuple P pres t X m k v) =
      extendParamTuple P pres t X n (K.map a k) (fun i ↦ (F.presheaf.value (X.obj i)).map a (v i)) := by
  apply (productValues P pres X n).injective
  funext i
  simp only [productValues_apply]
  calc
    _ = (G.presheaf.value (X.obj i)).map a (act G (P.leg X i m) (extendParamTuple P pres t X m k v)) := by
      rw [act_map, P.map_leg]
    _ = _ := by rw [extendParamTuple_coord, extendParamTuple_coord, Param.simplicial t]

private theorem extendParamTuple_act {K : SSet.{u}} (pres : PreservesProducts P G)
    (t : Param K F G) {X Y : Family C} (n : SimplexCategoryᵒᵖ) (f : Family.Arrow X Y n)
    (k : K.obj n) (v : ∀ i, (F.presheaf.value (Y.obj i)).obj n) :
    act G (P.mapArrow f) (extendParamTuple P pres t Y n k v) =
      extendParamTuple P pres t X n k (fun i ↦ act F (f.hom i) (v (f.index i))) := by
  apply (productValues P pres X n).injective
  funext i
  simp only [productValues_apply]
  rw [← act_comp, P.leg_mapArrow, act_comp, extendParamTuple_coord, extendParamTuple_coord]
  exact Param.action_naturality t n (f.hom i) k (v (f.index i))

private def extendParamAt {K : SSet.{u}} (pres : PreservesProducts P G) (t : Param K F G)
    (d : C) (n : SimplexCategoryᵒᵖ) (k : K.obj n) :
    ((LPlus P F).presheaf.value d).obj n → (G.presheaf.value d).obj n :=
  Quot.lift (fun z ↦ act G z.2.1 (extendParamTuple P pres t z.1 n k z.2.2)) (by
    intro a b r
    cases r with
    | step h f v =>
      change act G h (extendParamTuple P pres t _ n k (act (EPlus F) f v)) =
        act G (comp h (P.mapArrow f)) (extendParamTuple P pres t _ n k v)
      rw [act_comp, extendParamTuple_act, EPlus_act_tuple])

/-- Factor a parametrized map through the canonical reflection by the enriched
coend, using the product universal property coordinate by coordinate. -/
@[no_expose] def extendParam {K : SSet.{u}} (pres : PreservesProducts P G) (t : Param K F G) :
    Param K (LPlus P F) G :=
  Param.ofDegreewise (extendParamAt P pres t) (fun d _ _ a k z ↦ by
    obtain ⟨X, h, v, rfl⟩ := plusMk_surjective P F z
    rw [plusMk_map]
    change (G.presheaf.value d).map a (act G h (extendParamTuple P pres t X _ k v)) =
      act G ((d ⟶[SSet.{u}] P.obj X).map a h) (extendParamTuple P pres t X _ _ _)
    rw [act_map, extendParamTuple_map]) (fun n h k z ↦ by
    obtain ⟨X, g, v, rfl⟩ := plusMk_surjective P F z
    rw [plusMk_act]
    exact (act_comp G h g (extendParamTuple P pres t X n k v)).symm)

theorem extendParam_precomp {K : SSet.{u}} (pres : PreservesProducts P G)
    (t : Param K F G) : Param.precomp (unit P F) (extendParam P pres t) = t := by
  apply Param.ext
  intro d n k v
  change extendParamAt P pres t d n k ((SimplicialPresheafDiagram.component (unit P F) d).app n v) = _
  rw [unit_app]
  exact extendParamTuple_coord P pres t (Family.single d) n k (fun _ ↦ v) 0

theorem plusMk_leg_single (F : SimplicialPresheafDiagram C)
    (X : Family C) (n : SimplexCategoryᵒᵖ) (v : ∀ i, (F.presheaf.value (X.obj i)).obj n)
    (i : Fin X.size) :
    plusMk P F X (P.leg X i n) v =
      (SimplicialPresheafDiagram.component (unit P F) (X.obj i)).app n (v i) := by
  rw [unit_app]
  let f : Family.Arrow (Family.single (X.obj i)) X n :=
    ⟨fun _ ↦ i, fun _ ↦ identity (X.obj i) n⟩
  have h := plusMk_balance P F (P.leg (Family.single (X.obj i)) 0 n) f v
  rw [P.leg_mapArrow] at h
  change plusMk P F (Family.single (X.obj i)) _ (fun _ ↦ act F (identity (X.obj i) n) (v i)) =
    plusMk P F X (comp (identity (X.obj i) n) (P.leg X i n)) v at h
  calc
    _ = plusMk P F X (comp (identity (X.obj i) n) (P.leg X i n)) v :=
      congrArg (fun a ↦ plusMk P F X a v) (identity_comp (P.leg X i n)).symm
    _ = _ := h.symm
    _ = _ := congrArg (fun a ↦ plusMk P F (Family.single (X.obj i))
      (P.leg (Family.single (X.obj i)) 0 n) (fun _ ↦ a)) (act_id F (X.obj i) (v i))

private theorem precomp_extendParam {K : SSet.{u}} (pres : PreservesProducts P G)
    (s : Param K (LPlus P F) G) : extendParam P pres (Param.precomp (unit P F) s) = s := by
  apply Param.ext
  intro d n k z
  obtain ⟨X, h, v, rfl⟩ := plusMk_surjective P F z
  change act G h (extendParamTuple P pres (Param.precomp (unit P F) s) X n k v) =
    Param.evaluate s d n k (plusMk P F X h v)
  have natH := Param.action_naturality s n h k (plusMk P F X (identity (P.obj X) n) v)
  rw [plusMk_act, comp_identity] at natH
  rw [← natH]
  congr 1
  apply (productValues P pres X n).injective
  funext i
  simp only [productValues_apply, extendParamTuple_coord]
  rw [Param.action_naturality s, plusMk_act, comp_identity, plusMk_leg_single]
  rfl

/-- HTT Lemma 5.5.9.6(2). The map on simplicial mapping objects is literally
precomposition by `β ∘ α` and is an isomorphism for product-preserving targets. -/
theorem isIso_mappingPrecomp_unit (pres : PreservesProducts P G) :
    IsIso (mappingPrecomp (G := G) (unit P F)) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  rw [isIso_iff_bijective]
  change Function.Bijective (Param.precomp (K := SSet.stdSimplex.obj n.unop) (G := G) (unit P F))
  exact ⟨Function.LeftInverse.injective (precomp_extendParam P pres),
    Function.RightInverse.surjective (extendParam_precomp P pres)⟩

end HigherToposTheory.EnrichedProductReflection.Diagram

namespace HigherToposTheory.EnrichedProductReflection

namespace Family

variable {C : SmallSimplicialCategory.{u}} {k : ℕ}

/-- The disjoint union of the index sets, enumerated by a finite ordinal. -/
def blockIndex (X : Fin k → Family C) :
    Fin (Fintype.card (Σ i, Fin (X i).size)) ≃ (Σ i, Fin (X i).size) :=
  (Fintype.equivFin _).symm

/-- The concatenation of a finite tuple of families, including the empty tuple. -/
def block (X : Fin k → Family C) : Family C :=
  ⟨_, fun j ↦ (X ((blockIndex X) j).1).obj ((blockIndex X) j).2⟩

private def transportedId (X : Fin k → Family C)
    {i j : Σ i, Fin (X i).size} (e : i = j) (n : SimplexCategoryᵒᵖ) :
    H ((X i.1).obj i.2) ((X j.1).obj j.2) n := by
  subst j
  exact identity _ n

/-- The inclusion of one block in the concatenated family, in the indexing variance. -/
@[no_expose] def blockLeg (X : Fin k → Family C) (i : Fin k) (n : SimplexCategoryᵒᵖ) :
    Arrow (X i) (block X) n :=
  ⟨fun j ↦ (blockIndex X).symm ⟨i, j⟩,
    fun j ↦ transportedId X ((blockIndex X).apply_symm_apply ⟨i, j⟩).symm n⟩

/-- The map from a concatenated family assembled from its blocks. -/
def blockDesc {X : Fin k → Family C} {Y : Family C} {n : SimplexCategoryᵒᵖ}
    (f : ∀ i, Arrow (X i) Y n) : Arrow (block X) Y n :=
  ⟨fun j ↦ (f ((blockIndex X) j).1).index ((blockIndex X) j).2,
    fun j ↦ (f ((blockIndex X) j).1).hom ((blockIndex X) j).2⟩

private theorem Arrow.ext_coords {X Y : Family C} {n : SimplexCategoryᵒᵖ}
    {a b : Arrow X Y n} (hi : ∀ i, a.index i = b.index i)
    (hh : ∀ i, HEq (a.hom i) (b.hom i)) : a = b := by
  cases a with
  | mk ai ah =>
    cases b with
    | mk bi bh =>
      have e : ai = bi := funext hi
      subst bi
      have q : ah = bh := funext fun i ↦ eq_of_heq (hh i)
      subst bh
      rfl

private theorem transportedId_comp (X : Fin k → Family C)
    {Y : Family C} {n : SimplexCategoryᵒᵖ} (f : ∀ i, Arrow (X i) Y n)
    {j q : Σ i, Fin (X i).size} (e : j = q) :
    HEq (comp (transportedId X e n) ((f q.1).hom q.2)) ((f j.1).hom j.2) := by
  subst q
  exact heq_of_eq (identity_comp _)

theorem blockLeg_blockDesc {X : Fin k → Family C} {Y : Family C} {n : SimplexCategoryᵒᵖ}
    (f : ∀ i, Arrow (X i) Y n) (i : Fin k) :
    arrowComp (blockLeg X i n) (blockDesc f) = f i := by
  apply Arrow.ext_coords
  · intro j
    exact congrArg (fun p : Σ i, Fin (X i).size ↦ (f p.1).index p.2)
      ((blockIndex X).apply_symm_apply ⟨i, j⟩)
  · intro j
    exact transportedId_comp X f ((blockIndex X).apply_symm_apply ⟨i, j⟩).symm

end Family

namespace Products

variable {C : SmallSimplicialCategory.{u}} (P : Products C)

/-- The map on composites of family simplices. -/
theorem mapArrow_comp {X Y Z : Family C} {n : SimplexCategoryᵒᵖ}
    (f : Family.Arrow X Y n) (g : Family.Arrow Y Z n) :
    P.mapArrow (Family.arrowComp f g) = comp (P.mapArrow f) (P.mapArrow g) :=
  (degreeFunctor P.product n).map_comp f g

theorem mapArrow_id (X : Family C) (n : SimplexCategoryᵒᵖ) :
    P.mapArrow (Family.arrowId X n) = identity (P.obj X) n :=
  (degreeFunctor P.product n).map_id X

end Products

namespace Diagram

variable {C : SmallSimplicialCategory.{u}} {k : ℕ}

private abbrev values (F : SimplicialPresheafDiagram C) (X : Family C) (n : SimplexCategoryᵒᵖ) :=
  ∀ j, (F.presheaf.value (X.obj j)).obj n

private def blockValues (F : SimplicialPresheafDiagram C)
    {X : Fin k → Family C} {n : SimplexCategoryᵒᵖ} (v : ∀ i, values F (X i) n) :
    values F (Family.block X) n :=
  fun j ↦ v ((Family.blockIndex X) j).1 ((Family.blockIndex X) j).2

private theorem transportedId_act (F : SimplicialPresheafDiagram C)
    {X : Fin k → Family C} {n : SimplexCategoryᵒᵖ}
    (v : ∀ i, values F (X i) n) {j q : Σ i, Fin (X i).size} (e : j = q) :
    act F (Family.transportedId X e n) (v q.1 q.2) = v j.1 j.2 := by
  subst q
  exact act_id F _ _

private theorem blockValues_proj (F : SimplicialPresheafDiagram C)
    {X : Fin k → Family C} {n : SimplexCategoryᵒᵖ}
    (v : ∀ i, values F (X i) n) (i : Fin k) :
    act (EPlus F) (Family.blockLeg X i n) (blockValues F v) = v i := by
  funext j
  rw [EPlus_act]
  exact transportedId_act F v ((Family.blockIndex X).apply_symm_apply ⟨i, j⟩).symm

private theorem blockValues_desc (F : SimplicialPresheafDiagram C)
    {X : Fin k → Family C} {Y : Family C} {n : SimplexCategoryᵒᵖ}
    (f : ∀ i, Family.Arrow (X i) Y n) (v : values F Y n) :
    act (EPlus F) (Family.blockDesc f) v =
      blockValues F (fun i ↦ act (EPlus F) (f i) v) := by
  funext j
  rw [EPlus_act]
  change act F _ _ =
    act (EPlus F) (f ((Family.blockIndex X) j).1) v ((Family.blockIndex X) j).2
  rw [EPlus_act]
  rfl

private abbrev Reps (P : Products C) (F : SimplicialPresheafDiagram C)
    (d : C) (n : SimplexCategoryᵒᵖ) :=
  SimplicialPresheafDiagram.Generator P.product (EPlus F).presheaf d n

private abbrev balance (P : Products C) (F : SimplicialPresheafDiagram C)
    (d : C) (n : SimplexCategoryᵒᵖ) :=
  SimplicialPresheafDiagram.Balance P.product (EPlus F).presheaf d n

private def merge (P : Products C) (F : SimplicialPresheafDiagram C)
    (X : Family C) (n : SimplexCategoryᵒᵖ)
    (z : ∀ i, Reps P F (X.obj i) n) : ((LPlus P F).presheaf.value (P.obj X)).obj n :=
  let B := fun i ↦ (z i).1
  plusMk P F (Family.block B)
    (P.desc (fun i ↦ comp (z i).2.1 (P.mapArrow (Family.blockLeg B i n))))
    (blockValues F (fun i ↦ (z i).2.2))

private theorem merge_projection (P : Products C) (F : SimplicialPresheafDiagram C)
    (X : Family C) (n : SimplexCategoryᵒᵖ) (z : ∀ i, Reps P F (X.obj i) n) (i : Fin X.size) :
    act (LPlus P F) (P.leg X i n) (merge P F X n z) = plusMk P F (z i).1 (z i).2.1 (z i).2.2 := by
  unfold merge
  rw [plusMk_act, P.leg_desc]
  let B := fun i ↦ (z i).1
  have h := plusMk_balance P F (z i).2.1 (Family.blockLeg B i n)
    (blockValues F (fun j ↦ (z j).2.2))
  rw [← EPlus_act_tuple, blockValues_proj] at h
  exact h.symm

private theorem merge_fold (P : Products C) (F : SimplicialPresheafDiagram C)
    (X Y : Family C) (n : SimplexCategoryᵒᵖ) (h : H (P.obj X) (P.obj Y) n) (v : values F Y n) :
    merge P F X n (fun i ↦ ⟨Y, comp (P.leg X i n) h, v⟩) = plusMk P F Y h v := by
  let B : Fin X.size → Family C := fun _ ↦ Y
  let f := Family.blockDesc (X := B) (fun _ ↦ Family.arrowId Y n)
  let q := P.desc (X := X) (fun i ↦ comp (comp (P.leg X i n) h) (P.mapArrow (Family.blockLeg B i n)))
  have hq : comp q (P.mapArrow f) = h := by
    apply P.hom_ext
    intro i
    rw [← comp_assoc, P.leg_desc, comp_assoc, ← P.mapArrow_comp, Family.blockLeg_blockDesc,
      P.mapArrow_id, comp_identity]
  change plusMk P F (Family.block B) q (blockValues F fun _ ↦ v) = _
  have hb := plusMk_balance P F q f v
  rw [← EPlus_act_tuple, blockValues_desc, hq] at hb
  have hv : (fun _ : Fin X.size ↦ act (EPlus F) (Family.arrowId Y n) v) = fun _ ↦ v :=
    funext fun _ ↦ act_id (EPlus F) Y v
  rw [hv] at hb
  exact hb

end Diagram
end HigherToposTheory.EnrichedProductReflection

namespace HigherToposTheory.EnrichedProductReflection.Diagram

variable {C : SmallSimplicialCategory.{u}}

private theorem merge_transition (P : Products C) (F : SimplicialPresheafDiagram C)
    (X : Family C) (n : SimplexCategoryᵒᵖ) (z w : ∀ i, Reps P F (X.obj i) n)
    (f : ∀ i, Family.Arrow (z i).1 (w i).1 n)
    (hh : ∀ i, comp (z i).2.1 (P.mapArrow (f i)) = (w i).2.1)
    (hv : ∀ i, act (EPlus F) (f i) (w i).2.2 = (z i).2.2) :
    merge P F X n z = merge P F X n w := by
  let Z := fun i ↦ (z i).1
  let W := fun i ↦ (w i).1
  let g := Family.blockDesc (X := Z) (fun i ↦ Family.arrowComp (f i) (Family.blockLeg W i n))
  let q := P.desc (X := X) (fun i ↦ comp (z i).2.1 (P.mapArrow (Family.blockLeg Z i n)))
  let r := P.desc (X := X) (fun i ↦ comp (w i).2.1 (P.mapArrow (Family.blockLeg W i n)))
  have hqr : comp q (P.mapArrow g) = r := by
    apply P.hom_ext
    intro i
    rw [← comp_assoc, P.leg_desc, P.leg_desc, comp_assoc, ← P.mapArrow_comp,
      Family.blockLeg_blockDesc, P.mapArrow_comp, ← comp_assoc, hh]
    rfl
  have hvo : act (EPlus F) g (blockValues F (fun i ↦ (w i).2.2)) =
      blockValues F (fun i ↦ (z i).2.2) := by
    unfold g
    rw [blockValues_desc]
    congr 1
    funext i
    change act (EPlus F) (comp (f i) (Family.blockLeg W i n)) (blockValues F _) = _
    rw [act_comp, blockValues_proj, hv]
  change plusMk P F (Family.block Z) q (blockValues F fun i ↦ (z i).2.2) =
    plusMk P F (Family.block W) r (blockValues F fun i ↦ (w i).2.2)
  have hb := plusMk_balance P F q g (blockValues F (fun i ↦ (w i).2.2))
  rw [← EPlus_act_tuple, hvo, hqr] at hb
  exact hb

private theorem merge_of_balance (P : Products C) (F : SimplicialPresheafDiagram C)
    (X : Family C) (n : SimplexCategoryᵒᵖ) (z w : ∀ i, Reps P F (X.obj i) n)
    (h : ∀ i, z i = w i ∨ balance P F (X.obj i) n (z i) (w i)) :
    merge P F X n z = merge P F X n w := by
  have hw (i : Fin X.size) :
      ∃ f : Family.Arrow (z i).1 (w i).1 n,
        comp (z i).2.1 (P.mapArrow f) = (w i).2.1 ∧
          act (EPlus F) f (w i).2.2 = (z i).2.2 := by
    rcases h i with he | hb
    · generalize hu : z i = u at he ⊢
      rw [← he]
      refine ⟨Family.arrowId u.1 n, ?_, act_id (EPlus F) u.1 u.2.2⟩
      rw [P.mapArrow_id]
      exact comp_identity u.2.1
    · generalize hu : z i = u at hb ⊢
      generalize hv : w i = v at hb ⊢
      cases hb with
      | step a f v => exact ⟨f, rfl, rfl⟩
  choose f hf hg using hw
  exact merge_transition P F X n z w f hf hg

private theorem finiteQuotSound {k : ℕ} {A : Fin k → Type u} {T : Type u}
    (r : ∀ i, A i → A i → Prop) (f : (∀ i, A i) → T)
    (hf : ∀ a b, (∀ i, a i = b i ∨ r i (a i) (b i)) → f a = f b)
    (a b : ∀ i, A i) (h : ∀ i, Quot.mk (r i) (a i) = Quot.mk (r i) (b i)) :
    f a = f b := by
  classical
  have one (a : ∀ i, A i) (i : Fin k) (v w : A i)
      (e : Quot.mk (r i) v = Quot.mk (r i) w) :
      f (Function.update a i v) = f (Function.update a i w) := by
    let g : Quot (r i) → T := Quot.lift (fun s ↦ f (Function.update a i s)) (by
      intro s t hst
      apply hf
      intro j
      by_cases hj : j = i
      · subst j
        exact Or.inr (by simpa only [Function.update_self] using hst)
      · exact Or.inl (by simp only [Function.update_of_ne hj]))
    exact congrArg g e
  have many (s : Finset (Fin k)) (a b : ∀ i, A i)
      (h : ∀ i ∈ s, Quot.mk (r i) (a i) = Quot.mk (r i) (b i))
      (he : ∀ i ∉ s, a i = b i) : f a = f b := by
    induction s using Finset.induction_on generalizing a b with
    | empty =>
      exact congrArg f (funext fun i ↦ he i (Finset.notMem_empty i))
    | @insert i s hi ih =>
      let c := Function.update a i (b i)
      have hac : f a = f c := by
        have e := one a i (a i) (b i) (h i (Finset.mem_insert_self i s))
        simpa only [Function.update_eq_self] using e
      refine hac.trans (ih c b (fun j hj ↦ ?_) (fun j hj ↦ ?_))
      · have hji : j ≠ i := fun eq ↦ hi (eq ▸ hj)
        simpa only [c, Function.update_of_ne hji] using h j (Finset.mem_insert_of_mem hj)
      · by_cases hji : j = i
        · subst j
          exact Function.update_self i (b i) a
        · exact (Function.update_of_ne hji _ _).trans (he j (by simp [hji, hj]))
  exact many Finset.univ a b (fun i _ ↦ h i) (fun i hi ↦ (hi (Finset.mem_univ i)).elim)

private theorem merge_eq (P : Products C) (F : SimplicialPresheafDiagram C)
    (X : Family C) (n : SimplexCategoryᵒᵖ) (z w : ∀ i, Reps P F (X.obj i) n)
    (h : ∀ i, plusMk P F (z i).1 (z i).2.1 (z i).2.2 =
      plusMk P F (w i).1 (w i).2.1 (w i).2.2) :
    merge P F X n z = merge P F X n w :=
  finiteQuotSound (fun i ↦ balance P F (X.obj i) n) (merge P F X n)
    (merge_of_balance P F X n) z w h

/-- HTT Lemma 5.5.9.6(1). The literal projections of the enriched left Kan
extension are invertible as a product comparison, including the empty family. -/
theorem LPlus_preservesProducts (P : Products C) (F : SimplicialPresheafDiagram C) :
    PreservesProducts P (LPlus P F) := by
  apply (preservesProducts_iff P (LPlus P F)).mpr
  intro X n
  constructor
  · intro a b hab
    obtain ⟨Y, h, v, rfl⟩ := plusMk_surjective P F a
    obtain ⟨Z, g, w, rfl⟩ := plusMk_surjective P F b
    rw [← merge_fold P F X Y, ← merge_fold P F X Z]
    apply merge_eq
    intro i
    have eq := congrFun hab i
    change act (LPlus P F) (P.leg X i n) (plusMk P F Y h v) =
      act (LPlus P F) (P.leg X i n) (plusMk P F Z g w) at eq
    rw [plusMk_act, plusMk_act] at eq
    change plusMk P F Y (comp (P.leg X i n) h) v = plusMk P F Z (comp (P.leg X i n) g) w
    exact eq
  · intro target
    have existsRep (i : Fin X.size) := plusMk_surjective P F (target i)
    choose Y h v eq using existsRep
    let r : ∀ i, Reps P F (X.obj i) n := fun i ↦ ⟨Y i, h i, v i⟩
    exact ⟨merge P F X n r, funext fun i ↦ (merge_projection P F X n r i).trans (eq i)⟩

/-- Both assertions of HTT Lemma 5.5.9.6 for the original enriched extension and unit. -/
theorem productReflection (P : Products C) (F : SimplicialPresheafDiagram C) :
    PreservesProducts P (LPlus P F) ∧
      ∀ G : SimplicialPresheafDiagram C, PreservesProducts P G →
        IsIso (mappingPrecomp (G := G) (unit P F)) :=
  ⟨LPlus_preservesProducts P F, fun _ ↦ isIso_mappingPrecomp_unit P⟩

end HigherToposTheory.EnrichedProductReflection.Diagram

namespace HigherToposTheory.EnrichedProductReflection.Diagram

variable {C : SmallSimplicialCategory.{u}}

/-- The map to the product of the actual values, regarded as an isomorphism. -/
def LPlusProductIso (P : Products C) (F : SimplicialPresheafDiagram C) (X : Family C) :
    (LPlus P F).presheaf.value (P.obj X) ≅ tuple (fun i ↦ (LPlus P F).presheaf.value (X.obj i)) :=
  letI := LPlus_preservesProducts P F X
  asIso (productComparison P (LPlus P F) X)

/-- The enriched mapping isomorphism whose forward map precomposes by `β ∘ α`. -/
def mappingReflectionIso (P : Products C) (F G : SimplicialPresheafDiagram C)
    (pres : PreservesProducts P G) : mapping (LPlus P F) G ≅ mapping F G :=
  letI := isIso_mappingPrecomp_unit (F := F) P pres
  asIso (mappingPrecomp (unit P F))

end HigherToposTheory.EnrichedProductReflection.Diagram

namespace HigherToposTheory.EnrichedProductReflection.Diagram

open SimplicialPresheafDiagram

variable {C : SmallSimplicialCategory.{u}} {F G : SimplicialPresheafDiagram C}

private def familyComponent (a : F ⟶ G) (X : Family C) :
    (EPlus F).presheaf.value X ⟶ (EPlus G).presheaf.value X where
  app n := ↾fun v i ↦ (component a (X.obj i)).app n (v i)
  naturality m n b := by
    apply ConcreteCategory.hom_ext
    intro v
    exact funext fun i ↦ (component a (X.obj i)).naturality_apply b (v i)

/-- The coordinatewise extension of a diagram transformation. -/
@[no_expose] def familyMap (a : F ⟶ G) : EPlus F ⟶ EPlus G :=
  SimplicialPresheaf.Transformation.ofAction (familyComponent a) (fun X Y ↦ by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    rintro ⟨f, v⟩
    funext i
    change (component a (X.obj i)).app n (act (EPlus F) f v i) =
      act (EPlus G) f (fun j ↦ (component a (Y.obj j)).app n (v j)) i
    rw [EPlus_act, EPlus_act]
    exact mapValue_act a (f.hom i) (v (f.index i)))

private theorem familyMap_component (a : F ⟶ G) (X : Family C) :
    component (familyMap a) X = familyComponent a X :=
  SimplicialPresheaf.Transformation.mapValue_ofAction _ _ _

/-- The enriched finite-family extension on diagrams and transformations. -/
def EPlusFunctor :
    SimplicialPresheafDiagram C ⥤ SimplicialPresheafDiagram (Family.envelope C) where
  obj := EPlus
  map := familyMap
  map_id F := by
    apply hom_ext
    intro X
    show component (familyMap (𝟙 F)) X = component (𝟙 (EPlus F)) X
    rw [familyMap_component, component_id]
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro v
    funext i
    change (component (𝟙 F) (X.obj i)).app n (v i) = v i
    rw [component_id]
    rfl
  map_comp a b := by
    apply hom_ext
    intro X
    show component (familyMap (a ≫ b)) X = component (familyMap a ≫ familyMap b) X
    rw [component_comp, familyMap_component, familyMap_component, familyMap_component]
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro v
    funext i
    change (component (a ≫ b) (X.obj i)).app n (v i) =
      (component b (X.obj i)).app n ((component a (X.obj i)).app n (v i))
    rw [component_comp]
    rfl

/-- The finite-product reflection functor, computed by the enriched coend. -/
def LPlusFunctor (P : Products C) :
    SimplicialPresheafDiagram C ⥤ SimplicialPresheafDiagram C :=
  EPlusFunctor ⋙ SimplicialPresheafDiagram.extend P.product

/-- The intermediate Kan extension functor from the restricted envelope. -/
def LFunctor (P : Products C) :
    SimplicialPresheafDiagram C ⥤ SimplicialPresheafDiagram C :=
  EPlusFunctor ⋙ SimplicialPresheafDiagram.restrict (Family.inclusion C) ⋙
    SimplicialPresheafDiagram.extend P.productNonempty

theorem LPlusFunctor_obj (P : Products C) (F : SimplicialPresheafDiagram C) :
    (LPlusFunctor P).obj F = LPlus P F := by
  rfl

theorem LFunctor_obj (P : Products C) (F : SimplicialPresheafDiagram C) :
    (LFunctor P).obj F = L P F := by
  rfl

end HigherToposTheory.EnrichedProductReflection.Diagram

namespace HigherToposTheory.EnrichedProductReflection.Diagram

open SimplicialPresheafDiagram

variable {C : SmallSimplicialCategory.{u}} {F G : SimplicialPresheafDiagram C} (P : Products C)

theorem beta_app {d : C} {n : SimplexCategoryᵒᵖ} (X : Family.NonemptyFamily C)
    (h : H d (P.obj X.val) n) (v : ∀ i, (F.presheaf.value (X.val.obj i)).obj n) :
    (component (beta P F) d).app n (restrictedMk P F X h v) = plusMk P F X.val h v := by
  rw [beta]
  simp only [component, SimplicialPresheaf.Transformation.mapValue_ofAction]
  rfl

theorem alpha_app (d : C) (n : SimplexCategoryᵒᵖ) (v : (F.presheaf.value d).obj n) :
    (component (alpha P F) d).app n v =
      restrictedMk P F ((Family.singletonNonempty C).obj d)
        (P.leg (Family.single d) (0 : Fin 1) n) (fun _ ↦ v) := by
  rw [alpha]
  simp only [component, SimplicialPresheaf.Transformation.mapValue_ofAction]
  rfl

/-- At the singleton, `α` is the original Kan extension unit applied to the
singleton tuple, then pulled back along the product injection. -/
theorem alpha_from_kan_unit (d : C) (n : SimplexCategoryᵒᵖ)
    (v : (F.presheaf.value d).obj n) :
    (component (alpha P F) d).app n v =
      act (L P F) (P.leg (Family.single d) (0 : Fin 1) n)
        ((restrictValueIso P.productNonempty (L P F) ((Family.singletonNonempty C).obj d)).hom.app n
          ((component ((extendAdjunction P.productNonempty).unit.app (E F))
            ((Family.singletonNonempty C).obj d)).app n
              ((restrictValueIso (Family.inclusion C) (EPlus F)
                ((Family.singletonNonempty C).obj d)).inv.app n (fun _ ↦ v)))) := by
  rw [alpha_app]
  unfold restrictValueIso
  have hu : (extendAdjunction P.productNonempty).unit.app (E F) =
      extensionUnit P.productNonempty (E F) := by
    change (extensionUnit P.productNonempty (E F)) ≫ (restrict P.productNonempty).map
      (𝟙 ((extend P.productNonempty).obj (E F))) = _
    exact (congrArg (fun a ↦ extensionUnit P.productNonempty (E F) ≫ a)
      ((restrict P.productNonempty).map_id ((extend P.productNonempty).obj (E F)))).trans
      (Category.comp_id _)
  rw [hu]
  change _ = act (L P F) _ ((component (extensionUnit P.productNonempty (E F))
    ((Family.singletonNonempty C).obj d)).app n (fun _ ↦ v))
  rw [extensionUnit_component]
  change _ = act (L P F) _ (restrictedMk P F ((Family.singletonNonempty C).obj d)
    (identity _ n) (fun _ ↦ v))
  rw [restrictedMk_act, comp_identity]

private theorem LPlusFunctor_map_mk (a : F ⟶ G) {d : C} {n : SimplexCategoryᵒᵖ}
    (X : Family C) (h : H d (P.obj X) n) (v : ∀ i, (F.presheaf.value (X.obj i)).obj n) :
    (component ((LPlusFunctor P).map a) d).app n (plusMk P F X h v) =
      plusMk P G X h (fun i ↦ (component a (X.obj i)).app n (v i)) := by
  change (component ((extend P.product).map (familyMap a)) d).app n _ = _
  rw [extend_component]
  change plusMk P G X h ((component (familyMap a) X).app n v) = _
  rw [familyMap_component]
  rfl

private theorem LFunctor_map_mk (a : F ⟶ G) {d : C} {n : SimplexCategoryᵒᵖ}
    (X : Family.NonemptyFamily C) (h : H d (P.obj X.val) n)
    (v : ∀ i, (F.presheaf.value (X.val.obj i)).obj n) :
    (component ((LFunctor P).map a) d).app n (restrictedMk P F X h v) =
      restrictedMk P G X h (fun i ↦ (component a (X.val.obj i)).app n (v i)) := by
  change (component ((extend P.productNonempty).map ((restrict (Family.inclusion C)).map
    (familyMap a))) d).app n _ = _
  rw [extend_component]
  change restrictedMk P G X h
    ((component ((restrict (Family.inclusion C)).map (familyMap a)) X).app n v) = _
  rw [restrict_component, familyMap_component]
  rfl

/-- The canonical natural transformation from the original diagram to the
Kan extension from the surjective envelope. -/
def alphaNat : 𝟭 (SimplicialPresheafDiagram C) ⟶ LFunctor P where
  app F := alpha P F
  naturality F G a := by
    apply hom_ext
    intro d
    rw [component_comp, component_comp]
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro v
    change (component (alpha P G) d).app n ((component a d).app n v) =
      (component ((LFunctor P).map a) d).app n ((component (alpha P F) d).app n v)
    rw [alpha_app, alpha_app, LFunctor_map_mk]
    rfl

/-- The canonical natural transformation induced by the envelope inclusion. -/
@[no_expose] def betaNat : LFunctor P ⟶ LPlusFunctor P where
  app F := beta P F
  naturality F G a := by
    apply hom_ext
    intro d
    rw [component_comp, component_comp]
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro z
    refine Quot.inductionOn z ?_
    rintro ⟨X, h, v⟩
    change (component (beta P G) d).app n
      ((component ((LFunctor P).map a) d).app n (restrictedMk P F X h v)) =
      (component ((LPlusFunctor P).map a) d).app n
        ((component (beta P F) d).app n (restrictedMk P F X h v))
    rw [LFunctor_map_mk, beta_app, beta_app, LPlusFunctor_map_mk]

/-- The original unit as a natural transformation of diagram functors. -/
def unitNat : 𝟭 (SimplicialPresheafDiagram C) ⟶ LPlusFunctor P :=
  alphaNat P ≫ betaNat P

theorem unitNat_app (F : SimplicialPresheafDiagram C) :
    (unitNat P).app F = unit P F := by
  unfold unitNat alphaNat betaNat unit
  rfl

end HigherToposTheory.EnrichedProductReflection.Diagram
