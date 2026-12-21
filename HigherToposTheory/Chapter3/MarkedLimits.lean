module

public import HigherToposTheory.Chapter3.MarkedSimplicialSets
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Limits and colimits of marked simplicial sets

HTT works in the category `Set⁺_Δ` of marked simplicial sets (Definition 3.1.0.1, April 9, 2017,
printed p. 146, [PDF p. 164](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=164)) and uses
its colimits and products without comment, for instance in Definition 3.1.1.1 and in the smash
products of Proposition 3.1.2.3. We compute them from the underlying simplicial sets.

* Colimits (`imageCocone`, `isColimitImageCocone`). The underlying simplicial set is the colimit in
  `SSet`. An edge is marked if it is the image of a marked edge of some term of the diagram, or
  degenerate. `mem_marked_iff_of_isColimit` describes the marking of any colimit cocone.
* Limits (`preimageCone`, `isLimitPreimageCone`). The underlying simplicial set is the limit in
  `SSet`. An edge is marked if all of its projections are marked (`mem_marked_iff_of_isLimit`).

`MarkedSSet.{u}` therefore has all limits and colimits that `SSet.{u}` has, in particular all small
ones. The forgetful functor to `SSet` preserves them, since it is left adjoint to `sharp` and right
adjoint to `flat`.

## Products

We make `MarkedSSet` a Cartesian monoidal category with chosen products. The product `X ⊗ Y` has
underlying simplicial set `X.obj ⊗ Y.obj` (`tensorObj_obj`), and an edge is marked if both of its
projections are (`mem_tensorObj_marked_iff`). The unit is the point with its only edge marked.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial

universe w w' u

namespace HigherToposTheory

namespace MarkedSSet

variable {K : Type*} [Category K] (F : K ⥤ MarkedSSet.{u})

/-! ### Colimits -/

/-- The cocone over `F` given by a cocone `c` over the underlying diagram of simplicial sets.
An edge of `c.pt` is marked if it is the image of a marked edge of some `F.obj k`, or
degenerate. -/
@[simps]
def imageCocone (c : Cocone (F ⋙ forget)) : Cocone F where
  pt := ofEdges c.pt {e | ∃ (k : K) (e' : (Δ[1] : SSet.{u}) ⟶ (F.obj k).obj),
    e' ∈ (F.obj k).marked ∧ e' ≫ c.ι.app k = e}
  ι :=
    { app k :=
        { hom := c.ι.app k
          map_mem {e'} he' := Or.inl ⟨k, e', he', rfl⟩ }
      naturality _ _ φ := hom_ext ((c.w φ).trans (Category.comp_id _).symm) }

/-- If `c` is a colimit of the underlying simplicial sets, then `imageCocone F c` is a colimit of
marked simplicial sets. -/
def isColimitImageCocone {c : Cocone (F ⋙ forget)} (hc : IsColimit c) :
    IsColimit (imageCocone F c) where
  desc s := ofEdgesLift _ s.pt (hc.desc (forget.mapCocone s)) (by
    rintro _ ⟨k, e', he', rfl⟩
    have h : (e' ≫ c.ι.app k) ≫ hc.desc (forget.mapCocone s) = e' ≫ (s.ι.app k).hom :=
      (Category.assoc _ _ _).trans (congrArg (e' ≫ ·) (hc.fac (forget.mapCocone s) k))
    exact h ▸ (s.ι.app k).map_mem he')
  fac s k := hom_ext (hc.fac (forget.mapCocone s) k)
  uniq s m hm := hom_ext (hc.uniq (forget.mapCocone s) m.hom fun k ↦ congrArg Hom.hom (hm k))

instance hasColimitsOfShape [HasColimitsOfShape K SSet.{u}] : HasColimitsOfShape K MarkedSSet.{u} :=
  ⟨fun F ↦ ⟨⟨⟨_, isColimitImageCocone F (colimit.isColimit (F ⋙ forget))⟩⟩⟩⟩

instance hasColimitsOfSize [HasColimitsOfSize.{w, w'} SSet.{u}] :
    HasColimitsOfSize.{w, w'} MarkedSSet.{u} :=
  ⟨fun _ _ ↦ inferInstance⟩

instance preservesColimitsOfSize_forget : PreservesColimitsOfSize.{w, w'} forget.{u} :=
  sharpAdjunction.leftAdjoint_preservesColimits

instance preservesColimitsOfSize_flat : PreservesColimitsOfSize.{w, w'} flat.{u} :=
  flatAdjunction.leftAdjoint_preservesColimits

/-- The marking of a colimit: an edge is marked exactly when it is the image of a marked edge of
some term of the diagram, or degenerate. -/
theorem mem_marked_iff_of_isColimit {c : Cocone F} (hc : IsColimit c)
    (e : (Δ[1] : SSet.{u}) ⟶ c.pt.obj) :
    e ∈ c.pt.marked ↔ (∃ (k : K) (e' : (Δ[1] : SSet.{u}) ⟶ (F.obj k).obj),
      e' ∈ (F.obj k).marked ∧ e' ≫ (c.ι.app k).hom = e) ∨ ∃ x, SSet.const x = e := by
  constructor
  · intro he
    let d := hc.desc (imageCocone F (forget.mapCocone c))
    have hd : d.hom = 𝟙 _ := (isColimitOfPreserves forget hc).hom_ext fun k ↦
      (congrArg Hom.hom (hc.fac (imageCocone F (forget.mapCocone c)) k)).trans
        (Category.comp_id _).symm
    have h : e ≫ d.hom = e := by rw [hd]; exact Category.comp_id e
    exact h ▸ d.map_mem he
  · rintro (⟨k, e', he', rfl⟩ | ⟨x, rfl⟩)
    · exact (c.ι.app k).map_mem he'
    · exact c.pt.const_mem x

/-- The marking of a pushout `P = B ⊔_A C`: an edge is marked exactly when it is the image of a
marked edge of `B` or of `C`, or degenerate. -/
theorem mem_marked_iff_of_isPushout {A B C P : MarkedSSet.{u}} {f : A ⟶ B} {g : A ⟶ C}
    {inl : B ⟶ P} {inr : C ⟶ P} (h : IsPushout f g inl inr) (e : (Δ[1] : SSet.{u}) ⟶ P.obj) :
    e ∈ P.marked ↔ (∃ e' ∈ B.marked, e' ≫ inl.hom = e) ∨ (∃ e' ∈ C.marked, e' ≫ inr.hom = e) ∨
      ∃ x, SSet.const x = e := by
  refine (mem_marked_iff_of_isColimit _ h.isColimit e).trans ?_
  constructor
  · rintro (⟨k, e', he', rfl⟩ | hx)
    · rcases k with _ | _ | _
      · exact Or.inl ⟨e' ≫ f.hom, f.map_mem he', Category.assoc _ _ _⟩
      · exact Or.inl ⟨e', he', rfl⟩
      · exact Or.inr (Or.inl ⟨e', he', rfl⟩)
    · exact Or.inr (Or.inr hx)
  · rintro (⟨e', he', rfl⟩ | ⟨e', he', rfl⟩ | hx)
    · exact Or.inl ⟨WalkingSpan.left, e', he', rfl⟩
    · exact Or.inl ⟨WalkingSpan.right, e', he', rfl⟩
    · exact Or.inr hx

/-! ### Limits -/

/-- The cone over `F` given by a cone `c` over the underlying diagram of simplicial sets. An edge
of `c.pt` is marked if all of its projections are marked. -/
@[simps]
def preimageCone (c : Cone (F ⋙ forget)) : Cone F where
  pt :=
    { obj := c.pt
      marked := {e | ∀ k, e ≫ c.π.app k ∈ (F.obj k).marked}
      const_mem x k := by
        rw [SSet.const_comp]
        exact (F.obj k).const_mem _ }
  π :=
    { app k :=
        { hom := c.π.app k
          map_mem he := he k }
      naturality _ _ φ := hom_ext ((Category.id_comp _).trans (c.w φ).symm) }

/-- If `c` is a limit of the underlying simplicial sets, then `preimageCone F c` is a limit of
marked simplicial sets. -/
def isLimitPreimageCone {c : Cone (F ⋙ forget)} (hc : IsLimit c) :
    IsLimit (preimageCone F c) where
  lift s :=
    { hom := hc.lift (forget.mapCone s)
      map_mem {e} he k :=
        (congrArg (· ∈ (F.obj k).marked) ((Category.assoc _ _ _).trans
          (congrArg (e ≫ ·) (hc.fac (forget.mapCone s) k)))).mpr ((s.π.app k).map_mem he) }
  fac s k := hom_ext (hc.fac (forget.mapCone s) k)
  uniq s m hm := hom_ext (hc.uniq (forget.mapCone s) m.hom fun k ↦ congrArg Hom.hom (hm k))

instance hasLimitsOfShape [HasLimitsOfShape K SSet.{u}] : HasLimitsOfShape K MarkedSSet.{u} :=
  ⟨fun F ↦ ⟨⟨⟨_, isLimitPreimageCone F (limit.isLimit (F ⋙ forget))⟩⟩⟩⟩

instance hasLimitsOfSize [HasLimitsOfSize.{w, w'} SSet.{u}] :
    HasLimitsOfSize.{w, w'} MarkedSSet.{u} :=
  ⟨fun _ _ ↦ inferInstance⟩

instance preservesLimitsOfSize_forget : PreservesLimitsOfSize.{w, w'} forget.{u} :=
  flatAdjunction.rightAdjoint_preservesLimits

instance preservesLimitsOfSize_sharp : PreservesLimitsOfSize.{w, w'} sharp.{u} :=
  sharpAdjunction.rightAdjoint_preservesLimits

/-- The marking of a limit: an edge is marked exactly when all of its projections are. -/
theorem mem_marked_iff_of_isLimit {c : Cone F} (hc : IsLimit c)
    (e : (Δ[1] : SSet.{u}) ⟶ c.pt.obj) :
    e ∈ c.pt.marked ↔ ∀ k, e ≫ (c.π.app k).hom ∈ (F.obj k).marked := by
  refine ⟨fun he k ↦ (c.π.app k).map_mem he, fun he ↦ ?_⟩
  let l := hc.lift (preimageCone F (forget.mapCone c))
  have hl : l.hom = 𝟙 _ := (isLimitOfPreserves forget hc).hom_ext fun k ↦
    (congrArg Hom.hom (hc.fac (preimageCone F (forget.mapCone c)) k)).trans
      (Category.id_comp _).symm
  have h : e ≫ l.hom = e := by rw [hl]; exact Category.comp_id e
  exact h ▸ l.map_mem (show e ∈ (preimageCone F (forget.mapCone c)).pt.marked from he)

/-- The marking of a pullback `P = X ×_Z Y`: an edge is marked exactly when both of its
projections are. -/
theorem mem_marked_iff_of_isPullback {P X Y Z : MarkedSSet.{u}} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback fst snd f g) (e : (Δ[1] : SSet.{u}) ⟶ P.obj) :
    e ∈ P.marked ↔ e ≫ fst.hom ∈ X.marked ∧ e ≫ snd.hom ∈ Y.marked := by
  refine (mem_marked_iff_of_isLimit _ h.isLimit e).trans ?_
  refine ⟨fun he ↦ ⟨he WalkingCospan.left, he WalkingCospan.right⟩, fun ⟨h₁, h₂⟩ k ↦ ?_⟩
  rcases k with _ | _ | _
  · exact (congrArg (· ∈ Z.marked) (Category.assoc _ _ _).symm).mpr (f.map_mem h₁)
  · exact h₁
  · exact h₂

/-- The converse of `mem_marked_iff_of_isPullback`: a square of marked simplicial sets is a
pullback when its underlying square of simplicial sets is a pullback and an edge of the corner
`A` is marked exactly when both of its projections are. -/
theorem isPullback_of_marked_iff {A B D E : MarkedSSet.{u}}
    {i : A ⟶ B} {j : A ⟶ D} {p : B ⟶ E} {q : D ⟶ E}
    (h : IsPullback i.hom j.hom p.hom q.hom)
    (hm : ∀ e : (Δ[1] : SSet.{u}) ⟶ A.obj,
      e ∈ A.marked ↔ e ≫ i.hom ∈ B.marked ∧ e ≫ j.hom ∈ D.marked) :
    IsPullback i j p q := by
  refine IsPullback.of_isLimit' ⟨MarkedSSet.hom_ext h.w⟩ (PullbackCone.isLimitAux' _ fun s ↦ ?_)
  have hs : s.fst.hom ≫ p.hom = s.snd.hom ≫ q.hom := congrArg Hom.hom s.condition
  let l : s.pt ⟶ A :=
    { hom := h.lift s.fst.hom s.snd.hom hs
      map_mem := fun {e} he ↦ (hm _).2 ⟨by
        rw [Category.assoc, h.lift_fst]
        exact s.fst.map_mem he, by
        rw [Category.assoc, h.lift_snd]
        exact s.snd.map_mem he⟩ }
  refine ⟨l, MarkedSSet.hom_ext (h.lift_fst _ _ _), MarkedSSet.hom_ext (h.lift_snd _ _ _), ?_⟩
  intro m hm₁ hm₂
  apply MarkedSSet.hom_ext
  exact h.hom_ext ((congrArg Hom.hom hm₁).trans (h.lift_fst _ _ _).symm)
    ((congrArg Hom.hom hm₂).trans (h.lift_snd _ _ _).symm)

/-! ### Products -/

/-- The chosen product `X × Y` of marked simplicial sets: the product of the underlying simplicial
sets, where an edge is marked if both of its projections are marked. -/
@[simps]
def chosenProd (X Y : MarkedSSet.{u}) : MarkedSSet.{u} where
  obj := X.obj ⊗ Y.obj
  marked := {e | e ≫ fst X.obj Y.obj ∈ X.marked ∧ e ≫ snd X.obj Y.obj ∈ Y.marked}
  const_mem x := ⟨X.const_comp_mem x _, Y.const_comp_mem x _⟩

/-- The projections from `X × Y`. -/
def chosenProdFan (X Y : MarkedSSet.{u}) : BinaryFan X Y :=
  BinaryFan.mk (P := chosenProd X Y) ⟨fst X.obj Y.obj, fun he ↦ he.1⟩
    ⟨snd X.obj Y.obj, fun he ↦ he.2⟩

/-- `chosenProd X Y` is a product of `X` and `Y`. -/
def isLimitChosenProdFan (X Y : MarkedSSet.{u}) : IsLimit (chosenProdFan X Y) :=
  BinaryFan.IsLimit.mk _
    (fun f g ↦
      { hom := lift f.hom g.hom
        map_mem {e} he :=
          ⟨(congrArg (· ∈ X.marked) ((Category.assoc _ _ _).trans
              (congrArg (e ≫ ·) (lift_fst _ _)))).mpr (f.map_mem he),
            (congrArg (· ∈ Y.marked) ((Category.assoc _ _ _).trans
              (congrArg (e ≫ ·) (lift_snd _ _)))).mpr (g.map_mem he)⟩ })
    (fun _ _ ↦ hom_ext (lift_fst _ _)) (fun _ _ ↦ hom_ext (lift_snd _ _))
    (fun _ _ _ hf hg ↦ hom_ext (CartesianMonoidalCategory.hom_ext _ _
      ((congrArg Hom.hom hf).trans (lift_fst _ _).symm)
      ((congrArg Hom.hom hg).trans (lift_snd _ _).symm)))

/-- The point, with its only edge marked, is a terminal marked simplicial set. -/
def isTerminalSharpTensorUnit : IsTerminal (sharp.obj (𝟙_ SSet.{u})) :=
  IsTerminal.ofUniqueHom (fun X ↦ (sharpHomEquiv X _).symm (toUnit X.obj))
    fun _ _ ↦ hom_ext (toUnit_unique _ _)

/-- `MarkedSSet` is a Cartesian monoidal category, with the products `chosenProd X Y`. -/
instance cartesianMonoidalCategory : CartesianMonoidalCategory MarkedSSet.{u} :=
  .ofChosenFiniteProducts ⟨_, isTerminalSharpTensorUnit.{u}⟩ fun X Y ↦
    ⟨_, isLimitChosenProdFan X Y⟩

theorem tensorObj_obj (X Y : MarkedSSet.{u}) : (X ⊗ Y).obj = X.obj ⊗ Y.obj :=
  rfl

theorem mem_tensorObj_marked_iff (X Y : MarkedSSet.{u}) (e : (Δ[1] : SSet.{u}) ⟶ (X ⊗ Y).obj) :
    e ∈ (X ⊗ Y).marked ↔ e ≫ fst X.obj Y.obj ∈ X.marked ∧ e ≫ snd X.obj Y.obj ∈ Y.marked :=
  Iff.rfl

theorem tensorUnit_obj : (𝟙_ MarkedSSet.{u}).obj = 𝟙_ SSet.{u} :=
  rfl

theorem mem_tensorUnit_marked (e : (Δ[1] : SSet.{u}) ⟶ (𝟙_ MarkedSSet.{u}).obj) :
    e ∈ (𝟙_ MarkedSSet.{u}).marked :=
  trivial

@[simp]
theorem fst_hom (X Y : MarkedSSet.{u}) : (fst X Y).hom = fst X.obj Y.obj :=
  rfl

@[simp]
theorem snd_hom (X Y : MarkedSSet.{u}) : (snd X Y).hom = snd X.obj Y.obj :=
  rfl

@[simp]
theorem lift_hom {T X Y : MarkedSSet.{u}} (f : T ⟶ X) (g : T ⟶ Y) :
    (lift f g).hom = lift f.hom g.hom :=
  CartesianMonoidalCategory.hom_ext _ _
    ((congrArg Hom.hom (lift_fst f g)).trans (lift_fst _ _).symm)
    ((congrArg Hom.hom (lift_snd f g)).trans (lift_snd _ _).symm)

@[simp]
theorem tensorHom_hom {X₁ X₂ Y₁ Y₂ : MarkedSSet.{u}} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) :
    (f ⊗ₘ g).hom = f.hom ⊗ₘ g.hom :=
  CartesianMonoidalCategory.hom_ext _ _
    ((congrArg Hom.hom (tensorHom_fst f g)).trans (tensorHom_fst _ _).symm)
    ((congrArg Hom.hom (tensorHom_snd f g)).trans (tensorHom_snd _ _).symm)

@[simp]
theorem whiskerLeft_hom (X : MarkedSSet.{u}) {Y₁ Y₂ : MarkedSSet.{u}} (g : Y₁ ⟶ Y₂) :
    (X ◁ g).hom = X.obj ◁ g.hom :=
  CartesianMonoidalCategory.hom_ext _ _
    ((congrArg Hom.hom (whiskerLeft_fst X g)).trans (whiskerLeft_fst _ _).symm)
    ((congrArg Hom.hom (whiskerLeft_snd X g)).trans (whiskerLeft_snd _ _).symm)

@[simp]
theorem whiskerRight_hom {X₁ X₂ : MarkedSSet.{u}} (f : X₁ ⟶ X₂) (Y : MarkedSSet.{u}) :
    (f ▷ Y).hom = f.hom ▷ Y.obj :=
  CartesianMonoidalCategory.hom_ext _ _
    ((congrArg Hom.hom (whiskerRight_fst f Y)).trans (whiskerRight_fst _ _).symm)
    ((congrArg Hom.hom (whiskerRight_snd f Y)).trans (whiskerRight_snd _ _).symm)

end MarkedSSet

end HigherToposTheory
