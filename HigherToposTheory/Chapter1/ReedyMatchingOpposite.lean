module

public import HigherToposTheory.Chapter1.ReedyOpposite
public import HigherToposTheory.Chapter1.ReedySieveColimitComparison
import Mathlib.CategoryTheory.Limits.Opposites

/-!
# Matching objects as opposite latching objects

[HTT Remark A.2.9.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=854)
identifies the matching object of a diagram with the opposite of the latching
object of its opposite diagram. The original matching index and cone are
adapted from the archived A.2.9.7 construction in Book PR #879.
-/

@[expose] public section

namespace HigherToposTheory.ReedyCategory

open CategoryTheory Limits Opposite

universe u v u' v'

variable {J : Type u} [Category.{v} J] (R : ReedyCategory J)

/-- The matching index consists of left arrows out of `j` to objects other than `j`. -/
abbrev MatchingIndex (j : J) :=
  ObjectProperty.FullSubcategory (fun f : Under j ↦ R.left f.hom ∧ f.right ≠ j)

/-- An ambient triangle under `j` between distinguished left arrows has a left triangle map. -/
theorem matchingIndex_hom_left {j : J} {a b : R.MatchingIndex j} (h : a ⟶ b) :
    R.left h.hom.right := by
  apply (R.factorizationSystem.left_iff _).2
  intro A B p hp
  apply hasUniqueLiftingProperty_iff.mpr
  intro s t sq
  have composite : CommSq (a.obj.hom ≫ s) b.obj.hom p t := ⟨by
    rw [Category.assoc, sq.w, ← Category.assoc, Under.w h.hom]⟩
  obtain ⟨d, hd, unique⟩ := hasUniqueLiftingProperty_iff.1
    ((R.factorizationSystem.left_iff _).1 b.property.1 p hp) composite
  have outer : CommSq (a.obj.hom ≫ s) a.obj.hom p (h.hom.right ≫ t) := ⟨by
    rw [Category.assoc, sq.w]⟩
  obtain ⟨e, _, uniqueOuter⟩ := hasUniqueLiftingProperty_iff.1
    ((R.factorizationSystem.left_iff _).1 a.property.1 p hp) outer
  have hd' : h.hom.right ≫ d = s := by
    have first : h.hom.right ≫ d = e := uniqueOuter _ ⟨
      by rw [← Category.assoc, Under.w h.hom, hd.1], by rw [Category.assoc, hd.2]⟩
    have second : s = e := uniqueOuter _ ⟨rfl, sq.w⟩
    exact first.trans second.symm
  exact ⟨d, ⟨hd', hd.2⟩, fun d' hd'' ↦ unique d' ⟨by
    rw [← Under.w h.hom, Category.assoc, hd''.1], hd''.2⟩⟩

/-- The matching index remembers the target of each left arrow. -/
def matchingIndexToBase (j : J) : R.MatchingIndex j ⥤ J :=
  ObjectProperty.ι _ ⋙ Under.forget j

variable {C : Type u'} [Category.{v'} C]

/-- The original diagram evaluated on the targets of the proper left arrows out of `j`. -/
def matchingDiagram (X : J ⥤ C) (j : J) : R.MatchingIndex j ⥤ C :=
  R.matchingIndexToBase j ⋙ X

/-- The maps out of `X.obj j` from the original diagram form its matching cone. -/
def matchingCone (X : J ⥤ C) (j : J) : Cone (R.matchingDiagram X j) where
  pt := X.obj j
  π.app a := X.map a.obj.hom
  π.naturality a b h := by
    change 𝟙 (X.obj j) ≫ X.map b.obj.hom = X.map a.obj.hom ≫ X.map h.hom.right
    rw [Category.id_comp, ← X.map_comp, Under.w]

/-- The matching object is the limit of the proper left-arrow diagram. -/
noncomputable def matchingObject (X : J ⥤ C) (j : J) [HasLimit (R.matchingDiagram X j)] : C :=
  limit (R.matchingDiagram X j)

/-- The canonical map from the value of the original diagram at `j` to the matching object. -/
noncomputable def matchingMap (X : J ⥤ C) (j : J) [HasLimit (R.matchingDiagram X j)] :
    X.obj j ⟶ R.matchingObject X j :=
  limit.lift (R.matchingDiagram X j) (R.matchingCone X j)

@[reassoc (attr := simp)]
theorem matchingMap_π (X : J ⥤ C) (j : J) [HasLimit (R.matchingDiagram X j)]
    (a : R.MatchingIndex j) :
    R.matchingMap X j ≫ limit.π (R.matchingDiagram X j) a = X.map a.obj.hom :=
  limit.lift_π (R.matchingCone X j) a

/-- The native latching index at the opposite object. -/
abbrev OppositeLatchingIndex (j : J) := (R.op.latchingObjects (Opposite.op j)).FullSubcategory

/-- Reverse a proper outgoing distinguished left arrow to a proper incoming
right arrow in the opposite Reedy category. -/
def matchingIndexOp (j : J) (a : R.MatchingIndex j) : R.OppositeLatchingIndex j :=
  ⟨Over.mk ⟨a.obj.hom.op, a.property.1⟩, fun h ↦ a.property.2 (congrArg unop h)⟩

/-- Reverse a proper incoming distinguished right arrow in the opposite
Reedy category to a proper outgoing left arrow. -/
def matchingIndexUnop (j : J) (a : R.OppositeLatchingIndex j) : R.MatchingIndex j :=
  ⟨Under.mk a.obj.hom.hom.unop, a.obj.hom.property,
    fun h ↦ a.property (congrArg Opposite.op h)⟩

set_option backward.isDefEq.respectTransparency false in
/-- Reversing the original triangles is an equivalence between the matching
index and the opposite of the native latching index. -/
def matchingIndexEquivOpLatching (j : J) :
    R.MatchingIndex j ≌ (R.OppositeLatchingIndex j)ᵒᵖ where
  functor :=
    { obj := fun a ↦ Opposite.op (R.matchingIndexOp j a)
      map := fun {a b} f ↦
        let d : (R.matchingIndexOp j b).obj.left ⟶ (R.matchingIndexOp j a).obj.left :=
          ⟨f.hom.right.op, R.matchingIndex_hom_left f⟩
        let g : (R.matchingIndexOp j b).obj ⟶ (R.matchingIndexOp j a).obj :=
          Over.homMk d (by
            apply WideSubcategory.hom_ext
            exact congrArg Quiver.Hom.op (Under.w f.hom))
        (ObjectProperty.homMk g : R.matchingIndexOp j b ⟶ R.matchingIndexOp j a).op
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  inverse :=
    { obj := fun a ↦ R.matchingIndexUnop j a.unop
      map := fun f ↦ ObjectProperty.homMk (Under.homMk f.unop.hom.left.hom.unop (by
        exact congrArg (fun g ↦ g.hom.unop) (Over.w f.unop.hom)))
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- The diagram whose colimit is the native latching object of the opposite diagram. -/
abbrev oppositeLatchingDiagram (X : J ⥤ C) (j : J) : R.OppositeLatchingIndex j ⥤ Cᵒᵖ :=
  rightSieveDiagram X.op (R.op.latchingObjects (Opposite.op j))

/-- The actual matching diagram is the opposite latching diagram reindexed
by reversal of the original triangles. -/
theorem matchingDiagram_eq_oppositeLatchingDiagram (X : J ⥤ C) (j : J) :
    R.matchingDiagram X j =
      (R.matchingIndexEquivOpLatching j).functor ⋙ (R.oppositeLatchingDiagram X j).leftOp := rfl

/-- HTT A.2.9.9. The matching limit is the opposite of the actual latching
colimit of the opposite diagram at the same object. -/
noncomputable def matchingIsoOppositeLatching (X : J ⥤ C) (j : J)
    [HasLimit (R.matchingDiagram X j)] [HasColimit (R.oppositeLatchingDiagram X j)] :
    R.matchingObject X j ≅ unop (colimit (R.oppositeLatchingDiagram X j)) :=
  limit.isoLimitCone ⟨_,
    IsLimit.whiskerEquivalence
      (isLimitConeLeftOpOfCocone _ (colimit.isColimit (R.oppositeLatchingDiagram X j)))
      (R.matchingIndexEquivOpLatching j)⟩

/-- The matching projection corresponds to the opposite of the original
colimit injection at the reversed arrow. -/
@[reassoc (attr := simp)]
theorem matchingIsoOppositeLatching_inv_π (X : J ⥤ C) (j : J)
    [HasLimit (R.matchingDiagram X j)] [HasColimit (R.oppositeLatchingDiagram X j)]
    (a : R.MatchingIndex j) :
    (R.matchingIsoOppositeLatching X j).inv ≫ limit.π (R.matchingDiagram X j) a =
      (colimit.ι (R.oppositeLatchingDiagram X j) (R.matchingIndexOp j a)).unop :=
  limit.isoLimitCone_inv_π _ _

/-- The matching map itself corresponds to the opposite of the native
latching map of the opposite diagram. -/
@[reassoc]
theorem matchingMap_comp_matchingIsoOppositeLatching (X : J ⥤ C) (j : J)
    [HasLimit (R.matchingDiagram X j)] [HasColimitsOfSize.{v, max u v} Cᵒᵖ] :
    R.matchingMap X j ≫ (R.matchingIsoOppositeLatching X j).hom =
      (R.op.latchingMap X.op (Opposite.op j)).unop := by
  apply (cancel_mono (R.matchingIsoOppositeLatching X j).inv).1
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply limit.hom_ext
  intro a
  erw [matchingMap_π, Category.assoc, matchingIsoOppositeLatching_inv_π, ← unop_comp, latchingMap_ι]
  rfl

end HigherToposTheory.ReedyCategory
