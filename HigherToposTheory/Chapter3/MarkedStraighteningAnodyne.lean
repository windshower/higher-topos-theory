module

public import HigherToposTheory.Chapter3.MarkedStraighteningAnodyne.ProjectiveLifting
import HigherToposTheory.Chapter3.MarkedStraighteningAnodyne.Composition
import HigherToposTheory.Chapter3.MarkedStraighteningAnodyne.ConstantProbes
import HigherToposTheory.Chapter3.MarkedStraighteningAnodyne.HornGenerators

/-!
# Marked straightening preserves marked anodyne maps

[HTT Proposition 3.2.1.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=192)
(April 9, 2017, printed pp. 174–176). The left lifting test is against transformations
whose components are Cartesian fibrations. Source and target change transport the
identity-label computations to any base and label. The original marked right adjoint
then sends projective fibrations to maps lifting against the entire marked anodyne class.

The enriched prism attachment in case (1) runs from the initial base vertex `v₀`
to the adjoined cone vertex. The text indexes the nontrivial component by `vₙ`,
although it states that the components away from `v₀` are isomorphisms. The actual
cone chart uses `v₀`, as recorded in
[Hub #2957](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/2957).
-/

public section

section

open CategoryTheory SSet
open scoped Simplicial

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

universe u

private theorem lifts_left_of_sliceCells {S : SSet.{u}} {U V : MarkedSSet.{u}} (j : U ⟶ V)
    {X Y : MarkedSSetOver S} (q : X ⟶ Y)
    (h : ∀ b : V.obj ⟶ S, HasLiftingProperty (sliceCell j b) q) :
    HasLiftingProperty j q.left := by
  constructor
  intro a b sq
  let g : V.obj ⟶ S := b.hom ≫ Y.hom.hom
  have hw : a ≫ X.hom = j ≫ (sharpHomEquiv V S).symm g := by
    change a ≫ X.hom = j ≫ (b ≫ Y.hom)
    rw [← Category.assoc, ← sq.w, Category.assoc, Over.w]
  have ws : CommSq (Over.homMk a hw) (sliceCell j g) q (Over.homMk b rfl) :=
    ⟨Over.OverMorphism.ext sq.w⟩
  let := h g
  exact CommSq.HasLift.mk' ⟨ws.lift.left, congrArg Over.Hom.left ws.fac_left,
    congrArg Over.Hom.left ws.fac_right⟩

set_option backward.isDefEq.respectTransparency false in
private theorem unstraightening_marks_constant_coherentIso
    {S : SSet.{u}} {B : SmallSimplicialCategory.{u}} (φ : coherentRealization.obj S ⟶ B)
    {F G : MarkedSimplicialPresheafDiagram B} (p : F ⟶ G) (hp : projectiveFibrations B p)
    (g : coherentIso.{u} ⟶ ((coherentMarkedUnstraighteningFunctor φ).obj F).left.obj)
    (hg : ∃ v, g ≫ ((coherentMarkedUnstraighteningFunctor φ).map p).left.hom = SSet.const v) :
    SSet.yonedaEquiv.symm coherentIso.hom.edge ≫ g ∈
      ((coherentMarkedUnstraighteningFunctor φ).obj F).left.marked := by
  let L := coherentMarkedUnstraighteningFunctor φ
  let X := L.obj F
  let Y := L.obj G
  let q := L.map p
  obtain ⟨v, hv⟩ := hg
  let s : (Δ[0] : SSet.{u}) ⟶ S := SSet.const (Y.hom.hom.app (Opposite.op ⦋0⦌) v)
  let t : flat.obj coherentIso.{u} ⟶ X.left := (flatHomEquiv _ _).symm g
  let b : sharp.obj coherentIso.{u} ⟶ Y.left := ⟨SSet.const v, fun {e} _ ↦ by rw [SSet.comp_const]; exact Y.left.const_mem v⟩
  let d := straighteningToPoint coherentIso.{u} ≫ s
  have hb : b ≫ Y.hom = (sharpHomEquiv (sharp.obj coherentIso.{u}) S).symm d := by
    apply MarkedSSet.hom_ext
    change SSet.const v ≫ Y.hom.hom = straighteningToPoint coherentIso.{u} ≫ s
    rw [SSet.const_comp]
    exact (SSet.comp_const _ _).symm
  let j := flatToSharp.app coherentIso.{u}
  have hq : t ≫ q.left = j ≫ b := by
    apply MarkedSSet.hom_ext
    change g ≫ q.left.hom = 𝟙 _ ≫ SSet.const v
    rw [Category.id_comp]
    exact hv
  have ht : t ≫ X.hom = j ≫ (sharpHomEquiv (sharp.obj coherentIso.{u}) S).symm d := by
    rw [← hb, ← Category.assoc, ← hq, Category.assoc, Over.w]
  let sq : CommSq (Over.homMk t ht) (sliceCell j d) q (Over.homMk b hb) :=
    ⟨Over.OverMorphism.ext hq⟩
  have : coherentIso.{u}.KanComplex := (SSet.modelCategoryQuillen.fibration_iff _).2
    (fun _ _ j hj ↦ coherentIso.rlp_terminal_from j (SSet.modelCategoryQuillen.J_le_monomorphisms _ hj))
  have hL := constantKan_straightening_lifts φ s coherentIso.{u}
  have := ((coherentMarkedStraighteningAdjunction φ).hasLiftingProperty_iff (sliceCell j d) p).1 (hL p hp)
  have h := congrArg (fun m : MarkedSSetOver.mk (flat.obj coherentIso.{u}) (j.hom ≫ d) ⟶ X ↦ m.left.hom) sq.fac_left
  change 𝟙 _ ≫ sq.lift.left.hom = g at h
  rw [Category.id_comp] at h
  rw [← h]
  exact sq.lift.left.map_mem trivial

set_option backward.isDefEq.respectTransparency false in
/-- HTT Proposition 3.2.1.11. For the original relative-cone marking, all marked
anodyne maps straighten to projective trivial cofibrations. -/
theorem coherentMarkedStraightening_map_projectiveTrivialCofibration
    {S : SSet.{u}} {B : SmallSimplicialCategory.{u}} (φ : coherentRealization.obj S ⟶ B)
    {X Y : MarkedSSetOver S} (f : X ⟶ Y) (hf : markedAnodyne f.left) :
    projectiveTrivialCofibrations B ((coherentMarkedStraighteningFunctor φ).map f) := by
  intro F G p hp
  let adj := coherentMarkedStraighteningAdjunction φ
  let q := (coherentMarkedUnstraighteningFunctor φ).map p
  apply (adj.hasLiftingProperty_iff f p).2
  have hgen {U V : MarkedSSet.{u}} (j : U ⟶ V) (hj : identityStraighteningProjectiveLift j) :
      HasLiftingProperty j q.left :=
    lifts_left_of_sliceCells j q fun b ↦ (adj.hasLiftingProperty_iff (sliceCell j b) p).1
      (coherentMarkedStraightening_sliceCell_of_identity φ j b hj p hp)
  have hq : markedAnodyne.rlp q.left :=
    markedAnodyne_rlp_of_horns_triangle_constantIso q.left
      (fun n i h₀ h₁ ↦ hgen _ (identityInnerHornUnstraighteningLifting_iff.1
        identityInnerHornUnstraighteningLifting_proof n i h₀ h₁))
      (fun n ↦ hgen _ (identityStraighteningProjectiveLift_lastHorn_exact n))
      (hgen _ identityStraighteningProjectiveLift_composition_exact)
      (unstraightening_marks_constant_coherentIso φ p hp)
  have := hq f.left hf
  exact HasLiftingProperty.over f q

/-- The Kan marking generator lifts for its original identity-base straightening map. -/
theorem identityStraighteningProjectiveLift_kan_exact (K : SSet.{u}) [K.KanComplex] :
    identityStraighteningProjectiveLift.{u} (flatToSharp.app K) :=
  coherentMarkedStraightening_map_projectiveTrivialCofibration (𝟙 _) _ (markedAnodyne_flatToSharp K)

end HigherToposTheory

end
