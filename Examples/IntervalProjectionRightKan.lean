module

import HigherToposTheory.Chapter1.IntervalProjectionRightKan
import HigherToposTheory.Chapter1.TrivialModelStructure
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Presentable.Type

/-! A moving comma leg in the diagram on the intervals of the walking edge. -/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra HigherToposTheory
open HigherToposTheory.IntervalProjection

namespace HigherToposTheoryExamples

noncomputable section

private abbrev Sets := Type

private local instance : ModelCategory Sets := trivialModelStructure Sets

private def generator (b : Bool) : Arrow Sets :=
  if b then Arrow.mk (↾fun (_ : Bool) => ()) else Arrow.mk (↾PEmpty.elim : PEmpty ⟶ Unit)

private def generators : MorphismProperty Sets := ofHoms (fun b : Bool => (generator b).hom)

private local instance : IsSmall.{0} generators := isSmall_ofHoms _

private theorem generators_rlp : generators.rlp = trivialFibrations Sets := by
  change generators.rlp = ⊤ ⊓ isomorphisms Sets
  rw [top_inf_eq]
  ext X Y f
  constructor
  · intro hf
    apply (isIso_iff_bijective f).2
    constructor
    · intro x y h
      let q : Bool ⟶ Unit := ↾fun _ => ()
      have : HasLiftingProperty q f := hf q (show generators q from ⟨true⟩)
      let sq : CommSq (↾fun b : Bool => if b then y else x) q f (↾fun _ => f x) :=
        ⟨by ext b; cases b <;> simp [h, q]⟩
      have hx := ConcreteCategory.congr_hom sq.fac_left false
      have hy := ConcreteCategory.congr_hom sq.fac_left true
      exact hx.symm.trans hy
    · intro y
      let q : PEmpty ⟶ Unit := ↾PEmpty.elim
      have : HasLiftingProperty q f := hf q (show generators q from ⟨false⟩)
      let sq : CommSq (↾PEmpty.elim) q f (↾fun _ => y) := ⟨by ext x; exact x.elim⟩
      exact ⟨sq.lift (), ConcreteCategory.congr_hom sq.fac_right ()⟩
  · intro hf
    have : IsIso f := hf
    intro _ _ g _
    infer_instance

private def trivialGenerators : MorphismProperty Sets := ofHoms (fun _ : Unit => 𝟙 (Unit : Sets))

private local instance : IsSmall.{0} trivialGenerators :=
  isSmall_ofHoms _

private theorem trivialGenerators_rlp : trivialGenerators.rlp = fibrations Sets := by
  ext X Y f
  constructor
  · intro _
    trivial
  · intro _ _ _ _ h
    rcases h with ⟨⟨⟩⟩
    infer_instance

private abbrev hi : (Fin 2)ᵒᵖ := Opposite.op 1
private abbrev lo : (Fin 2)ᵒᵖ := Opposite.op 0
private abbrev edge : hi ⟶ lo := (homOfLE (show (0 : Fin 2) ≤ 1 by decide)).op
private abbrev π : Intervals (Fin 2) ⥤ (Fin 2)ᵒᵖ := projection (Fin 2)

private def chooseTrue : Unit ⟶ Bool := ↾fun _ => true

private abbrev moving : (Fin 2)ᵒᵖ ⥤ Sets :=
  (orderDualEquivalence (Fin 2)).inverse ⋙ Fin.revOrderIso.monotone.functor ⋙
    ComposableArrows.mk₁ chooseTrue

private abbrev intervalDiagram : Intervals (Fin 2) ⥤ Sets := π ⋙ moving
private abbrev original : π ⋙ moving ⟶ intervalDiagram := 𝟙 _

private def unchangedReplacement : InjectiveFibrantReplacement intervalDiagram where
  diagram := intervalDiagram
  hom := 𝟙 _
  weakEquivalence b := (weakEquivalence_iff _).1
    (inferInstanceAs (WeakEquivalence (𝟙 (intervalDiagram.obj b))))
  fibrant := by
    intro X Y f hf
    have : IsIso f := (NatTrans.isIso_iff_isIso_app f).2 fun j => hf.2 j
    infer_instance

private def movingTranspose : moving ⟶ π.ran.obj intervalDiagram :=
  (π.ranAdjunction Sets).homEquiv moving intervalDiagram (original ≫ unchangedReplacement.hom)

private abbrev lowInterval : Intervals (Fin 2) := ⟨(OrderDual.toDual 0, 0), le_rfl⟩

private def movingCommaLeg : StructuredArrow hi π :=
  StructuredArrow.mk (Y := lowInterval) edge

set_option backward.isDefEq.respectTransparency false in
/-- At upper endpoint 1 the comma category also sees the interval (0,0). The
original transpose is weakly invertible, and its leg to (0,0) evaluates to the
selected vertex true along the nonidentity index arrow. -/
example :
    diagramWeakEquivalences (Fin 2)ᵒᵖ Sets movingTranspose ∧
      ((movingTranspose.app hi ≫ (π.ranObjObjIsoLimit intervalDiagram hi).hom) ≫
        limit.π _ movingCommaLeg) () = true := by
  constructor
  · exact weakEquivalence_rightKanTranspose generators_rlp trivialGenerators_rlp
      moving intervalDiagram original (fun b => (weakEquivalence_iff _).1
        (inferInstanceAs (WeakEquivalence (𝟙 (intervalDiagram.obj b))))) unchangedReplacement
  · have hmate : Functor.whiskerLeft π movingTranspose ≫ π.ranCounit.app intervalDiagram =
        original ≫ unchangedReplacement.hom := by
      have h : ((π.ranAdjunction Sets).homEquiv moving intervalDiagram).symm movingTranspose =
          original ≫ unchangedReplacement.hom := Equiv.symm_apply_apply _ _
      rw [Adjunction.homEquiv_counit, Functor.ranAdjunction_counit] at h
      exact h
    have hleg : movingTranspose.app lo ≫ (π.ranCounit.app intervalDiagram).app lowInterval =
        𝟙 Bool := NatTrans.congr_app hmate lowInterval
    have key : (movingTranspose.app hi ≫ (π.ranObjObjIsoLimit intervalDiagram hi).hom) ≫
        limit.π _ movingCommaLeg = moving.map edge := by
      rw [Category.assoc, Functor.ranObjObjIsoLimit_hom_π]
      change movingTranspose.app hi ≫ (π.ran.obj intervalDiagram).map edge ≫
        (π.ranCounit.app intervalDiagram).app lowInterval = _
      rw [← NatTrans.naturality_assoc, hleg]
      exact Category.comp_id (moving.map edge)
    exact ConcreteCategory.congr_hom key ()

end

end HigherToposTheoryExamples
