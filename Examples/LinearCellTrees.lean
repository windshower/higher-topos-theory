module

import HigherToposTheory.Chapter1.LinearCellTrees
import Mathlib.CategoryTheory.Limits.Types.Colimits

/-! Attaching one point to a nonempty root gives a pushout of the empty-to-point
generator. The attachment itself is outside the singleton generator class. -/

open CategoryTheory Limits MorphismProperty HigherToposTheory

namespace LinearCellTreeExample

private def emptyToPoint : PEmpty.{1} ⟶ PUnit.{1} := ↾PEmpty.elim
private def emptyToRoot : PEmpty.{1} ⟶ Bool := ↾PEmpty.elim
private def rootLeg : Bool ⟶ Bool ⊕ PUnit.{1} := ↾Sum.inl
private def pointLeg : PUnit.{1} ⟶ Bool ⊕ PUnit.{1} := ↾Sum.inr

private abbrev generators : MorphismProperty (Type 0) :=
  ofHoms (fun (_ : Unit) ↦ emptyToPoint)

private theorem attachment : generators.pushouts rootLeg := by
  have square : IsPushout emptyToRoot emptyToPoint rootLeg pointLeg := by
    refine IsPushout.of_isColimit' (⟨by ext x; exact x.elim⟩ : CommSq
      emptyToRoot emptyToPoint rootLeg pointLeg) ?_
    refine PushoutCocone.IsColimit.mk _ (fun s ↦ ↾Sum.elim s.inl s.inr) (fun _ ↦ rfl)
      (fun _ ↦ rfl) (fun s m hl hr ↦ ?_)
    ext x
    cases x with
    | inl b => exact ConcreteCategory.congr_hom hl b
    | inr p => exact ConcreteCategory.congr_hom hr p
  exact generators.pushouts_mk square ⟨()⟩

private def diagram : Fin 1 ⥤ Under Bool := (Functor.const _).obj (Under.mk rootLeg)

private instance (a : Fin 1) : IsEmpty (Set.Iio a) :=
  ⟨fun b ↦ ((show b.val < a from b.property).ne (Subsingleton.elim ..)).elim⟩

private def prefixCocone (a : Fin 1) : Cocone (earlierStages diagram a) where
  pt := Under.mk (𝟙 Bool)
  ι.app b := isEmptyElim b
  ι.naturality b := isEmptyElim b

private noncomputable def prefixIsColimit (a : Fin 1) : IsColimit (prefixCocone a) where
  desc s := Under.mkIdInitial.to s.pt
  fac _ b := isEmptyElim b
  uniq _ _ _ := Under.mkIdInitial.hom_ext _ _

private theorem stageDesc (a : Fin 1) :
    ((prefixIsColimit a).desc ((Set.principalSegIio a).cocone diagram)).right = rootLeg := by
  simpa [prefixCocone, diagram] using
    (Under.w ((prefixIsColimit a).desc ((Set.principalSegIio a).cocone diagram)))

private noncomputable def tree : CellTree generators Bool (Fin 1) :=
  CellTree.ofPushoutStages diagram prefixCocone prefixIsColimit (fun a ↦ by
    rw [stageDesc]
    exact attachment)

example (a : Fin 1) :
    generators.pushouts
      ((prefixIsColimit a).desc ((Set.principalSegIio a).cocone tree.diagram)).right :=
  tree.pushouts_stageDesc a (prefixIsColimit a)

private theorem rootLeg_not_mem : ¬ generators rootLeg := by
  intro h
  obtain ⟨i, hi⟩ := (MorphismProperty.ofHoms_iff _ _).1 h
  have hDomain : Bool = PEmpty.{1} := congrArg Arrow.left hi
  exact (hDomain ▸ false : PEmpty.{1}).elim

/-- The actual strict-prefix map of the one-vertex tree is outside the generators. -/
example (a : Fin 1) :
    ¬ generators ((prefixIsColimit a).desc ((Set.principalSegIio a).cocone tree.diagram)).right := by
  change ¬ generators ((prefixIsColimit a).desc ((Set.principalSegIio a).cocone diagram)).right
  rw [stageDesc]
  exact rootLeg_not_mem

/-- The same tree obstructs pushout stability of the original class. -/
example : ¬ generators.IsStableUnderCobaseChange := by
  intro h
  have hall := (CellTree.isStableUnderCobaseChange_iff_linearStageDesc_mem generators).1 h
  have hm := hall (Fin 1) tree 0 (prefixIsColimit 0)
  change generators
    ((prefixIsColimit 0).desc ((Set.principalSegIio (0 : Fin 1)).cocone diagram)).right at hm
  rw [stageDesc] at hm
  exact rootLeg_not_mem hm

example (b : Bool) : rootLeg b ≠ Sum.inr PUnit.unit := by
  simp [rootLeg]

private def endpoint : Cocone diagram where
  pt := Under.mk rootLeg
  ι.app _ := 𝟙 _
  ι.naturality := by intros; simp [diagram]

private def endpointIsColimit : IsColimit endpoint where
  desc s := s.ι.app 0
  fac s a := by
    have h : a = 0 := Subsingleton.elim ..
    subst a
    simp [endpoint, diagram]
  uniq s m hm := by
    have h := hm 0
    change 𝟙 endpoint.pt ≫ m = s.ι.app 0 at h
    rw [Category.id_comp] at h
    exact h

noncomputable example : colimit tree.diagram ≅ Under.mk rootLeg := by
  change (colimit.cocone diagram).pt ≅ endpoint.pt
  exact (colimit.isColimit diagram).coconePointUniqueUpToIso endpointIsColimit

end LinearCellTreeExample
