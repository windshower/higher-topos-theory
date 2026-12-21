import HigherToposTheory.Chapter6.CoequalizerSimplicialResolution
import HigherToposTheory.Chapter6.ZeroTopoiLocales

open CategoryTheory Limits Opposite SSet HigherToposTheory
open scoped Simplicial

namespace HigherToposTheory.Examples.CoequalizerSimplicialResolution

open AugmentedParallelPair

set_option backward.isDefEq.respectTransparency false

private abbrev Index := (AsSmall.{1} AugmentedParallelPair)ᵒᵖ
private abbrev Target := Set (ULift.{1} (Fin 1))

private def diagramFunctor : Index ⥤ Target where
  obj a := match AsSmall.down.obj a.unop with
    | .degreeOne => ⊥
    | .degreeZero => ⊤
    | .minusOne => ⊤
  map {a b} f := homOfLE (by
    obtain ⟨⟨a⟩⟩ := a
    obtain ⟨⟨b⟩⟩ := b
    cases a <;> cases b
    all_goals first
      | exact le_rfl
      | exact bot_le
      | exact (WithInitial.false_of_to_star f.unop.down.val).elim
      | exfalso
        let g : Fin 2 → Fin 1 := augmentedOrdinalMapEquiv _ _ f.unop.down.val
        have hinj : Function.Injective g := f.unop.down.property
        exact (by decide : (0 : Fin 2) ≠ 1) (hinj (Subsingleton.elim (g 0) (g 1))))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private def diagram : index.{1} ⟶ nerve Target :=
  nerveMap diagramFunctor

private abbrev zero : Index := op ⟨.degreeZero⟩
private abbrev one : Index := op ⟨.degreeOne⟩

private def face : one ⟶ zero :=
  (AsSmall.up.map ((augmentationHomEquiv 0 .degreeOne).symm
    (WithInitial.incl.map (SimplexCategory.δ (0 : Fin 2))))).op

private def movingEdge : (Δ[1] : SSet.{1}) ⟶ index.{1} :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ face)

private theorem movingEdge_image :
    SSet.yonedaEquiv (movingEdge ≫ diagram) =
      ComposableArrows.mk₁ (homOfLE (show (⊥ : Target) ≤ ⊤ from bot_le)) := by
  let e : ((Δ[1] : SSet.{1}) ⟶ nerve Index) ≃ _ := SSet.yonedaEquiv
  change SSet.yonedaEquiv (e.symm (ComposableArrows.mk₁ face) ≫ nerveMap diagramFunctor) = _
  rw [SSet.yonedaEquiv_comp]
  change (nerveMap diagramFunctor).app _ (e (e.symm _)) = _
  rw [Equiv.apply_symm_apply]
  exact nerveMap_app_mk₁ diagramFunctor face

private theorem apex_eq_top : rightConeApex (coequalizerConeIndex ≫ diagram) = (⊤ : Target) := by
  have h := nerveCoconeDiagram_inr coequalizerCocone.{1}
  change simplicialJoinInr _ _ ≫ coequalizerConeIndex =
    SSet.yonedaEquiv.symm (nerveEquiv.symm (op ⟨.minusOne⟩ : Index)) at h
  have hd : simplicialJoinInr _ (Δ[0] : SSet.{1}) ≫ (coequalizerConeIndex ≫ diagram) =
      SSet.yonedaEquiv.symm (nerveEquiv.symm (op ⟨.minusOne⟩ : Index)) ≫ diagram :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ diagram) h)
  have hι : SSet.yonedaEquiv (simplicialJoinInr (nerve PositiveIndex.{1}) (Δ[0] : SSet.{1})) =
      (simplicialJoinInr _ _).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
    rw [← Category.id_comp (simplicialJoinInr (nerve PositiveIndex.{1}) (Δ[0] : SSet.{1})),
      SSet.yonedaEquiv_comp]
    congr 1
    exact stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  have hv := congrArg SSet.yonedaEquiv hd
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hι] at hv
  unfold rightConeApex
  rw [hv]
  rfl

private theorem diagram_isCoequalizer : IsCoequalizerDiagram diagram := by
  change IsColimitDiagram (coequalizerConeIndex ≫ diagram)
  rw [isColimitDiagram_nerve_iff, apex_eq_top]
  refine ⟨fun _ _ => le_top, ?_⟩
  intro y hy
  apply hy
  let a : PositiveIndex.{1} := ⟨zero, by intro h; cases h⟩
  refine ⟨nerveEquiv.symm a, ?_⟩
  have hd : simplicialJoinInl _ (Δ[0] : SSet.{1}) ≫ (coequalizerConeIndex ≫ diagram) =
      nerveMap positiveInclusion ≫ diagram :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ diagram)
      (nerveCoconeDiagram_inl coequalizerCocone))
  rw [hd]
  rfl

private theorem targetColimits : AdmitsCountableColimits (nerve Target) := by
  intro K _ d
  exact (hasSmallColimits_nerve_iff (U := Target)).2
    (fun s => ⟨sSup s, isLUB_sSup s⟩) K d

/-- The upper and lower vertices of the original degree-one face are different.
The supplied left Kan extension realizes the actual augmented simplicial
diagram and retains the equivalence on the degree-zero augmentation arrow. -/
theorem movingCoequalizerResolution :
    SSet.yonedaEquiv (movingEdge ≫ diagram) =
      ComposableArrows.mk₁ (homOfLE (show (⊥ : Target) ≤ ⊤ from bot_le)) ∧
    (⊥ : Target) ≠ ⊤ ∧
    ∃ e : LeftExtension indexInclusion diagram, e.IsLeftKan ∧
      IsGeometricRealization (AugmentedSimplicialObjectIn.forget e.target) e.target ∧
      IsIso (SSet.HomotopyCategory.homMk (augmentationUnit e)) := by
  obtain ⟨e, he⟩ := exists_leftKanExtension_indexInclusion targetColimits diagram
  exact ⟨movingEdge_image, bot_ne_top, e, he,
    isGeometricRealization_of_isLeftKan_coequalizer targetColimits diagram_isCoequalizer e he,
    isIso_augmentationUnit_of_isLeftKan e he⟩

end HigherToposTheory.Examples.CoequalizerSimplicialResolution
