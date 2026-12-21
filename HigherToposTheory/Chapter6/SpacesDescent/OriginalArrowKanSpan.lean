module

public import HigherToposTheory.Chapter6.SpacesDescent.OriginalArrowModelPushout
import all HigherToposTheory.Chapter4.PushoutPasting
import all HigherToposTheory.Chapter3.RelativeNerve
import all HigherToposTheory.Chapter6.KanArrowPushout
import Mathlib.CategoryTheory.Limits.Shapes.Preorder.Fin

public section

open CategoryTheory Limits Opposite SSet HomotopicalAlgebra
open HigherToposTheory.RelativeNerve
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

local instance originalArrowKanSpanKanModel : ModelCategory SSet.{u} := kanQuillenModelCategory

abbrev kanSpanRoot : SpanPoset.{u} := ⟨⟨(0, 0), by decide⟩⟩
abbrev kanSpanLeft : SpanPoset.{u} := ⟨⟨(1, 0), by decide⟩⟩
abbrev kanSpanRight : SpanPoset.{u} := ⟨⟨(0, 1), by decide⟩⟩

private abbrev EdgeIndex := ULift.{u} (Fin 2)

private def spanLeg (b : SpanPoset.{u}) (h : kanSpanRoot ≤ b) : EdgeIndex.{u} ⥤ SpanPoset.{u} :=
  (show Monotone (fun t : EdgeIndex.{u} ↦ if t.down = 0 then kanSpanRoot else b) from by
    intro i j hij
    have hh := ULift.up_le.1 hij
    change (if i.down = 0 then kanSpanRoot else b) ≤ (if j.down = 0 then kanSpanRoot else b)
    by_cases hi : i.down = 0
    · by_cases hj : j.down = 0
      · simp [hi, hj]
      · simpa [hi, hj] using h
    · have hj : j.down ≠ 0 := fun he ↦ hi (Fin.le_zero_iff.mp (he ▸ hh))
      simp [hi, hj]).functor

private abbrev leg₁ : EdgeIndex.{u} ⥤ SpanPoset.{u} := spanLeg kanSpanLeft (show ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0) by decide)
private abbrev leg₂ : EdgeIndex.{u} ⥤ SpanPoset.{u} := spanLeg kanSpanRight (show ((0, 0) : Fin 2 × Fin 2) ≤ (0, 1) by decide)

private theorem spanLeg_source (b : SpanPoset.{u}) (h : kanSpanRoot ≤ b) :
    stdSimplex.δ (1 : Fin 2) ≫ (stdSimplex.isoNerve 1).hom ≫ nerveMap (spanLeg b h) =
      (SSet.const (nerveEquiv.symm kanSpanRoot) : (Δ[0] : SSet.{u}) ⟶ _) := by
  apply nerve_poset_hom_ext
  intro v
  obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  fin_cases k
  exact ComposableArrows.ext₀ rfl

private theorem spanLeg₁_chart :
    (stdSimplex.isoNerve.{u} 1).hom ≫ nerveMap leg₁ =
      horn₂₀.ι₀₁ ≫ horn20IsoNerveSpan.hom := by
  apply nerve_poset_hom_ext
  intro v
  obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  fin_cases k <;> exact ComposableArrows.ext₀ rfl

private theorem spanLeg₂_chart :
    (stdSimplex.isoNerve.{u} 1).hom ≫ nerveMap leg₂ =
      horn₂₀.ι₀₂ ≫ horn20IsoNerveSpan.hom := by
  apply nerve_poset_hom_ext
  intro v
  obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  fin_cases k <;> exact ComposableArrows.ext₀ rfl

private def edgeTerminal : IsTerminal (ULift.up (1 : Fin 2) : EdgeIndex.{u}) :=
  isTerminalTop

private abbrev edgeMap : (ULift.up (0 : Fin 2) : EdgeIndex.{u}) ⟶ ULift.up (1 : Fin 2) :=
  homOfLE (by decide)

private theorem relativeNerveFiberInclusion_reindex
    {D C : Type u} [SmallCategory D] [SmallCategory C] (G : D ⥤ C) (F : C ⥤ SSet.{u}) (t : D) :
    relativeNerveFiberInclusion (G ⋙ F) t ≫ relativeNerveReindex G F =
      relativeNerveFiberInclusion F (G.obj t) := by
  ext d v
  let x := constantBaseSimplex (G ⋙ F) t d.unop v
  change (⟨x.base ⋙ G, x.value, x.compatible⟩ : RelativeNerve.Simplex F d.unop.len) =
    constantBaseSimplex F (G.obj t) d.unop v
  refine Simplex.ext_value (CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ ?_))
    (fun _ ↦ HEq.rfl)
  change G.map (𝟙 t) = _
  simp only [G.map_id, constantBaseSimplex, Functor.const_obj_map]
  change 𝟙 (G.obj t) = 𝟙 (G.obj t) ≫ 𝟙 (G.obj t) ≫ 𝟙 (G.obj t)
  simp

private theorem fiberInclusion_comp_terminalEvaluation {C : Type u} [SmallCategory C]
    (F : C ⥤ SSet.{u}) {b : C} (hb : IsTerminal b) (a : C) :
    relativeNerveFiberInclusion F a ≫ terminalEvaluation F hb = F.map (hb.from a) := by
  ext d v
  rcases d with ⟨⟨n⟩⟩
  change SSet.yonedaEquiv
    ((constantBaseSimplex F a ⦋n⦌ v).value (Fin.last n) ≫ F.map (hb.from a)) = _
  erw [lastValue_constantBaseSimplex, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rfl

private theorem reindex_comp_coconeMap {C D : Type u} [SmallCategory C] [SmallCategory D]
    {F : C ⥤ SSet.{u}} (c : Cocone F) (G : D ⥤ C) {t : D} (ht : IsTerminal t) :
    relativeNerveReindex G F ≫ relativeNerveCoconeMap c.ι =
      terminalEvaluation (G ⋙ F) ht ≫ c.ι.app (G.obj t) := by
  ext d v
  rcases d with ⟨⟨n⟩⟩
  let x : RelativeNerve.Simplex (G ⋙ F) n := v
  let y : RelativeNerve.Simplex F n := ⟨x.base ⋙ G, x.value, x.compatible⟩
  change (relativeNerveCoconeMap c.ι).app (op ⦋n⦌) y =
    (c.ι.app (G.obj t)).app (op ⦋n⦌) (SSet.yonedaEquiv (x.terminalValue ht))
  rw [relativeNerveCoconeMap_app]
  change _ = (c.ι.app (G.obj t)).app (op ⦋n⦌)
    (SSet.yonedaEquiv (x.value (Fin.last n) ≫ F.map (G.map (ht.from (x.base.obj (Fin.last n))))))
  rw [← SSet.yonedaEquiv_comp, Category.assoc]
  apply congrArg SSet.yonedaEquiv
  rw [c.ι.naturality]
  simp [y]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem spanRelativeNervePushout (F : SpanPoset.{u} ⥤ SSet.{u}) :
    IsPushout (relativeNerveFiberInclusion (leg₁ ⋙ F) ⟨0⟩)
      (relativeNerveFiberInclusion (leg₂ ⋙ F) ⟨0⟩)
      (relativeNerveReindex leg₁ F) (relativeNerveReindex leg₂ F) := by
  let e := (stdSimplex.isoNerve.{u} 1)
  let f := stdSimplex.δ (1 : Fin 2) ≫ e.hom
  have hbottom : IsPushout f f (nerveMap leg₁) (nerveMap leg₂) := by
    refine horn₂₀.isPushout.of_iso (Iso.refl _) e e horn20IsoNerveSpan ?_ ?_ ?_ ?_
    · simp [f]
    · simp [f]
    · exact spanLeg₁_chart.symm
    · exact spanLeg₂_chart.symm
  let pb₁ := isPullback_relativeNerveReindex leg₁ F
  let pb₂ := isPullback_relativeNerveReindex leg₂ F
  have hp₁ : IsPullback (relativeNerveFiberInclusion (leg₁ ⋙ F) ⟨0⟩)
      (stdSimplex.isTerminalObj₀.from (F.obj kanSpanRoot))
      (relativeNerveProjection (leg₁ ⋙ F)) f := by
    have hf : f = SSet.const (nerveEquiv.symm (ULift.up (0 : Fin 2) : EdgeIndex.{u})) := by
      apply nerve_poset_hom_ext
      intro v
      obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      fin_cases k
      exact ComposableArrows.ext₀ rfl
    exact hf.symm ▸ isPullback_relativeNerveFiber (leg₁ ⋙ F) ⟨0⟩
  have hp₂ : IsPullback (relativeNerveFiberInclusion (leg₂ ⋙ F) ⟨0⟩)
      (stdSimplex.isTerminalObj₀.from (F.obj kanSpanRoot))
      (relativeNerveProjection (leg₂ ⋙ F)) f := by
    have hf : f = SSet.const (nerveEquiv.symm (ULift.up (0 : Fin 2) : EdgeIndex.{u})) := by
      apply nerve_poset_hom_ext
      intro v
      obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      fin_cases k
      exact ComposableArrows.ext₀ rfl
    exact hf.symm ▸ isPullback_relativeNerveFiber (leg₂ ⋙ F) ⟨0⟩
  have w : CommSq (relativeNerveFiberInclusion (leg₁ ⋙ F) ⟨0⟩)
      (relativeNerveFiberInclusion (leg₂ ⋙ F) ⟨0⟩)
      (relativeNerveReindex leg₁ F) (relativeNerveReindex leg₂ F) :=
    ⟨(relativeNerveFiberInclusion_reindex leg₁ F ⟨0⟩).trans
      (relativeNerveFiberInclusion_reindex leg₂ F ⟨0⟩).symm⟩
  let : Mono f := inferInstanceAs (Mono (stdSimplex.δ (1 : Fin 2) ≫ e.hom))
  exact (Adhesive.van_kampen hbottom _ _ _ _ _ _ _ _ hp₁ hp₂ pb₁.toCommSq pb₂.toCommSq w).2 ⟨pb₁, pb₂⟩

set_option backward.isDefEq.respectTransparency false in
/-- For a Kan span with a monomorphic leg, its ordinary pushout models the
total simplicial set of its relative nerve. This compares the maps to the
supplied cocone vertex and retains both pushout legs. -/
theorem weakEquivalence_relativeNerveCoconeMap_iff_pushout_desc
    {F : SpanPoset.{u} ⥤ SSet.{u}} (c : Cocone F)
    (hF : ∀ x, (F.obj x).KanComplex)
    (f₁ : kanSpanRoot ⟶ kanSpanLeft) (f₂ : kanSpanRoot ⟶ kanSpanRight)
    [Mono (F.map f₂)] :
    WeakEquivalence (relativeNerveCoconeMap c.ι) ↔
      WeakEquivalence (pushout.desc (c.ι.app kanSpanLeft) (c.ι.app kanSpanRight)
        ((c.w f₁).trans (c.w f₂).symm)) := by
  let E₁ := leg₁ ⋙ F
  let E₂ := leg₂ ⋙ F
  let e₁ := terminalEvaluation E₁ edgeTerminal
  let e₂ := terminalEvaluation E₂ edgeTerminal
  let : WeakEquivalence e₁ := (weakEquivalence_iff _).2
    (simplicialGeometricWeakEquivalences_relativeNerve_terminalEvaluation E₁ (fun x ↦ hF _) _)
  let : WeakEquivalence e₂ := (weakEquivalence_iff _).2
    (simplicialGeometricWeakEquivalences_relativeNerve_terminalEvaluation E₂ (fun x ↦ hF _) _)
  let h := spanRelativeNervePushout F
  let q := pushout.desc (c.ι.app kanSpanLeft) (c.ι.app kanSpanRight)
    ((c.w f₁).trans (c.w f₂).symm)
  have w₁ : relativeNerveFiberInclusion E₁ ⟨0⟩ ≫ e₁ = F.map f₁ := by
    rw [fiberInclusion_comp_terminalEvaluation]
    exact congrArg F.map (Subsingleton.elim _ f₁)
  have w₂ : relativeNerveFiberInclusion E₂ ⟨0⟩ ≫ e₂ = F.map f₂ := by
    rw [fiberInclusion_comp_terminalEvaluation]
    exact congrArg F.map (Subsingleton.elim _ f₂)
  let k := h.desc (e₁ ≫ pushout.inl (F.map f₁) (F.map f₂))
    (e₂ ≫ pushout.inr (F.map f₁) (F.map f₂)) (by
      rw [← Category.assoc, ← Category.assoc, w₁, w₂, pushout.condition])
  have h₁ : relativeNerveReindex leg₁ F ≫ k = e₁ ≫ pushout.inl (F.map f₁) (F.map f₂) :=
    h.inl_desc _ _ _
  have h₂ : relativeNerveReindex leg₂ F ≫ k = e₂ ≫ pushout.inr (F.map f₁) (F.map f₂) :=
    h.inr_desc _ _ _
  let : Mono (SSet.const (nerveEquiv.symm (ULift.up (0 : Fin 2) : EdgeIndex.{u})) :
      (Δ[0] : SSet.{u}) ⟶ nerve EdgeIndex.{u}) := stdSimplex.isTerminalObj₀.mono_from _
  let : Mono (relativeNerveFiberInclusion E₂ ⟨0⟩) :=
    (isPullback_relativeNerveFiber E₂ ⟨0⟩).mono_fst_of_mono
  let : WeakEquivalence k := weakEquivalence_pushout_comparison h (IsPushout.of_hasPushout _ _)
    (𝟙 _) e₁ e₂ k (w₁.trans (Category.id_comp _).symm) (w₂.trans (Category.id_comp _).symm) h₁ h₂
  have hk : k ≫ q = relativeNerveCoconeMap c.ι := by
    apply h.hom_ext
    · rw [← Category.assoc, h₁, Category.assoc]
      exact (congrArg (e₁ ≫ ·) (pushout.inl_desc _ _ _)).trans
        (reindex_comp_coconeMap c leg₁ edgeTerminal).symm
    · rw [← Category.assoc, h₂, Category.assoc]
      exact (congrArg (e₂ ≫ ·) (pushout.inr_desc _ _ _)).trans
        (reindex_comp_coconeMap c leg₂ edgeTerminal).symm
  change _ ↔ WeakEquivalence q
  rw [← hk, weakEquivalence_precomp_iff]

end
end HigherToposTheory
