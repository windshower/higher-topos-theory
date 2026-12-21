module

import HigherToposTheory.Chapter6.TerminalShiftGroupoidCriterion
import all HigherToposTheory.Chapter5.FactorizationLocalization
import all HigherToposTheory.Chapter5.FactorizationSystems

/-!
# The terminal shift detects that the simplicial 2-sphere is not a groupoid object

The sphere `Δ²/∂Δ²` has one simplex in degrees 0 and 1 and two in degree 2. Over the vertex
inclusion `{0} ⊆ [1]` the comparison from the terminal shift is the square
```
S₂ ──▶ S₁
│       │
▼       ▼
S₁ ──▶ S₀
```
Its lower side is a bijection and its upper side is not, so the square is not a pullback.
-/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

namespace HigherToposTheory.Examples.TerminalShiftGroupoidCriterion

open TerminalShift

noncomputable section

/-- The simplices of the sphere in dimension `n`: the base point and the surjections
`[n] → [2]`. -/
private abbrev Cell (a : SimplexCategory) : Type :=
  Option {f : a ⟶ ⦋2⦌ // Function.Surjective f.toOrderHom}

open Classical in
/-- Restriction of a simplex, which collapses the nonsurjective maps to the base point. -/
private def restrictCell {a b : SimplexCategory} (g : b ⟶ a) (x : Cell a) : Cell b :=
  x.bind fun f ↦
    if h : Function.Surjective (g ≫ f.val).toOrderHom then some ⟨g ≫ f.val, h⟩ else none

private theorem restrictCell_of_surjective {a b : SimplexCategory} (g : b ⟶ a)
    (f : {f : a ⟶ ⦋2⦌ // Function.Surjective f.toOrderHom})
    (h : Function.Surjective (g ≫ f.val).toOrderHom) :
    restrictCell g (some f) = some ⟨g ≫ f.val, h⟩ :=
  dite_eq_left h

private theorem restrictCell_of_not_surjective {a b : SimplexCategory} (g : b ⟶ a)
    (f : {f : a ⟶ ⦋2⦌ // Function.Surjective f.toOrderHom})
    (h : ¬ Function.Surjective (g ≫ f.val).toOrderHom) : restrictCell g (some f) = none :=
  dite_eq_right h

private theorem surjective_right {a b c : SimplexCategory} (g : a ⟶ b) (f : b ⟶ c)
    (h : Function.Surjective (g ≫ f).toOrderHom) : Function.Surjective f.toOrderHom :=
  fun y ↦ (h y).imp' g.toOrderHom fun _ h ↦ h

private theorem restrictCell_id (a : SimplexCategory) (x : Cell a) : restrictCell (𝟙 a) x = x := by
  rcases x with _ | ⟨f, hf⟩
  · rfl
  · simp [restrictCell, hf]

private theorem restrictCell_comp {a b c : SimplexCategory} (g : b ⟶ a) (h : c ⟶ b) (x : Cell a) :
    restrictCell (h ≫ g) x = restrictCell h (restrictCell g x) := by
  rcases x with _ | ⟨f, hf⟩
  · rfl
  · by_cases hg : Function.Surjective (g ≫ f).toOrderHom
    · rw [restrictCell_of_surjective g _ hg]
      by_cases hh : Function.Surjective (h ≫ g ≫ f).toOrderHom
      · rw [restrictCell_of_surjective _ _ hh, restrictCell_of_surjective _ _ hh]
        rfl
      · rw [restrictCell_of_not_surjective _ _ hh, restrictCell_of_not_surjective _ _ hh]
    · rw [restrictCell_of_not_surjective g _ hg, restrictCell_of_not_surjective _ _
        fun hh ↦ hg (surjective_right h _ hh)]
      rfl

private theorem cell_eq_none {n : ℕ} (hn : n < 2) (x : Cell ⦋n⦌) : x = none := by
  rcases x with _ | ⟨f, hf⟩
  · rfl
  · have h : Fintype.card (Fin 3) ≤ Fintype.card (Fin (n + 1)) :=
      Fintype.card_le_of_surjective f.toOrderHom hf
    simp only [Fintype.card_fin] at h
    omega

/-- The sphere as a functor on the ordinal index. -/
private def cells : Index.{1} ⥤ AsSmall.{1} Type where
  obj a := AsSmall.up.obj (Cell (AsSmall.down.obj a.unop))
  map f := AsSmall.up.map (↾restrictCell (AsSmall.down.map f.unop))
  map_id a := by
    apply ULift.ext
    apply ConcreteCategory.hom_ext
    exact restrictCell_id _
  map_comp f g := by
    apply ULift.ext
    apply ConcreteCategory.hom_ext
    exact restrictCell_comp _ _

private def sphere : SimplicialObjectIn (nerve (AsSmall.{1} Type)) :=
  indexIso.inv ≫ nerveMap cells

set_option backward.isDefEq.respectTransparency false in
/-- An edge of a nerve is an equivalence exactly when its arrow is an isomorphism. -/
private theorem isEquivalenceEdge_nerveEdge_iff {D : Type 1} [Category.{1} D] {x y : D}
    (f : x ⟶ y) : IsEquivalenceEdge (nerveEdge f) ↔ IsIso f := by
  constructor
  · intro h
    have hl := hasLiftingProperty_of_isOrthogonal_nerve
      (isOrthogonal_of_isEquivalenceEdge_left (g := nerveEdge f) h)
    have sq : CommSq (𝟙 x) f f (𝟙 y) := ⟨by simp⟩
    have := hl.sq_hasLift sq
    exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  · intro h
    apply (isIso_homMk_iff_nonempty_invStruct _).2
    have I : (nerve.edgeMk f).InvStruct :=
      { inv := nerve.edgeMk (inv f)
        homInvId := by
          rw [← nerve.edgeMk_id]
          exact ((nerve.nonempty_compStruct_iff f (inv f) (𝟙 x)).2 (by simp)).some
        invHomId := by
          rw [← nerve.edgeMk_id]
          exact ((nerve.nonempty_compStruct_iff (inv f) f (𝟙 y)).2 (by simp)).some }
    exact ⟨I.ofEq (Equiv.apply_symm_apply _ _).symm⟩

/-- The inclusion of the vertex 0 in `[1]`, read in the opposite index. -/
private def vertexZero : (op (AsSmall.up.obj ⦋1⦌) : Index.{1}) ⟶ op (AsSmall.up.obj ⦋0⦌) :=
  (AsSmall.up.map (SimplexCategory.δ (1 : Fin 2))).op

private def testEdge : (Δ[1] : SSet.{1}) ⟶ (simplexCategoryNerve.{1}).op :=
  nerveEdge vertexZero ≫ indexIso.hom

set_option backward.isDefEq.respectTransparency false in
private theorem nerveEdge_comp_nerveMap {D E : Type 1} [Category.{1} D] [Category.{1} E]
    (F : D ⥤ E) {x y : D} (f : x ⟶ y) : nerveEdge f ≫ nerveMap F = nerveEdge (F.map f) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, nerveEdge, nerveEdge, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact ComposableArrows.ext₁ rfl rfl (by simp [nerveMap])

set_option backward.isDefEq.respectTransparency false in
private theorem testEdge_target :
    (testEdge ≫ sphere.terminalShiftTransformation) ≫ arrowEndpoint _ 1 =
      nerveEdge (cells.map vertexZero) := by
  rw [Category.assoc, SimplicialObjectIn.terminalShiftTransformation_target, testEdge, sphere,
    Category.assoc, Iso.hom_inv_id_assoc, nerveEdge_comp_nerveMap]

set_option backward.isDefEq.respectTransparency false in
private theorem testEdge_source :
    (testEdge ≫ sphere.terminalShiftTransformation) ≫ arrowEndpoint _ 0 =
      nerveEdge (cells.map (indexShift.map vertexZero)) := by
  rw [Category.assoc, SimplicialObjectIn.terminalShiftTransformation_source,
    SimplicialObjectIn.terminalShift_forget, testEdge, sphere]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc, nerveEdge_comp_nerveMap, nerveEdge_comp_nerveMap]

/-- The square of the comparison over the vertex 0 of `[1]` is not a pullback, so the
simplicial 2-sphere is not a groupoid object. -/
example :
    ¬ IsCartesianEdge (arrowEndpoint _ 1) (testEdge ≫ sphere.terminalShiftTransformation) ∧
      ¬ IsGroupoidObject sphere := by
  suffices h : ¬ IsCartesianEdge (arrowEndpoint _ 1)
      (testEdge ≫ sphere.terminalShiftTransformation) from
    ⟨h, fun hS ↦ h ((isCartesianTransformation_iff_cartesianEdges _).1
      ((SimplicialObjectIn.isGroupoidObject_iff_isCartesianTransformation_terminalShift _).1 hS)
      testEdge)⟩
  intro h
  have hTarget : IsIso (cells.map vertexZero) := by
    have : IsIso (↾restrictCell (SimplexCategory.δ (1 : Fin 2))) := (isIso_iff_bijective _).2
      ⟨fun x y _ ↦ (cell_eq_none (by decide) x).trans (cell_eq_none (by decide) y).symm,
        fun y ↦ ⟨none, (cell_eq_none (by decide) y).symm⟩⟩
    exact inferInstanceAs (IsIso (AsSmall.up.map (↾restrictCell (SimplexCategory.δ (1 : Fin 2)))))
  have hc : IsEquivalenceEdge (testEdge ≫ sphere.terminalShiftTransformation) := by
    have : InnerFibration (arrowEndpoint (nerve (AsSmall.{1} Type)) 1) := arrowTarget_innerFibration
    rw [IsEquivalenceEdge, isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map (arrowEndpoint _ 1),
      SSet.Edge.mk'_edge, Equiv.symm_apply_apply]
    refine ⟨h, isIso_homMk_of_edge_eq (SSet.Edge.mk' (SSet.yonedaEquiv
      ((testEdge ≫ sphere.terminalShiftTransformation) ≫ arrowEndpoint _ 1))) _ ?_ ?_⟩
    · rw [SSet.Edge.map_edge, SSet.Edge.mk'_edge, SSet.Edge.mk'_edge, SSet.yonedaEquiv_comp]
    · rw [testEdge_target]
      exact (isEquivalenceEdge_nerveEdge_iff _).2 hTarget
  have hs := map_equivalenceEdge (arrowEndpoint _ 0) _ hc
  rw [testEdge_source, isEquivalenceEdge_nerveEdge_iff] at hs
  have hb := (isIso_iff_bijective
    (AsSmall.down.map (cells.map (indexShift.map vertexZero)))).1 inferInstance
  let top : Cell ⦋2⦌ := some ⟨𝟙 _, Function.surjective_id⟩
  have ht : top = none := hb.injective
    ((cell_eq_none (n := 1) (by decide) _).trans (cell_eq_none (n := 1) (by decide) _).symm)
  exact Option.some_ne_none _ ht

end

end HigherToposTheory.Examples.TerminalShiftGroupoidCriterion
