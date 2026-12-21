module

import HigherToposTheory.Chapter6.TerminalShiftSimplicialObject
import HigherToposTheory.Chapter2.NCategories
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import Mathlib.CategoryTheory.CodiscreteCategory

/-! The degree diagram in the codiscrete category on natural numbers is a
groupoid object with distinct vertices in distinct degrees. A moving edge
tests the shift on both ends of the comparison. -/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

namespace HigherToposTheory.Examples

open TerminalShift

noncomputable section

private def degrees : Index.{0} ⥤ Codiscrete ℕ :=
  Codiscrete.functor fun a ↦ (AsSmall.down.obj a.unop).len

private def moving : SimplicialObjectIn (nerve (Codiscrete ℕ)) :=
  indexIso.inv ≫ nerveMap degrees

private theorem moving_groupoid : IsGroupoidObject moving := by
  intro n S T s hCover hInter
  let q := stdSimplex.isTerminalObj₀.from (nerve (Codiscrete ℕ))
  have hq : categoricalEquivalences q :=
    (categoricalEquivalences_nerve_of_unique (Codiscrete.mk 0)).1
  apply (isLimitDiagram_comp_iff_of_categoricalEquivalences hq _).1
  let x : (Δ[0] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have h : moving ≫ q = SSet.const x := stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [← SimplicialObjectRestriction.faceSquareDiagram_comp, h]
  exact isGroupoidObject_const x n S T s hCover hInter

example : IsGeometricRealization moving.terminalShift.forget moving.terminalShift :=
  moving.isGeometricRealization_terminalShift

example : moving.terminalShift.augmentationVertex = moving.degree 0 :=
  moving.terminalShift_augmentationVertex

set_option backward.isDefEq.respectTransparency false in
private theorem moving_shift :
    moving.terminalShift.forget = indexIso.inv ≫ nerveMap (indexShift ⋙ degrees) := by
  rw [SimplicialObjectIn.terminalShift_forget, moving]
  simp only [Iso.hom_inv_id_assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The two endpoint diagrams of the comparison already differ in degree zero. -/
example : moving.terminalShiftTransformation ≫ arrowEndpoint _ 0 ≠
    moving.terminalShiftTransformation ≫ arrowEndpoint _ 1 := by
  rw [SimplicialObjectIn.terminalShiftTransformation_source,
    SimplicialObjectIn.terminalShiftTransformation_target, moving_shift, moving]
  intro h
  have h' := congrArg (indexIso.hom ≫ ·) h
  simp only [Iso.hom_inv_id_assoc] at h'
  have hv := ConcreteCategory.congr_hom (congr_app h' (op ⦋0⦌))
    (nerveVertex (op (AsSmall.up.obj ⦋0⦌) : Index.{0}))
  have he := congrArg (Codiscrete.as ∘ nerveEquiv) hv
  exact Nat.noConfusion (show 1 = 0 from he)

private def movingEdge : (Δ[1] : SSet.{0}) ⟶ (simplexCategoryNerve.{0}).op :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁
    ((AsSmall.up.map (SimplexCategory.δ (1 : Fin 3))).op :
      (op (AsSmall.up.obj ⦋2⦌) : Index.{0}) ⟶ op (AsSmall.up.obj ⦋1⦌))) ≫ indexIso.hom

/-- On the face omitting vertex 1, both vertical edges change degree. -/
example : IsCartesianEdge (arrowEndpoint _ 1) (movingEdge ≫ moving.terminalShiftTransformation) :=
  (isCartesianTransformation_iff_cartesianEdges _).1
    (SimplicialObjectIn.isCartesianTransformation_terminalShift moving_groupoid) movingEdge

/-- The same face retains the images 0 and 2 and sends the newly adjoined vertex to 3. -/
example :
    ((ordinary.map (SimplexCategory.δ (1 : Fin 3))).toOrderHom 0).val = 0 ∧
    ((ordinary.map (SimplexCategory.δ (1 : Fin 3))).toOrderHom 1).val = 2 ∧
    ((ordinary.map (SimplexCategory.δ (1 : Fin 3))).toOrderHom 2).val = 3 :=
  ⟨rfl, rfl, rfl⟩

end

end HigherToposTheory.Examples
