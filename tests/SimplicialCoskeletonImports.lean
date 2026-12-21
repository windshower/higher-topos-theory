module

import HigherToposTheory

open CategoryTheory CartesianMonoidalCategory MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.SimplicialCoskeleton
noncomputable section

private theorem boolAdmitsCountableLimits : AdmitsCountableLimits (nerve Bool) := by
  intro K _ p
  let b := sInf (Set.range (posetNerveEval p))
  have hb : IsGLB (Set.range (posetNerveEval p)) b := isGLB_sInf _
  let q : (Δ[0] : SSet.{0}) ⟶ nerve Bool := SSet.const (ComposableArrows.mk₀ b)
  let f : simplicialJoin (Δ[0] : SSet.{0}) K ⟶ nerve Bool :=
    (nervePosetJoinHomEquiv Δ[0] K Bool).symm ⟨(q, p), fun _ k ↦ hb.1 ⟨k, rfl⟩⟩
  have hq : simplicialJoinInl Δ[0] K ≫ f = q := nervePosetJoinHomEquiv_symm_inl _
  have hp : simplicialJoinInr Δ[0] K ≫ f = p := nervePosetJoinHomEquiv_symm_inr _
  refine ⟨f, hp, (isLimitDiagram_nerve_iff f).2 ?_⟩
  have hApex : leftConeApex f = b := by
    change nerveEquiv ((simplicialJoinInl Δ[0] K ≫ f).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0)) = b
    rw [hq]
    rfl
  rw [hApex, hp]
  exact hb

private def boolExtension : RightExtension (1 : WithBot ℕ) (nerve Bool) :=
  (nonempty_rightExtension _ _ boolAdmitsCountableLimits).some

private def ordinalOne : (degreeAtMost.{0} (1 : WithBot ℕ)).FullSubcategory :=
  ⟨AsSmall.up.obj ⦋1⦌, by change (1 : WithBot ℕ) ≤ 1; exact le_rfl⟩

private def inputVertex : (truncatedIndex.{0} (1 : WithBot ℕ)) _⦋0⦌ :=
  (truncatedIndexIso 1).hom.app (op ⦋0⦌) (opObjEquiv.symm (ComposableArrows.mk₀ ordinalOne))

private def boolArrow : (Δ[1] : SSet.{0}) ⟶ nerve Bool :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE (by decide : false ≤ true)))

private def movingFamily :
    (Δ[1] : SSet.{0}) ⟶ (ihom (truncatedIndex.{0} (1 : WithBot ℕ))).obj (nerve Bool) :=
  curry (snd _ _ ≫ boolArrow)

private def expandedFamily :
    (Δ[1] : SSet.{0}) ⟶ (ihom (simplexCategoryNerve.{0}).op).obj (nerve Bool) :=
  movingFamily ≫ boolExtension.extension

example : expandedFamily ≫ restriction 1 (nerve Bool) = movingFamily := by
  rw [expandedFamily, Category.assoc, boolExtension.restriction_eq, Category.comp_id]

/-- Evaluating the extended family on the image of [1] recovers the actual
nonidentity arrow from false to true. -/
example :
    lift (SSet.const ((inclusion 1).app (op ⦋0⦌) inputVertex)) (𝟙 (Δ[1] : SSet.{0})) ≫
      uncurry expandedFamily = boolArrow := by
  have hFamily : expandedFamily ≫ restriction 1 (nerve Bool) = movingFamily := by
    rw [expandedFamily, Category.assoc, boolExtension.restriction_eq, Category.comp_id]
  have hEval :
      inclusion (1 : WithBot ℕ) ▷ (Δ[1] : SSet.{0}) ≫ uncurry expandedFamily =
        snd (truncatedIndex.{0} (1 : WithBot ℕ)) Δ[1] ≫ boolArrow := by
    rw [← uncurry_pre_app, hFamily]
    exact uncurry_curry _
  have hLift :
      lift (SSet.const inputVertex) (𝟙 (Δ[1] : SSet.{0})) ≫
        inclusion (1 : WithBot ℕ) ▷ (Δ[1] : SSet.{0}) =
      lift (SSet.const ((inclusion 1).app (op ⦋0⦌) inputVertex)) (𝟙 (Δ[1] : SSet.{0})) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, whiskerRight_fst, lift_fst_assoc, SSet.const_comp, lift_fst]
    · simp only [Category.assoc, whiskerRight_snd, lift_snd]
  rw [← hLift, Category.assoc, hEval, lift_snd_assoc, Category.id_comp]

example : ¬ degreeAtMost.{0} (1 : WithBot ℕ) (AsSmall.up.obj ⦋2⦌) := by
  change ¬ ((2 : ℕ) : WithBot ℕ) ≤ 1
  decide

example : ¬ degreeAtMost.{0} (⊥ : WithBot ℕ) (AsSmall.up.obj ⦋0⦌) := by
  change ¬ ((0 : ℕ) : WithBot ℕ) ≤ ⊥
  decide

end

end HigherToposTheory.SimplicialCoskeleton
