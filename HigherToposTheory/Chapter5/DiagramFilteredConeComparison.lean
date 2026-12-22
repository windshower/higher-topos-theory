module

public import HigherToposTheory.Chapter1.HomotopyPullback
public import HigherToposTheory.Chapter5.FilteredHomotopyPullbackColimits
import LeanFormalizations.Quasicategories.FilteredColimitMonoLifting

/-! The projective homotopy pullback test of HTT 5.4.5.6 from the objectwise one. -/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty SSet
open LeanFormalizations.Quasicategories
open scoped SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

attribute [local instance] simplicialGeometricModelCategory

/-- A square of diagrams that is a Kan–Quillen homotopy pullback at every stage
is a projective homotopy pullback. -/
theorem isProjectiveKanHomotopyPullback_of_objectwise {J : Type u} [SmallCategory J]
    {P A B S : J ⥤ SSet.{u}}
    {a : P ⟶ A} {b : P ⟶ B} {f : A ⟶ S} {g : B ⟶ S} (sq : CommSq a b f g)
    (h : ∀ i, IsHomotopyPullback (sq.map ((evaluation J SSet.{u}).obj i))) :
    IsProjectiveKanHomotopyPullback sq := by
  obtain ⟨D, _⟩ := KanDiagramCospanReplacement.exists_anodyne f g
  have hD (i : J) : simplicialGeometricWeakEquivalences ((D.gap sq).app i) := by
    let R : FibrantCospanResolution (f.app i) (g.app i) :=
      { base := D.base.obj i
        left := D.left.obj i
        right := D.right.obj i
        f := D.leftLeg.app i
        g := D.rightLeg.app i
        k := D.baseUnit.app i
        i := D.leftUnit.app i
        j := D.rightUnit.app i
        i_f := NatTrans.congr_app D.left_comm i
        j_g := NatTrans.congr_app D.right_comm i
        fibrant_base := D.kan_base i
        fibration_f := D.fibration_left i
        fibration_g := D.fibration_right i
        weakEquivalence_k := (weakEquivalence_iff _).2 (D.weak_base i)
        weakEquivalence_i := (weakEquivalence_iff _).2 (D.weak_left i)
        weakEquivalence_j := (weakEquivalence_iff _).2 (D.weak_right i) }
    let ev := (evaluation J SSet.{u}).obj i
    let e := (IsPullback.of_hasPullback D.leftLeg D.rightLeg).map ev
    have eq : (D.gap sq).app i ≫ e.isoPullback.hom = R.comparison (sq.map ev) := by
      apply pullback.hom_ext
      · rw [Category.assoc, e.isoPullback_hom_fst]
        exact (NatTrans.congr_app (pullback.lift_fst _ _ _) i).trans
          (R.comparison_fst (sq.map ev)).symm
      · rw [Category.assoc, e.isoPullback_hom_snd]
        exact (NatTrans.congr_app (pullback.lift_snd _ _ _) i).trans
          (R.comparison_snd (sq.map ev)).symm
    have hw := (isHomotopyPullback_iff (sq.map ev) R).1 (h i)
    have hcomp : WeakEquivalence ((D.gap sq).app i ≫ e.isoPullback.hom) := eq ▸ hw
    have hgap : WeakEquivalence ((D.gap sq).app i) :=
      weakEquivalence_of_postcomp ((D.gap sq).app i) e.isoPullback.hom
    exact (weakEquivalence_iff _).1 hgap
  exact ⟨D, hD⟩

end

end HigherToposTheory
