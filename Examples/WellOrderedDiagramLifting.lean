module

import HigherToposTheory.Chapter1.WellOrderedDiagramLifting
import HigherToposTheory.Chapter1.ProjectiveDiagramModel
import Mathlib.Logic.Equiv.Bool
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Equalizers

/-!
# The original parallel arrows in the latching and matching diagrams

The two arrows carry a Boolean into different coordinates of a discrete simplicial set.
The transformation changes the Boolean while preserving each labelled arrow.
-/

open CategoryTheory Limits Opposite HomotopicalAlgebra SSet
open HigherToposTheory HigherToposTheory.WellOrderedDiagram
open scoped Simplicial SSet.modelCategoryQuillen

namespace WellOrderedDiagramLiftingExamples

noncomputable section

local instance : ModelCategory SSet.{0} := HigherToposTheory.kanQuillenModelCategory

private abbrev J := WalkingParallelPair
private abbrev lower : J := .zero
private abbrev upper : J := .one
private abbrev left : lower ⟶ upper := WalkingParallelPairHom.left
private abbrev right : lower ⟶ upper := WalkingParallelPairHom.right

private def rank (j : J) : Fin 2 := match j with
  | .zero => 0
  | .one => 1

private theorem rank_injective : Function.Injective rank := by
  intro a b h
  cases a <;> cases b <;> first | rfl | simp [rank] at h

local instance : LinearOrder J := LinearOrder.lift' rank rank_injective

local instance : WellFoundedLT J := by
  exact ⟨(InvImage.wf rank wellFounded_lt).apply⟩

private theorem forward : HasForwardArrows J where
  le_of_hom {a b} k := by
    change WalkingParallelPairHom a b at k
    cases k
    · exact show rank lower ≤ rank upper by decide
    · exact show rank lower ≤ rank upper by decide
    · exact le_rfl
  endomorphism_eq_id {a} k := by
    change WalkingParallelPairHom a a at k
    cases k
    rfl

private abbrev onLeft : Bool ⟶ Bool × Bool := TypeCat.ofHom fun x ↦ (false, x)
private abbrev onRight : Bool ⟶ Bool × Bool := TypeCat.ofHom fun x ↦ (true, x)
private abbrev labels : J ⥤ Type := parallelPair onLeft onRight

private def flipPair : (Bool × Bool) ≃ (Bool × Bool) where
  toFun x := (x.1, !x.2)
  invFun x := (x.1, !x.2)
  left_inv x := by cases x; simp
  right_inv x := by cases x; simp

private def labelIso : labels ≅ labels :=
  NatIso.ofComponents (fun j ↦ match j with
    | .zero => Equiv.boolNot.toIso
    | .one => flipPair.toIso) (by
      intro a b k
      change WalkingParallelPairHom a b at k
      cases k <;> rfl)

private abbrev discreteSimplicial : Type ⥤ SSet.{0} := Functor.const SimplexCategoryᵒᵖ
private abbrev D : J ⥤ SSet.{0} := labels ⋙ discreteSimplicial
private abbrev α : D ⟶ D := (Functor.isoWhiskerRight labelIso discreteSimplicial).hom

private theorem left_ne_right : D.map left ≠ D.map right := by
  intro h
  have hh := congrArg (fun k : D.obj lower ⟶ D.obj upper ↦ k.app (op ⦋0⦌) false) h
  exact Bool.false_ne_true (congrArg Prod.fst hh)

example : (α.app lower).app (op ⦋0⦌) false = true := rfl

private abbrev incoming (k : lower ⟶ upper) : (properIncoming upper).FullSubcategory :=
  ⟨Over.mk k, show lower ≠ upper by decide⟩

example : colimit.ι (latchingDiagram upper D) (incoming left) ≠
    colimit.ι (latchingDiagram upper D) (incoming right) := by
  intro h
  apply left_ne_right
  exact (ι_latchingMap upper D _).symm.trans ((congrArg (fun k ↦ k ≫ latchingMap upper D) h).trans
    (ι_latchingMap upper D _))

example : Cofibration (relativeLatchingMap upper α) ∧ WeakEquivalence (relativeLatchingMap upper α) := by
  apply (projectiveFibrations_llp_iff_relativeLatchingMap forward α).1 _ upper
  intro X Y p hp
  infer_instance

private abbrev Dinv : Jᵒᵖ ⥤ SSet.{0} := walkingParallelPairOpEquiv.inverse ⋙ D
private abbrev β : Dinv ⟶ Dinv :=
  (Functor.isoWhiskerLeft walkingParallelPairOpEquiv.inverse
    (Functor.isoWhiskerRight labelIso discreteSimplicial)).hom

example : limit.π (matchingDiagram upper Dinv) (op (incoming left)) ≠
    limit.π (matchingDiagram upper Dinv) (op (incoming right)) := by
  intro h
  apply left_ne_right
  exact (matchingMap_π upper Dinv _).symm.trans
    ((congrArg (fun k ↦ matchingMap upper Dinv ≫ k) h).trans (matchingMap_π upper Dinv _))

example : Fibration (relativeMatchingMap upper β) ∧ WeakEquivalence (relativeMatchingMap upper β) := by
  apply (injectiveCofibrations_rlp_iff_relativeMatchingMap forward β).1 _ upper
  intro X Y p hp
  infer_instance

end
end WellOrderedDiagramLiftingExamples
