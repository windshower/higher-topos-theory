module

import all HigherToposTheory.Chapter5.RawCoherentBoundary.BoundedJoinGeometry
import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open AugmentedSimplexCategory (inl' inr' inl'_eval inr'_eval)
open scoped Simplicial CategoryTheory.Prod

namespace BoundedJoinSplice

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

abbrev splice {p q : ℕ} {X Y : SSet.{u}} (x : Δ[p] ⟶ X) (y : Δ[q] ⟶ Y) :
    (Δ[p+q+1] : SSet.{u}) ⟶ simplicialJoin X Y :=
  (simplicialJoinStdIso p q).inv ≫ simplicialJoinBifunctor.map (x ×ₘ y)

theorem splice_left {p q : ℕ} {X Y : SSet.{u}} (x : Δ[p] ⟶ X) (y : Δ[q] ⟶ Y) :
    stdSimplex.map (inl' ⦋p⦌ ⦋q⦌) ≫ splice x y = x ≫ simplicialJoinInl X Y := by
  rw [splice, ← simplicialJoinStdIso_inl, Category.assoc, Iso.hom_inv_id_assoc,
    simplicialJoinInl_naturality]

theorem splice_right {p q : ℕ} {X Y : SSet.{u}} (x : Δ[p] ⟶ X) (y : Δ[q] ⟶ Y) :
    stdSimplex.map (inr' ⦋p⦌ ⦋q⦌) ≫ splice x y = y ≫ simplicialJoinInr X Y := by
  rw [splice, ← simplicialJoinStdIso_inr, Category.assoc, Iso.hom_inv_id_assoc,
    simplicialJoinInr_naturality]

private abbrev Mask (m : ℕ) := BoundedJoinLabel.Mask.{u} m
private abbrev Physical (m : ℕ) := BoundedJoinLabel.Physical.{u} m
private abbrev compare := BoundedJoinGeometry.compare.{u}

theorem compare_inl (m : ℕ) :
    simplicialJoinInl (nerve (Mask.{u} m)) (Δ[m] : SSet.{u}) ≫ (compare m).inv =
      nerveMap (Join.inclLeft (Mask m) (Physical m)) := by
  change _ ≫ simplicialJoinBifunctor.map (𝟙 (nerve (Mask.{u} m)) ×ₘ (stdSimplex.isoNerve.{u} m).hom) ≫
    (nerveJoinIso _ _).inv = _
  rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp, nerveJoinIso_inl]

theorem compare_inr (m : ℕ) :
    simplicialJoinInr (nerve (Mask.{u} m)) (Δ[m] : SSet.{u}) ≫ (compare m).inv =
      (stdSimplex.isoNerve m).hom ≫ nerveMap (Join.inclRight (Mask m) (Physical m)) := by
  change _ ≫ simplicialJoinBifunctor.map (𝟙 (nerve (Mask.{u} m)) ×ₘ (stdSimplex.isoNerve.{u} m).hom) ≫
    (nerveJoinIso _ _).inv = _
  rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, nerveJoinIso_inr]

theorem splice_chart_left {m p q : ℕ} (x : (Δ[p] : SSet.{u}) ⟶ nerve (Mask.{u} m))
    (y : (Δ[q] : SSet.{u}) ⟶ Δ[m]) (i : Fin (p+1)) :
    (SSet.yonedaEquiv (splice x y ≫ (compare m).inv)).obj ((inl' ⦋p⦌ ⦋q⦌).toOrderHom i) =
      Join.left ((SSet.yonedaEquiv x).obj i) := by
  have h := congrArg (fun (k : (Δ[p] : SSet.{u}) ⟶ nerve (BoundedJoinLabel.Label.{u} m)) ↦
      (SSet.yonedaEquiv k).obj i)
    (show stdSimplex.map (inl' ⦋p⦌ ⦋q⦌) ≫ splice x y ≫ (compare m).inv =
      x ≫ nerveMap (Join.inclLeft (Mask m) (Physical m)) by
        rw [← Category.assoc, splice_left, Category.assoc, compare_inl])
  rw [← SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_comp] at h
  exact h

theorem splice_chart_right {m p q : ℕ} (x : (Δ[p] : SSet.{u}) ⟶ nerve (Mask.{u} m))
    (y : (Δ[q] : SSet.{u}) ⟶ Δ[m]) (i : Fin (q+1)) :
    (SSet.yonedaEquiv (splice x y ≫ (compare m).inv)).obj ((inr' ⦋p⦌ ⦋q⦌).toOrderHom i) =
      Join.right (ULift.up ((SSet.yonedaEquiv y) i)) := by
  have h := congrArg (fun (k : (Δ[q] : SSet.{u}) ⟶ nerve (BoundedJoinLabel.Label.{u} m)) ↦
      (SSet.yonedaEquiv k).obj i)
    (show stdSimplex.map (inr' ⦋p⦌ ⦋q⦌) ≫ splice x y ≫ (compare m).inv =
      y ≫ (stdSimplex.isoNerve m).hom ≫ nerveMap (Join.inclRight (Mask m) (Physical m)) by
        rw [← Category.assoc, splice_right, Category.assoc, compare_inr])
  rw [← SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_comp] at h
  exact h

theorem inl_zero (m : ℕ) : (inl' ⦋0⦌ ⦋m⦌).toOrderHom 0 = 0 := by
  apply Fin.ext
  rw [inl'_eval]
  rfl

theorem inr_succ (m : ℕ) (i : Fin (m+1)) :
    (inr' ⦋0⦌ ⦋m⦌).toOrderHom i = i.succ.cast (by change m+2 = 0+m+2; omega) := by
  apply Fin.ext
  rw [inr'_eval]
  change 1 + i.val = i.val + 1
  omega

theorem inl_castSucc (p : ℕ) (i : Fin (p+1)) :
    (inl' ⦋p⦌ ⦋0⦌).toOrderHom i = i.castSucc := by
  apply Fin.ext
  rw [inl'_eval]
  rfl

theorem inr_last (p : ℕ) :
    (inr' ⦋p⦌ ⦋0⦌).toOrderHom 0 = Fin.last (p+1) := by
  apply Fin.ext
  rw [inr'_eval]
  change p+1+0 = p+1
  omega

/-- The ordinal-sum presentation specializes its left summand to a point. -/
def zeroShift (m : ℕ) : ⦋m+1⦌ ≅ ⦋0+m+1⦌ :=
  eqToIso (congrArg SimplexCategory.mk (by simp))

theorem zeroShift_apply (m : ℕ) (i : Fin (m+2)) :
    (zeroShift m).hom.toOrderHom i = i.cast (by change m+2 = 0+m+2; omega) := by
  rw [zeroShift, eqToIso.hom, SimplexCategory.eqToHom_toOrderHom]
  rfl

def splicePoint {m : ℕ} {X Y : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ X) (y : Δ[m] ⟶ Y) :
    (Δ[m+1] : SSet.{u}) ⟶ simplicialJoin X Y :=
  stdSimplex.map (zeroShift m).hom ≫ splice x y

theorem splicePoint_chart_zero {m : ℕ} (x : (Δ[0] : SSet.{u}) ⟶ nerve (Mask.{u} m))
    (y : (Δ[m] : SSet.{u}) ⟶ Δ[m]) :
    (SSet.yonedaEquiv (splicePoint x y ≫ (compare m).inv)).obj 0 =
      Join.left ((SSet.yonedaEquiv x).obj 0) := by
  rw [splicePoint, Category.assoc, ← SSet.yonedaEquiv_naturality]
  change (SSet.yonedaEquiv (splice x y ≫ (compare m).inv)).obj
    ((zeroShift m).hom.toOrderHom 0) = _
  rw [zeroShift_apply, show (0 : Fin (m+2)).cast _ = (0 : Fin (0+m+2)) from rfl, ← inl_zero]
  exact splice_chart_left x y 0

theorem splicePoint_chart_succ {m : ℕ} (x : (Δ[0] : SSet.{u}) ⟶ nerve (Mask.{u} m))
    (y : (Δ[m] : SSet.{u}) ⟶ Δ[m]) (i : Fin (m+1)) :
    (SSet.yonedaEquiv (splicePoint x y ≫ (compare m).inv)).obj i.succ =
      Join.right (ULift.up ((SSet.yonedaEquiv y) i)) := by
  rw [splicePoint, Category.assoc, ← SSet.yonedaEquiv_naturality]
  change (SSet.yonedaEquiv (splice x y ≫ (compare m).inv)).obj
    ((zeroShift m).hom.toOrderHom i.succ) = _
  rw [zeroShift_apply, ← inr_succ]
  exact splice_chart_right x y i

end

end BoundedJoinSplice
