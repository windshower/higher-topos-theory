module

public import HigherToposTheory.Chapter6.KanArrowPushout
public import HigherToposTheory.Chapter1.ProperModelCategories
import all HigherToposTheory.Chapter4.NerveHomotopyTheorems
import LeanFormalizations.Quasicategories.FibrationDuality

public section

open CategoryTheory Limits SSet HomotopicalAlgebra LeanFormalizations.Quasicategories
open scoped SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

local instance originalArrowModelApexKanModel : ModelCategory SSet.{u} := kanQuillenModelCategory

/-- Replacing the apex by a componentwise weakly equivalent arrow preserves
the model Cartesian condition on a morphism into that apex. -/
theorem isKanHomotopyCartesian_iff_postcomp_weakEquivalence
    (proper : IsRightProper SSet.{u}) {P Q M : Arrow SSet.{u}} (a : P ⟶ Q) (b : Q ⟶ M)
    [WeakEquivalence b.left] [WeakEquivalence b.right] :
    IsKanHomotopyCartesian a ↔ IsKanHomotopyCartesian (a ≫ b) := by
  let R := MorphismProperty.factorizationData (trivialCofibrations SSet.{u})
    (fibrations SSet.{u}) M.hom
  let : Fibration R.p := (fibration_iff _).2 R.hp
  let : WeakEquivalence R.i := (weakEquivalence_iff _).2 R.hi.2
  let B := IsPullback.of_hasPullback R.p b.right
  let : Fibration (pullback.snd R.p b.right) := inferInstance
  let : WeakEquivalence (pullback.fst R.p b.right) :=
    (isRightProper_iff SSet.{u}).1 proper B.flip inferInstance inferInstance
  let k := arrowGap b R.i R.fac
  have hk : k ≫ pullback.snd R.p b.right = Q.hom := arrowGap_snd b R.i R.fac
  let : WeakEquivalence k := weakEquivalence_of_postcomp_of_fac (arrowGap_fst b R.i R.fac)
  rw [isKanHomotopyCartesian_iff_gap a k hk, isKanHomotopyCartesian_iff_gap (a ≫ b) R.i R.fac]
  let C := (IsPullback.of_hasPullback (pullback.snd R.p b.right) a.right).paste_horiz B
  let e := C.isoPullback
  have he : arrowGap a k hk ≫ e.hom = arrowGap (a ≫ b) R.i R.fac := by
    apply pullback.hom_ext
    · rw [Category.assoc, C.isoPullback_hom_fst, ← Category.assoc, arrowGap_fst,
        Category.assoc, arrowGap_fst]
      exact ((Category.assoc a.left b.left R.i).symm).trans (arrowGap_fst (a ≫ b) R.i R.fac).symm
    · rw [Category.assoc, C.isoPullback_hom_snd, arrowGap_snd]
      exact (arrowGap_snd (a ≫ b) R.i R.fac).symm
  exact (weakEquivalence_postcomp_iff (arrowGap a k hk) e.hom).symm.trans
    (Iff.of_eq (congrArg (fun f : P.left ⟶ pullback R.p (a.right ≫ b.right) ↦
      WeakEquivalence f) he))

/-- A change of source by a componentwise weak equivalence preserves the
model Cartesian test. -/
theorem isKanHomotopyCartesian_iff_precomp_weakEquivalence
    (proper : IsRightProper SSet.{u}) {P Q M : Arrow SSet.{u}} (a : P ⟶ Q) (b : Q ⟶ M)
    [WeakEquivalence a.left] [WeakEquivalence a.right] :
    IsKanHomotopyCartesian b ↔ IsKanHomotopyCartesian (a ≫ b) := by
  let R := MorphismProperty.factorizationData (trivialCofibrations SSet.{u})
    (fibrations SSet.{u}) M.hom
  let : Fibration R.p := (fibration_iff _).2 R.hp
  let : WeakEquivalence R.i := (weakEquivalence_iff _).2 R.hi.2
  let B := IsPullback.of_hasPullback R.p b.right
  let C := IsPullback.of_hasPullback R.p (a.right ≫ b.right)
  let k : pullback R.p (a.right ≫ b.right) ⟶ pullback R.p b.right :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ a.right) C.w
  have hk₁ : k ≫ pullback.fst _ _ = pullback.fst R.p (a.right ≫ b.right) :=
    pullback.lift_fst _ _ _
  have hk₂ : k ≫ pullback.snd _ _ = pullback.snd R.p (a.right ≫ b.right) ≫ a.right :=
    pullback.lift_snd _ _ _
  have D : IsPullback k (pullback.snd R.p (a.right ≫ b.right))
      (pullback.snd R.p b.right) a.right :=
    IsPullback.of_right (by simpa only [hk₁] using C) hk₂ B
  let : Fibration (pullback.snd R.p b.right) := inferInstance
  let : WeakEquivalence k :=
    (isRightProper_iff SSet.{u}).1 proper D.flip inferInstance inferInstance
  let g : P.left ⟶ pullback R.p (a.right ≫ b.right) := arrowGap (a ≫ b) R.i R.fac
  have hg₁ : g ≫ pullback.fst _ _ = (a.left ≫ b.left) ≫ R.i :=
    arrowGap_fst (a ≫ b) R.i R.fac
  have hg₂ : g ≫ pullback.snd _ _ = P.hom := arrowGap_snd (a ≫ b) R.i R.fac
  have h : g ≫ k = a.left ≫ arrowGap b R.i R.fac := by
    apply pullback.hom_ext
    · rw [Category.assoc, hk₁, hg₁, Category.assoc a.left b.left,
        Category.assoc a.left (arrowGap b R.i R.fac), arrowGap_fst]
    · rw [Category.assoc, hk₂, ← Category.assoc, hg₂, Category.assoc a.left, arrowGap_snd]
      exact (Arrow.w a).symm
  rw [isKanHomotopyCartesian_iff_gap _ R.i R.fac, isKanHomotopyCartesian_iff_gap _ R.i R.fac]
  change WeakEquivalence (arrowGap b R.i R.fac) ↔ WeakEquivalence g
  calc
    WeakEquivalence (arrowGap b R.i R.fac) ↔ WeakEquivalence (a.left ≫ arrowGap b R.i R.fac) :=
      (weakEquivalence_precomp_iff _ _).symm
    _ ↔ WeakEquivalence (g ≫ k) := by rw [h]
    _ ↔ WeakEquivalence g := weakEquivalence_postcomp_iff g k

/-- Objectwise simplicial opposition preserves and reflects the model
Cartesian condition. -/
theorem isKanHomotopyCartesian_iff_opMapArrow {P Q : Arrow SSet.{u}} (a : P ⟶ Q) :
    IsKanHomotopyCartesian a ↔ IsKanHomotopyCartesian (SSet.opFunctor.mapArrow.map a) := by
  let O := SSet.opFunctor.{u}
  let b := O.mapArrow.map a
  let R := MorphismProperty.factorizationData (trivialCofibrations SSet.{u})
    (fibrations SSet.{u}) Q.hom
  let : Fibration R.p := (fibration_iff _).2 R.hp
  let : WeakEquivalence R.i := (weakEquivalence_iff _).2 R.hi.2
  let : Fibration (O.map R.p) := (fibration_iff _).2 (fibrations_opFunctor_map R.hp)
  let : WeakEquivalence (O.map R.i) := (weakEquivalence_iff _).2
    ((simplicialGeometricWeakEquivalences_opFunctor_map_iff R.i).2 R.hi.2)
  have w : O.map R.i ≫ O.map R.p = (O.mapArrow.obj Q).hom :=
    (O.map_comp _ _).symm.trans (congrArg O.map R.fac)
  let : PreservesLimits O := SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits
  let C := (IsPullback.of_hasPullback R.p a.right).map O
  let e := C.isoPullback
  have h : O.map (arrowGap a R.i R.fac) ≫ e.hom = arrowGap b (O.map R.i) w := by
    apply pullback.hom_ext
    · rw [Category.assoc, C.isoPullback_hom_fst, ← O.map_comp, arrowGap_fst]
      exact (O.map_comp _ _).trans (arrowGap_fst b _ w).symm
    · rw [Category.assoc, C.isoPullback_hom_snd, ← O.map_comp, arrowGap_snd]
      exact (arrowGap_snd b _ w).symm
  change IsKanHomotopyCartesian a ↔ IsKanHomotopyCartesian b
  rw [isKanHomotopyCartesian_iff_gap a R.i R.fac, isKanHomotopyCartesian_iff_gap b _ w]
  calc
    WeakEquivalence (arrowGap a R.i R.fac) ↔ WeakEquivalence (O.map (arrowGap a R.i R.fac)) := by
      rw [weakEquivalence_iff, weakEquivalence_iff]
      exact (simplicialGeometricWeakEquivalences_opFunctor_map_iff _).symm
    _ ↔ WeakEquivalence (O.map (arrowGap a R.i R.fac) ≫ e.hom) :=
      (weakEquivalence_postcomp_iff _ _).symm
    _ ↔ _ := Iff.of_eq (congrArg (fun f ↦ WeakEquivalence f) h)

/-- The two outgoing maps to a specified model apex are homotopy Cartesian
when the canonical arrow-category pushout maps to it by weak equivalences
on both components. -/
theorem kanHomotopyCartesian_of_weakEquivalence_pushoutApex
    (proper : IsRightProper SSet.{u}) {P Q R M : Arrow SSet.{u}}
    {p : P ⟶ Q} {q : P ⟶ R} {i : Q ⟶ M} {j : R ⟶ M}
    (square : CommSq p q i j) [Mono q.left] [Mono q.right]
    (hLeft : WeakEquivalence (pushout.desc i j square.w).left)
    (hRight : WeakEquivalence (pushout.desc i j square.w).right)
    (hp : IsKanHomotopyCartesian p) (hq : IsKanHomotopyCartesian q) :
    IsKanHomotopyCartesian i ∧ IsKanHomotopyCartesian j := by
  let k := pushout.desc i j square.w
  let : WeakEquivalence k.left := hLeft
  let : WeakEquivalence k.right := hRight
  have out := kanHomotopyCartesian_pushout (IsPushout.of_hasPushout p q) hp hq
  have hi := (isKanHomotopyCartesian_iff_postcomp_weakEquivalence proper (pushout.inl p q) k).1 out.1
  have hj := (isKanHomotopyCartesian_iff_postcomp_weakEquivalence proper (pushout.inr p q) k).1 out.2.1
  exact ⟨by simpa only [k, pushout.inl_desc] using hi, by simpa only [k, pushout.inr_desc] using hj⟩

end
end HigherToposTheory
