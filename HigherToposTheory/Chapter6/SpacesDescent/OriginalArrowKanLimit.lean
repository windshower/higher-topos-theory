module

public import HigherToposTheory.Chapter6.KanArrowPushout
public import HigherToposTheory.Chapter4.StrictKanSquareSections
import all HigherToposTheory.Chapter4.StrictKanSquareSections
import HigherToposTheory.Chapter1.RealizedKanComparison

/-!
# The relative nerve section test for the Kan gap map

The section comparison uses the strict section charts of Book #1116
(fa2aebdca3d58c4d5650bb2f0fb59cb022bb2d91, Dharmavati213). The cospan calculation
allows a trivial cofibration into the chosen fibrational replacement, so it detects
the gap of the supplied square in both directions.
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory SSet HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory
namespace RelativeNerve

noncomputable section

local instance originalArrowKanLimitKanModel : ModelCategory SSet.{u} := kanQuillenModelCategory

theorem weakEquivalence_iff_hasSimplicialHomotopyInverse_of_kan
    {A B : SSet.{u}} [A.KanComplex] [B.KanComplex] (f : A ⟶ B) :
    WeakEquivalence f ↔ HasSimplicialHomotopyInverse f := by
  rw [weakEquivalence_iff]
  change simplicialGeometricWeakEquivalences f ↔ _
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
    isIso_toKanHomotopyCategory_map_iff_of_kan]

/-- The section restriction detects the gap map into the pullback of a chosen
fibrational replacement of the right leg. -/
theorem hasSimplicialHomotopyInverse_relativeNerve_squareConeRestriction_iff
    (H : SquarePoset.{u} ⥤ SSet.{u}) (hH : ∀ a, (H.obj a).KanComplex)
    (f₁ : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 0)⟩)
    (f₂ : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(0, 1)⟩)
    (g₁ : (⟨(1, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩)
    (g₂ : (⟨(0, 1)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩)
    {Z : SSet.{u}} (a : H.obj ⟨(1, 0)⟩ ⟶ Z) (p : Z ⟶ H.obj ⟨(1, 1)⟩)
    [Cofibration a] [WeakEquivalence a] [Fibration p] (hw : a ≫ p = H.map g₁)
    (gap : H.obj ⟨(0, 0)⟩ ⟶ pullback p (H.map g₂))
    (hg₁ : gap ≫ pullback.fst _ _ = H.map f₁ ≫ a)
    (hg₂ : gap ≫ pullback.snd _ _ = H.map f₂) :
    HasSimplicialHomotopyInverse (sectionSpaceRestriction
      (simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u})) (relativeNerveProjection H)
      squareConeChart) ↔ WeakEquivalence gap := by
  let P := relativeNerveProjection H
  have hP : leftFibrations P := leftFibrations_relativeNerveProjection H hH
  have hK : ∀ {B : SSet.{u}} (b : B ⟶ nerve SquarePoset.{u}), (sectionSpace P b).KanComplex :=
    fun b ↦ kanComplex_sectionSpace_left hP b
  let κ := squareConeChart.{u}
  let i := simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u})
  let β := i ≫ κ
  let e₁ := horn₂₂.ι₀₂ ≫ β
  let e₂ := horn₂₂.ι₁₂ ≫ β
  -- the strict section over the whole cone
  have hC : LiesAbove sq00.{u} κ := fun _ _ _ ↦ ⟨Fin.zero_le _, Fin.zero_le _⟩
  let sC := strictSection H sq00 κ hC
  have hsC : HasSimplicialHomotopyInverse sC := by
    let a := simplicialLeftConePoint.app (Λ[2, 2] : SSet.{u})
    have ha : leftAnodyneExtensions a := leftAnodyneExtensions_simplicialJoinInl_point _
    have hr := (isLeftCofinal_of_leftAnodyne ha).hasSimplicialHomotopyInverse_restriction hP κ
    refine hasSimplicialHomotopyInverse_of_comp_right' hr ?_
    rw [strictSection_restriction]
    have := isIso_strictSection_point H sq00 _ squareConeChart_apex (hC.comp _)
    exact hasSimplicialHomotopyInverse_of_isIso _
  -- strict sections over the two edges and their common vertex
  let s₁ := strictSection H sq10 e₁ liesAbove_edge₀₂
  let s₂ := strictSection H sq01 e₂ liesAbove_edge₁₂
  have hc : LiesAbove sq11.{u} (stdSimplex.δ (0 : Fin 2) ≫ e₁) := by
    change LiesAbove sq11.{u} (stdSimplex.δ (0 : Fin 2) ≫ horn₂₂.ι₀₂ ≫
      simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u}) ≫ squareConeChart)
    rw [edge₀₂_target]
    exact liesAbove_const _
  let sc := strictSection H sq11 (stdSimplex.δ (0 : Fin 2) ≫ e₁) hc
  have hs₁ : HasSimplicialHomotopyInverse s₁ := by
    have hr := (isLeftCofinal_of_leftAnodyne leftAnodyneExtensions_initialEndpoint
      ).hasSimplicialHomotopyInverse_restriction hP e₁
    refine hasSimplicialHomotopyInverse_of_comp_right' hr ?_
    rw [strictSection_restriction]
    have := isIso_strictSection_point H sq10 _ edge₀₂_source (liesAbove_edge₀₂.comp _)
    exact hasSimplicialHomotopyInverse_of_isIso _
  have hs₂ : HasSimplicialHomotopyInverse s₂ := by
    have hr := (isLeftCofinal_of_leftAnodyne leftAnodyneExtensions_initialEndpoint
      ).hasSimplicialHomotopyInverse_restriction hP e₂
    refine hasSimplicialHomotopyInverse_of_comp_right' hr ?_
    rw [strictSection_restriction]
    have := isIso_strictSection_point H sq01 _ edge₁₂_source (liesAbove_edge₁₂.comp _)
    exact hasSimplicialHomotopyInverse_of_isIso _
  have hsc : HasSimplicialHomotopyInverse sc := by
    have := isIso_strictSection_point H sq11 _ edge₀₂_target hc
    exact hasSimplicialHomotopyInverse_of_isIso _
  -- gluing the sections over `Λ²₂` from the two edges
  have hglue := isPullback_sectionSpaceRestriction_of_isPushout horn₂₂.isPushout P β
  let ρ₁ := sectionSpaceRestriction (stdSimplex.δ (0 : Fin 2)) P e₁
  have hρ₁ : Fibration ρ₁ := fibration_sectionSpaceRestriction_of_leftFibrations hP _ _
  let ρ₂ := sectionSpaceRestriction (stdSimplex.δ (0 : Fin 2)) P e₂ ≫
    eqToHom (congrArg (sectionSpace P) (horn₂₂.isPushout.w_assoc β).symm)
  have hb : s₁ ≫ ρ₁ = H.map g₁ ≫ sc := by
    rw [strictSection_restriction, show g₁ = homOfLE (sq_le (by decide)) from
      Subsingleton.elim _ _, map_strictSection]
  have ha : s₂ ≫ ρ₂ = H.map g₂ ≫ sc := by
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [strictSection_restriction, strictSection_eqToHom H sq01 _ (hc.of_le
      (sq_le (by decide))) (horn₂₂.isPushout.w_assoc β).symm, show g₂ = homOfLE
      (sq_le (by decide)) from Subsingleton.elim _ _, map_strictSection]
  have h₁ : (sC ≫ sectionSpaceRestriction i P κ) ≫ sectionSpaceRestriction horn₂₂.ι₀₂ P β =
      H.map f₁ ≫ s₁ := by
    rw [strictSection_restriction, strictSection_restriction, show f₁ = homOfLE
      (sq_le (by decide)) from Subsingleton.elim _ _, map_strictSection]
  have h₂ : (sC ≫ sectionSpaceRestriction i P κ) ≫ sectionSpaceRestriction horn₂₂.ι₁₂ P β =
      H.map f₂ ≫ s₂ := by
    rw [strictSection_restriction, strictSection_restriction, show f₂ = homOfLE
      (sq_le (by decide)) from Subsingleton.elim _ _, map_strictSection]
  let square : CommSq s₁ a ρ₁ (p ≫ sc) := ⟨hb.trans
    ((congrArg (fun k : H.obj sq10 ⟶ H.obj sq11 ↦ k ≫ sc) hw).symm.trans
      (Category.assoc a p sc))⟩
  have hLift := square.fac_left
  have hLiftRight := square.fac_right
  let : Z.KanComplex := isFibrant_of_fibration p
  let : WeakEquivalence s₁ := (weakEquivalence_iff_hasSimplicialHomotopyInverse_of_kan s₁).2 hs₁
  have hLiftWeak : WeakEquivalence square.lift := weakEquivalence_of_precomp_of_fac hLift
  have hLiftInv : HasSimplicialHomotopyInverse square.lift :=
    (weakEquivalence_iff_hasSimplicialHomotopyInverse_of_kan _).1 hLiftWeak
  let comparison := pullback.map p (H.map g₂) ρ₁ ρ₂ square.lift s₂ sc hLiftRight.symm ha.symm
  have hComparison : HasSimplicialHomotopyInverse comparison :=
    hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans
      s₂ square.lift sc ha hLiftRight hs₂ hLiftInv hsc
  let restrict := sectionSpaceRestriction i P κ
  have hGap : (gap ≫ comparison) ≫ hglue.isoPullback.inv = sC ≫ restrict := by
    rw [Iso.comp_inv_eq]
    apply pullback.hom_ext
    · rw [Category.assoc (sC ≫ restrict), IsPullback.isoPullback_hom_fst, h₁]
      simp only [comparison, pullback.map, Category.assoc, pullback.lift_fst]
      rw [← Category.assoc, hg₁, Category.assoc, hLift]
    · rw [Category.assoc (sC ≫ restrict), IsPullback.isoPullback_hom_snd, h₂]
      simp only [comparison, pullback.map, Category.assoc, pullback.lift_snd]
      rw [← Category.assoc, hg₂]
  let : (pullback p (H.map g₂)).KanComplex := isFibrant_of_fibration (pullback.snd _ _)
  let : (pullback ρ₁ ρ₂).KanComplex := isFibrant_of_fibration (pullback.snd _ _)
  let : WeakEquivalence comparison :=
    (weakEquivalence_iff_hasSimplicialHomotopyInverse_of_kan _).2 hComparison
  let : WeakEquivalence sC :=
    (weakEquivalence_iff_hasSimplicialHomotopyInverse_of_kan _).2 hsC
  rw [← weakEquivalence_iff_hasSimplicialHomotopyInverse_of_kan]
  calc
    WeakEquivalence restrict ↔ WeakEquivalence (sC ≫ restrict) :=
      (weakEquivalence_precomp_iff sC restrict).symm
    _ ↔ WeakEquivalence ((gap ≫ comparison) ≫ hglue.isoPullback.inv) := by rw [hGap]
    _ ↔ WeakEquivalence (gap ≫ comparison) := weakEquivalence_postcomp_iff _ _
    _ ↔ WeakEquivalence gap := weakEquivalence_postcomp_iff _ _

end
end RelativeNerve
end HigherToposTheory
