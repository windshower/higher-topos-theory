module

public import HigherToposTheory.Chapter6.SpacesDescent.OriginalArrowKanLimit
public import HigherToposTheory.Chapter4.StrictKanPullbacks
public import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
public import HigherToposTheory.Chapter6.UniversalColimits
import all HigherToposTheory.Chapter4.StrictKanPullbacks
import all HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import all HigherToposTheory.Chapter4.NativeClassifiedLeftFibrationLimits
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter1.RealizedKanComparison

public section

open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed SSet HomotopicalAlgebra
open LeanFormalizations.Quasicategories HigherToposTheory.RelativeNerve
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

local instance originalArrowModelEdgeKanModel : ModelCategory SSet.{u} := kanQuillenModelCategory

set_option backward.isDefEq.respectTransparency false in
/-- For the strict chart on the four Kan corners, a coherent pullback square
is equivalent to the model gap being a weak equivalence. -/
theorem isPullbackSquare_strictKanSquareNerve_iff_isKanHomotopyCartesian
    {P Q : Arrow SSet.{u}}
    [P.left.KanComplex] [P.right.KanComplex] [Q.left.KanComplex] [Q.right.KanComplex]
    (a : P ⟶ Q) :
    IsPullbackSquare (strictKanSquareNerve a.left P.hom Q.hom a.right (Arrow.w a)) ↔
      IsKanHomotopyCartesian a := by
  let H := strictSquareDiagram a.left P.hom Q.hom a.right (Arrow.w a)
  have hH : ∀ x, (H.obj x).KanComplex :=
    strictSquareDiagram_kanComplex a.left P.hom Q.hom a.right (Arrow.w a)
  let f₁ : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 0)⟩ := homOfLE (ULift.up_le.2 (by decide))
  let f₂ : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(0, 1)⟩ := homOfLE (ULift.up_le.2 (by decide))
  let g₁ : (⟨(1, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩ := homOfLE (ULift.up_le.2 (by decide))
  let g₂ : (⟨(0, 1)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩ := homOfLE (ULift.up_le.2 (by decide))
  have hf₁ : H.map f₁ = a.left := strictSquareDiagram_map₁ _ _ _ _ _ _
  have hf₂ : H.map f₂ = P.hom := strictSquareDiagram_map₂ _ _ _ _ _ _
  have hg₁ : H.map g₁ = Q.hom := strictSquareDiagram_map₃ _ _ _ _ _ _
  have hg₂ : H.map g₂ = a.right := strictSquareDiagram_map₄ _ _ _ _ _ _
  rw [IsPullbackSquare, strictKanSquareNerve, Iso.hom_inv_id_assoc]
  change IsLimitDiagram (liftedSquareConeChart ≫ strictKanDiagramNerve H hH) ↔ _
  rw [isLimitDiagram_iff_pointedSectionRestriction,
    sectionRestriction_iff_comp leftFibrations_pointedSpacesProjection]
  change HasSimplicialHomotopyInverse (sectionSpaceRestriction _
      (Over.mk (pullback.snd pointedSpacesProjection (strictKanDiagramNerve H hH))).hom _) ↔ _
  rw [← (strictKanDiagram_relativeNerve_classifies H hH).sectionRestriction_iff]
  change HasSimplicialHomotopyInverse (sectionSpaceRestriction _
      ((SSet.uliftFunctor.{u + 1, u}).map (relativeNerveProjection (H ⋙ SSet.opFunctor)))
      (liftedHornConeIso.inv ≫ (SSet.uliftFunctor.{u + 1, u}).map _)) ↔ _
  have hHop : ∀ x, ((H ⋙ SSet.opFunctor).obj x).KanComplex := fun x ↦ by
    let : (H.obj x).KanComplex := hH x
    exact inferInstanceAs (H.obj x).op.KanComplex
  rw [hasSimplicialHomotopyInverse_uliftSectionRestriction_iff _
    (leftFibrations_relativeNerveProjection _ hHop) _ _ _ _ liftedHornConeIso_inclusion]
  let R := MorphismProperty.factorizationData (trivialCofibrations SSet.{u})
    (fibrations SSet.{u}) Q.hom
  let O := SSet.opFunctor.{u}
  change HasSimplicialHomotopyInverse (sectionSpaceRestriction _
      (relativeNerveProjection (H ⋙ O)) _) ↔ _
  let : Fibration R.p := (fibration_iff _).2 R.hp
  let : WeakEquivalence R.i := (weakEquivalence_iff _).2 R.hi.2
  let : Fibration (O.map R.p) := (fibration_iff _).2 (fibrations_opFunctor_map R.hp)
  let : WeakEquivalence (O.map R.i) := (weakEquivalence_iff _).2
    ((simplicialGeometricWeakEquivalences_opFunctor_map_iff R.i).2 R.hi.2)
  let : PreservesLimits O := SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits
  let : Mono R.i := (SSet.modelCategoryQuillen.cofibration_iff _).1 ((cofibration_iff _).2 R.hi.1)
  let : Cofibration (O.map R.i) := (SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance
  have hw : O.map R.i ≫ O.map R.p = (H ⋙ O).map g₁ := by
    change O.map R.i ≫ O.map R.p = O.map (H.map g₁)
    rw [← O.map_comp, R.fac, hg₁]
  let B := (IsPullback.of_hasPullback R.p a.right).map O
  let e₀ := pullback.congrHom (f₁ := O.map R.p) rfl (congrArg O.map hg₂.symm)
  have he₀₁ : e₀.hom ≫ pullback.fst _ _ = pullback.fst _ _ := by
    change (pullback.congrHom _ _).hom ≫ pullback.fst _ _ = _
    rw [pullback.congrHom_hom]
    simp
  have he₀₂ : e₀.hom ≫ pullback.snd _ _ = pullback.snd _ _ := by
    change (pullback.congrHom _ _).hom ≫ pullback.snd _ _ = _
    rw [pullback.congrHom_hom]
    simp
  let e := B.isoPullback ≪≫ e₀
  let gap := arrowGap a R.i R.fac
  let gapOp : (H ⋙ O).obj ⟨(0, 0)⟩ ⟶ pullback (O.map R.p) ((H ⋙ O).map g₂) :=
    O.map gap ≫ e.hom
  have hg₁' : gapOp ≫ pullback.fst _ _ = (H ⋙ O).map f₁ ≫ O.map R.i := calc
    _ = O.map gap ≫ B.isoPullback.hom ≫ e₀.hom ≫
        pullback.fst (O.map R.p) (O.map (H.map g₂)) := by
      exact (Category.assoc _ _ _).trans (congrArg (O.map gap ≫ ·) (Category.assoc _ _ _))
    _ = O.map gap ≫ B.isoPullback.hom ≫ pullback.fst (O.map R.p) (O.map a.right) :=
      congrArg (fun k ↦ O.map gap ≫ B.isoPullback.hom ≫ k) he₀₁
    _ = O.map (gap ≫ pullback.fst R.p a.right) :=
      (congrArg (O.map gap ≫ ·) B.isoPullback_hom_fst).trans (O.map_comp _ _).symm
    _ = _ := (congrArg O.map (arrowGap_fst a R.i R.fac)).trans
      ((congrArg O.map (congrArg (· ≫ R.i) hf₁.symm)).trans (O.map_comp _ _))
  have hg₂' : gapOp ≫ pullback.snd _ _ = (H ⋙ O).map f₂ := calc
    _ = O.map gap ≫ B.isoPullback.hom ≫ e₀.hom ≫
        pullback.snd (O.map R.p) (O.map (H.map g₂)) := by
      exact (Category.assoc _ _ _).trans (congrArg (O.map gap ≫ ·) (Category.assoc _ _ _))
    _ = O.map gap ≫ B.isoPullback.hom ≫ pullback.snd (O.map R.p) (O.map a.right) :=
      congrArg (fun k ↦ O.map gap ≫ B.isoPullback.hom ≫ k) he₀₂
    _ = O.map (gap ≫ pullback.snd R.p a.right) :=
      (congrArg (O.map gap ≫ ·) B.isoPullback_hom_snd).trans (O.map_comp _ _).symm
    _ = _ := congrArg O.map ((arrowGap_snd a R.i R.fac).trans hf₂.symm)
  rw [hasSimplicialHomotopyInverse_relativeNerve_squareConeRestriction_iff
    _ hHop f₁ f₂ g₁ g₂ _ _ hw gapOp hg₁' hg₂', isKanHomotopyCartesian_iff_gap a R.i R.fac]
  change WeakEquivalence (O.map gap ≫ e.hom) ↔ WeakEquivalence gap
  rw [weakEquivalence_postcomp_iff, weakEquivalence_iff, weakEquivalence_iff]
  exact simplicialGeometricWeakEquivalences_opFunctor_map_iff gap

/-- Tests any supplied edge equivalent to the whole strict Kan square. The
chosen model square may require a fibrational replacement of its target map. -/
theorem originalArrowCartesian_iff_isKanHomotopyCartesian
    {P Q : Arrow SSet.{u}}
    [P.left.KanComplex] [P.right.KanComplex] [Q.left.KanComplex] [Q.right.KanComplex]
    (a : P ⟶ Q)
    (edge : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u})
    (he : AreHomotopic ((β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom ≫ uncurry edge)
      (strictKanSquareNerve a.left P.hom Q.hom a.right (Arrow.w a))) :
    IsCartesianEdge (arrowEndpoint spaces.{u} 1) edge ↔ IsKanHomotopyCartesian a := by
  let s := (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom ≫ uncurry edge
  have hs : horizontalArrowDiagram s = edge := by
    rw [horizontalArrowDiagram, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp,
      curry_uncurry]
  calc
    _ ↔ IsPullbackSquare s := hs ▸ isCartesianEdge_horizontalArrowDiagram_iff s
    _ ↔ IsPullbackSquare (strictKanSquareNerve a.left P.hom Q.hom a.right (Arrow.w a)) :=
      isLimitDiagram_iff_of_areHomotopic (he.comp_left horn22LeftConeIsoSquare.hom)
    _ ↔ _ := isPullbackSquare_strictKanSquareNerve_iff_isKanHomotopyCartesian a

end
end HigherToposTheory
