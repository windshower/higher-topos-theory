module

public import HigherToposTheory.Chapter6.SpacesDescent.OriginalArrowPointedComparison
public import HigherToposTheory.Chapter6.SpacesDescent.OriginalArrowPushout
import all HigherToposTheory.Chapter6.SpacesDescent.OriginalArrowKanCube
import all HigherToposTheory.Chapter6.SpacesDescent.OriginalArrowSquareFaces
import all HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import all HigherToposTheory.Chapter6.PullbackStableArrowClasses
import all HigherToposTheory.Chapter6.SquareShapeComparison
import HigherToposTheory.Chapter4.ClassifiedLeftFibrationLimits
import HigherToposTheory.Chapter4.PointedColimitGeometricConverse

/-!
# Pushouts of arrows in spaces

[HTT Lemma 6.1.3.14(2)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=568).
The proof from [Hub #3282](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3282#issuecomment-7902992897)
models the pointed family over the supplied cube. It compares both endpoint
pushouts with the same model apex and transfers the Cartesian tests on the
four faces.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HomotopicalAlgebra
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

local instance spacesArrowPushoutsKanModel : ModelCategory SSet.{u} := kanQuillenModelCategory

private abbrev I := (Δ[1] : SSet.{u+1})

/-- Comparison of the actual pointed pullbacks over the entire common shape. -/
abbrev PointedFamilyComparison {B : SSet.{u + 1}} (b c : B ⟶ spaces.{u}) :=
  LeftFibrationCovariantZigzag (Over.mk (pullback.snd pointedSpacesProjection b))
    (Over.mk (pullback.snd pointedSpacesProjection c))

private theorem PointedFamilyComparison.congr
    {B : SSet.{u+1}} {b c b' c' : B ⟶ spaces.{u}}
    (h : PointedFamilyComparison b c) (hb : b = b') (hc : c = c') :
    PointedFamilyComparison b' c' :=
  (congrArg₂ PointedFamilyComparison hb hc).mp h

theorem PointedFamilyComparison.isPushoutSquare_iff
    {b c : (Δ[1] : SSet.{u+1}) ⊗ Δ[1] ⟶ spaces.{u}} (h : PointedFamilyComparison b c) :
    IsPushoutSquare b ↔ IsPushoutSquare c := by
  let K := (Λ[2,0] : SSet.{u+1})
  let : FunctorToTypes.Small.{u} K := fun d ↦
    small_of_injective (f := fun v : K.obj d ↦ SSet.stdSimplex.objEquiv v.val)
      (fun _ _ e ↦ Subtype.ext (SSet.stdSimplex.objEquiv.injective e))
  let f := horn20RightConeIsoSquare.hom
  have hb := isColimitDiagram_iff_geometric_pointedBaseInclusion (f ≫ b)
  have hc := isColimitDiagram_iff_geometric_pointedBaseInclusion (f ≫ c)
  exact hb.trans (((pointedComparison_restrict h f).geometric_restriction_iff
    (simplicialRightConeDiagram.app K)).trans hc.symm)

theorem PointedFamilyComparison.isPullbackSquare_iff
    {b c : (Δ[1] : SSet.{u+1}) ⊗ Δ[1] ⟶ spaces.{u}} (h : PointedFamilyComparison b c) :
    IsPullbackSquare b ↔ IsPullbackSquare c := by
  let f := horn22LeftConeIsoSquare.hom
  have hb := isLimitDiagram_iff_classifiedSectionRestriction (f ≫ b)
    (pullback.snd pointedSpacesProjection (f ≫ b)) (Relation.EqvGen.refl _)
  have hc := isLimitDiagram_iff_classifiedSectionRestriction (f ≫ c)
    (pullback.snd pointedSpacesProjection (f ≫ b)) (pointedComparison_restrict h f)
  exact hb.trans hc.symm

/-- Read the original arrow coordinate last. -/
def originalArrowUncurry {B : SSet.{u+1}} (s : B ⟶ SpaceArrows.{u}) : B ⊗ Δ[1] ⟶ spaces.{u} :=
  (β_ B I).hom ≫ uncurry s

@[simp]
theorem horizontalArrowDiagram_originalArrowUncurry {B : SSet.{u+1}} (s : B ⟶ SpaceArrows.{u}) :
    horizontalArrowDiagram (originalArrowUncurry s) = s := by
  rw [horizontalArrowDiagram, originalArrowUncurry, SymmetricCategory.symmetry_assoc, curry_uncurry]

private theorem originalArrowUncurry_precomp {A B : SSet.{u+1}}
    (g : A ⟶ B) (s : B ⟶ SpaceArrows.{u}) :
    originalArrowUncurry (g ≫ s) = (g ▷ I) ≫ originalArrowUncurry s := by
  simp only [originalArrowUncurry, uncurry_natural_left, ← Category.assoc]
  congr 1

private theorem originalArrowUncurry_endpoint {B : SSet.{u+1}} (s : B ⟶ SpaceArrows.{u}) (i : Fin 2) :
    lift (𝟙 B) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ originalArrowUncurry s =
      s ≫ arrowEndpoint spaces.{u} i := by
  let pt : B ⟶ I := SSet.const (stdSimplex.obj₀Equiv.symm i)
  have h : lift (𝟙 B) pt ≫ (β_ B I).hom = lift pt (𝟙 B) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, braiding_hom_fst, lift_snd, lift_fst]
    · rw [Category.assoc, braiding_hom_snd, lift_fst, lift_snd]
  have he : evalAtVertex (stdSimplex.obj₀Equiv.symm i : I.{u} _⦋0⦌) spaces.{u} =
      arrowEndpoint spaces.{u} i := rfl
  rw [← he, comp_evalAtVertex]
  change lift (𝟙 B) pt ≫ (β_ B I).hom ≫ uncurry s = lift pt (𝟙 B) ≫ uncurry s
  rw [← Category.assoc, h]

theorem PointedFamilyComparison.isPushoutSquare_spaceArrows_iff
    {s t : SpaceArrowSquare.{u}} (h : PointedFamilyComparison (originalArrowUncurry s) (originalArrowUncurry t)) :
    IsPushoutSquare s ↔ IsPushoutSquare t := by
  have endpoint (i : Fin 2) :
      IsPushoutSquare (s ≫ arrowEndpoint spaces.{u} i) ↔
        IsPushoutSquare (t ≫ arrowEndpoint spaces.{u} i) := by
    have c := pointedComparison_restrict h (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)))
    exact (PointedFamilyComparison.congr c
      (originalArrowUncurry_endpoint s i) (originalArrowUncurry_endpoint t i)).isPushoutSquare_iff
  exact (HigherToposTheory.isPushoutSquare_spaceArrows_iff s).trans
    ((and_congr (endpoint 0) (endpoint 1)).trans (HigherToposTheory.isPushoutSquare_spaceArrows_iff t).symm)

theorem PointedFamilyComparison.cartesian_iff
    {s t : SpaceArrowSquare.{u}} (h : PointedFamilyComparison (originalArrowUncurry s) (originalArrowUncurry t))
    (e : (Δ[1] : SSet.{u+1}) ⟶ (Δ[1] : SSet.{u+1}) ⊗ Δ[1]) :
    OriginalArrowSquare.Cartesian (e ≫ s) ↔ OriginalArrowSquare.Cartesian (e ≫ t) := by
  have comparison := pointedComparison_restrict h (e ▷ I)
  have comparison' := PointedFamilyComparison.congr comparison
    (originalArrowUncurry_precomp e s).symm (originalArrowUncurry_precomp e t).symm
  have edge (a : I.{u} ⟶ SpaceArrows.{u}) :
      OriginalArrowSquare.Cartesian a ↔ IsPullbackSquare (originalArrowUncurry a) := by
    have test := isCartesianEdge_horizontalArrowDiagram_iff (originalArrowUncurry a)
    rw [horizontalArrowDiagram_originalArrowUncurry] at test
    exact test
  exact (edge (e ≫ s)).trans (comparison'.isPullbackSquare_iff.trans (edge (e ≫ t)).symm)

set_option backward.isDefEq.respectTransparency false in
theorem exists_originalArrowPointedPresentation (s : SpaceArrowSquare.{u}) :
    ∃ (F : ArrowCubeIndex.{u} ⥤ SSet.{u}) (hF : ∀ x, (F.obj x).KanComplex),
      PointedFamilyComparison (originalArrowUncurry s) (originalArrowUncurry (kanCubeNerve F hF)) := by
  let : IsIso kanCubeIndexChart.{u} := isIso_kanCubeIndexChart
  let e := asIso kanCubeIndexChart.{u}
  obtain ⟨F, hF, h⟩ := exists_strictKanDiagramPointedComparison (e.inv ≫ originalArrowUncurry s)
  refine ⟨F, hF, ?_⟩
  have h' := pointedComparison_restrict h e.hom
  apply PointedFamilyComparison.congr h' (Iso.hom_inv_id_assoc e _)
  change kanCubeIndexChart ≫ strictKanDiagramNerve F hF =
    (β_ (I.{u} ⊗ I.{u}) I.{u}).hom ≫ uncurry (horizontalArrowDiagram
      (kanCubeIndexChart ≫ strictKanDiagramNerve F hF))
  rw [uncurry_horizontalArrowDiagram]

private abbrev unitToPoint : (𝟙_ SSet.{u+1}) ⟶ (Δ[0] : SSet.{u+1}) :=
  stdSimplex.isTerminalObj₀.from _

private theorem originalArrowUncurry_vertex {B : SSet.{u+1}} (s : B ⟶ SpaceArrows.{u})
    (v : (Δ[0] : SSet.{u+1}) ⟶ B) :
    (λ_ I.{u}).inv ≫ ((unitToPoint ≫ v) ▷ I) ≫ originalArrowUncurry s =
      arrowVertexEquiv spaces.{u} (SSet.yonedaEquiv (v ≫ s)) := by
  rw [← originalArrowUncurry_precomp]
  have hp : unitToPoint.{u}.app (op ⦋0⦌) PUnit.unit = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u+1})) :=
    stdSimplex.obj₀Equiv.injective ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
  have he : (SSet.unitHomEquiv _).symm (SSet.yonedaEquiv (v ≫ s)) = (unitToPoint ≫ v) ≫ s := by
    apply (SSet.unitHomEquiv _).injective
    rw [Equiv.apply_symm_apply]
    change _ = (v ≫ s).app (op ⦋0⦌) (unitToPoint.app (op ⦋0⦌) PUnit.unit)
    rw [hp, ← SSet.yonedaEquiv_comp, Category.id_comp]
  change (λ_ I.{u}).inv ≫ (β_ (𝟙_ SSet) I.{u}).hom ≫ uncurry ((unitToPoint ≫ v) ≫ s) =
    uncurry' ((SSet.unitHomEquiv _).symm (SSet.yonedaEquiv (v ≫ s)))
  rw [he, uncurry', ← Category.assoc, leftUnitor_inv_braiding]

/-- The single comparison over the cube restricts at its literal apex to
the pointed family of the actual model structure map. -/
theorem PointedFamilyComparison.apex_arrow {s : SpaceArrowSquare.{u}}
    (F : ArrowCubeIndex.{u} ⥤ SSet.{u}) (hF : ∀ x, (F.obj x).KanComplex)
    (h : PointedFamilyComparison (originalArrowUncurry s) (originalArrowUncurry (kanCubeNerve F hF))) :
    let M := (kanCubeArrowDiagram F).obj squareTop
    letI : M.left.KanComplex := hF (squareTop, ULift.up 0)
    letI : M.right.KanComplex := hF (squareTop, ULift.up 1)
    PointedFamilyComparison
      (arrowVertexEquiv spaces.{u}
        (SSet.yonedaEquiv ((SSet.const (squareTensorVertex 1 1) : (Δ[0] : SSet.{u+1}) ⟶ _) ≫ s)))
      (kanArrowStructureEdge M.hom) := by
  let v : (Δ[0] : SSet.{u+1}) ⟶ (Δ[1] : SSet.{u+1}) ⊗ Δ[1] := SSet.const (squareTensorVertex 1 1)
  let f := (λ_ I.{u}).inv ≫ ((unitToPoint ≫ v) ▷ I)
  have hc := pointedComparison_restrict h f
  have he (b : SpaceArrowSquare.{u}) :
      f ≫ originalArrowUncurry b = arrowVertexEquiv spaces.{u} (SSet.yonedaEquiv (v ≫ b)) :=
    (Category.assoc _ _ _).trans (originalArrowUncurry_vertex b v)
  exact PointedFamilyComparison.congr hc (he s) ((he _).trans (kanCubeNerve_apex F hF))

/-- Present the whole supplied pushout by one model cube. The ordinary
pushout of its two relative-nerve arrows compares by weak equivalences to
both sides of the apex of that same cube. -/
theorem exists_originalArrowPushoutModel (s : SpaceArrowSquare.{u}) (hs : IsPushoutSquare s) :
    ∃ (F : ArrowCubeIndex.{u} ⥤ SSet.{u}) (hF : ∀ x, (F.obj x).KanComplex),
      PointedFamilyComparison (originalArrowUncurry s) (originalArrowUncurry (kanCubeNerve F hF)) ∧
        let c := kanSquareCocone (kanCubeArrowDiagram F ⋙ SSet.opFunctor.mapArrow)
        WeakEquivalence (relativeNerveArrowCocone c).left ∧
          WeakEquivalence (relativeNerveArrowCocone c).right := by
  obtain ⟨F, hF, h⟩ := exists_originalArrowPointedPresentation s
  exact ⟨F, hF, h, kanCubeNerve_pushoutApex_weakEquivalences F hF (h.isPushoutSquare_spaceArrows_iff.1 hs)⟩

/-- Each of the four original Cartesian tests agrees with the
homotopy-Cartesian condition on the corresponding face of the model. -/
theorem PointedFamilyComparison.cartesian_iff_model {s : SpaceArrowSquare.{u}}
    (F : ArrowCubeIndex.{u} ⥤ SSet.{u}) (hF : ∀ x, (F.obj x).KanComplex)
    (h : PointedFamilyComparison (originalArrowUncurry s) (originalArrowUncurry (kanCubeNerve F hF)))
    (v : Bool) (i : Fin 2) :
    OriginalArrowSquare.Cartesian (axisInclusion v i ≫ s) ↔
      IsKanHomotopyCartesian ((kanCubeArrowDiagram F ⋙ SSet.opFunctor.mapArrow).map
        ((squareAxis v i).map cubeIntervalArrow)) :=
  (h.cartesian_iff (axisInclusion v i)).trans
    (originalArrowCartesian_iff_kanCubeFace_model F hF (AreHomotopic.refl _) v i)

/-- HTT 6.1.3.14(2) for a supplied pushout in the original arrow
infinity-category. The strict model represents the entire pointed family
of the supplied cube, and each test is on the literal restriction. -/
theorem originalArrowPushout (s : SpaceArrowSquare.{u}) (hs : IsPushoutSquare s)
    (hNorth : OriginalArrowSquare.Cartesian (OriginalArrowSquare.horizontal 0 ≫ s))
    (hWest : OriginalArrowSquare.Cartesian (OriginalArrowSquare.vertical 0 ≫ s)) :
    OriginalArrowSquare.Cartesian (OriginalArrowSquare.horizontal 1 ≫ s) ∧
      OriginalArrowSquare.Cartesian (OriginalArrowSquare.vertical 1 ≫ s) := by
  obtain ⟨F, hF, h, hA, hB⟩ := exists_originalArrowPushoutModel s hs
  exact originalArrowPushout_of_kanCubeModel F hF hA hB (h.cartesian_iff_model F hF) hNorth hWest

end

end HigherToposTheory
