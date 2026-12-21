module

public import HigherToposTheory.Chapter6.SpacesDescent.OriginalArrowKanSpan
public import HigherToposTheory.Chapter4.StrictKanPullbacks
import all HigherToposTheory.Chapter4.PushoutPasting
import all HigherToposTheory.Chapter4.StrictKanPullbacks
import all HigherToposTheory.Chapter4.FilteredPointedRightCones
import all HigherToposTheory.Chapter4.StrictFilteredRightCones
import all HigherToposTheory.Chapter1.SimplicialCones
import HigherToposTheory.Chapter1.RealizedKanComparison

public section

open CategoryTheory Limits Opposite MonoidalCategory SSet HomotopicalAlgebra
open LeanFormalizations.Quasicategories HigherToposTheory.RelativeNerve
open scoped Simplicial SSet.modelCategoryQuillen CategoryTheory.Join CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

local instance originalArrowKanSquareKanModel : ModelCategory SSet.{u} := kanQuillenModelCategory
private abbrev Lift := SSet.uliftFunctor.{u + 1, u}

/-- The span of the strict commutative square, with its actual square as cocone. -/
@[expose] def squareSpanInclusion : SpanPoset.{u} ⥤ SquarePoset.{u} where
  obj p := ⟨p.down.1⟩
  map h := homOfLE (show (⟨_⟩ : SquarePoset.{u}) ≤ ⟨_⟩ from leOfHom h)

abbrev squareTop : SquarePoset.{u} := ⟨(1, 1)⟩

@[expose] def squareToTop (x : SquarePoset.{u}) : x ⟶ squareTop :=
  homOfLE ⟨Fin.le_last x.down.1, Fin.le_last x.down.2⟩

@[expose] def kanSquareCocone {D : Type*} [Category D] (H : SquarePoset.{u} ⥤ D) : Cocone (squareSpanInclusion ⋙ H) where
  pt := H.obj squareTop
  ι :=
    { app := fun x ↦ H.map (squareToTop (squareSpanInclusion.obj x))
      naturality := by
        intro _ _ f
        change H.map (squareSpanInclusion.map f) ≫ H.map (squareToTop _) = H.map (squareToTop _) ≫ 𝟙 _
        rw [Category.comp_id, ← H.map_comp]
        exact congrArg H.map (Subsingleton.elim _ _) }

private def spanConeInclusion : OrdinaryRightCone SpanPoset.{u} ⥤ SquarePoset.{u} :=
  Join.mkFunctor squareSpanInclusion ((Functor.const _).obj squareTop)
    { app := fun p ↦ squareToTop (squareSpanInclusion.obj p.1)
      naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }

private theorem spanConeInclusion_restrict :
    OrdinaryRightCone.incl SpanPoset.{u} ⋙ spanConeInclusion = squareSpanInclusion := rfl

private theorem spanConeInclusion_apex :
    spanConeInclusion.obj (OrdinaryRightCone.apex SpanPoset.{u}) = squareTop := rfl

private theorem spanConeInclusion_comp (H : SquarePoset.{u} ⥤ SSet.{u}) :
    spanConeInclusion ⋙ H = coconeExtendToRightCone (kanSquareCocone H) := by
  refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun x y f ↦ ?_)
  · cases x <;> rfl
  · cases x <;> cases y
    · erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
    · erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
    · cases f
    · change H.map (𝟙 squareTop) = 𝟙 (H.obj squareTop) ≫ 𝟙 _ ≫ 𝟙 _
      simp

private def liftSpanIso :
    Lift.obj (nerve SpanPoset.{u}) ≅ (Λ[2, 0] : SSet.{u + 1}) :=
  Lift.mapIso horn20IsoNerveSpan.symm ≪≫ uliftHornIso 2 0

private def squareCoconeChart :
    simplicialRightCone (Lift.obj (nerve SpanPoset.{u})) ⟶ Lift.obj (nerve SquarePoset.{u}) :=
  simplicialRightConeFunctor.map liftSpanIso.hom ≫ horn20RightConeIsoSquare.hom ≫
    squareIsoNerve.hom ≫ squareNerveLift

private def ordinaryConeChart :
    simplicialRightCone (Lift.obj (nerve SpanPoset.{u})) ⟶ Lift.obj (nerve SquarePoset.{u}) :=
  (uliftJoinStdIso.{u, u + 1} (nerve SpanPoset.{u}) ⦋0⦌).inv ≫
    Lift.map ((OrdinaryRightCone.nerveIso SpanPoset.{u}).inv ≫ nerveMap spanConeInclusion)

set_option backward.isDefEq.respectTransparency false in
private theorem squareCoconeChart_eq : squareCoconeChart.{u} = ordinaryConeChart := by
  have : IsSplitMono squareNerveLower.{u} := IsSplitMono.mk' ⟨_, squareNerveLower_lift⟩
  apply (cancel_mono squareNerveLower.{u}).1
  apply nerve_poset_join_hom_ext
  · intro x
    change (simplicialRightConeDiagram.app _ ≫ squareCoconeChart ≫ squareNerveLower).app _ x =
      (simplicialRightConeDiagram.app _ ≫ ordinaryConeChart ≫ squareNerveLower).app _ x
    have hi := (uliftJoinStdIso_inl.{u, u + 1} (nerve SpanPoset.{u}) ⦋0⦌)
    have hLeft : simplicialRightConeDiagram.app _ ≫ squareCoconeChart ≫ squareNerveLower =
        liftSpanIso.hom ≫ horn20IsoNerveSpan.hom ≫ nerveMap squareSpanInclusion := by
      rw [squareCoconeChart, Category.assoc, Category.assoc, Category.assoc,
        squareNerveLift_lower, Category.comp_id, ← Category.assoc (simplicialRightConeDiagram.app _),
        ← simplicialRightConeDiagram.naturality, Category.assoc]
      exact congrArg (liftSpanIso.hom ≫ ·) horn20RightConeIsoSquare_hom_inl
    have hRight : simplicialRightConeDiagram.app _ ≫ ordinaryConeChart ≫ squareNerveLower =
        Lift.map (nerveMap squareSpanInclusion) ≫ squareNerveLower := by
      have he : simplicialRightConeDiagram.app (Lift.obj (nerve SpanPoset.{u})) ≫
          (uliftJoinStdIso.{u, u + 1} (nerve SpanPoset.{u}) ⦋0⦌).inv =
          Lift.map (simplicialRightConeDiagram.app (nerve SpanPoset.{u})) := by
        rw [Iso.comp_inv_eq]
        exact hi.symm
      rw [ordinaryConeChart, ← Category.assoc (simplicialRightConeDiagram.app _),
        ← Category.assoc (simplicialRightConeDiagram.app _), he, Category.assoc,
        ← Lift.map_comp_assoc, OrdinaryRightCone.nerveIso_inv_base_assoc, nerveMap_comp',
        spanConeInclusion_restrict]
    rw [hLeft, hRight]
    obtain ⟨x⟩ := x
    obtain ⟨v, rfl⟩ := (nerveEquiv (C := SpanPoset.{u})).symm.surjective x
    obtain ⟨⟨⟨i, j⟩, hv⟩⟩ := v
    fin_cases i <;> fin_cases j
    · exact ComposableArrows.ext₀ rfl
    · exact ComposableArrows.ext₀ rfl
    · exact ComposableArrows.ext₀ rfl
    · exact (hv rfl).elim
  · intro y
    change (simplicialRightConePoint.app _ ≫ squareCoconeChart ≫ squareNerveLower).app _ y =
      (simplicialRightConePoint.app _ ≫ ordinaryConeChart ≫ squareNerveLower).app _ y
    have hLeft : simplicialRightConePoint.app _ ≫ squareCoconeChart ≫ squareNerveLower =
        SSet.const (nerveEquiv.symm squareTop) := by
      rw [squareCoconeChart, Category.assoc, Category.assoc, Category.assoc,
        squareNerveLift_lower, Category.comp_id, ← Category.assoc (simplicialRightConePoint.app _),
        ← simplicialRightConePoint.naturality]
      exact Category.id_comp _ |>.trans horn20RightConeIsoSquare_hom_inr
    have hRight : simplicialRightConePoint.app _ ≫ ordinaryConeChart ≫ squareNerveLower =
        (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
          Lift.map (SSet.const (nerveEquiv.symm squareTop) : (Δ[0] : SSet.{u}) ⟶ _) ≫
          squareNerveLower := by
      have hl : Lift.map (simplicialRightConePoint.app (nerve SpanPoset.{u})) ≫
          (uliftJoinStdIso.{u, u + 1} (nerve SpanPoset.{u}) ⦋0⦌).hom =
          (uliftStdIso.{u, u + 1} ⦋0⦌).hom ≫
            simplicialRightConePoint.app (Lift.obj (nerve SpanPoset.{u})) := by
        rw [uliftJoinStdIso, Iso.trans_hom, ← Category.assoc]
        refine (congrArg (· ≫ _) (uliftJoinIso_inr.{u, u + 1}
          (nerve SpanPoset.{u}) (Δ[0] : SSet.{u}))).trans ?_
        exact simplicialJoinInr_naturality (𝟙 _) (uliftStdIso ⦋0⦌).hom
      have he : simplicialRightConePoint.app (Lift.obj (nerve SpanPoset.{u})) ≫
          (uliftJoinStdIso.{u, u + 1} (nerve SpanPoset.{u}) ⦋0⦌).inv =
          (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
            Lift.map (simplicialRightConePoint.app (nerve SpanPoset.{u})) := by
        rw [Iso.comp_inv_eq, Category.assoc]
        exact ((Iso.inv_comp_eq _).2 hl).symm
      rw [ordinaryConeChart, ← Category.assoc (simplicialRightConePoint.app _),
        ← Category.assoc (simplicialRightConePoint.app _), he]
      simp only [Category.assoc, ← Lift.map_comp, OrdinaryRightCone.nerveIso_inv_apex_assoc]
      rfl
    rw [hLeft, hRight]
    obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
    fin_cases k
    exact ComposableArrows.ext₀ rfl

/-- The simplicial square as the lifted nerve of its ordinary indexing poset. -/
def kanSquareIndexChart :
    (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (SSet.uliftFunctor.{u + 1, u}).obj (nerve SquarePoset.{u}) :=
  squareIsoNerve.hom ≫ squareNerveLift

/-- Read a strict Kan diagram on the square poset in the original spaces. -/
@[expose] def kanSquareDiagramNerve (H : SquarePoset.{u} ⥤ SSet.{u})
    (hH : ∀ x, (H.obj x).KanComplex) : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ spaces.{u} :=
  kanSquareIndexChart ≫ strictKanDiagramNerve H hH

theorem kanSquareDiagramNerve_strictSquare
    {A B C D : SSet.{u}} [A.KanComplex] [B.KanComplex] [C.KanComplex] [D.KanComplex]
    (f : A ⟶ B) (g : A ⟶ C) (i : B ⟶ D) (j : C ⟶ D) (w : f ≫ i = g ≫ j) :
    kanSquareDiagramNerve (strictSquareDiagram f g i j w)
      (strictSquareDiagram_kanComplex f g i j w) = strictKanSquareNerve f g i j w :=
  (Category.assoc _ _ _).trans (strictKanSquareNerve_eq f g i j w).symm

theorem strictKanDiagramNerve_congr {C : Type u} [SmallCategory C]
    {F G : C ⥤ SSet.{u}} (hF : ∀ x, (F.obj x).KanComplex) (hG : ∀ x, (G.obj x).KanComplex)
    (h : F = G) : strictKanDiagramNerve F hF = strictKanDiagramNerve G hG := by
  subst G
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem isPushoutSquare_kanSquareDiagramNerve_iff_colimitCocone
    (H : SquarePoset.{u} ⥤ SSet.{u}) (hH : ∀ x, (H.obj x).KanComplex) :
    IsPushoutSquare (kanSquareDiagramNerve H hH) ↔
      IsColimitDiagram (strictKanCoconeNerve (kanSquareCocone H) (fun _ ↦ hH _) (hH squareTop)) := by
  rw [IsPushoutSquare, kanSquareDiagramNerve, kanSquareIndexChart]
  refine (isColimitDiagram_iff_of_iso liftSpanIso _).trans ?_
  simp only [Category.assoc]
  change IsColimitDiagram (simplicialRightConeFunctor.map liftSpanIso.hom ≫
    horn20RightConeIsoSquare.hom ≫ squareIsoNerve.hom ≫ squareNerveLift ≫ strictKanDiagramNerve H hH) ↔ _
  simp only [← Category.assoc]
  change IsColimitDiagram (squareCoconeChart ≫ strictKanDiagramNerve H hH) ↔ _
  rw [squareCoconeChart_eq]
  have h := strictKanDiagramNerve_restrict spanConeInclusion H hH
  simp only [ordinaryConeChart, Lift.map_comp, Category.assoc]
  have hh := strictKanDiagramNerve_congr (fun a ↦ hH (spanConeInclusion.obj a))
    (coconeExtendToRightCone_kanComplex _ (fun _ ↦ hH _) (hH squareTop))
    (spanConeInclusion_comp H)
  refine Iff.of_eq (congrArg (fun f : simplicialRightCone (Lift.obj (nerve SpanPoset.{u})) ⟶ spaces.{u} ↦
    IsColimitDiagram f) ?_)
  exact congrArg (fun f ↦ (uliftJoinStdIso (nerve SpanPoset) ⦋0⦌).inv ≫
    Lift.map (OrdinaryRightCone.nerveIso SpanPoset).inv ≫ f) (h.trans hh)


/-- The pointwise comparison map of a Kan square uses its given apex. -/
theorem isPushoutSquare_iff_weakEquivalence_relativeNerveCoconeMap
    (H : SquarePoset.{u} ⥤ SSet.{u}) (hH : ∀ x, (H.obj x).KanComplex) :
    IsPushoutSquare (kanSquareDiagramNerve H hH) ↔
      WeakEquivalence (relativeNerveCoconeMap (opFunctor.mapCocone (kanSquareCocone H)).ι) := by
  refine (isPushoutSquare_kanSquareDiagramNerve_iff_colimitCocone H hH).trans
    ((isColimitDiagram_strictKanCoconeNerve_iff_relativeNerveCoconeMap
      (kanSquareCocone H) (fun _ ↦ hH _) (hH squareTop)).trans ?_)
  exact (weakEquivalence_iff (relativeNerveCoconeMap (opFunctor.mapCocone (kanSquareCocone H)).ι)).symm

end
end HigherToposTheory
