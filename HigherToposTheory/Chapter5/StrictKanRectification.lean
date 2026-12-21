module

public import HigherToposTheory.Chapter3.RelativeNerveLeftAdjoint
public import HigherToposTheory.Chapter5.SpacesDiagramClassification
import HigherToposTheory.Chapter3.RelativeNerveQuillen
import all HigherToposTheory.Chapter4.StrictKanPullbacks
import all HigherToposTheory.Chapter5.SpacesDiagramClassification

/-!
# Diagrams of spaces on an ordinary category are strict up to equivalence

Let `C` be a small ordinary category. A functor `G : C ⥤ SSet` with Kan complexes as values gives a
diagram `strictKanDiagramNerve G : N(C) ⟶ spaces`. We show that every diagram `N(C) ⟶ spaces` is
equivalent to one of this form, as an object of the infinity-category of diagrams
(`exists_strictKanDiagramNerve_areHomotopic`).

[HTT Proposition 4.2.4.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=276) describes the
whole infinity-category of diagrams by strict diagrams, for a general simplicial model category and
a general shape. Here we only treat its objects, for spaces and an ordinary category `C`, and we do
not show that the strict diagram can be chosen projectively cofibrant.

## Construction

The pullback of pointed spaces along a diagram `F` is the universe lift of a small left fibration
`p : X ⟶ N(C)` (`exists_small_leftFibration_iso_pointedPullback`). The functor
`c ↦ X ×_{N(C)} N(C/c)` is strict, and its value at `c` is weakly equivalent to the fibre of `p`
over `c`. Its objectwise Kan replacement is the diagram we want, up to passing to opposite
simplicial sets, which is needed because the pullback of pointed spaces along
`strictKanDiagramNerve G` is modelled by the relative nerve of `c ↦ G(c)ᵒᵖ`. The adjunction of
[HTT Remark 3.2.5.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=214) gives a map from `X`
to this relative nerve which is an equivalence on fibres. So `F` and the strict diagram classify
the same left fibration, and they are equivalent by `areHomotopic_smallLeftFibrationDiagram`.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories HigherToposTheory.RelativeNerve
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

private abbrev L := SSet.uliftFunctor.{u + 1, u}
private abbrev O := SSet.opFunctor

private instance : O.{u}.IsEquivalence := opEquivalence.isEquivalence_functor

private instance : PreservesFiniteLimits L.{u} := by
  unfold L SSet.uliftFunctor SimplicialObject.whiskering
  infer_instance

section SmallTotal

variable {S : SSet.{u}}

/-- The pullback of pointed spaces along a diagram of small shape is the universe lift of a small
left fibration. -/
theorem exists_small_leftFibration_iso_pointedPullback
    (F : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ spaces.{u}) :
    ∃ (X : SSet.{u}) (p : X ⟶ S), leftFibrations p ∧
      Nonempty (Over.mk ((SSet.uliftFunctor.{u + 1, u}).map p) ≅
        Over.mk (pullback.snd pointedSpacesProjection F)) := by
  obtain ⟨Φ, hΦ, hF⟩ := exists_presheaf F
  let Q := (coherentUnstraighteningFunctor (𝟙 (Base S))).obj Φ
  let : ∀ x, (Φ.presheaf.value x).KanComplex := hΦ
  have hQ : rightFibrations Q.hom := (isRightFibration_iff_rightFibrations _).1
    (coherentUnstraighteningFunctor_isRightFibration (𝟙 _) Φ)
  let j := (opFunctorCompOpFunctorIso.app S).hom
  refine ⟨O.obj Q.left, O.map Q.hom ≫ j,
    leftFibrations.comp_mem _ _ ((rightFibrations_iff_op_leftFibrations _).1 hQ)
      (leftFibrations.of_isIso _), ⟨?_⟩⟩
  exact Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ L.map (O.map Q.hom) ≫ L.map j = L.map (O.map Q.hom ≫ j)
    rw [Category.id_comp, Functor.map_comp]) ≪≫ pointedPullbackIso F Φ hΦ hF

set_option backward.isDefEq.respectTransparency false in
/-- Equivalences on fibres are preserved by the universe lift. -/
private theorem liftFiberMap {P Q : Over S} (f : P ⟶ Q)
    (h : ∀ v : (Δ[0] : SSet.{u}) ⟶ S,
      simplicialGeometricWeakEquivalences ((Over.pullback v).map f).left)
    (v : (Δ[0] : SSet.{u + 1}) ⟶ L.obj S) :
    simplicialGeometricWeakEquivalences
      ((Over.pullback v).map ((Over.post (X := S) L).map f)).left := by
  let d : L.obj (Δ[0] : SSet.{u}) ≅ (Δ[0] : SSet.{u + 1}) := uliftStdIso.{u, u + 1} ⦋0⦌
  let v₀ : (Δ[0] : SSet.{u}) ⟶ S := fullyFaithfulSSetULift.{u, u + 1}.preimage (d.hom ≫ v)
  have hv : L.map v₀ = d.hom ≫ v := fullyFaithfulSSetULift.{u, u + 1}.map_preimage _
  have sq (R : Over S) : IsPullback (L.map (pullback.fst R.hom v₀))
      (L.map (pullback.snd R.hom v₀) ≫ d.hom) (L.map R.hom) v :=
    ((IsPullback.of_hasPullback R.hom v₀).map L).of_iso (Iso.refl _) (Iso.refl _) d (Iso.refl _)
      (Category.id_comp _).symm (Category.id_comp _).symm (Category.id_comp _).symm
      ((Category.comp_id _).trans hv)
  let m := ((Over.pullback v₀).map f).left
  let n := ((Over.pullback v).map ((Over.post (X := S) L).map f)).left
  have e : (sq P).isoPullback.hom ≫ n = L.map m ≫ (sq Q).isoPullback.hom := by
    apply pullback.hom_ext
    · have h₁ : n ≫ pullback.fst (L.map Q.hom) v = pullback.fst (L.map P.hom) v ≫ L.map f.left :=
        pullback.lift_fst _ _ _
      have h₂ : m ≫ pullback.fst Q.hom v₀ = pullback.fst P.hom v₀ ≫ f.left :=
        pullback.lift_fst _ _ _
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans ?_)
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ L.map f.left) (sq P).isoPullback_hom_fst).trans ?_)
      refine Eq.trans ?_ (congrArg (L.map m ≫ ·) (sq Q).isoPullback_hom_fst).symm
      exact (L.map_comp _ _).symm.trans ((congrArg L.map h₂.symm).trans (L.map_comp _ _))
    · have h₁ : n ≫ pullback.snd (L.map Q.hom) v = pullback.snd (L.map P.hom) v :=
        pullback.lift_snd _ _ _
      have h₂ : m ≫ pullback.snd Q.hom v₀ = pullback.snd P.hom v₀ := pullback.lift_snd _ _ _
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans ?_)
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine (sq P).isoPullback_hom_snd.trans (Eq.trans ?_
        (congrArg (L.map m ≫ ·) (sq Q).isoPullback_hom_snd).symm)
      refine Eq.trans ?_ (Category.assoc _ _ _)
      exact congrArg (· ≫ d.hom) ((congrArg L.map h₂.symm).trans (L.map_comp _ _))
  have hm : simplicialGeometricWeakEquivalences (L.map m) :=
    (simplicialGeometricWeakEquivalences_uliftFunctor_map_iff _).2 (h v₀)
  rw [← simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso (sq P).isoPullback.hom, e,
    simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso]
  exact hm

private theorem fibre_comp {B : SSet.{u}} {P Q R : Over B} (f : P ⟶ Q) (g : Q ⟶ R)
    (t : (Δ[0] : SSet.{u}) ⟶ B)
    (hf : simplicialGeometricWeakEquivalences ((Over.pullback t).map f).left)
    (hg : simplicialGeometricWeakEquivalences ((Over.pullback t).map g).left) :
    simplicialGeometricWeakEquivalences ((Over.pullback t).map (f ≫ g)).left := by
  rw [Functor.map_comp, Over.comp_left]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ hf hg

end SmallTotal

section Rectification

variable {C : Type u} [SmallCategory C]

/-- The strict diagram of a simplicial set `p : X ⟶ N(C)` over the nerve of `C`. Its value at `c` is
the opposite of the Kan replacement of `X ×_{N(C)} N(C/c)`. -/
def strictKanRectification {X : SSet.{u}} (p : X ⟶ nerve C) : C ⥤ SSet.{u} :=
  leftAdjointFunctor.obj (Over.mk p) ⋙ kanReplacementFunctor ⋙ SSet.opFunctor

private theorem kanComplex_kanReplacement (Z : SSet.{u}) :
    (kanReplacementFunctor.obj Z).KanComplex := by
  let Y := cgGeometricRealization.obj Z
  let e := cgSingularIso.app Y
  have he : HomotopicalAlgebra.Fibration e.hom :=
    (HomotopicalAlgebra.fibration_iff _).2 ((HomotopicalAlgebra.fibrations SSet.{u}).of_isIso _)
  exact @HomotopicalAlgebra.isFibrant_of_fibration _ _ _ _ _ _ _ e.hom he
    (singularSet_kanComplex (cgForgetToTop.obj Y))

/-- The values of the strict diagram are Kan complexes. -/
theorem strictKanRectification_kanComplex {X : SSet.{u}} (p : X ⟶ nerve C) (c : C) :
    ((strictKanRectification p).obj c).KanComplex := by
  let : (kanReplacementFunctor.obj
    ((leftAdjointFunctor.obj (Over.mk p)).obj c)).KanComplex := kanComplex_kanReplacement _
  exact inferInstanceAs (SSet.op _).KanComplex

/-- The comparison of the relative nerve with the pullback of pointed spaces is an equivalence on
fibres. -/
private theorem comparison_fibre (G : C ⥤ SSet.{u}) (hG : ∀ c, (G.obj c).KanComplex)
    (v : (Δ[0] : SSet.{u + 1}) ⟶ L.obj (nerve C)) :
    simplicialGeometricWeakEquivalences
      ((Over.pullback v).map (strictKanDiagramComparison G hG)).left := by
  have hGop : ∀ a, ((G ⋙ SSet.opFunctor).obj a).KanComplex := fun a ↦ by
    let : (G.obj a).KanComplex := hG a
    exact inferInstanceAs (G.obj a).op.KanComplex
  have hw := geometric_liftOpposite_vertexFiberMap
    (relativeNerveToCoherentUnstraightening (G ⋙ SSet.opFunctor))
    (relativeNerveToCoherentUnstraightening_pointwise _ hGop) (oppositeBase C) v
  rw [strictKanDiagramComparison, Functor.map_comp, Functor.map_comp, Over.comp_left,
    Over.comp_left, simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso,
    simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso]
  exact hw

/-- The unit of the Kan replacement, into the objectwise opposite of the rectification. -/
private def rectificationUnit {X : SSet.{u}} (p : X ⟶ nerve C) :
    leftAdjointFunctor.obj (Over.mk p) ⟶ strictKanRectification p ⋙ SSet.opFunctor :=
  Functor.whiskerLeft (leftAdjointFunctor.obj (Over.mk p))
    (cgGeometricRealizationAdjunction.unit ≫
      Functor.whiskerLeft kanReplacementFunctor opFunctorCompOpFunctorIso.inv)

/-- The strict diagram of a left fibration `p` is equivalent to its classifying diagram. -/
theorem areHomotopic_strictKanDiagramNerve_strictKanRectification {X : SSet.{u}}
    (p : X ⟶ nerve C) (hp : leftFibrations p) :
    AreHomotopic (strictKanDiagramNerve (strictKanRectification p)
      (strictKanRectification_kanComplex p)) (smallLeftFibrationDiagram p) := by
  let G := strictKanRectification p
  have hG : ∀ c, (G.obj c).KanComplex := strictKanRectification_kanComplex p
  have hGop : ∀ c, ((G ⋙ SSet.opFunctor).obj c).KanComplex := fun c ↦ by
    let : (G.obj c).KanComplex := hG c
    exact inferInstanceAs (G.obj c).op.KanComplex
  let f : Over.mk p ⟶ relativeNerveFunctor.obj (G ⋙ SSet.opFunctor) :=
    (RelativeNerve.adjunction.homEquiv _ _) (rectificationUnit p)
  have hf : covariantHEquivalences (nerve C) f :=
    (covariantHEquivalences_iff_geometric_mate hGop f).2 fun c ↦ by
      rw [Equiv.symm_apply_apply]
      exact simplicialGeometricWeakEquivalences.comp_mem _ _
        (cgGeometricRealization_unit_weakEquivalence _)
        (MorphismProperty.of_isIso _ (opFunctorCompOpFunctorIso.inv.app _))
  have hr : leftFibrations (relativeNerveFunctor.obj (G ⋙ SSet.opFunctor)).hom :=
    leftFibrations_relativeNerveProjection _ hGop
  let v : Over.mk (L.map p) ⟶
      Over.mk (pullback.snd pointedSpacesProjection (strictKanDiagramNerve G hG)) :=
    (Over.post (X := nerve C) L).map f ≫ strictKanDiagramComparison G hG
  refine areHomotopic_smallLeftFibrationDiagram p hp _ v fun t ↦ ?_
  exact fibre_comp _ _ t
    (liftFiberMap f ((covariantHEquivalences_iff_geometric_vertexFibres f hp hr).1 hf) t)
    (comparison_fibre G hG t)

/-- **Diagrams of spaces on an ordinary category are strict up to equivalence.** Every diagram
`N(C) ⟶ spaces` is equivalent, as an object of the infinity-category of diagrams, to the diagram of
a functor from `C` to simplicial sets whose values are Kan complexes. -/
theorem exists_strictKanDiagramNerve_areHomotopic
    (F : (SSet.uliftFunctor.{u + 1, u}).obj (nerve C) ⟶ spaces.{u}) :
    ∃ (G : C ⥤ SSet.{u}) (hG : ∀ c, (G.obj c).KanComplex),
      AreHomotopic F (strictKanDiagramNerve G hG) := by
  obtain ⟨X, p, hp, ⟨e⟩⟩ := exists_small_leftFibration_iso_pointedPullback F
  refine ⟨strictKanRectification p, strictKanRectification_kanComplex p, ?_⟩
  exact (areHomotopic_smallLeftFibrationDiagram p hp F e.hom fun t ↦
    MorphismProperty.of_isIso _ _).trans
      (areHomotopic_strictKanDiagramNerve_strictKanRectification p hp).symm

end Rectification

end

end HigherToposTheory
