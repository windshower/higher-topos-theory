module

public import HigherToposTheory.Chapter3.UniversalRightFibrationAmbient
import HigherToposTheory.Chapter1.CoherentPosetHom
import HigherToposTheory.Chapter1.OrdinalThickeningUniverseTransport
import all HigherToposTheory.Chapter3.AmbientMarkedEvaluation
import HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase
import HigherToposTheory.Chapter3.MarkedSliceAdjunctions

/-!
# Small universal Cartesian pullbacks

[HTT Remark 3.3.2.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=229)
states that pullbacks of the original universal Cartesian fibration along
small diagrams are small. The proof retains the marked label restriction.
A simplex over a standard simplex is tested by the marked straightening
adjunction, whose source has small forward Hom simplicial sets.
-/

public section

open CategoryTheory EnrichedCategory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory

universe u

noncomputable section

private theorem small_of_simplicialIso {X Y : SSet.{u + 1}} (e : X ≅ Y)
    (hY : FunctorToTypes.Small.{u} Y) : FunctorToTypes.Small.{u} X := by
  intro d
  let : Small.{u} (Y.obj d) := hY d
  exact small_of_injective (f := (e.app d).toEquiv) (e.app d).toEquiv.injective

private theorem small_of_liftedSimplicialSet (X : SSet.{u}) :
    FunctorToTypes.Small.{u} ((SSet.uliftFunctor.{u + 1, u}).obj X) :=
  fun d ↦ Small.mk' (Equiv.ulift : ULift.{u + 1} (X.obj d) ≃ X.obj d)

private theorem small_simplicialHom {X Y : SSet.{u + 1}}
    (hX : FunctorToTypes.Small.{u} X) (hY : FunctorToTypes.Small.{u} Y) :
    Small.{u} (X ⟶ Y) := by
  let (d : SimplexCategoryᵒᵖ) : Small.{u} (X.obj d) := hX d
  let (d : SimplexCategoryᵒᵖ) : Small.{u} (Y.obj d) := hY d
  apply small_of_injective (f := fun (f : X ⟶ Y) (d : SimplexCategoryᵒᵖ) (x : X.obj d) ↦
    f.app d x)
  intro f g h
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  exact congrFun (congrFun h d)

private theorem small_markedTransformation {A : SmallSimplicialCategory.{u + 1}}
    [Small.{u} A] {F G : MarkedSimplicialPresheafDiagram A}
    (hF : ∀ x, FunctorToTypes.Small.{u} (F.value x).obj)
    (hG : ∀ x, FunctorToTypes.Small.{u} (G.value x).obj) : Small.{u} (F ⟶ G) := by
  let (x : A) : Small.{u} (F.diagram.presheaf.value x ⟶ G.diagram.presheaf.value x) :=
    small_simplicialHom (hF x) (hG x)
  apply small_of_injective (f := fun (f : F ⟶ G) (x : A) ↦
    SimplicialPresheafDiagram.component f.hom x)
  intro f g h
  apply MarkedSimplicialPresheafDiagram.Hom.ext
  apply SimplicialPresheafDiagram.hom_ext
  intro x
  exact congrFun h x

private theorem small_standardRealizationHom (n : ℕ)
    (x y : coherentRealization.obj (Δ[n] : SSet.{u + 1})) :
    FunctorToTypes.Small.{u} (x ⟶[SSet.{u + 1}] y) := by
  let e := coherentRealizationStdSimplexIso.{u + 1}.app ⦋n⦌
  let : IsIso (e.hom.map x y) := EndpointChain.homMap_isIso e x y
  let i := (show SimplicialThickening (ULift.{u + 1} (Fin (n + 1))) from e.hom.obj x).as.down
  let j := (show SimplicialThickening (ULift.{u + 1} (Fin (n + 1))) from e.hom.obj y).as.down
  exact small_of_simplicialIso
    (asIso (e.hom.map x y) ≪≫ (SimplicialThickening.uliftOrdinalHomIso.{u, u + 1} n i j).symm)
    (small_of_liftedSimplicialSet _)

private theorem small_standardIdentityStraightening (n : ℕ)
    (x : coherentRealization.obj (Δ[n] : SSet.{u + 1})) :
    let T := (Δ[n] : SSet.{u + 1})
    let P := (MarkedSSet.flatOver T).obj (Over.mk (𝟙 T))
    FunctorToTypes.Small.{u}
      (((coherentMarkedStraighteningFunctor (𝟙 (coherentRealization.obj T))).obj P).value x).obj := by
  intro T P
  let A := coherentRealization.obj T
  let f := coherentRealization.map (simplicialJoinInl T (Δ[0] : SSet.{u + 1}))
  let g := coherentRealization.map (𝟙 T) ≫ 𝟙 A
  let : IsIso g := by dsimp [g]; rw [coherentRealization.map_id, Category.comp_id]; infer_instance
  let : IsIso (pushout.inl f g) := (IsPushout.of_hasPushout f g).isIso_inl_of_isIso
  let e := (asIso (pushout.inl f g)).symm ≪≫
    coherentRealization.mapIso (simplicialJoinStdIso n 0)
  let X := (coherentRelativeConeBase (𝟙 T) (𝟙 A)).obj x
  let Y := coherentRelativeConeApex (𝟙 T) (𝟙 A)
  change FunctorToTypes.Small.{u} (X ⟶[SSet.{u + 1}] Y)
  let eHom := @asIso _ _ _ _ (e.hom.map X Y) (EndpointChain.homMap_isIso e X Y)
  exact small_of_simplicialIso eHom
    (small_standardRealizationHom (n + 1) _ _)

private def forgetMarkedPullbackIso {T S : SSet.{u + 1}} (p : T ⟶ S)
    (M : MarkedSSetOver S) :
    (MarkedSSet.forgetOver T).obj ((Over.pullback (MarkedSSet.sharp.map p)).obj M) ≅
      (Over.pullback p).obj ((MarkedSSet.forgetOver S).obj M) := by
  let h := (IsPullback.of_hasPullback M.hom (MarkedSSet.sharp.map p)).map MarkedSSet.forget
  exact Over.isoMk h.isoPullback h.isoPullback_hom_snd

private theorem small_standardRealizationObjects (n : ℕ) :
    Small.{u} (coherentRealization.obj (Δ[n] : SSet.{u + 1})) := by
  let T := (Δ[n] : SSet.{u + 1})
  let h := small_of_simplicialIso (uliftStdIso.{u, u + 1} ⦋n⦌).symm
    (small_of_liftedSimplicialSet (Δ[n] : SSet.{u}))
  let : Small.{u} (T.obj (op ⦋0⦌)) := h _
  let e : coherentRealization.obj T ≃ T.obj (op ⦋0⦌) :=
    (coherentRealizationObjectsIso.app T).toEquiv
  exact small_of_injective (f := e) e.injective

private theorem small_standardProbeToUnstraightening
    {S : SSet.{u + 1}} {B : SmallSimplicialCategory.{u + 1}}
    (ψ : coherentRealization.obj S ⟶ B) (G : MarkedSimplicialPresheafDiagram B)
    (hG : ∀ x, FunctorToTypes.Small.{u} (G.value x).obj)
    {n : ℕ} (σ : (Δ[n] : SSet.{u + 1}) ⟶ S) :
    Small.{u} (Over.mk σ ⟶
      (MarkedSSet.forgetOver S).obj ((coherentMarkedUnstraighteningFunctor ψ).obj G)) := by
  let T := (Δ[n] : SSet.{u + 1})
  let A := coherentRealization.obj T
  let label := coherentRealization.map σ ≫ ψ
  let F := (MarkedSimplicialPresheafDiagram.restrict label).obj G
  let M := (coherentMarkedUnstraighteningFunctor ψ).obj G
  let U := (MarkedSSet.forgetOver S).obj M
  let Q := Over.mk (𝟙 T)
  let P := (MarkedSSet.flatOver T).obj Q
  let eQ : (Over.map σ).obj Q ≅ Over.mk σ := Over.isoMk (Iso.refl T) (by simp [Q])
  let ePB := (forgetMarkedPullbackIso σ M).symm ≪≫
    (MarkedSSet.forgetOver T).mapIso
      ((coherentMarkedUnstraighteningPullbackIso σ label (𝟙 A) ψ
        (Category.id_comp label).symm).app G)
  let e := (Iso.homCongr eQ.symm (Iso.refl U)).trans
    (((Over.mapPullbackAdj σ).homEquiv Q U).trans
      ((Iso.homCongr (Iso.refl Q) ePB).trans
        (((MarkedSSet.flatOverAdjunction T).homEquiv Q _).symm.trans
          (((coherentMarkedStraighteningAdjunction (𝟙 A)).homEquiv P F).symm))))
  let : Small.{u} A := small_standardRealizationObjects n
  let : Small.{u} ((coherentMarkedStraighteningFunctor (𝟙 A)).obj P ⟶ F) :=
    small_markedTransformation (small_standardIdentityStraightening n) (fun x ↦ by
      dsimp only [F]
      rw [MarkedSimplicialPresheafDiagram.restrict_value]
      exact hG (label.obj x))
  exact small_of_injective (f := e) e.injective

private theorem small_unstraightening
    {T : SSet.{u + 1}} {B : SmallSimplicialCategory.{u + 1}}
    (ψ : coherentRealization.obj T ⟶ B) (G : MarkedSimplicialPresheafDiagram B)
    (hT : FunctorToTypes.Small.{u} T)
    (hG : ∀ x, FunctorToTypes.Small.{u} (G.value x).obj) :
    FunctorToTypes.Small.{u}
      ((MarkedSSet.forgetOver T).obj ((coherentMarkedUnstraighteningFunctor ψ).obj G)).left := by
  intro d
  let U := (MarkedSSet.forgetOver T).obj ((coherentMarkedUnstraighteningFunctor ψ).obj G)
  let probe (s : T.obj d) : Over T := Over.mk (SSet.yonedaEquiv.symm s)
  let : Small.{u} (T.obj d) := hT d
  let (s : T.obj d) : Small.{u} (probe s ⟶ U) := by
    obtain ⟨⟨n⟩⟩ := d
    exact small_standardProbeToUnstraightening ψ G hG (SSet.yonedaEquiv.symm s)
  let attach (x : U.left.obj d) : Σ s : T.obj d, probe s ⟶ U :=
    ⟨U.hom.app d x, Over.homMk (SSet.yonedaEquiv.symm x) (by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm)⟩
  apply small_of_injective (f := attach)
  intro x y h
  let read : (Σ s : T.obj d, probe s ⟶ U) → U.left.obj d :=
    fun q ↦ SSet.yonedaEquiv q.2.left
  simpa [read, attach] using congrArg read h

/-- **HTT Remark 3.3.2.1.** Pulling back the original universal Cartesian
projection along any degreewise small base gives a degreewise small total. -/
theorem small_ambientUniversalPullback {T : SSet.{u + 1}}
    (b : T ⟶ ambientOppositeCatInfinity.{u}) (hT : FunctorToTypes.Small.{u} T) :
    FunctorToTypes.Small.{u} (pullback ambientUniversalProjection.{u}.hom b) := by
  let ψ := coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u}
  let label := coherentRealization.map b ≫ ψ
  let G := (MarkedSimplicialPresheafDiagram.restrict label).obj ambientMarkedEvaluation.{u}
  let e := (forgetMarkedPullbackIso b ambientMarkedUniversalProjection.{u}).symm ≪≫
    (MarkedSSet.forgetOver T).mapIso
      ((coherentMarkedUnstraighteningPullbackIso b label (𝟙 (coherentRealization.obj T)) ψ
        (Category.id_comp label).symm).app ambientMarkedEvaluation.{u})
  apply small_of_simplicialIso ((Over.forget T).mapIso e)
  apply small_unstraightening (𝟙 (coherentRealization.obj T)) G hT
  intro x
  dsimp only [G]
  rw [MarkedSimplicialPresheafDiagram.restrict_value]
  let A := (show SmallQuasicategory.{u}ᵒᵖ from label.obj x).unop
  change FunctorToTypes.Small.{u} ((SSet.uliftFunctor.{u + 1, u}).obj A.1)
  exact small_of_liftedSimplicialSet _

end

end HigherToposTheory
