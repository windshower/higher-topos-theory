module

public import HigherToposTheory.Chapter3.CatInfinity
public import HigherToposTheory.Chapter5.EdgeFunctorAdjoints
public import HigherToposTheory.Chapter6.UniversalColimitsClassification
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter2.PosetNerveFibers
import HigherToposTheory.Chapter3.CartesianCategoricalFibrationsArbitraryBase
import HigherToposTheory.Chapter3.CartesianEquivalenceBaseIso
import HigherToposTheory.Chapter3.CartesianFibrationEquivalenceCriteria
import HigherToposTheory.Chapter3.CartesianStrongInverse
import HigherToposTheory.Chapter3.CocartesianSliceExponentials
import HigherToposTheory.Chapter3.MarkedCartesianFibrations
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.AssociatedFunctorClassification
import HigherToposTheory.Chapter5.CartesianIntervalCorrespondence
import HigherToposTheory.Chapter5.IntervalCorrespondenceOpposite
import HigherToposTheory.Chapter5.RightAdjointUniqueness
import HigherToposTheory.Chapter6.RightFibrationLocalizations
import all HigherToposTheory.Chapter6.UniversalCartesianTransport
import LeanFormalizations.Quasicategories.CategoricalEquivalenceCoproducts
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import LeanFormalizations.Quasicategories.CocartesianComposition
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import Mathlib.CategoryTheory.Limits.Preserves.Ulift

/-!
# Dual Cartesian and coCartesian classifications of a biCartesian fibration

Formalization of [HTT Warning 3.3.2.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=229)
(April 9, 2017, printed p. 211, PDF p. 229) together with the dual classification predicates of
Definition 3.3.2.2:

When a map of simplicial sets `p : X ⟶ S` is both a Cartesian fibration and a coCartesian fibration
(a *biCartesian fibration*), the classification terminology of HTT Definition 3.3.2.2 applies in
two distinct ways:

1. Viewed as a Cartesian fibration, `p` is classified by a contravariant functor
   `χCart : S↑ ⟶ catInfinity.op`, sending each edge `e : Δ¹ ⟶ S` to the Cartesian pullback
   functor `e^* : X_{e(1)} ⟶ X_{e(0)}`.
2. Viewed as a coCartesian fibration, `p` is classified by a covariant functor
   `χCocart : S↑ ⟶ catInfinity` (literally, `χCocart.op` classifies the Cartesian fibration
   `p.op : X.op ⟶ S.op`), sending each edge `e : Δ¹ ⟶ S` to the opposite of the coCartesian
   pushforward functor `e_! : X_{e(0)} ⟶ X_{e(1)}`.
3. For every edge `e : Δ¹ ⟶ S`, the restriction `X ×_S Δ¹ ⟶ Δ¹` is biCartesian and presents an
   adjunction `e_! ⊣ e^*` (HTT Definition 5.2.2.1 / Corollary 5.2.2.5) rather than an equivalence;
   in general neither `e_!` nor `e^*` is a categorical equivalence, so the two classifications are
   genuinely distinct.

## Main results

* `IsBicartesianFibration`, `ClassifiesAsCartesian`, `ClassifiesAsCocartesian`:
  biCartesian fibrations and the literal Cartesian and coCartesian classification predicates of
  HTT Definition 3.3.2.2.
* `IsBicartesianFibration.exists_adjoint_edge_transitions`,
  `IsBicartesianFibration.isQuasicategoryLeftAdjoint_of_associated`:
  over an arbitrary simplicial base `S`, every edge `e : Δ¹ ⟶ S` of a biCartesian fibration
  determines a coCartesian pushforward `e_!` and Cartesian pullback `e^*` with `e_! ⊣ e^*`.
* `exists_classifiesAsCartesian_of_interval`, `exists_classifiesAsCocartesian_of_interval`,
  `exists_dualClassifications_of_interval`:
  every Cartesian, coCartesian, or biCartesian fibration over `Δ¹` unconditionally admits its
  literal classifying functor(s) into `catInfinity.op` and `catInfinity`.
* `ClassifiesAsCartesian.categoricalEquivalences_edgeFunctor_iff`,
  `ClassifiesAsCocartesian.categoricalEquivalences_edgeFunctor_iff`,
  `dualClassifications_edge_equivalences_tfae`:
  over an arbitrary simplicial base `S`, given classifying functors `χCart : S↑ ⟶ catInfinity.op`
  and `χCocart : S↑ ⟶ catInfinity` of a biCartesian fibration `p : X ⟶ S`, their edge functors
  match `e^*` and `(e_!).op` up to homotopy across fiber categorical equivalences, and all four
  maps are simultaneously categorical equivalences or non-equivalences.
* `asymmetricProjection` (`stdSimplex.σ 1 : Δ[2] ⟶ Δ[1]`):
  explicit universe-polymorphic biCartesian fibration over `Δ¹` whose fibers are `Δ⁰` and `Δ¹`,
  exhibiting both literal classifying functors `χCart : (Δ¹)↑ ⟶ catInfinity.op` and
  `χCocart : (Δ¹)↑ ⟶ catInfinity`, with `e_! ⊣ e^*` and neither transition functor (nor either
  classifying edge functor) a categorical equivalence.
* `trivialProjection` (`snd C Δ[1] : C ⊗ Δ[1] ⟶ Δ[1]`):
  positive boundary contrast for any quasicategory `C`, where both literal classifying functors
  exist and `e_!`, `e^*` are mutually inverse equivalences.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.BicartesianDualClassification

noncomputable section

private instance : PreservesLimitsOfShape WalkingCospan SSet.uliftFunctor.{u + 1, u} := by
  unfold SSet.uliftFunctor
  infer_instance

private theorem isCartesianEdge_comp_iso {X S T : SSet.{u}} (e : S ≅ T) (p : X ⟶ S)
    (a : (Δ[1] : SSet.{u}) ⟶ X) (ha : IsCartesianEdge p a) :
    IsCartesianEdge (p ≫ e.hom) a := by
  have hPb : IsPullback (𝟙 X) (p ≫ e.hom) p e.inv :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩
  exact isCartesianEdge_of_isPullback hPb a (by rwa [Category.comp_id])

private theorem uliftStdIso_inv_natural {d e : SimplexCategory} (f : d ⟶ e) :
    stdSimplex.map f ≫ (uliftStdIso.{u, u + 1} e).inv =
      (uliftStdIso.{u, u + 1} d).inv ≫ (SSet.uliftFunctor.{u + 1, u}).map (stdSimplex.map f) := rfl

private theorem uliftTensor_app {X Y : SSet.{u}} (d : SimplexCategoryᵒᵖ)
    (a : ((SSet.uliftFunctor.{u + 1, u}).obj X).obj d)
    (b : ((SSet.uliftFunctor.{u + 1, u}).obj Y).obj d) :
    (Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 1, u} X Y).app d ⟨a, b⟩ = ⟨⟨a.down, b.down⟩⟩ := by
  apply ULift.ext
  apply Prod.ext
  · exact congrArg ULift.down
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (Functor.Monoidal.μ_fst SSet.uliftFunctor.{u + 1, u} X Y) d) ⟨a, b⟩)
  · exact congrArg ULift.down
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (Functor.Monoidal.μ_snd SSet.uliftFunctor.{u + 1, u} X Y) d) ⟨a, b⟩)

private theorem ulift_edgeEndpointPoint {S : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ S) (i : Fin 2) :
    (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
        (SSet.uliftFunctor.{u + 1, u}).map (edgeEndpointPoint e i) =
      edgeEndpointPoint ((uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫
        (SSet.uliftFunctor.{u + 1, u}).map e) i := by
  fin_cases i
  · change (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
        (SSet.uliftFunctor.{u + 1, u}).map (edgeEndpointPoint e 0) =
      edgeEndpointPoint ((uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫
        (SSet.uliftFunctor.{u + 1, u}).map e) 0
    rw [edgeEndpointPoint_zero, edgeEndpointPoint_zero, Functor.map_comp, ← Category.assoc]
    exact (congrArg (· ≫ _) (uliftStdIso_inv_natural.{u} (SimplexCategory.δ (1 : Fin 2))).symm).trans
      (Category.assoc _ _ _)
  · change (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
        (SSet.uliftFunctor.{u + 1, u}).map (edgeEndpointPoint e 1) =
      edgeEndpointPoint ((uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫
        (SSet.uliftFunctor.{u + 1, u}).map e) 1
    rw [edgeEndpointPoint_one, edgeEndpointPoint_one, Functor.map_comp, ← Category.assoc]
    exact (congrArg (· ≫ _) (uliftStdIso_inv_natural.{u} (SimplexCategory.δ (0 : Fin 2))).symm).trans
      (Category.assoc _ _ _)

private def uliftFiberIso {E S : SSet.{u}} (p : E ⟶ S) (s : (Δ[0] : SSet.{u}) ⟶ S) :
    (SSet.uliftFunctor.{u + 1, u}).obj (pullback p s) ≅
      pullback ((SSet.uliftFunctor.{u + 1, u}).map p)
        ((uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫ (SSet.uliftFunctor.{u + 1, u}).map s) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let pb : IsPullback (L.map (pullback.fst p s))
      (L.map (pullback.snd p s) ≫ (uliftStdIso.{u, u + 1} ⦋0⦌).hom)
      (L.map p) ((uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫ L.map s) :=
    ((IsPullback.of_hasPullback p s).map L).of_iso
      (Iso.refl _) (Iso.refl _) (uliftStdIso.{u, u + 1} ⦋0⦌) (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp)
  exact pb.isoPullback

private theorem uliftFiberIso_hom_fst {E S : SSet.{u}} (p : E ⟶ S) (s : (Δ[0] : SSet.{u}) ⟶ S) :
    (uliftFiberIso p s).hom ≫
        pullback.fst ((SSet.uliftFunctor.{u + 1, u}).map p)
          ((uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫ (SSet.uliftFunctor.{u + 1, u}).map s) =
      (SSet.uliftFunctor.{u + 1, u}).map (pullback.fst p s) := by
  unfold uliftFiberIso
  exact IsPullback.isoPullback_hom_fst _

private def uliftEdgePullbackIso {E S : SSet.{u}} (p : E ⟶ S) (e : (Δ[1] : SSet.{u}) ⟶ S) :
    (SSet.uliftFunctor.{u + 1, u}).obj (pullback p e) ≅
      pullback ((SSet.uliftFunctor.{u + 1, u}).map p)
        ((uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ (SSet.uliftFunctor.{u + 1, u}).map e) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let pb : IsPullback (L.map (pullback.fst p e))
      (L.map (pullback.snd p e) ≫ (uliftStdIso.{u, u + 1} ⦋1⦌).hom)
      (L.map p) ((uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ L.map e) :=
    ((IsPullback.of_hasPullback p e).map L).of_iso
      (Iso.refl _) (Iso.refl _) (uliftStdIso.{u, u + 1} ⦋1⦌) (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp)
  exact pb.isoPullback

private theorem uliftEdgePullbackIso_hom_fst {E S : SSet.{u}} (p : E ⟶ S)
    (e : (Δ[1] : SSet.{u}) ⟶ S) :
    (uliftEdgePullbackIso p e).hom ≫
        pullback.fst ((SSet.uliftFunctor.{u + 1, u}).map p)
          ((uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ (SSet.uliftFunctor.{u + 1, u}).map e) =
      (SSet.uliftFunctor.{u + 1, u}).map (pullback.fst p e) := by
  unfold uliftEdgePullbackIso
  exact IsPullback.isoPullback_hom_fst _

private theorem uliftEdgePullbackIso_hom_snd {E S : SSet.{u}} (p : E ⟶ S)
    (e : (Δ[1] : SSet.{u}) ⟶ S) :
    (uliftEdgePullbackIso p e).hom ≫
        pullback.snd ((SSet.uliftFunctor.{u + 1, u}).map p)
          ((uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ (SSet.uliftFunctor.{u + 1, u}).map e) =
      (SSet.uliftFunctor.{u + 1, u}).map (pullback.snd p e) ≫ (uliftStdIso.{u, u + 1} ⦋1⦌).hom := by
  unfold uliftEdgePullbackIso
  exact IsPullback.isoPullback_hom_snd _

set_option backward.isDefEq.respectTransparency false in
private theorem ulift_isAssociatedRight {E S : SSet.{u}} {p : E ⟶ S}
    (e : (Δ[1] : SSet.{u}) ⟶ S)
    (g : pullback p (edgeEndpointPoint e 1) ⟶ pullback p (edgeEndpointPoint e 0))
    (hg : (IntervalCorrespondence.ofEdge p e).IsAssociatedRight g) :
    let L := SSet.uliftFunctor.{u + 1, u}
    let e' : (Δ[1] : SSet.{u + 1}) ⟶ L.obj S := (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ L.map e
    let φ (i : Fin 2) : L.obj (pullback p (edgeEndpointPoint e i)) ≅
        pullback (L.map p) (edgeEndpointPoint e' i) :=
      uliftFiberIso p (edgeEndpointPoint e i) ≪≫
        eqToIso (congrArg (fun t ↦ pullback (L.map p) t) (ulift_edgeEndpointPoint e i))
    (IntervalCorrespondence.ofEdge (L.map p) e').IsAssociatedRight
      ((φ 1).inv ≫ L.map g ≫ (φ 0).hom) := by
  intro L e' φ
  obtain ⟨G, hG⟩ := hg
  let M' := IntervalCorrespondence.ofEdge (L.map p) e'
  let ψ : L.obj (pullback p e) ≅ pullback (L.map p) e' := uliftEdgePullbackIso p e
  let μ := Functor.LaxMonoidal.μ L (pullback p (edgeEndpointPoint e 1)) (Δ[1] : SSet.{u})
  let H : pullback (L.map p) (edgeEndpointPoint e' 1) ⊗ (Δ[1] : SSet.{u + 1}) ⟶
      pullback (L.map p) e' :=
    ((φ 1).inv ⊗ₘ (uliftStdIso.{u, u + 1} ⦋1⦌).inv) ≫ μ ≫ L.map G.hom ≫ ψ.hom
  have hIncl (i : Fin 2) :
      L.map ((SimplicialCorrespondence.edgeEndpointFiberIso p e i).inv ≫
          pullback.fst (pullback.snd p e) _) ≫ ψ.hom =
        (φ i).hom ≫ (SimplicialCorrespondence.edgeEndpointFiberIso (L.map p) e' i).inv ≫
          pullback.fst (pullback.snd (L.map p) e') _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, uliftEdgePullbackIso_hom_fst, ← Functor.map_comp]
      have hL : ((SimplicialCorrespondence.edgeEndpointFiberIso p e i).inv ≫
            pullback.fst (pullback.snd p e) _) ≫ pullback.fst p e =
          pullback.fst p (edgeEndpointPoint e i) := by
        rw [Category.assoc, ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst,
          Iso.inv_hom_id_assoc]
      rw [hL]
      have hR : ((SimplicialCorrespondence.edgeEndpointFiberIso (L.map p) e' i).inv ≫
            pullback.fst (pullback.snd (L.map p) e') _) ≫ pullback.fst (L.map p) e' =
          pullback.fst (L.map p) (edgeEndpointPoint e' i) := by
        rw [Category.assoc, ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst,
          Iso.inv_hom_id_assoc]
      calc L.map (pullback.fst p (edgeEndpointPoint e i))
          = (φ i).hom ≫ pullback.fst (L.map p) (edgeEndpointPoint e' i) := by
              dsimp only [φ]
              have hEq : ∀ {t₁ t₂ : (Δ[0] : SSet.{u + 1}) ⟶ L.obj S} (h : t₁ = t₂),
                  (eqToIso (congrArg (fun t ↦ pullback (L.map p) t) h)).hom ≫ pullback.fst (L.map p) t₂ =
                    pullback.fst (L.map p) t₁ := by
                rintro _ _ rfl; exact Category.id_comp _
              rw [Iso.trans_hom, Category.assoc, hEq (ulift_edgeEndpointPoint e i), uliftFiberIso_hom_fst]
        _ = ((φ i).hom ≫ (SimplicialCorrespondence.edgeEndpointFiberIso (L.map p) e' i).inv ≫
              pullback.fst (pullback.snd (L.map p) e') _) ≫ pullback.fst (L.map p) e' := by
              rw [Category.assoc, Category.assoc, ← Category.assoc (SimplicialCorrespondence.edgeEndpointFiberIso _ _ _).inv,
                hR]
    · rw [Category.assoc, uliftEdgePullbackIso_hom_snd, ← Category.assoc, ← Functor.map_comp]
      have hL : ((SimplicialCorrespondence.edgeEndpointFiberIso p e i).inv ≫
            pullback.fst (pullback.snd p e) _) ≫ pullback.snd p e =
          SSet.const (stdSimplex.obj₀Equiv.symm i) := by
        rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const]
      have hR : ((SimplicialCorrespondence.edgeEndpointFiberIso (L.map p) e' i).inv ≫
            pullback.fst (pullback.snd (L.map p) e') _) ≫ pullback.snd (L.map p) e' =
          SSet.const (stdSimplex.obj₀Equiv.symm i) := by
        rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const]
      rw [hL]
      calc L.map (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ (uliftStdIso.{u, u + 1} ⦋1⦌).hom
          = SSet.const (stdSimplex.obj₀Equiv.symm i) := by
              apply SSet.hom_ext
              intro d
              apply ConcreteCategory.hom_ext
              intro x
              rfl
        _ = (φ i).hom ≫ (((SimplicialCorrespondence.edgeEndpointFiberIso (L.map p) e' i).inv ≫
              pullback.fst (pullback.snd (L.map p) e') _) ≫ pullback.snd (L.map p) e') := by
              rw [hR, SSet.comp_const]
        _ = ((φ i).hom ≫ (SimplicialCorrespondence.edgeEndpointFiberIso (L.map p) e' i).inv ≫
              pullback.fst (pullback.snd (L.map p) e') _) ≫ pullback.snd (L.map p) e' := by
              simp only [Category.assoc]
  have hOver : H ≫ M'.projection = snd _ Δ[1] := by
    have h1 : L.map G.hom ≫ ψ.hom ≫ M'.projection =
        L.map (snd _ (Δ[1] : SSet.{u})) ≫ (uliftStdIso.{u, u + 1} ⦋1⦌).hom := by
      change L.map G.hom ≫ (uliftEdgePullbackIso p e).hom ≫ pullback.snd (L.map p) e' = _
      rw [uliftEdgePullbackIso_hom_snd, ← Category.assoc, ← Functor.map_comp]
      exact congrArg (L.map · ≫ (uliftStdIso.{u, u + 1} ⦋1⦌).hom) G.over
    calc H ≫ M'.projection
        = ((φ 1).inv ⊗ₘ (uliftStdIso.{u, u + 1} ⦋1⦌).inv) ≫ μ ≫ (L.map G.hom ≫ ψ.hom ≫ M'.projection) := by
          simp only [H, Category.assoc]
      _ = ((φ 1).inv ⊗ₘ (uliftStdIso.{u, u + 1} ⦋1⦌).inv) ≫ μ ≫
            L.map (snd _ (Δ[1] : SSet.{u})) ≫ (uliftStdIso.{u, u + 1} ⦋1⦌).hom := by rw [h1]
      _ = snd _ Δ[1] := by
          apply SSet.hom_ext
          intro d
          apply ConcreteCategory.hom_ext
          intro ⟨a, b⟩
          change ULift.up (((L.map (snd _ (Δ[1] : SSet.{u}))).app d
            (μ.app d ⟨((φ 1).inv).app d a, ((uliftStdIso.{u, u + 1} ⦋1⦌).inv).app d b⟩)).down.down) = b
          rw [uliftTensor_app]
          rfl
  have hFace (i : Fin 2) :
      IntervalCorrespondence.intervalFace _ i ≫
          ((φ 1).inv ⊗ₘ (uliftStdIso.{u, u + 1} ⦋1⦌).inv) ≫ μ =
        (φ 1).inv ≫ L.map (IntervalCorrespondence.intervalFace _ i) := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    change μ.app d ⟨((φ 1).inv).app d x,
      ((uliftStdIso.{u, u + 1} ⦋1⦌).inv).app d ((SSet.const (stdSimplex.obj₀Equiv.symm i)).app d x)⟩ =
      (L.map (IntervalCorrespondence.intervalFace _ i)).app d (((φ 1).inv).app d x)
    rw [uliftTensor_app]
    apply ULift.ext
    apply Prod.ext
    · rfl
    · apply stdSimplex.ext
      intro j
      rfl
  have hAtSource : IntervalCorrespondence.intervalFace _ 0 ≫ H =
      ((φ 1).inv ≫ L.map g ≫ (φ 0).hom) ≫ M'.sourceInclusion := by
    calc IntervalCorrespondence.intervalFace _ 0 ≫ H
        = (IntervalCorrespondence.intervalFace _ 0 ≫
            ((φ 1).inv ⊗ₘ (uliftStdIso.{u, u + 1} ⦋1⦌).inv) ≫ μ) ≫ L.map G.hom ≫ ψ.hom := by
          simp only [H, Category.assoc]
      _ = (φ 1).inv ≫ L.map (IntervalCorrespondence.intervalFace _ 0 ≫ G.hom) ≫ ψ.hom := by
          rw [hFace 0, Functor.map_comp, Category.assoc, Category.assoc]
      _ = (φ 1).inv ≫ L.map g ≫
            (L.map ((SimplicialCorrespondence.edgeEndpointFiberIso p e 0).inv ≫
              pullback.fst (pullback.snd p e) _) ≫ ψ.hom) := by
          rw [G.atSource]
          change (φ 1).inv ≫ L.map (g ≫ ((SimplicialCorrespondence.edgeEndpointFiberIso p e 0).inv ≫
              pullback.fst (pullback.snd p e) _)) ≫ ψ.hom = _
          rw [Functor.map_comp, Category.assoc]
      _ = ((φ 1).inv ≫ L.map g ≫ (φ 0).hom) ≫ M'.sourceInclusion := by
          rw [hIncl 0]
          simp only [M', IntervalCorrespondence.ofEdge, IntervalCorrespondence.sourceInclusion,
            Category.assoc]
  have hAtTarget : IntervalCorrespondence.intervalFace _ 1 ≫ H = M'.targetInclusion := by
    calc IntervalCorrespondence.intervalFace _ 1 ≫ H
        = (IntervalCorrespondence.intervalFace _ 1 ≫
            ((φ 1).inv ⊗ₘ (uliftStdIso.{u, u + 1} ⦋1⦌).inv) ≫ μ) ≫ L.map G.hom ≫ ψ.hom := by
          simp only [H, Category.assoc]
      _ = (φ 1).inv ≫ L.map (IntervalCorrespondence.intervalFace _ 1 ≫ G.hom) ≫ ψ.hom := by
          rw [hFace 1, Functor.map_comp, Category.assoc, Category.assoc]
      _ = (φ 1).inv ≫ (L.map ((SimplicialCorrespondence.edgeEndpointFiberIso p e 1).inv ≫
            pullback.fst (pullback.snd p e) _) ≫ ψ.hom) := by
          rw [G.atTarget]
          rfl
      _ = M'.targetInclusion := by
          rw [hIncl 1]
          simp only [M', IntervalCorrespondence.ofEdge, IntervalCorrespondence.targetInclusion,
            Iso.inv_hom_id_assoc]
  refine ⟨⟨H, hOver, hAtSource, hAtTarget⟩, fun y ↦ ?_⟩
  let y₀ : (pullback p (edgeEndpointPoint e 1)) _⦋0⦌ :=
    (((φ 1).inv).app (op ⦋0⦌) y).down
  have hEdge : IntervalCorrespondence.intervalEdge y ≫ H =
      (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫
        L.map (IntervalCorrespondence.intervalEdge y₀ ≫ G.hom) ≫ ψ.hom := by
    have hPre : IntervalCorrespondence.intervalEdge y ≫
        ((φ 1).inv ⊗ₘ (uliftStdIso.{u, u + 1} ⦋1⦌).inv) ≫ μ =
        (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ L.map (IntervalCorrespondence.intervalEdge y₀) := by
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      intro s
      change μ.app d ⟨((φ 1).inv).app d ((SSet.const y).app d s),
        ((uliftStdIso.{u, u + 1} ⦋1⦌).inv).app d s⟩ =
        (L.map (IntervalCorrespondence.intervalEdge y₀)).app d
          (((uliftStdIso.{u, u + 1} ⦋1⦌).inv).app d s)
      rw [uliftTensor_app]
      apply ULift.ext
      apply Prod.ext
      · have hNat := ConcreteCategory.congr_hom
          (((φ 1).inv).naturality (SimplexCategory.const d.unop ⦋0⦌ 0).op) y
        exact congrArg ULift.down hNat
      · rfl
    calc IntervalCorrespondence.intervalEdge y ≫ H
        = (IntervalCorrespondence.intervalEdge y ≫
            ((φ 1).inv ⊗ₘ (uliftStdIso.{u, u + 1} ⦋1⦌).inv) ≫ μ) ≫ L.map G.hom ≫ ψ.hom := by
          simp only [H, Category.assoc]
      _ = (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫
            L.map (IntervalCorrespondence.intervalEdge y₀ ≫ G.hom) ≫ ψ.hom := by
          rw [hPre, Functor.map_comp, Category.assoc, Category.assoc]
  rw [hEdge]
  have hCartL := isCartesianEdge_uliftFunctor_map (hG y₀)
  have hBase : ψ.hom ≫ M'.projection = L.map (pullback.snd p e) ≫ (uliftStdIso.{u, u + 1} ⦋1⦌).hom :=
    uliftEdgePullbackIso_hom_snd p e
  have hIsoCart : IsCartesianEdge (L.map (pullback.snd p e) ≫ (uliftStdIso.{u, u + 1} ⦋1⦌).hom)
      ((uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ L.map (IntervalCorrespondence.intervalEdge y₀ ≫ G.hom)) :=
    isCartesianEdge_comp_iso (uliftStdIso.{u, u + 1} ⦋1⦌) _ _ hCartL
  have hPb : IsPullback ψ.inv M'.projection
      (L.map (pullback.snd p e) ≫ (uliftStdIso.{u, u + 1} ⦋1⦌).hom) (𝟙 _) :=
    IsPullback.of_horiz_isIso
      ⟨by rw [Category.comp_id, Iso.inv_comp_eq, hBase]⟩
  have hGoal : ((uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫
        L.map (IntervalCorrespondence.intervalEdge y₀ ≫ G.hom) ≫ ψ.hom) ≫ ψ.inv =
      (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ L.map (IntervalCorrespondence.intervalEdge y₀ ≫ G.hom) := by
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact isCartesianEdge_of_isPullback hPb _ (hGoal.symm ▸ hIsoCart)

/-- Self-duality of `WalkingIso` fixing both objects. -/
private def walkingIsoOpFunctor : WalkingIso.{u} ⥤ WalkingIso.{u}ᵒᵖ where
  obj x := op x
  map _ := Opposite.op ⟨⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The free-living isomorphism is canonically self-dual, fixing both endpoints `x₀` and `x₁`. -/
private def coherentIsoToOp : coherentIso.{u} ⟶ coherentIso.{u}.op :=
  nerveMap walkingIsoOpFunctor ≫ (nerveOpIso WalkingIso.{u}).hom

private theorem coherentIsoToOp_x₀ :
    coherentIsoToOp.{u}.app (op ⦋0⦌) coherentIso.x₀ = opObjEquiv.symm coherentIso.x₀ := by
  change (nerveOpIso WalkingIso.{u}).hom.app (op ⦋0⦌)
    ((nerveMap walkingIsoOpFunctor).app (op ⦋0⦌) coherentIso.x₀) = _
  apply opObjEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply ComposableArrows.ext₀
  exact (nerveOpIso_hom_app_obj (A := WalkingIso.{u})
    ((nerveMap walkingIsoOpFunctor).app (op ⦋0⦌) coherentIso.x₀) 0)

private theorem coherentIsoToOp_x₁ :
    coherentIsoToOp.{u}.app (op ⦋0⦌) coherentIso.x₁ = opObjEquiv.symm coherentIso.x₁ := by
  change (nerveOpIso WalkingIso.{u}).hom.app (op ⦋0⦌)
    ((nerveMap walkingIsoOpFunctor).app (op ⦋0⦌) coherentIso.x₁) = _
  apply opObjEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply ComposableArrows.ext₀
  exact (nerveOpIso_hom_app_obj (A := WalkingIso.{u})
    ((nerveMap walkingIsoOpFunctor).app (op ⦋0⦌) coherentIso.x₁) 0)

/-- Universe-polymorphic opposite reflection of `AreHomotopic`: two maps into a quasicategory
whose simplicial opposites are homotopic are themselves homotopic. -/
private theorem areHomotopic_of_opFunctor_map_univ {A B : SSet.{u}} [B.Quasicategory]
    {f f' : A ⟶ B} (h : AreHomotopic (SSet.opFunctor.map f) (SSet.opFunctor.map f')) :
    AreHomotopic f f' := by
  let : B.op.Quasicategory := quasicategory_op
  obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h)
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let ι : A ⊗ coherentIso.{u} ⟶ (A.op ⊗ coherentIso.{u}).op :=
    ((opFunctorCompOpFunctorIso.app A).inv ⊗ₘ coherentIsoToOp.{u}) ≫
      (Functor.LaxMonoidal.μ SSet.opFunctor.{u} A.op coherentIso.{u})
  let H' : A ⊗ coherentIso.{u} ⟶ B :=
    ι ≫ SSet.opFunctor.map H ≫ (opFunctorCompOpFunctorIso.app B).hom
  have hAt (x : coherentIso.{u} _⦋0⦌)
      (hx : coherentIsoToOp.{u}.app (op ⦋0⦌) x = opObjEquiv.symm x)
      (g : A ⟶ B) (hg : lift (𝟙 A.op) (SSet.const x) ≫ H = SSet.opFunctor.map g) :
      lift (𝟙 A) (SSet.const x) ≫ H' = g := by
    have hLift : lift (𝟙 A) (SSet.const x) ≫ ι =
        (opFunctorCompOpFunctorIso.app A).inv ≫
          SSet.opFunctor.map (lift (𝟙 A.op) (SSet.const x)) := by
      have h1 : lift (𝟙 A) (SSet.const x) ≫
          ((opFunctorCompOpFunctorIso.app A).inv ⊗ₘ coherentIsoToOp.{u}) =
          lift (opFunctorCompOpFunctorIso.app A).inv (SSet.const (opObjEquiv.symm x)) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · rw [Category.assoc, tensorHom_snd, lift_snd_assoc, lift_snd]
          apply SSet.hom_ext
          intro d
          apply ConcreteCategory.hom_ext
          intro a
          change coherentIsoToOp.{u}.app d ((SSet.const x).app d a) =
            (SSet.const (opObjEquiv.symm x)).app d a
          have hNat := ConcreteCategory.congr_hom
            (coherentIsoToOp.{u}.naturality (SimplexCategory.const d.unop ⦋0⦌ 0).op) x
          exact hNat.trans (congrArg (coherentIso.{u}.op.map _) hx)
      dsimp only [ι]
      rw [← Category.assoc, h1]
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      intro a
      apply opObjEquiv.injective
      apply Prod.ext
      · have hFst := ConcreteCategory.congr_hom
          (NatTrans.congr_app (Functor.Monoidal.μ_fst SSet.opFunctor.{u} A.op coherentIso.{u}) d)
          ⟨((opFunctorCompOpFunctorIso.app A).inv).app d a,
            (SSet.const (opObjEquiv.symm x)).app d a⟩
        exact congrArg opObjEquiv hFst
      · have hSnd := ConcreteCategory.congr_hom
          (NatTrans.congr_app (Functor.Monoidal.μ_snd SSet.opFunctor.{u} A.op coherentIso.{u}) d)
          ⟨((opFunctorCompOpFunctorIso.app A).inv).app d a,
            (SSet.const (opObjEquiv.symm x)).app d a⟩
        exact congrArg opObjEquiv hSnd
    calc lift (𝟙 A) (SSet.const x) ≫ H'
        = (lift (𝟙 A) (SSet.const x) ≫ ι) ≫ SSet.opFunctor.map H ≫
            (opFunctorCompOpFunctorIso.app B).hom := by simp only [H', Category.assoc]
      _ = (opFunctorCompOpFunctorIso.app A).inv ≫
            SSet.opFunctor.map (lift (𝟙 A.op) (SSet.const x) ≫ H) ≫
            (opFunctorCompOpFunctorIso.app B).hom := by
          rw [hLift, Functor.map_comp, Category.assoc, Category.assoc]
      _ = (opFunctorCompOpFunctorIso.app A).inv ≫
            (SSet.opFunctor.map (SSet.opFunctor.map g) ≫
              (opFunctorCompOpFunctorIso.app B).hom) := by rw [hg]
      _ = g := by
          have hNat : SSet.opFunctor.map (SSet.opFunctor.map g) ≫
              (opFunctorCompOpFunctorIso.app B).hom =
              (opFunctorCompOpFunctorIso.app A).hom ≫ g :=
            opFunctorCompOpFunctorIso.{u}.hom.naturality g
          rw [hNat, Iso.inv_hom_id_assoc]
  exact (areHomotopic_iff_functionSpaceIsoClass_eq f f').2
    (LeanFormalizations.Quasicategories.functionSpaceIsoClass_eq_of_coherentCylinder H'
      (hAt coherentIso.x₀ coherentIsoToOp_x₀ f h₀)
      (hAt coherentIso.x₁ coherentIsoToOp_x₁ f' h₁))

private def walkingIsoLift : WalkingIso.{u} ⥤ WalkingIso.{u + 1} where
  obj w := Codiscrete.mk (ULift.up w.as.down)
  map _ := ⟨⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private def walkingIsoDown : WalkingIso.{u + 1} ⥤ WalkingIso.{u} where
  obj w := Codiscrete.mk (ULift.up w.as.down)
  map _ := ⟨⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private def uliftCoherentIso :
    (SSet.uliftFunctor.{u + 1, u}).obj coherentIso.{u} ≅ coherentIso.{u + 1} :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦ x.down ⋙ walkingIsoLift.{u}
      invFun := fun x ↦ ULift.up (x ⋙ walkingIsoDown.{u})
      left_inv := fun ⟨x⟩ ↦ by
        apply ULift.ext
        dsimp only
        apply CategoryTheory.Functor.ext
        · intro i j f; exact Subsingleton.elim _ _
        · intro i; rfl
      right_inv := fun x ↦ by
        dsimp only
        apply CategoryTheory.Functor.ext
        · intro i j f; exact Subsingleton.elim _ _
        · intro i; rfl })
    (fun _ ↦ by
      ext ⟨x⟩
      rfl)

private theorem areHomotopic_ulift_iff {A B : SSet.{u}} [B.Quasicategory] {f g : A ⟶ B} :
    AreHomotopic ((SSet.uliftFunctor.{u + 1, u}).map f) ((SSet.uliftFunctor.{u + 1, u}).map g) ↔
      AreHomotopic f g := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let : (L.obj B).Quasicategory := (quasicategory_ulift_iff B).2 inferInstance
  let ff := LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{u, u + 1}
  let cIso := uliftCoherentIso.{u}
  let μ := Functor.LaxMonoidal.μ L A coherentIso.{u}
  constructor
  · intro h
    obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h)
    let H₀ : A ⊗ coherentIso.{u} ⟶ B :=
      ff.preimage ((inv μ) ≫ (𝟙 (L.obj A) ⊗ₘ cIso.hom) ≫ H)
    have hAt (v₀ : coherentIso.{u} _⦋0⦌) (v₁ : coherentIso.{u + 1} _⦋0⦌)
        (hv : cIso.hom.app (op ⦋0⦌) (ULift.up v₀) = v₁) (k : A ⟶ B)
        (hk : lift (𝟙 (L.obj A)) (SSet.const v₁) ≫ H = L.map k) :
        lift (𝟙 A) (SSet.const v₀) ≫ H₀ = k := by
      apply ff.map_injective
      rw [Functor.map_comp, ff.map_preimage]
      have hPre : L.map (lift (𝟙 A) (SSet.const v₀)) ≫ inv μ ≫ (𝟙 (L.obj A) ⊗ₘ cIso.hom) =
          lift (𝟙 (L.obj A)) (SSet.const v₁) := by
        apply CartesianMonoidalCategory.hom_ext
        · have hinv : inv μ ≫ fst (L.obj A) (L.obj coherentIso.{u}) =
              L.map (fst A coherentIso.{u}) := by
            rw [IsIso.inv_comp_eq]; exact (Functor.Monoidal.μ_fst L A coherentIso.{u}).symm
          rw [Category.assoc, Category.assoc, tensorHom_fst, Category.comp_id, hinv,
            ← Functor.map_comp, lift_fst, L.map_id, lift_fst]
        · have hinv : inv μ ≫ snd (L.obj A) (L.obj coherentIso.{u}) =
              L.map (snd A coherentIso.{u}) := by
            rw [IsIso.inv_comp_eq]; exact (Functor.Monoidal.μ_snd L A coherentIso.{u}).symm
          rw [Category.assoc, Category.assoc, tensorHom_snd, ← Category.assoc (inv μ), hinv,
            ← Category.assoc, ← Functor.map_comp, lift_snd, lift_snd]
          apply SSet.hom_ext
          intro d
          apply ConcreteCategory.hom_ext
          intro a
          change cIso.hom.app d (ULift.up ((SSet.const v₀).app d a.down)) = (SSet.const v₁).app d a
          have hNat := ConcreteCategory.congr_hom
            (cIso.hom.naturality (SimplexCategory.const d.unop ⦋0⦌ 0).op)
            (ULift.up.{u + 1} v₀ : (L.obj coherentIso.{u}) _⦋0⦌)
          exact hNat.trans (congrArg (coherentIso.{u + 1}.map _) hv)
      calc L.map (lift (𝟙 A) (SSet.const v₀)) ≫ inv μ ≫ (𝟙 (L.obj A) ⊗ₘ cIso.hom) ≫ H
          = (L.map (lift (𝟙 A) (SSet.const v₀)) ≫ inv μ ≫ (𝟙 (L.obj A) ⊗ₘ cIso.hom)) ≫ H := by
            simp only [Category.assoc]
        _ = L.map k := by rw [hPre, hk]
    exact (areHomotopic_iff_functionSpaceIsoClass_eq f g).2
      (LeanFormalizations.Quasicategories.functionSpaceIsoClass_eq_of_coherentCylinder H₀
        (hAt coherentIso.x₀ coherentIso.x₀ (by apply ComposableArrows.ext₀; rfl) f h₀)
        (hAt coherentIso.x₁ coherentIso.x₁ (by apply ComposableArrows.ext₀; rfl) g h₁))
  · intro h
    obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h)
    let H' : L.obj A ⊗ coherentIso.{u + 1} ⟶ L.obj B :=
      (𝟙 (L.obj A) ⊗ₘ cIso.inv) ≫ μ ≫ L.map H
    have hAt (v₀ : coherentIso.{u} _⦋0⦌) (v₁ : coherentIso.{u + 1} _⦋0⦌)
        (hv : cIso.inv.app (op ⦋0⦌) v₁ = ULift.up v₀) (k : A ⟶ B)
        (hk : lift (𝟙 A) (SSet.const v₀) ≫ H = k) :
        lift (𝟙 (L.obj A)) (SSet.const v₁) ≫ H' = L.map k := by
      have hPre : lift (𝟙 (L.obj A)) (SSet.const v₁) ≫ (𝟙 (L.obj A) ⊗ₘ cIso.inv) ≫ μ =
          L.map (lift (𝟙 A) (SSet.const v₀)) := by
        apply SSet.hom_ext
        intro d
        apply ConcreteCategory.hom_ext
        intro a
        change μ.app d ⟨a, cIso.inv.app d ((SSet.const v₁).app d a)⟩ = _
        rw [uliftTensor_app]
        apply ULift.ext
        apply Prod.ext
        · rfl
        · have hNat := ConcreteCategory.congr_hom
            (cIso.inv.naturality (SimplexCategory.const d.unop ⦋0⦌ 0).op) v₁
          exact congrArg ULift.down (hNat.trans (congrArg ((L.obj coherentIso.{u}).map _) hv))
      calc lift (𝟙 (L.obj A)) (SSet.const v₁) ≫ H'
          = (lift (𝟙 (L.obj A)) (SSet.const v₁) ≫ (𝟙 (L.obj A) ⊗ₘ cIso.inv) ≫ μ) ≫ L.map H := by
            simp only [H', Category.assoc]
        _ = L.map k := by rw [hPre, ← Functor.map_comp, hk]
    exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
      (LeanFormalizations.Quasicategories.functionSpaceIsoClass_eq_of_coherentCylinder H'
        (hAt coherentIso.x₀ coherentIso.x₀ (by apply ULift.ext; apply ComposableArrows.ext₀; rfl) f h₀)
        (hAt coherentIso.x₁ coherentIso.x₁ (by apply ULift.ext; apply ComposableArrows.ext₀; rfl) g h₁))

private theorem categoricalEquivalences_ulift_iff {A B : SSet.{u}}
    [A.Quasicategory] [B.Quasicategory] (f : A ⟶ B) :
    SSet.categoricalEquivalences ((SSet.uliftFunctor.{u + 1, u}).map f) ↔
      SSet.categoricalEquivalences f := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let : (L.obj A).Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  let : (L.obj B).Quasicategory := (quasicategory_ulift_iff B).2 inferInstance
  let ff := LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{u, u + 1}
  constructor
  · intro hf
    obtain ⟨g', hA', hB'⟩ := (SSet.categoricalEquivalences_iff_exists_inverse _).1 hf
    let g : B ⟶ A := ff.preimage g'
    have hg : L.map g = g' := ff.map_preimage g'
    refine (SSet.categoricalEquivalences_iff_exists_inverse f).2 ⟨g, ?_, ?_⟩
    · apply (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
      apply areHomotopic_ulift_iff.1
      rw [L.map_comp, L.map_id, hg]
      exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hA'
    · apply (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
      apply areHomotopic_ulift_iff.1
      rw [L.map_comp, L.map_id, hg]
      exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hB'
  · intro hf
    obtain ⟨g, hA, hB⟩ := (SSet.categoricalEquivalences_iff_exists_inverse f).1 hf
    refine (SSet.categoricalEquivalences_iff_exists_inverse (L.map f)).2 ⟨L.map g, ?_, ?_⟩
    · rw [← L.map_comp, ← L.map_id]
      exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
        (areHomotopic_ulift_iff.2 ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hA))
    · rw [← L.map_comp, ← L.map_id]
      exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
        (areHomotopic_ulift_iff.2 ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hB))

private theorem categoricalEquivalences_iff_of_homotopy_square {A B C D : SSet.{u}}
    [A.Quasicategory] [B.Quasicategory] [C.Quasicategory] [D.Quasicategory]
    {f : A ⟶ B} {g : C ⟶ D} {u : A ⟶ C} {v : B ⟶ D}
    (hu : SSet.categoricalEquivalences u) (hv : SSet.categoricalEquivalences v)
    (h : AreHomotopic (f ≫ v) (u ≫ g)) :
    SSet.categoricalEquivalences f ↔ SSet.categoricalEquivalences g := by
  constructor
  · intro hf
    have hfv : SSet.categoricalEquivalences (f ≫ v) := SSet.categoricalEquivalences.comp_mem _ _ hf hv
    have hug : SSet.categoricalEquivalences (u ≫ g) := categoricalEquivalences_of_areHomotopic h hfv
    exact SSet.categoricalEquivalences.of_precomp _ _ hu hug
  · intro hg
    have hug : SSet.categoricalEquivalences (u ≫ g) := SSet.categoricalEquivalences.comp_mem _ _ hu hg
    have hfv : SSet.categoricalEquivalences (f ≫ v) := categoricalEquivalences_of_areHomotopic h.symm hug
    exact SSet.categoricalEquivalences.of_postcomp _ _ hv hfv

/-! ### Section 1: Dual classification predicates (HTT Definition 3.3.2.2 & Warning 3.3.2.4) -/

/-- A map of simplicial sets is a *biCartesian fibration* if it is simultaneously a Cartesian
fibration and a coCartesian fibration (HTT Warning 3.3.2.4). -/
@[expose] def IsBicartesianFibration {E S : SSet.{u}} (p : E ⟶ S) : Prop :=
  IsCartesianFibration p ∧ IsCocartesianFibration p

/-- **HTT Definition 3.3.2.2 (Cartesian clause).** A functor
`χ : S↑ ⟶ catInfinity.{u}.op` classifies a Cartesian fibration `p : E ⟶ S` if `p` is a Cartesian
fibration and `χ ≫ catInfinity.oppositeIso.hom : S↑ ⟶ ambientOppositeCatInfinity.{u}` classifies
`p` in the sense of `ClassifiesCartesianFibration`. -/
@[expose] def ClassifiesAsCartesian {E S : SSet.{u}} (p : E ⟶ S)
    (χ : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ catInfinity.{u}.op) : Prop :=
  ClassifiesCartesianFibration p (χ ≫ catInfinity.oppositeIso.hom)

/-- **HTT Definition 3.3.2.2 (coCartesian clause).** A functor
`χ : S↑ ⟶ catInfinity.{u}` classifies a coCartesian fibration `p : E ⟶ S` if `p` is a coCartesian
fibration and `χ.op : (S.op)↑ ⟶ catInfinity.{u}.op` classifies the Cartesian fibration
`p.op : E.op ⟶ S.op`. -/
@[expose] def ClassifiesAsCocartesian {E S : SSet.{u}} (p : E ⟶ S)
    (χ : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ catInfinity.{u}) : Prop :=
  IsCocartesianFibration p ∧
    ClassifiesAsCartesian (S := S.op) (SSet.opFunctor.map p) (SSet.opFunctor.map χ)

theorem ClassifiesAsCartesian.isCartesianFibration {E S : SSet.{u}} {p : E ⟶ S}
    {χ : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ catInfinity.{u}.op}
    (hχ : ClassifiesAsCartesian p χ) : IsCartesianFibration p :=
  hχ.1

theorem ClassifiesAsCocartesian.isCocartesianFibration {E S : SSet.{u}} {p : E ⟶ S}
    {χ : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ catInfinity.{u}}
    (hχ : ClassifiesAsCocartesian p χ) : IsCocartesianFibration p :=
  hχ.1

/-- The contravariant edge functor represented by a Cartesian classifying map
`χ : S↑ ⟶ catInfinity.{u}.op` along an edge `e : Δ¹ ⟶ S`. -/
@[expose] def cartesianEdgeFunctor {S : SSet.{u}}
    (χ : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ catInfinity.{u}.op)
    (e : (Δ[1] : SSet.{u}) ⟶ S) :=
  ambientOppositeEdgeFunctor
    ((uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ (SSet.uliftFunctor.{u + 1, u}).map e ≫
      χ ≫ catInfinity.oppositeIso.hom)

/-- The opposite edge `(stdSimplex.opIso ⦋1⦌).inv ≫ e.op : Δ¹ ⟶ S.op` associated to an edge
`e : Δ¹ ⟶ S`. -/
abbrev oppositeEdge {S : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ S) :
    (Δ[1] : SSet.{u}) ⟶ S.op :=
  (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map e

/-- The covariant edge functor represented by a coCartesian classifying map
`χ : S↑ ⟶ catInfinity.{u}` along an edge `e : Δ¹ ⟶ S` (read via `χ.op` on the reversed edge
`oppositeEdge e`). -/
@[expose] def cocartesianEdgeFunctor {S : SSet.{u}}
    (χ : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ catInfinity.{u})
    (e : (Δ[1] : SSet.{u}) ⟶ S) :=
  cartesianEdgeFunctor (S := S.op) (SSet.opFunctor.map χ) (oppositeEdge e)

/-! ### Section 2: Edge-level biCartesian adjunctions over an arbitrary base -/

/-- Base change of a biCartesian fibration along any edge `e : Δ¹ ⟶ S` is biCartesian. -/
theorem IsBicartesianFibration.pullback_edge {E S : SSet.{u}} {p : E ⟶ S}
    (hp : IsBicartesianFibration p) (e : (Δ[1] : SSet.{u}) ⟶ S) :
    IsBicartesianFibration (pullback.snd p e) :=
  ⟨isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p e) hp.1,
    (hp.1.isCocartesianFibration_iff_forall_isCocartesianFibration_pullback.1 hp.2) e⟩

/-- The strict edge correspondence `IntervalCorrespondence.ofEdge p e` of a biCartesian fibration
underlies a quasicategory adjunction (HTT Definition 5.2.2.1 / Corollary 5.2.2.5). -/
@[expose] def IsBicartesianFibration.edgeAdjunction {E S : SSet.{u}} {p : E ⟶ S}
    (hp : IsBicartesianFibration p) (e : (Δ[1] : SSet.{u}) ⟶ S) :
    QuasicategoryAdjunction
      (pullback p (SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 0)) : Δ[0] ⟶ S))
      (pullback p (SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 1)) : Δ[0] ⟶ S)) :=
  edgePullbackAdjunction hp.1 e (hp.pullback_edge e).2

/-- For any biCartesian fibration `p : E ⟶ S` and any edge `e : Δ¹ ⟶ S`, every coCartesian
pushforward `e_!` associated to `IntervalCorrespondence.ofEdge p e` is left adjoint to every
Cartesian pullback `e^*` associated to the same correspondence. -/
theorem IsBicartesianFibration.isQuasicategoryLeftAdjoint_of_associated
    {E S : SSet.{u}} {p : E ⟶ S} (hp : IsBicartesianFibration p) (e : (Δ[1] : SSet.{u}) ⟶ S)
    {e_shriek : pullback p (SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 0)) : Δ[0] ⟶ S) ⟶
      pullback p (SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 1)) : Δ[0] ⟶ S)}
    {e_star : pullback p (SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 1)) : Δ[0] ⟶ S) ⟶
      pullback p (SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 0)) : Δ[0] ⟶ S)}
    (hl : (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft e_shriek)
    (hr : (IntervalCorrespondence.ofEdge p e).IsAssociatedRight e_star) :
    IsQuasicategoryLeftAdjoint e_shriek e_star :=
  ⟨hp.edgeAdjunction e, hl, hr⟩

/-- For any biCartesian fibration `p : E ⟶ S` over an arbitrary simplicial set `S` and any edge
`e : Δ¹ ⟶ S`, there exist both a coCartesian pushforward `e_! : X_{e(0)} ⟶ X_{e(1)}` and a
Cartesian pullback `e^* : X_{e(1)} ⟶ X_{e(0)}` with `e_! ⊣ e^*`. -/
theorem IsBicartesianFibration.exists_adjoint_edge_transitions
    {E S : SSet.{u}} {p : E ⟶ S} (hp : IsBicartesianFibration p) (e : (Δ[1] : SSet.{u}) ⟶ S) :
    ∃ (e_shriek : pullback p (SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 0)) : Δ[0] ⟶ S) ⟶
        pullback p (SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 1)) : Δ[0] ⟶ S))
      (e_star : pullback p (SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 1)) : Δ[0] ⟶ S) ⟶
        pullback p (SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 0)) : Δ[0] ⟶ S)),
      (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft e_shriek ∧
      (IntervalCorrespondence.ofEdge p e).IsAssociatedRight e_star ∧
      IsQuasicategoryLeftAdjoint e_shriek e_star := by
  let M := IntervalCorrespondence.ofEdge p e
  have hPb := hp.pullback_edge e
  let : InnerFibration p := hp.1.innerFibration
  let : (pullback p (SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 0)) : Δ[0] ⟶ S)).Quasicategory :=
    inferInstance
  let : (pullback p (SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 1)) : Δ[0] ⟶ S)).Quasicategory :=
    inferInstance
  obtain ⟨e_shriek, hl⟩ := M.exists_isAssociatedLeft hPb.2
  obtain ⟨e_star, hr⟩ := M.exists_isAssociatedRight hPb.1
  exact ⟨e_shriek, e_star, hl, hr, hp.isQuasicategoryLeftAdjoint_of_associated e hl hr⟩

/-- Any two Cartesian pullbacks associated to the same edge of a biCartesian fibration are
homotopic. -/
theorem IsBicartesianFibration.areHomotopic_associatedRight
    {E S : SSet.{u}} {p : E ⟶ S} (hp : IsBicartesianFibration p) (e : (Δ[1] : SSet.{u}) ⟶ S)
    {g g' : pullback p (SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 1)) : Δ[0] ⟶ S) ⟶
      pullback p (SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 0)) : Δ[0] ⟶ S)}
    (hg : (IntervalCorrespondence.ofEdge p e).IsAssociatedRight g)
    (hg' : (IntervalCorrespondence.ofEdge p e).IsAssociatedRight g') :
    AreHomotopic g g' := by
  let : InnerFibration p := hp.1.innerFibration
  let : (pullback p (SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 0)) : Δ[0] ⟶ S)).Quasicategory :=
    inferInstance
  exact (IntervalCorrespondence.ofEdge p e).areHomotopic_of_isAssociatedRight
    (hp.pullback_edge e).1 hg hg'

/-- Any two coCartesian pushforwards associated to the same edge of a biCartesian fibration are
homotopic. -/
theorem IsBicartesianFibration.areHomotopic_associatedLeft
    {E S : SSet.{u}} {p : E ⟶ S} (hp : IsBicartesianFibration p) (e : (Δ[1] : SSet.{u}) ⟶ S)
    {f f' : pullback p (SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 0)) : Δ[0] ⟶ S) ⟶
      pullback p (SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 1)) : Δ[0] ⟶ S)}
    (hf : (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft f)
    (hf' : (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft f') :
    AreHomotopic f f' := by
  let M := IntervalCorrespondence.ofEdge p e
  let : InnerFibration p := hp.1.innerFibration
  let : (pullback p (SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 1)) : Δ[0] ⟶ S)).Quasicategory :=
    inferInstance
  let : (pullback p (SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 1)) : Δ[0] ⟶ S)).op.Quasicategory :=
    quasicategory_op
  have hOp : AreHomotopic (SSet.opFunctor.map f) (SSet.opFunctor.map f') :=
    M.opposite.areHomotopic_of_isAssociatedRight
      (M.isCartesianFibration_opposite_iff.2 (hp.pullback_edge e).2)
      ((M.isAssociatedRight_opposite_iff f).2 hf)
      ((M.isAssociatedRight_opposite_iff f').2 hf')
  exact areHomotopic_of_opFunctor_map_univ hOp

/-- For any adjunction `f ⊣ g` between quasicategories, the left adjoint `f` is a categorical
equivalence if and only if the right adjoint `g` is a categorical equivalence. -/
theorem categoricalEquivalences_left_iff_right {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D} {g : D ⟶ C}
    (h : IsQuasicategoryLeftAdjoint f g) :
    SSet.categoricalEquivalences f ↔ SSet.categoricalEquivalences g := by
  have hFwd : ∀ {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory] {u : A ⟶ B} {v : B ⟶ A},
      IsQuasicategoryLeftAdjoint u v → SSet.categoricalEquivalences u →
        SSet.categoricalEquivalences v := by
    intro A B _ _ u v huv hu
    obtain ⟨v', hA, hB⟩ := (SSet.categoricalEquivalences_iff_exists_inverse u).1 hu
    have huv' : IsQuasicategoryLeftAdjoint u v' :=
      isQuasicategoryLeftAdjoint_of_areHomotopic_id
        ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hA)
        ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hB)
    have hvv' : AreHomotopic v v' := huv.areHomotopic_rightAdjoint huv'
    have hv' : SSet.categoricalEquivalences v' :=
      (SSet.categoricalEquivalences_iff_exists_inverse v').2 ⟨u, hB, hA⟩
    exact categoricalEquivalences_of_areHomotopic hvv'.symm hv'
  refine ⟨hFwd h, fun hg ↦ ?_⟩
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  have hop : SSet.categoricalEquivalences (SSet.opFunctor.map f) :=
    hFwd h.op ((SSet.categoricalEquivalences_op_iff g).2 hg)
  exact (SSet.categoricalEquivalences_op_iff f).1 hop

/-- On any edge of a biCartesian fibration, the coCartesian pushforward `e_!` is a categorical
equivalence if and only if the Cartesian pullback `e^*` is a categorical equivalence. -/
theorem IsBicartesianFibration.categoricalEquivalences_associatedLeft_iff_associatedRight
    {E S : SSet.{u}} {p : E ⟶ S} (hp : IsBicartesianFibration p) (e : (Δ[1] : SSet.{u}) ⟶ S)
    {e_shriek : pullback p (SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 0)) : Δ[0] ⟶ S) ⟶
      pullback p (SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 1)) : Δ[0] ⟶ S)}
    {e_star : pullback p (SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 1)) : Δ[0] ⟶ S) ⟶
      pullback p (SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 0)) : Δ[0] ⟶ S)}
    (hl : (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft e_shriek)
    (hr : (IntervalCorrespondence.ofEdge p e).IsAssociatedRight e_star) :
    SSet.categoricalEquivalences e_shriek ↔ SSet.categoricalEquivalences e_star := by
  let : InnerFibration p := hp.1.innerFibration
  let : (pullback p (SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 0)) : Δ[0] ⟶ S)).Quasicategory :=
    inferInstance
  let : (pullback p (SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 1)) : Δ[0] ⟶ S)).Quasicategory :=
    inferInstance
  exact categoricalEquivalences_left_iff_right (hp.isQuasicategoryLeftAdjoint_of_associated e hl hr)

/-! ### Section 3: Literal dual classification over `Δ¹` and edge-functor transport -/

private def edgeOfFunctor (C D : SmallQuasicategory.{u}) (g : D.1 ⟶ C.1) :
    (Δ[1] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u} :=
  ((coherentNerveEdgeEquiv (C := ambientOppositeQuasicategories.{u}) (op C) (op D)).symm
    ((catInfinity.homVertexEquiv D C).symm g)).1

private theorem edgeOfFunctor_source (C D : SmallQuasicategory.{u}) (g : D.1 ⟶ C.1) :
    ambientOppositeEdgeSource (edgeOfFunctor C D g) = C := by
  let e := (coherentNerveEdgeEquiv (C := ambientOppositeQuasicategories.{u}) (op C) (op D)).symm
    ((catInfinity.homVertexEquiv D C).symm g)
  have h := e.2.1
  change coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
    (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ edgeOfFunctor C D g)) = op C at h
  unfold ambientOppositeEdgeSource
  rw [edgeEndpointPoint_zero, h]

private theorem edgeOfFunctor_target (C D : SmallQuasicategory.{u}) (g : D.1 ⟶ C.1) :
    ambientOppositeEdgeTarget (edgeOfFunctor C D g) = D := by
  let e := (coherentNerveEdgeEquiv (C := ambientOppositeQuasicategories.{u}) (op C) (op D)).symm
    ((catInfinity.homVertexEquiv D C).symm g)
  have h := e.2.2
  change coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
    (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ edgeOfFunctor C D g)) = op D at h
  unfold ambientOppositeEdgeTarget
  rw [edgeEndpointPoint_one, h]

private theorem edgeOfFunctor_functor (C D : SmallQuasicategory.{u}) (g : D.1 ⟶ C.1) :
    eqToHom (congrArg (·.1) (edgeOfFunctor_target C D g)).symm ≫
      ambientOppositeEdgeFunctor (edgeOfFunctor C D g) ≫
      eqToHom (congrArg (·.1) (edgeOfFunctor_source C D g)) = g := by
  have hS := edgeOfFunctor_source C D g
  have hT := edgeOfFunctor_target C D g
  let e₀ := (coherentNerveEdgeEquiv (C := ambientOppositeQuasicategories.{u}) (op C) (op D)).symm
    ((catInfinity.homVertexEquiv D C).symm g)
  have hEval : ∀ (C' D' : SmallQuasicategory.{u}) (hC : C' = C) (hD : D' = D)
      (e : CoherentNerveEdge (C := ambientOppositeQuasicategories.{u}) (op C') (op D')),
      e.1 = e₀.1 →
      eqToHom (congrArg (·.1) hD).symm ≫
        catInfinity.homVertexEquiv D' C'
          (coherentNerveEdgeEquiv (C := ambientOppositeQuasicategories.{u}) (op C') (op D') e) ≫
        eqToHom (congrArg (·.1) hC) = g := by
    rintro C' D' rfl rfl e he
    have he' : e = e₀ := Subtype.ext he
    subst he'
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id, e₀]
    exact (congrArg (catInfinity.homVertexEquiv D' C') (Equiv.apply_symm_apply _ _)).trans
      (Equiv.apply_symm_apply _ _)
  unfold ambientOppositeEdgeFunctor
  exact hEval _ _ hS hT _ rfl

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Definition 3.3.2.2 / Remark 3.3.2.3 over `Δ¹` (Cartesian).** Every Cartesian fibration
`p : E ⟶ Δ[1]` in `SSet.{u}` admits a literal classifying functor
`χ : (Δ[1])↑ ⟶ catInfinity.{u}.op`. -/
theorem exists_classifiesAsCartesian_of_interval {E : SSet.{u}}
    {p : E ⟶ (Δ[1] : SSet.{u})} (hp : IsCartesianFibration p) :
    ∃ χ : (SSet.uliftFunctor.{u + 1, u}).obj (Δ[1] : SSet.{u}) ⟶ catInfinity.{u}.op,
      ClassifiesAsCartesian p χ := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let qAmb := ambientUniversalProjection.{u}.hom
  have hqAmb : IsCartesianFibration qAmb := isCartesianFibration_ambientUniversalProjection.{u}
  let : InnerFibration p := hp.innerFibration
  let X₀ := pullback p (edgeEndpointPoint (𝟙 (Δ[1] : SSet.{u})) 0)
  let X₁ := pullback p (edgeEndpointPoint (𝟙 (Δ[1] : SSet.{u})) 1)
  let : X₀.Quasicategory := SSet.quasicategory_of_innerFibration (pullback.snd p _)
  let : X₁.Quasicategory := SSet.quasicategory_of_innerFibration (pullback.snd p _)
  let C : SmallQuasicategory.{u} := ⟨X₀, inferInstance⟩
  let D : SmallQuasicategory.{u} := ⟨X₁, inferInstance⟩
  let Mp := IntervalCorrespondence.ofEdge p (𝟙 (Δ[1] : SSet.{u}))
  have hMp : IsCartesianFibration Mp.projection :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p (𝟙 _)) hp
  obtain ⟨g, hg⟩ := Mp.exists_isAssociatedRight hMp
  let e_g : (Δ[1] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u} := edgeOfFunctor C D g
  let χAmb : L.obj (Δ[1] : SSet.{u}) ⟶ ambientOppositeCatInfinity.{u} :=
    (uliftStdIso.{u, u + 1} ⦋1⦌).hom ≫ e_g
  let χ : L.obj (Δ[1] : SSet.{u}) ⟶ catInfinity.{u}.op :=
    χAmb ≫ catInfinity.oppositeIso.inv
  refine ⟨χ, hp, ?_⟩
  have hχEq : χ ≫ catInfinity.oppositeIso.hom = χAmb := by
    simp only [χ, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hχEq]
  let e' : (Δ[1] : SSet.{u + 1}) ⟶ L.obj (Δ[1] : SSet.{u}) :=
    (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ L.map (𝟙 (Δ[1] : SSet.{u}))
  have he' : e' = (uliftStdIso.{u, u + 1} ⦋1⦌).inv := by
    dsimp only [e']
    rw [L.map_id, Category.comp_id]
  let φ (i : Fin 2) : L.obj (pullback p (edgeEndpointPoint (𝟙 (Δ[1] : SSet.{u})) i)) ≅
      pullback (L.map p) (edgeEndpointPoint e' i) :=
    uliftFiberIso p (edgeEndpointPoint (𝟙 _) i) ≪≫
      eqToIso (congrArg (fun t ↦ pullback (L.map p) t) (ulift_edgeEndpointPoint (𝟙 _) i))
  have hpL : IsCartesianFibration (L.map p) := isCartesianFibration_uliftFunctor_map hp
  let M_L' := IntervalCorrespondence.ofEdge (L.map p) e'
  have hML' : IsCartesianFibration M_L'.projection :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback (L.map p) e') hpL
  have hg' : M_L'.IsAssociatedRight ((φ 1).inv ≫ L.map g ≫ (φ 0).hom) :=
    ulift_isAssociatedRight (𝟙 (Δ[1] : SSet.{u})) g hg
  let : (L.obj X₀).Quasicategory := (quasicategory_ulift_iff X₀).2 inferInstance
  let : (L.obj X₁).Quasicategory := (quasicategory_ulift_iff X₁).2 inferInstance
  let : InnerFibration (L.map p) := hpL.innerFibration
  let : (pullback (L.map p) (edgeEndpointPoint e' 0)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd (L.map p) _)
  let : (pullback (L.map p) (edgeEndpointPoint e' 1)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd (L.map p) _)
  let M_L : IntervalCorrespondence (L.obj X₀) (L.obj X₁) :=
    (M_L'.withTarget ((φ 1).hom ≫ M_L'.target)
      (SSet.categoricalEquivalences.comp_mem _ _
        (SSet.categoricalEquivalences.of_isIso _) M_L'.targetEquivalence)).withSource
      ((φ 0).hom ≫ M_L'.source)
      (SSet.categoricalEquivalences.comp_mem _ _
        (SSet.categoricalEquivalences.of_isIso _) M_L'.sourceEquivalence)
  have hML_assoc : M_L.IsAssociatedRight (L.map g) := by
    have h1 := (M_L'.withTarget ((φ 1).hom ≫ M_L'.target)
      (SSet.categoricalEquivalences.comp_mem _ _
        (SSet.categoricalEquivalences.of_isIso _) M_L'.targetEquivalence)).isAssociatedRight_withSource_comp_iff
      (φ 0).hom
      (SSet.categoricalEquivalences.comp_mem _ _
        (SSet.categoricalEquivalences.of_isIso _) M_L'.sourceEquivalence) (L.map g)
    have h2 := IntervalCorrespondence.isAssociatedRight_withTarget_comp_iff M_L' hML' (φ 1).hom
      (SSet.categoricalEquivalences.comp_mem _ _
        (SSet.categoricalEquivalences.of_isIso _) M_L'.targetEquivalence) hg' (L.map g ≫ (φ 0).hom)
    apply h1.2
    apply h2.2
    have hEq : L.map g ≫ (φ 0).hom = (φ 1).hom ≫ ((φ 1).inv ≫ L.map g ≫ (φ 0).hom) := by
      simp only [Iso.hom_inv_id_assoc]
    exact hEq ▸ AreHomotopic.refl _
  let M_U' := IntervalCorrespondence.ofEdge qAmb e_g
  have hMU' : IsCartesianFibration M_U'.projection :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback qAmb e_g) hqAmb
  let : InnerFibration qAmb := hqAmb.innerFibration
  let : (pullback qAmb (edgeEndpointPoint e_g 0)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd qAmb _)
  let : (pullback qAmb (edgeEndpointPoint e_g 1)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd qAmb _)
  obtain ⟨gUniv, hgUniv⟩ := M_U'.exists_isAssociatedRight hMU'
  obtain ⟨u₁, u₀, hu₁, hu₀, hHomU⟩ := ambientUniversalEdgePullback_areHomotopic e_g gUniv hgUniv
  have hSrc := edgeOfFunctor_source C D g
  have hTgt := edgeOfFunctor_target C D g
  let iso₀ : L.obj X₀ ≅ (ambientMarkedValue (op (ambientOppositeEdgeSource e_g))).obj :=
    L.mapIso (eqToIso (congrArg (·.1) hSrc)).symm
  let iso₁ : L.obj X₁ ≅ (ambientMarkedValue (op (ambientOppositeEdgeTarget e_g))).obj :=
    L.mapIso (eqToIso (congrArg (·.1) hTgt)).symm
  let v₀ : L.obj X₀ ⟶ pullback qAmb (edgeEndpointPoint e_g 0) := iso₀.hom ≫ u₀
  let v₁ : L.obj X₁ ⟶ pullback qAmb (edgeEndpointPoint e_g 1) := iso₁.hom ≫ u₁
  have hv₀ : SSet.categoricalEquivalences v₀ :=
    SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _) hu₀
  have hv₁ : SSet.categoricalEquivalences v₁ :=
    SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _) hu₁
  let M_U : IntervalCorrespondence (L.obj X₀) (L.obj X₁) :=
    (M_U'.withTarget (v₁ ≫ M_U'.target)
      (SSet.categoricalEquivalences.comp_mem _ _ hv₁ M_U'.targetEquivalence)).withSource
      (v₀ ≫ M_U'.source)
      (SSet.categoricalEquivalences.comp_mem _ _ hv₀ M_U'.sourceEquivalence)
  have hMU_assoc : M_U.IsAssociatedRight (L.map g) := by
    have h1 := (M_U'.withTarget (v₁ ≫ M_U'.target)
      (SSet.categoricalEquivalences.comp_mem _ _ hv₁ M_U'.targetEquivalence)).isAssociatedRight_withSource_comp_iff
      v₀ (SSet.categoricalEquivalences.comp_mem _ _ hv₀ M_U'.sourceEquivalence) (L.map g)
    have h2 := IntervalCorrespondence.isAssociatedRight_withTarget_comp_iff M_U' hMU' v₁
      (SSet.categoricalEquivalences.comp_mem _ _ hv₁ M_U'.targetEquivalence) hgUniv (L.map g ≫ v₀)
    apply h1.2
    apply h2.2
    have hSq : L.map g ≫ v₀ = iso₁.hom ≫ L.map (ambientOppositeEdgeFunctor e_g) ≫ u₀ := by
      have hFun : g ≫ eqToHom (congrArg (·.1) hSrc).symm =
          eqToHom (congrArg (·.1) hTgt).symm ≫ ambientOppositeEdgeFunctor e_g := by
        have h1' := edgeOfFunctor_functor C D g
        calc g ≫ eqToHom (congrArg (·.1) hSrc).symm
            = (eqToHom (congrArg (·.1) hTgt).symm ≫ ambientOppositeEdgeFunctor e_g ≫
                eqToHom (congrArg (·.1) hSrc)) ≫ eqToHom (congrArg (·.1) hSrc).symm := by
              rw [h1']
          _ = eqToHom (congrArg (·.1) hTgt).symm ≫ ambientOppositeEdgeFunctor e_g := by
              simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      calc L.map g ≫ v₀
          = (L.map g ≫ iso₀.hom) ≫ u₀ := by simp only [v₀, Category.assoc]
        _ = L.map (g ≫ eqToHom (congrArg (·.1) hSrc).symm) ≫ u₀ := by
              change (L.map g ≫ L.map (eqToHom (congrArg (·.1) hSrc).symm)) ≫ u₀ = _
              rw [← Functor.map_comp]
        _ = L.map (eqToHom (congrArg (·.1) hTgt).symm ≫ ambientOppositeEdgeFunctor e_g) ≫ u₀ := by
              rw [hFun]
        _ = iso₁.hom ≫ L.map (ambientOppositeEdgeFunctor e_g) ≫ u₀ := by
              rw [Functor.map_comp, Category.assoc]; rfl
    rw [hSq]
    dsimp only [v₁]
    rw [Category.assoc]
    exact hHomU.symm.comp_left iso₁.hom
  obtain ⟨N, sL, sU, hN, _, hsL_cat, hsU_cat, hsL_over, hsU_over, _, _, _, _⟩ :=
    CartesianIntervalCorrespondence.exists_commonCartesianIntervalCorrespondence
      M_L M_U (L.map g) hML' hMU' hML_assoc hMU_assoc
  have hsL_cart : ∀ e : (Δ[1] : SSet.{u + 1}) ⟶ N.total,
      IsCartesianEdge N.projection e → IsCartesianEdge M_L.projection (e ≫ sL) := fun e he ↦
    (CartesianIntervalCorrespondence.isCartesianEdge_iff_of_equivalence_over sL M_L.projection
      (IsCartesianFibration.categoricalFibrations_of_arbitrary_base hML')
      (hsL_over.symm ▸ IsCartesianFibration.categoricalFibrations_of_arbitrary_base hN) hsL_cat e).1
      (hsL_over.symm ▸ he)
  have hsU_cart : ∀ e : (Δ[1] : SSet.{u + 1}) ⟶ N.total,
      IsCartesianEdge N.projection e → IsCartesianEdge M_U.projection (e ≫ sU) := fun e he ↦
    (CartesianIntervalCorrespondence.isCartesianEdge_iff_of_equivalence_over sU M_U.projection
      (IsCartesianFibration.categoricalFibrations_of_arbitrary_base hMU')
      (hsU_over.symm ▸ IsCartesianFibration.categoricalFibrations_of_arbitrary_base hN) hsU_cat e).1
      (hsU_over.symm ▸ he)
  let sL_marked : MarkedSSetOver.mk (MarkedSSet.natural N.projection hN) N.projection ⟶
      MarkedSSetOver.mk (MarkedSSet.natural M_L.projection hML') M_L.projection :=
    (MarkedSSet.naturalOverHomEquiv hN hML').symm ⟨Over.homMk sL hsL_over, hsL_cart⟩
  have hsL_markEq : MarkedSSet.IsCartesianEquivalence sL_marked :=
    ((cartesianFibrationEquivalence_tfae hN hML' sL hsL_over hsL_cart).out 1 3).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hsL_cat)
  obtain ⟨rL, hrL_left, hrL_right⟩ :=
    MarkedSSet.exists_strongInverse_of_isCartesianEquivalence hN hML' hsL_markEq
  have hrL_markEq : MarkedSSet.IsCartesianEquivalence rL :=
    MarkedSSet.isCartesianEquivalence_of_strongInverse rL sL_marked hrL_right hrL_left
  have hrL_over : rL.left.hom ≫ N.projection = M_L.projection :=
    congrArg MarkedSSet.Hom.hom (Over.w rL)
  have hrL_cart : ∀ e : (Δ[1] : SSet.{u + 1}) ⟶ M_L.total,
      IsCartesianEdge M_L.projection e → IsCartesianEdge N.projection (e ≫ rL.left.hom) :=
    fun e he ↦ rL.left.map_mem he
  have hrL_cat : SimplicialMap.IsCategoricalEquivalence rL.left.hom :=
    ((cartesianFibrationEquivalence_tfae hML' hN rL.left.hom hrL_over hrL_cart).out 3 1).1
      (by
        convert hrL_markEq using 1
        apply CommaMorphism.ext
        · apply MarkedSSet.hom_ext
          rfl
        · exact Subsingleton.elim _ _)
  let pbL : IsPullback (𝟙 (L.obj E)) (L.map p ≫ (uliftStdIso.{u, u + 1} ⦋1⦌).hom)
      (L.map p) e' :=
    IsPullback.of_horiz_isIso
      ⟨by rw [Category.id_comp, he', Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩
  let eL_iso : L.obj E ≅ pullback (L.map p) e' := pbL.isoPullback
  let pbU : IsPullback (pullback.fst qAmb e_g)
      (pullback.snd qAmb e_g ≫ (uliftStdIso.{u, u + 1} ⦋1⦌).inv) qAmb χAmb :=
    (IsPullback.of_hasPullback qAmb e_g).of_iso (Iso.refl _) (Iso.refl _)
      (uliftStdIso.{u, u + 1} ⦋1⦌).symm (Iso.refl _)
      (by simp) (by simp) (by simp)
      (by simp [χAmb])
  let eU_iso : pullback qAmb e_g ≅ pullback qAmb χAmb := pbU.isoPullback
  have heL_snd : eL_iso.hom ≫ pullback.snd (L.map p) e' =
      L.map p ≫ (uliftStdIso.{u, u + 1} ⦋1⦌).hom := pbL.isoPullback_hom_snd
  have heU_snd : eU_iso.hom ≫ pullback.snd qAmb χAmb =
      pullback.snd qAmb e_g ≫ (uliftStdIso.{u, u + 1} ⦋1⦌).inv := pbU.isoPullback_hom_snd
  let f : L.obj E ⟶ pullback qAmb χAmb := eL_iso.hom ≫ rL.left.hom ≫ sU ≫ eU_iso.hom
  have hf_over : f ≫ pullback.snd qAmb χAmb = L.map p := by
    calc f ≫ pullback.snd qAmb χAmb
        = eL_iso.hom ≫ rL.left.hom ≫ sU ≫ (eU_iso.hom ≫ pullback.snd qAmb χAmb) := by
          simp only [f, Category.assoc]
      _ = eL_iso.hom ≫ rL.left.hom ≫ (sU ≫ pullback.snd qAmb e_g) ≫
            (uliftStdIso.{u, u + 1} ⦋1⦌).inv := by
          rw [heU_snd]; simp only [Category.assoc]
      _ = eL_iso.hom ≫ (rL.left.hom ≫ N.projection) ≫ (uliftStdIso.{u, u + 1} ⦋1⦌).inv := by
          change eL_iso.hom ≫ rL.left.hom ≫ (sU ≫ M_U.projection) ≫
            (uliftStdIso.{u, u + 1} ⦋1⦌).inv = _
          rw [hsU_over]; simp only [Category.assoc]
      _ = (eL_iso.hom ≫ pullback.snd (L.map p) e') ≫ (uliftStdIso.{u, u + 1} ⦋1⦌).inv := by
          rw [hrL_over]; simp only [M_L, M_L', IntervalCorrespondence.withSource,
            IntervalCorrespondence.withTarget, IntervalCorrespondence.ofEdge, Category.assoc]
      _ = L.map p := by
          rw [heL_snd, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hf_cart : ∀ e : (Δ[1] : SSet.{u + 1}) ⟶ L.obj E,
      IsCartesianEdge (L.map p) e → IsCartesianEdge (pullback.snd qAmb χAmb) (e ≫ f) := by
    intro e he
    have he₁ : IsCartesianEdge M_L.projection (e ≫ eL_iso.hom) := by
      have hPb : IsPullback eL_iso.inv M_L.projection (L.map p) (uliftStdIso.{u, u + 1} ⦋1⦌).inv :=
        IsPullback.of_horiz_isIso
          ⟨by
            change eL_iso.inv ≫ L.map p = pullback.snd (L.map p) e' ≫ (uliftStdIso.{u, u + 1} ⦋1⦌).inv
            rw [Iso.inv_comp_eq, ← Category.assoc, heL_snd, Category.assoc, Iso.hom_inv_id,
              Category.comp_id]⟩
      have hEq : (e ≫ eL_iso.hom) ≫ eL_iso.inv = e := by
        rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      exact isCartesianEdge_of_isPullback hPb _ (hEq.symm ▸ he)
    have he₂ : IsCartesianEdge N.projection ((e ≫ eL_iso.hom) ≫ rL.left.hom) :=
      hrL_cart _ he₁
    have he₃ : IsCartesianEdge M_U.projection (((e ≫ eL_iso.hom) ≫ rL.left.hom) ≫ sU) :=
      hsU_cart _ he₂
    have hPbU : IsPullback eU_iso.inv (pullback.snd qAmb χAmb) M_U.projection
        (uliftStdIso.{u, u + 1} ⦋1⦌).hom :=
      IsPullback.of_horiz_isIso
        ⟨by
          change eU_iso.inv ≫ pullback.snd qAmb e_g =
            pullback.snd qAmb χAmb ≫ (uliftStdIso.{u, u + 1} ⦋1⦌).hom
          rw [Iso.inv_comp_eq, ← Category.assoc, heU_snd, Category.assoc, Iso.inv_hom_id,
            Category.comp_id]⟩
    have hEq : (e ≫ f) ≫ eU_iso.inv = ((e ≫ eL_iso.hom) ≫ rL.left.hom) ≫ sU := by
      simp only [f, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact isCartesianEdge_of_isPullback hPbU _ (hEq.symm ▸ he₃)
  have hf_cat : SimplicialMap.IsCategoricalEquivalence f := by
    apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
    exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
      (SSet.categoricalEquivalences.comp_mem _ _ hrL_cat.categoricalEquivalences
        (SSet.categoricalEquivalences.comp_mem _ _ hsU_cat
          (SSet.categoricalEquivalences.of_isIso _)))
  exact ⟨f, hf_over, hf_cart, hf_cat⟩

/-- Transport of `ClassifiesAsCartesian` along an isomorphism of bases. -/
private theorem classifiesAsCartesian_comp_baseIso {E S T : SSet.{u}} {p : E ⟶ S} (e : S ≅ T)
    {χ : (SSet.uliftFunctor.{u + 1, u}).obj T ⟶ catInfinity.{u}.op}
    (hχ : ClassifiesAsCartesian (p ≫ e.hom) χ) :
    ClassifiesAsCartesian p ((SSet.uliftFunctor.{u + 1, u}).map e.hom ≫ χ) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let qAmb := ambientUniversalProjection.{u}.hom
  obtain ⟨hpe, f, hf_over, hf_cart, hf_cat⟩ := hχ
  have hp : IsCartesianFibration p := by
    have h := isCartesianFibration_comp hpe (isCartesianFibration_of_isIso e.inv)
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h
  refine ⟨hp, ?_⟩
  let χ' := χ ≫ catInfinity.oppositeIso.hom
  let pb : IsPullback (pullback.fst qAmb χ')
      (pullback.snd qAmb χ' ≫ L.map e.inv) qAmb (L.map e.hom ≫ χ') :=
    (IsPullback.of_hasPullback qAmb χ').of_iso (Iso.refl _) (Iso.refl _)
      (L.mapIso e).symm (Iso.refl _)
      (by simp) (by simp) (by simp)
      (by simp)
  let pbIso : pullback qAmb χ' ≅ pullback qAmb (L.map e.hom ≫ χ') := pb.isoPullback
  have hpb_snd : pbIso.hom ≫ pullback.snd qAmb (L.map e.hom ≫ χ') =
      pullback.snd qAmb χ' ≫ L.map e.inv := pb.isoPullback_hom_snd
  rw [Category.assoc]
  refine ⟨f ≫ pbIso.hom, ?_, ?_, ?_⟩
  · rw [Category.assoc, hpb_snd, ← Category.assoc, hf_over, L.map_comp, Category.assoc,
      ← L.map_comp, Iso.hom_inv_id, L.map_id, Category.comp_id]
  · intro a ha
    have ha' : IsCartesianEdge (L.map (p ≫ e.hom)) a := by
      rw [L.map_comp]
      exact isCartesianEdge_comp_iso (L.mapIso e) (L.map p) a ha
    have haf : IsCartesianEdge (pullback.snd qAmb χ') (a ≫ f) := hf_cart a ha'
    have hPb : IsPullback pbIso.inv (pullback.snd qAmb (L.map e.hom ≫ χ'))
        (pullback.snd qAmb χ') (L.map e.hom) :=
      IsPullback.of_horiz_isIso
        ⟨by
          rw [Iso.inv_comp_eq, ← Category.assoc, hpb_snd, Category.assoc, ← L.map_comp,
            Iso.inv_hom_id, L.map_id, Category.comp_id]⟩
    have hEq : (a ≫ f ≫ pbIso.hom) ≫ pbIso.inv = a ≫ f := by
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact isCartesianEdge_of_isPullback hPb _ (hEq.symm ▸ haf)
  · apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
    exact SSet.categoricalEquivalences.comp_mem _ _ hf_cat.categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso _)

/-- **HTT Definition 3.3.2.2 / Remark 3.3.2.3 over `Δ¹` (coCartesian).** Every coCartesian fibration
`p : E ⟶ Δ[1]` in `SSet.{u}` admits a literal classifying functor
`χ : (Δ[1])↑ ⟶ catInfinity.{u}`. -/
theorem exists_classifiesAsCocartesian_of_interval {E : SSet.{u}}
    {p : E ⟶ (Δ[1] : SSet.{u})} (hc : IsCocartesianFibration p) :
    ∃ χ : (SSet.uliftFunctor.{u + 1, u}).obj (Δ[1] : SSet.{u}) ⟶ catInfinity.{u},
      ClassifiesAsCocartesian p χ := by
  have hpOp : IsCartesianFibration (SSet.opFunctor.map p) := hc
  have hp' : IsCartesianFibration (SSet.opFunctor.map p ≫ (stdSimplex.opIso ⦋1⦌).hom) :=
    isCartesianFibration_comp hpOp (isCartesianFibration_of_isIso _)
  obtain ⟨χ', hχ'⟩ := exists_classifiesAsCartesian_of_interval hp'
  have hOp := classifiesAsCartesian_comp_baseIso (stdSimplex.opIso ⦋1⦌) hχ'
  let ff := SSet.opEquivalence.{u + 1}.fullyFaithfulFunctor
  let χ : (SSet.uliftFunctor.{u + 1, u}).obj (Δ[1] : SSet.{u}) ⟶ catInfinity.{u} :=
    ff.preimage ((SSet.uliftFunctor.{u + 1, u}).map (stdSimplex.opIso ⦋1⦌).hom ≫ χ')
  have hMap : SSet.opFunctor.map χ =
      (SSet.uliftFunctor.{u + 1, u}).map (stdSimplex.opIso ⦋1⦌).hom ≫ χ' :=
    ff.map_preimage _
  exact ⟨χ, hc, hMap.symm ▸ hOp⟩

/-- **HTT Warning 3.3.2.4 over `Δ¹`.** Every biCartesian fibration `p : E ⟶ Δ[1]` in `SSet.{u}`
is simultaneously classified by a contravariant functor `χCart : (Δ[1])↑ ⟶ catInfinity.{u}.op`
(as a Cartesian fibration) and by a covariant functor `χCocart : (Δ[1])↑ ⟶ catInfinity.{u}`
(as a coCartesian fibration). -/
theorem exists_dualClassifications_of_interval {E : SSet.{u}}
    {p : E ⟶ (Δ[1] : SSet.{u})} (hp : IsBicartesianFibration p) :
    (∃ χCart : (SSet.uliftFunctor.{u + 1, u}).obj (Δ[1] : SSet.{u}) ⟶ catInfinity.{u}.op,
      ClassifiesAsCartesian p χCart) ∧
    (∃ χCocart : (SSet.uliftFunctor.{u + 1, u}).obj (Δ[1] : SSet.{u}) ⟶ catInfinity.{u},
      ClassifiesAsCocartesian p χCocart) :=
  ⟨exists_classifiesAsCartesian_of_interval hp.1, exists_classifiesAsCocartesian_of_interval hp.2⟩

set_option backward.isDefEq.respectTransparency false in
/-- For any Cartesian fibration `p : E ⟶ S` classified by `χ : S↑ ⟶ catInfinity.{u}.op` and any
edge `e : Δ¹ ⟶ S`, the Cartesian pullback functor `g` associated to `e` is a categorical
equivalence if and only if the edge functor `cartesianEdgeFunctor χ e` represented by `χ` is a
categorical equivalence. -/
theorem ClassifiesAsCartesian.categoricalEquivalences_edgeFunctor_iff {E S : SSet.{u}} {p : E ⟶ S}
    {χ : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ catInfinity.{u}.op}
    (hχ : ClassifiesAsCartesian p χ) (e : (Δ[1] : SSet.{u}) ⟶ S)
    {g : pullback p (edgeEndpointPoint e 1) ⟶ pullback p (edgeEndpointPoint e 0)}
    (hg : (IntervalCorrespondence.ofEdge p e).IsAssociatedRight g) :
    SSet.categoricalEquivalences g ↔
      SSet.categoricalEquivalences (cartesianEdgeFunctor χ e) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let χAmb := χ ≫ catInfinity.oppositeIso.hom
  let qAmb := ambientUniversalProjection.{u}.hom
  let e' : (Δ[1] : SSet.{u + 1}) ⟶ L.obj S := (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ L.map e
  obtain ⟨hp, f, hw, hfCart, hfCat⟩ := hχ
  have hpL : IsCartesianFibration (L.map p) := isCartesianFibration_uliftFunctor_map hp
  have hqAmb : IsCartesianFibration qAmb := isCartesianFibration_ambientUniversalProjection.{u}
  have hqPb : IsCartesianFibration (pullback.snd qAmb χAmb) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback qAmb χAmb) hqAmb
  have hqEdge : IsCartesianFibration (pullback.snd qAmb (e' ≫ χAmb)) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback qAmb (e' ≫ χAmb)) hqAmb
  have hpEdge : IsCartesianFibration (pullback.snd (L.map p) e') :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback (L.map p) e') hpL
  let : InnerFibration p := hp.innerFibration
  let : InnerFibration (L.map p) := hpL.innerFibration
  let : InnerFibration qAmb := hqAmb.innerFibration
  let : (pullback p (edgeEndpointPoint e 1)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd p _)
  let : (pullback p (edgeEndpointPoint e 0)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd p _)
  let : (L.obj (pullback p (edgeEndpointPoint e 1))).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let : (L.obj (pullback p (edgeEndpointPoint e 0))).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let : (pullback (L.map p) (edgeEndpointPoint e' 1)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd (L.map p) _)
  let : (pullback (L.map p) (edgeEndpointPoint e' 0)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd (L.map p) _)
  let : (pullback qAmb (edgeEndpointPoint (e' ≫ χAmb) 1)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd qAmb _)
  let : (pullback qAmb (edgeEndpointPoint (e' ≫ χAmb) 0)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd qAmb _)
  let C := ambientOppositeEdgeSource (e' ≫ χAmb)
  let D := ambientOppositeEdgeTarget (e' ≫ χAmb)
  let : C.1.Quasicategory := C.2
  let : D.1.Quasicategory := D.2
  let : (ambientMarkedValue (op C)).obj.Quasicategory := (quasicategory_ulift_iff C.1).2 C.2
  let : (ambientMarkedValue (op D)).obj.Quasicategory := (quasicategory_ulift_iff D.1).2 D.2
  obtain ⟨gUniv, hgUniv⟩ :=
    (IntervalCorrespondence.ofEdge qAmb (e' ≫ χAmb)).exists_isAssociatedRight hqEdge
  obtain ⟨u₁, u₀, hu₁, hu₀, hHomU⟩ :=
    ambientUniversalEdgePullback_areHomotopic (e' ≫ χAmb) gUniv hgUniv
  have hUnivIff : SSet.categoricalEquivalences (cartesianEdgeFunctor χ e) ↔
      SSet.categoricalEquivalences gUniv := by
    have hLift : SSet.categoricalEquivalences (cartesianEdgeFunctor χ e) ↔
        SSet.categoricalEquivalences (L.map (ambientOppositeEdgeFunctor (e' ≫ χAmb))) := by
      change SSet.categoricalEquivalences (ambientOppositeEdgeFunctor (e' ≫ χAmb)) ↔ _
      exact (categoricalEquivalences_ulift_iff _).symm
    exact hLift.trans (categoricalEquivalences_iff_of_homotopy_square hu₁ hu₀ hHomU.symm)
  let φ (i : Fin 2) : L.obj (pullback p (edgeEndpointPoint e i)) ≅
      pullback (L.map p) (edgeEndpointPoint e' i) :=
    uliftFiberIso p (edgeEndpointPoint e i) ≪≫
      eqToIso (congrArg (fun t ↦ pullback (L.map p) t) (ulift_edgeEndpointPoint e i))
  let g' : pullback (L.map p) (edgeEndpointPoint e' 1) ⟶
      pullback (L.map p) (edgeEndpointPoint e' 0) :=
    (φ 1).inv ≫ L.map g ≫ (φ 0).hom
  have hg' : (IntervalCorrespondence.ofEdge (L.map p) e').IsAssociatedRight g' :=
    ulift_isAssociatedRight e g hg
  have hLiftIff : SSet.categoricalEquivalences g ↔ SSet.categoricalEquivalences g' := by
    refine (categoricalEquivalences_ulift_iff g).symm.trans ?_
    refine categoricalEquivalences_iff_of_homotopy_square
      (SSet.categoricalEquivalences.of_isIso (φ 1).hom)
      (SSet.categoricalEquivalences.of_isIso (φ 0).hom) ?_
    have hEq : L.map g ≫ (φ 0).hom = (φ 1).hom ≫ g' := by
      simp only [g', Iso.hom_inv_id_assoc]
    exact hEq ▸ AreHomotopic.refl _
  let pasteEdgePb := (IsPullback.of_hasPullback (pullback.snd qAmb χAmb) e').flip.paste_vert
    (IsPullback.of_hasPullback qAmb χAmb).flip |>.flip
  let pasteEdge : pullback (pullback.snd qAmb χAmb) e' ≅ pullback qAmb (e' ≫ χAmb) :=
    pasteEdgePb.isoPullback
  let fEdge : pullback (L.map p) e' ⟶ pullback qAmb (e' ≫ χAmb) :=
    baseChangeMap hw e' ≫ pasteEdge.hom
  have hfEdge_snd : fEdge ≫ pullback.snd qAmb (e' ≫ χAmb) = pullback.snd (L.map p) e' := by
    dsimp only [fEdge]
    rw [Category.assoc, pasteEdgePb.isoPullback_hom_snd]
    exact pullback.lift_snd _ _ _
  have hfEdge_fst : fEdge ≫ pullback.fst qAmb (e' ≫ χAmb) =
      pullback.fst (L.map p) e' ≫ f ≫ pullback.fst qAmb χAmb := by
    dsimp only [fEdge]
    rw [Category.assoc, pasteEdgePb.isoPullback_hom_fst, ← Category.assoc]
    dsimp only [baseChangeMap]
    rw [pullback.lift_fst, Category.assoc]
  have hPtComp (i : Fin 2) : edgeEndpointPoint e' i ≫ χAmb = edgeEndpointPoint (e' ≫ χAmb) i := by
    rw [SSet.const_comp]; rfl
  let fFib (i : Fin 2) :
      pullback (L.map p) (edgeEndpointPoint e' i) ⟶
        pullback qAmb (edgeEndpointPoint (e' ≫ χAmb) i) :=
    baseChangeMap hw (edgeEndpointPoint e' i) ≫
      (((IsPullback.of_hasPullback (pullback.snd qAmb χAmb) (edgeEndpointPoint e' i)).flip.paste_vert
        (IsPullback.of_hasPullback qAmb χAmb).flip).flip.isoPullback).hom ≫
      eqToHom (congrArg (fun t ↦ pullback qAmb t) (hPtComp i))
  have hFibAll : ∀ t : (Δ[0] : SSet.{u + 1}) ⟶ L.obj S,
      SimplicialMap.IsCategoricalEquivalence (baseChangeMap hw t) :=
    ((cartesianFibrationEquivalence_tfae hpL hqPb f hw hfCart).out 1 2).1 hfCat
  have hfFib_cat (i : Fin 2) : SSet.categoricalEquivalences (fFib i) :=
    SSet.categoricalEquivalences.comp_mem _ _
      (hFibAll (edgeEndpointPoint e' i)).categoricalEquivalences
      (SSet.categoricalEquivalences.comp_mem _ _
        (SSet.categoricalEquivalences.of_isIso _)
        (SSet.categoricalEquivalences.of_isIso _))
  have hfEdge_cart : ∀ a : (Δ[1] : SSet.{u + 1}) ⟶ pullback (L.map p) e',
      IsCartesianEdge (pullback.snd (L.map p) e') a →
        IsCartesianEdge (pullback.snd qAmb (e' ≫ χAmb)) (a ≫ fEdge) := by
    intro a ha
    have ha1 : IsCartesianEdge (L.map p) (a ≫ pullback.fst (L.map p) e') :=
      (hpL.isCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback (L.map p) e') a).1 ha
    have ha2 : IsCartesianEdge (pullback.snd qAmb χAmb) ((a ≫ pullback.fst (L.map p) e') ≫ f) :=
      hfCart _ ha1
    have ha3 : IsCartesianEdge qAmb (((a ≫ pullback.fst (L.map p) e') ≫ f) ≫ pullback.fst qAmb χAmb) :=
      (hqAmb.isCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback qAmb χAmb) _).1 ha2
    have hEq : (a ≫ fEdge) ≫ pullback.fst qAmb (e' ≫ χAmb) =
        ((a ≫ pullback.fst (L.map p) e') ≫ f) ≫ pullback.fst qAmb χAmb := by
      rw [Category.assoc, hfEdge_fst, Category.assoc, Category.assoc]
    exact isCartesianEdge_of_isPullback (IsPullback.of_hasPullback qAmb (e' ≫ χAmb)) _
      (hEq.symm ▸ ha3)
  have hfEdge_cat : SSet.categoricalEquivalences fEdge := by
    have hFib : ∀ s : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1],
        SimplicialMap.IsCategoricalEquivalence (baseChangeMap hfEdge_snd s) := by
      intro s
      let pbL_s := (IsPullback.of_hasPullback (pullback.snd (L.map p) e') s).flip.paste_vert
        (IsPullback.of_hasPullback (L.map p) e').flip |>.flip
      let isoL : pullback (pullback.snd (L.map p) e') s ≅ pullback (L.map p) (s ≫ e') :=
        pbL_s.isoPullback
      have hPasteSnd : pasteEdge.hom ≫ pullback.snd qAmb (e' ≫ χAmb) =
          pullback.snd (pullback.snd qAmb χAmb) e' := pasteEdgePb.isoPullback_hom_snd
      let pbR : IsPullback (pasteEdge.inv ≫ pullback.fst (pullback.snd qAmb χAmb) e')
          (pullback.snd qAmb (e' ≫ χAmb)) (pullback.snd qAmb χAmb) e' :=
        (IsPullback.of_hasPullback (pullback.snd qAmb χAmb) e').of_iso pasteEdge
          (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by simp) (by simp [hPasteSnd]) (by simp) (by simp)
      let pbR_s := (IsPullback.of_hasPullback (pullback.snd qAmb (e' ≫ χAmb)) s).flip.paste_vert
        pbR.flip |>.flip
      let isoR : pullback (pullback.snd qAmb (e' ≫ χAmb)) s ≅
          pullback (pullback.snd qAmb χAmb) (s ≫ e') :=
        pbR_s.isoPullback
      have hComm : baseChangeMap hfEdge_snd s ≫ isoR.hom =
          isoL.hom ≫ baseChangeMap hw (s ≫ e') := by
        apply pullback.hom_ext
        · calc (baseChangeMap hfEdge_snd s ≫ isoR.hom) ≫ pullback.fst (pullback.snd qAmb χAmb) (s ≫ e')
              = baseChangeMap hfEdge_snd s ≫
                  (pullback.fst (pullback.snd qAmb (e' ≫ χAmb)) s ≫
                    pasteEdge.inv ≫ pullback.fst (pullback.snd qAmb χAmb) e') := by
                rw [Category.assoc, pbR_s.isoPullback_hom_fst]
            _ = (baseChangeMap hfEdge_snd s ≫ pullback.fst (pullback.snd qAmb (e' ≫ χAmb)) s) ≫
                  pasteEdge.inv ≫ pullback.fst (pullback.snd qAmb χAmb) e' := by
                rw [← Category.assoc]
            _ = pullback.fst (pullback.snd (L.map p) e') s ≫
                  (baseChangeMap hw e' ≫ (pasteEdge.hom ≫ pasteEdge.inv)) ≫
                  pullback.fst (pullback.snd qAmb χAmb) e' := by
                rw [baseChangeMap_fst]; simp only [fEdge, Category.assoc]
            _ = pullback.fst (pullback.snd (L.map p) e') s ≫
                  (baseChangeMap hw e' ≫ pullback.fst (pullback.snd qAmb χAmb) e') := by
                rw [Iso.hom_inv_id, Category.comp_id]
            _ = (pullback.fst (pullback.snd (L.map p) e') s ≫ pullback.fst (L.map p) e') ≫ f := by
                rw [baseChangeMap_fst, ← Category.assoc]
            _ = (isoL.hom ≫ baseChangeMap hw (s ≫ e')) ≫
                  pullback.fst (pullback.snd qAmb χAmb) (s ≫ e') := by
                have hBase : baseChangeMap hw (s ≫ e') ≫ pullback.fst (pullback.snd qAmb χAmb) (s ≫ e') =
                    pullback.fst (L.map p) (s ≫ e') ≫ f := baseChangeMap_fst _ _
                have hL' : isoL.hom ≫ pullback.fst (L.map p) (s ≫ e') =
                    pullback.fst (pullback.snd (L.map p) e') s ≫ pullback.fst (L.map p) e' :=
                  pbL_s.isoPullback_hom_fst
                symm
                rw [Category.assoc, hBase, ← Category.assoc, hL']
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
      have hEq : baseChangeMap hfEdge_snd s = isoL.hom ≫ baseChangeMap hw (s ≫ e') ≫ isoR.inv :=
        calc baseChangeMap hfEdge_snd s
            = (baseChangeMap hfEdge_snd s ≫ isoR.hom) ≫ isoR.inv :=
                (Category.comp_id _).symm.trans
                  ((congrArg (baseChangeMap hfEdge_snd s ≫ ·) isoR.hom_inv_id.symm).trans
                    (Category.assoc _ _ _).symm)
          _ = (isoL.hom ≫ baseChangeMap hw (s ≫ e')) ≫ isoR.inv := congrArg (· ≫ isoR.inv) hComm
          _ = isoL.hom ≫ baseChangeMap hw (s ≫ e') ≫ isoR.inv := Category.assoc _ _ _
      rw [hEq]
      exact SSet.categoricalEquivalences.comp_mem _ _
        (SSet.categoricalEquivalences.of_isIso _)
        (SSet.categoricalEquivalences.comp_mem _ _
          (hFibAll (s ≫ e')).categoricalEquivalences
          (SSet.categoricalEquivalences.of_isIso _))
    have hEdgeEquiv : SimplicialMap.IsCategoricalEquivalence fEdge :=
      ((cartesianFibrationEquivalence_tfae hpEdge hqEdge fEdge hfEdge_snd hfEdge_cart).out 2 1).1 hFib
    exact hEdgeEquiv.categoricalEquivalences
  have hIncl (i : Fin 2) :
      ((SimplicialCorrespondence.edgeEndpointFiberIso (L.map p) e' i).inv ≫
          pullback.fst (pullback.snd (L.map p) e') _) ≫ fEdge =
        fFib i ≫ ((SimplicialCorrespondence.edgeEndpointFiberIso qAmb (e' ≫ χAmb) i).inv ≫
          pullback.fst (pullback.snd qAmb (e' ≫ χAmb)) _) := by
    apply pullback.hom_ext
    · have hL : ((SimplicialCorrespondence.edgeEndpointFiberIso (L.map p) e' i).inv ≫
            pullback.fst (pullback.snd (L.map p) e') _) ≫ pullback.fst (L.map p) e' =
          pullback.fst (L.map p) (edgeEndpointPoint e' i) :=
        (Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst (L.map p) e' i).symm).trans
            (Iso.inv_hom_id_assoc _ _))
      have hR : ((SimplicialCorrespondence.edgeEndpointFiberIso qAmb (e' ≫ χAmb) i).inv ≫
            pullback.fst (pullback.snd qAmb (e' ≫ χAmb)) _) ≫ pullback.fst qAmb (e' ≫ χAmb) =
          pullback.fst qAmb (edgeEndpointPoint (e' ≫ χAmb) i) :=
        (Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst qAmb (e' ≫ χAmb) i).symm).trans
            (Iso.inv_hom_id_assoc _ _))
      have hEq : ∀ {t₁ t₂ : (Δ[0] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u}}
          (h : t₁ = t₂),
          eqToHom (congrArg (fun t ↦ pullback qAmb t) h) ≫ pullback.fst qAmb t₂ =
            pullback.fst qAmb t₁ := by
        rintro _ _ rfl; exact Category.id_comp _
      have hPaste : (((IsPullback.of_hasPullback (pullback.snd qAmb χAmb)
          (edgeEndpointPoint e' i)).flip.paste_vert
          (IsPullback.of_hasPullback qAmb χAmb).flip).flip.isoPullback).hom ≫
          pullback.fst qAmb (edgeEndpointPoint e' i ≫ χAmb) =
          pullback.fst (pullback.snd qAmb χAmb) (edgeEndpointPoint e' i) ≫ pullback.fst qAmb χAmb :=
        IsPullback.isoPullback_hom_fst _
      have hBase : baseChangeMap hw (edgeEndpointPoint e' i) ≫
          pullback.fst (pullback.snd qAmb χAmb) (edgeEndpointPoint e' i) =
          pullback.fst (L.map p) (edgeEndpointPoint e' i) ≫ f :=
        baseChangeMap_fst hw (edgeEndpointPoint e' i)
      calc
        (((SimplicialCorrespondence.edgeEndpointFiberIso (L.map p) e' i).inv ≫
            pullback.fst (pullback.snd (L.map p) e') _) ≫ fEdge) ≫ pullback.fst qAmb (e' ≫ χAmb)
          = (((SimplicialCorrespondence.edgeEndpointFiberIso (L.map p) e' i).inv ≫
              pullback.fst (pullback.snd (L.map p) e') _) ≫ pullback.fst (L.map p) e') ≫
              f ≫ pullback.fst qAmb χAmb :=
                (Category.assoc _ _ _).trans
                  ((congrArg (_ ≫ ·) hfEdge_fst).trans (Category.assoc _ _ _).symm)
        _ = (pullback.fst (L.map p) (edgeEndpointPoint e' i) ≫ f) ≫ pullback.fst qAmb χAmb :=
              (congrArg (· ≫ _) hL).trans (Category.assoc _ _ _).symm
        _ = fFib i ≫ pullback.fst qAmb (edgeEndpointPoint (e' ≫ χAmb) i) := by
              dsimp only [fFib]
              symm
              rw [Category.assoc, Category.assoc, hEq (hPtComp i), hPaste, ← Category.assoc, hBase]
        _ = (fFib i ≫ ((SimplicialCorrespondence.edgeEndpointFiberIso qAmb (e' ≫ χAmb) i).inv ≫
              pullback.fst (pullback.snd qAmb (e' ≫ χAmb)) _)) ≫ pullback.fst qAmb (e' ≫ χAmb) :=
              (congrArg (fFib i ≫ ·) hR.symm).trans (Category.assoc _ _ _).symm
    · have hL : ((SimplicialCorrespondence.edgeEndpointFiberIso (L.map p) e' i).inv ≫
            pullback.fst (pullback.snd (L.map p) e') _) ≫ pullback.snd (L.map p) e' =
          SSet.const (stdSimplex.obj₀Equiv.symm i) :=
        (Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (pullback.condition (f := pullback.snd (L.map p) e')
            (g := SSet.const (stdSimplex.obj₀Equiv.symm i)))).trans
            (by rw [← Category.assoc, SSet.comp_const]))
      have hR : ((SimplicialCorrespondence.edgeEndpointFiberIso qAmb (e' ≫ χAmb) i).inv ≫
            pullback.fst (pullback.snd qAmb (e' ≫ χAmb)) _) ≫ pullback.snd qAmb (e' ≫ χAmb) =
          SSet.const (stdSimplex.obj₀Equiv.symm i) :=
        (Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (pullback.condition (f := pullback.snd qAmb (e' ≫ χAmb))
            (g := SSet.const (stdSimplex.obj₀Equiv.symm i)))).trans
            ((congrArg (_ ≫ ·) (SSet.comp_const _ _)).trans (SSet.comp_const _ _)))
      calc (((SimplicialCorrespondence.edgeEndpointFiberIso (L.map p) e' i).inv ≫
              pullback.fst (pullback.snd (L.map p) e') _) ≫ fEdge) ≫ pullback.snd qAmb (e' ≫ χAmb)
          = ((SimplicialCorrespondence.edgeEndpointFiberIso (L.map p) e' i).inv ≫
              pullback.fst (pullback.snd (L.map p) e') _) ≫ pullback.snd (L.map p) e' :=
              (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hfEdge_snd)
        _ = SSet.const (stdSimplex.obj₀Equiv.symm i) := hL
        _ = (fFib i ≫ ((SimplicialCorrespondence.edgeEndpointFiberIso qAmb (e' ≫ χAmb) i).inv ≫
              pullback.fst (pullback.snd qAmb (e' ≫ χAmb)) _)) ≫ pullback.snd qAmb (e' ≫ χAmb) :=
              (SSet.comp_const (fFib i) _).symm.trans
                ((congrArg (fFib i ≫ ·) hR.symm).trans (Category.assoc _ _ _).symm)
  let M₁ := ((IntervalCorrespondence.ofEdge qAmb (e' ≫ χAmb)).withTarget
    (fFib 1 ≫ (IntervalCorrespondence.ofEdge qAmb (e' ≫ χAmb)).target)
    (SSet.categoricalEquivalences.comp_mem _ _ (hfFib_cat 1)
      (IntervalCorrespondence.ofEdge qAmb (e' ≫ χAmb)).targetEquivalence)).withSource
    (fFib 0 ≫ (IntervalCorrespondence.ofEdge qAmb (e' ≫ χAmb)).source)
    (SSet.categoricalEquivalences.comp_mem _ _ (hfFib_cat 0)
      (IntervalCorrespondence.ofEdge qAmb (e' ≫ χAmb)).sourceEquivalence)
  have hM₁ : M₁.IsAssociatedRight g' :=
    (CartesianIntervalCorrespondence.isAssociatedRight_iff_of_equivalence
      (IntervalCorrespondence.ofEdge (L.map p) e') M₁ fEdge g' hfEdge_snd
      (by simpa only [M₁, IntervalCorrespondence.withSource, IntervalCorrespondence.withTarget,
        IntervalCorrespondence.sourceInclusion, IntervalCorrespondence.ofEdge, Category.assoc]
        using hIncl 0)
      (by simpa only [M₁, IntervalCorrespondence.withSource, IntervalCorrespondence.withTarget,
        IntervalCorrespondence.targetInclusion, IntervalCorrespondence.ofEdge, Category.assoc]
        using hIncl 1)
      hfEdge_cat hpEdge hqEdge).1 hg'
  have hHomG : AreHomotopic (g' ≫ fFib 0) (fFib 1 ≫ gUniv) := by
    have h1 := ((IntervalCorrespondence.ofEdge qAmb (e' ≫ χAmb)).withTarget
      (fFib 1 ≫ (IntervalCorrespondence.ofEdge qAmb (e' ≫ χAmb)).target)
      (SSet.categoricalEquivalences.comp_mem _ _ (hfFib_cat 1)
        (IntervalCorrespondence.ofEdge qAmb (e' ≫ χAmb)).targetEquivalence)).isAssociatedRight_withSource_comp_iff
      (fFib 0) (SSet.categoricalEquivalences.comp_mem _ _ (hfFib_cat 0)
        (IntervalCorrespondence.ofEdge qAmb (e' ≫ χAmb)).sourceEquivalence) g'
    have h2 := IntervalCorrespondence.isAssociatedRight_withTarget_comp_iff
      (IntervalCorrespondence.ofEdge qAmb (e' ≫ χAmb)) hqEdge (fFib 1)
      (SSet.categoricalEquivalences.comp_mem _ _ (hfFib_cat 1)
        (IntervalCorrespondence.ofEdge qAmb (e' ≫ χAmb)).targetEquivalence) hgUniv (g' ≫ fFib 0)
    exact h2.1 (h1.1 hM₁)
  have hCompIff : SSet.categoricalEquivalences g' ↔ SSet.categoricalEquivalences gUniv :=
    categoricalEquivalences_iff_of_homotopy_square (hfFib_cat 1) (hfFib_cat 0) hHomG
  exact hLiftIff.trans (hCompIff.trans hUnivIff.symm)

set_option backward.isDefEq.respectTransparency false in
/-- For any coCartesian fibration `p : E ⟶ S` classified by `χ : S↑ ⟶ catInfinity.{u}` and any
edge `e : Δ¹ ⟶ S`, the coCartesian pushforward functor `f` associated to `e` is a categorical
equivalence if and only if the edge functor `cocartesianEdgeFunctor χ e` represented by `χ` is a
categorical equivalence. -/
theorem ClassifiesAsCocartesian.categoricalEquivalences_edgeFunctor_iff {E S : SSet.{u}} {p : E ⟶ S}
    {χ : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ catInfinity.{u}}
    (hχ : ClassifiesAsCocartesian p χ) (e : (Δ[1] : SSet.{u}) ⟶ S)
    {f : pullback p (edgeEndpointPoint e 0) ⟶ pullback p (edgeEndpointPoint e 1)}
    (hf : (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft f) :
    SSet.categoricalEquivalences f ↔
      SSet.categoricalEquivalences (cocartesianEdgeFunctor χ e) := by
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  have hpOp : IsCartesianFibration (SSet.opFunctor.map p) := hχ.2.isCartesianFibration
  let : InnerFibration (SSet.opFunctor.map p) := hpOp.innerFibration
  let : InnerFibration p := (isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hχ.1 |>.1
  let eOp := oppositeEdge e
  have hPt (i : Fin 2) :
      (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map (edgeEndpointPoint e i) =
        edgeEndpointPoint eOp i.rev := by
    have h1 : edgeEndpointPoint e i = stdSimplex.δ i.rev ≫ e := by
      fin_cases i
      · exact edgeEndpointPoint_zero e
      · exact edgeEndpointPoint_one e
    have h2 : edgeEndpointPoint eOp i.rev = stdSimplex.δ i ≫ eOp := by
      fin_cases i
      · exact edgeEndpointPoint_one eOp
      · exact edgeEndpointPoint_zero eOp
    rw [h1, h2, SSet.opFunctor.map_comp]
    have hnat := LeanFormalizations.Quasicategories.stdSimplex_opIso_inv_naturality.{u}
      (SimplexCategory.δ i)
    rw [SimplexCategory.rev_map_δ] at hnat
    change stdSimplex.δ i ≫ (stdSimplex.opIso ⦋1⦌).inv =
      (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map (stdSimplex.δ i.rev) at hnat
    dsimp only [eOp, oppositeEdge]
    rw [← Category.assoc, ← hnat, Category.assoc]
  let fibOpPb (i : Fin 2) : IsPullback
      (SSet.opFunctor.map (pullback.fst p (edgeEndpointPoint e i)))
      (SSet.opFunctor.map (pullback.snd p (edgeEndpointPoint e i)) ≫ (stdSimplex.opIso ⦋0⦌).hom)
      (SSet.opFunctor.map p) (edgeEndpointPoint eOp i.rev) :=
    ((IsPullback.of_hasPullback p (edgeEndpointPoint e i)).map SSet.opFunctor).of_iso
      (Iso.refl _) (Iso.refl _) (stdSimplex.opIso ⦋0⦌) (Iso.refl _)
      (by simp) (by simp) (by simp)
      (by simp [← hPt i])
  let fibOpIso (i : Fin 2) :
      (pullback p (edgeEndpointPoint e i)).op ≅
        pullback (SSet.opFunctor.map p) (edgeEndpointPoint eOp i.rev) :=
    (fibOpPb i).isoPullback
  let edgeOpPb : IsPullback
      (SSet.opFunctor.map (pullback.fst p e))
      (SSet.opFunctor.map (pullback.snd p e) ≫ (stdSimplex.opIso ⦋1⦌).hom)
      (SSet.opFunctor.map p) eOp :=
    ((IsPullback.of_hasPullback p e).map SSet.opFunctor).of_iso
      (Iso.refl _) (Iso.refl _) (stdSimplex.opIso ⦋1⦌) (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp [eOp, oppositeEdge])
  let edgeOpIso : (pullback p e).op ≅ pullback (SSet.opFunctor.map p) eOp :=
    edgeOpPb.isoPullback
  have hEdge_fst : edgeOpIso.hom ≫ pullback.fst (SSet.opFunctor.map p) eOp =
      SSet.opFunctor.map (pullback.fst p e) := edgeOpPb.isoPullback_hom_fst
  have hEdge_snd : edgeOpIso.hom ≫ pullback.snd (SSet.opFunctor.map p) eOp =
      (IntervalCorrespondence.ofEdge p e).opposite.projection := edgeOpPb.isoPullback_hom_snd
  have hFib_fst (i : Fin 2) :
      (fibOpIso i).hom ≫ pullback.fst (SSet.opFunctor.map p) (edgeEndpointPoint eOp i.rev) =
        SSet.opFunctor.map (pullback.fst p (edgeEndpointPoint e i)) :=
    (fibOpPb i).isoPullback_hom_fst
  let Mop := (IntervalCorrespondence.ofEdge p e).opposite
  let Mtarget := IntervalCorrespondence.ofEdge (SSet.opFunctor.map p) eOp
  have hSrc : Mop.sourceInclusion ≫ edgeOpIso.hom =
      (fibOpIso 1).hom ≫ Mtarget.sourceInclusion := by
    apply pullback.hom_ext
    · have hL : (IntervalCorrespondence.ofEdge p e).targetInclusion ≫ pullback.fst p e =
          pullback.fst p (edgeEndpointPoint e 1) := by
        change ((SimplicialCorrespondence.edgeEndpointFiberIso p e 1).inv ≫
          pullback.fst (pullback.snd p e) _) ≫ pullback.fst p e = _
        rw [Category.assoc, ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst,
          Iso.inv_hom_id_assoc]
      have hR : Mtarget.sourceInclusion ≫ pullback.fst (SSet.opFunctor.map p) eOp =
          pullback.fst (SSet.opFunctor.map p) (edgeEndpointPoint eOp 0) := by
        change ((SimplicialCorrespondence.edgeEndpointFiberIso (SSet.opFunctor.map p) eOp 0).inv ≫
          pullback.fst (pullback.snd (SSet.opFunctor.map p) eOp) _) ≫
          pullback.fst (SSet.opFunctor.map p) eOp = _
        rw [Category.assoc, ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst,
          Iso.inv_hom_id_assoc]
      calc (Mop.sourceInclusion ≫ edgeOpIso.hom) ≫ pullback.fst (SSet.opFunctor.map p) eOp
          = Mop.sourceInclusion ≫ SSet.opFunctor.map (pullback.fst p e) := by
              rw [Category.assoc, hEdge_fst]
        _ = SSet.opFunctor.map ((IntervalCorrespondence.ofEdge p e).targetInclusion ≫
              pullback.fst p e) := by
              rw [IntervalCorrespondence.opposite_sourceInclusion, ← Functor.map_comp]
        _ = (fibOpIso 1).hom ≫ pullback.fst (SSet.opFunctor.map p) (edgeEndpointPoint eOp 0) := by
              rw [hL]; exact (hFib_fst 1).symm
        _ = ((fibOpIso 1).hom ≫ Mtarget.sourceInclusion) ≫
              pullback.fst (SSet.opFunctor.map p) eOp := by
              rw [Category.assoc, hR]
    · have hL : Mop.sourceInclusion ≫ Mop.projection =
          SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
        change (Mop.source ≫ pullback.fst Mop.projection _) ≫ Mop.projection = _
        rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const]
      have hR : Mtarget.sourceInclusion ≫ Mtarget.projection =
          SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
        change (Mtarget.source ≫ pullback.fst Mtarget.projection _) ≫ Mtarget.projection = _
        rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const]
      calc (Mop.sourceInclusion ≫ edgeOpIso.hom) ≫ pullback.snd (SSet.opFunctor.map p) eOp
          = Mop.sourceInclusion ≫ Mop.projection := by rw [Category.assoc, hEdge_snd]
        _ = SSet.const (stdSimplex.obj₀Equiv.symm 0) := hL
        _ = (fibOpIso 1).hom ≫ (Mtarget.sourceInclusion ≫ Mtarget.projection) := by
              rw [hR, SSet.comp_const]
        _ = ((fibOpIso 1).hom ≫ Mtarget.sourceInclusion) ≫
              pullback.snd (SSet.opFunctor.map p) eOp := by
              change (fibOpIso 1).hom ≫ (Mtarget.sourceInclusion ≫ pullback.snd (SSet.opFunctor.map p) eOp) = _
              rw [← Category.assoc]
  have hTgt : Mop.targetInclusion ≫ edgeOpIso.hom =
      (fibOpIso 0).hom ≫ Mtarget.targetInclusion := by
    apply pullback.hom_ext
    · have hL : (IntervalCorrespondence.ofEdge p e).sourceInclusion ≫ pullback.fst p e =
          pullback.fst p (edgeEndpointPoint e 0) := by
        change ((SimplicialCorrespondence.edgeEndpointFiberIso p e 0).inv ≫
          pullback.fst (pullback.snd p e) _) ≫ pullback.fst p e = _
        rw [Category.assoc, ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst,
          Iso.inv_hom_id_assoc]
      have hR : Mtarget.targetInclusion ≫ pullback.fst (SSet.opFunctor.map p) eOp =
          pullback.fst (SSet.opFunctor.map p) (edgeEndpointPoint eOp 1) := by
        change ((SimplicialCorrespondence.edgeEndpointFiberIso (SSet.opFunctor.map p) eOp 1).inv ≫
          pullback.fst (pullback.snd (SSet.opFunctor.map p) eOp) _) ≫
          pullback.fst (SSet.opFunctor.map p) eOp = _
        rw [Category.assoc, ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst,
          Iso.inv_hom_id_assoc]
      calc (Mop.targetInclusion ≫ edgeOpIso.hom) ≫ pullback.fst (SSet.opFunctor.map p) eOp
          = Mop.targetInclusion ≫ SSet.opFunctor.map (pullback.fst p e) := by
              rw [Category.assoc, hEdge_fst]
        _ = SSet.opFunctor.map ((IntervalCorrespondence.ofEdge p e).sourceInclusion ≫
              pullback.fst p e) := by
              rw [IntervalCorrespondence.opposite_targetInclusion, ← Functor.map_comp]
        _ = (fibOpIso 0).hom ≫ pullback.fst (SSet.opFunctor.map p) (edgeEndpointPoint eOp 1) := by
              rw [hL]; exact (hFib_fst 0).symm
        _ = ((fibOpIso 0).hom ≫ Mtarget.targetInclusion) ≫
              pullback.fst (SSet.opFunctor.map p) eOp := by
              rw [Category.assoc, hR]
    · have hL : Mop.targetInclusion ≫ Mop.projection =
          SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
        change (Mop.target ≫ pullback.fst Mop.projection _) ≫ Mop.projection = _
        rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const]
      have hR : Mtarget.targetInclusion ≫ Mtarget.projection =
          SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
        change (Mtarget.target ≫ pullback.fst Mtarget.projection _) ≫ Mtarget.projection = _
        rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const]
      calc (Mop.targetInclusion ≫ edgeOpIso.hom) ≫ pullback.snd (SSet.opFunctor.map p) eOp
          = Mop.targetInclusion ≫ Mop.projection := by rw [Category.assoc, hEdge_snd]
        _ = SSet.const (stdSimplex.obj₀Equiv.symm 1) := hL
        _ = (fibOpIso 0).hom ≫ (Mtarget.targetInclusion ≫ Mtarget.projection) := by
              rw [hR, SSet.comp_const]
        _ = ((fibOpIso 0).hom ≫ Mtarget.targetInclusion) ≫
              pullback.snd (SSet.opFunctor.map p) eOp := by
              change (fibOpIso 0).hom ≫ (Mtarget.targetInclusion ≫ pullback.snd (SSet.opFunctor.map p) eOp) = _
              rw [← Category.assoc]
  have hfOp : Mop.IsAssociatedRight (SSet.opFunctor.map f) :=
    ((IntervalCorrespondence.ofEdge p e).isAssociatedRight_opposite_iff f).2 hf
  let gOp : pullback (SSet.opFunctor.map p) (edgeEndpointPoint eOp 1) ⟶
      pullback (SSet.opFunctor.map p) (edgeEndpointPoint eOp 0) :=
    (fibOpIso 0).inv ≫ SSet.opFunctor.map f ≫ (fibOpIso 1).hom
  have hgOp : Mtarget.IsAssociatedRight gOp := by
    obtain ⟨G, hG⟩ := hfOp
    let H : pullback (SSet.opFunctor.map p) (edgeEndpointPoint eOp 1) ⊗ (Δ[1] : SSet.{u}) ⟶
        pullback (SSet.opFunctor.map p) eOp :=
      ((fibOpIso 0).inv ▷ (Δ[1] : SSet.{u})) ≫ G.hom ≫ edgeOpIso.hom
    have hFaceW (i : Fin 2) :
        IntervalCorrespondence.intervalFace (pullback (SSet.opFunctor.map p) (edgeEndpointPoint eOp 1)) i ≫
            ((fibOpIso 0).inv ▷ (Δ[1] : SSet.{u})) =
          (fibOpIso 0).inv ≫ IntervalCorrespondence.intervalFace _ i := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [IntervalCorrespondence.intervalFace]
      · simp [IntervalCorrespondence.intervalFace, SSet.comp_const]
    have hEdgeW (y : (pullback (SSet.opFunctor.map p) (edgeEndpointPoint eOp 1)) _⦋0⦌) :
        IntervalCorrespondence.intervalEdge y ≫ ((fibOpIso 0).inv ▷ (Δ[1] : SSet.{u})) =
          IntervalCorrespondence.intervalEdge (((fibOpIso 0).inv).app (op ⦋0⦌) y) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
      · simp [IntervalCorrespondence.intervalEdge]
    refine ⟨⟨H, ?_, ?_, ?_⟩, fun y ↦ ?_⟩
    · calc H ≫ Mtarget.projection
          = ((fibOpIso 0).inv ▷ (Δ[1] : SSet.{u})) ≫ G.hom ≫ Mop.projection := by
              dsimp only [H, Mtarget, IntervalCorrespondence.ofEdge]
              rw [Category.assoc, Category.assoc, hEdge_snd]
        _ = snd _ Δ[1] := by rw [G.over, whiskerRight_snd]
    · calc IntervalCorrespondence.intervalFace _ 0 ≫ H
          = (fibOpIso 0).inv ≫ (IntervalCorrespondence.intervalFace _ 0 ≫ G.hom) ≫ edgeOpIso.hom := by
              dsimp only [H]
              rw [← Category.assoc, hFaceW 0, Category.assoc, Category.assoc]
        _ = (fibOpIso 0).inv ≫ SSet.opFunctor.map f ≫ (Mop.sourceInclusion ≫ edgeOpIso.hom) := by
              rw [G.atSource]; simp only [Category.assoc]
        _ = gOp ≫ Mtarget.sourceInclusion := by
              rw [hSrc]; simp only [gOp, Category.assoc]
    · calc IntervalCorrespondence.intervalFace _ 1 ≫ H
          = (fibOpIso 0).inv ≫ (IntervalCorrespondence.intervalFace _ 1 ≫ G.hom) ≫ edgeOpIso.hom := by
              dsimp only [H]
              rw [← Category.assoc, hFaceW 1, Category.assoc, Category.assoc]
        _ = (fibOpIso 0).inv ≫ (Mop.targetInclusion ≫ edgeOpIso.hom) := by
              rw [G.atTarget]
        _ = Mtarget.targetInclusion := by
              rw [hTgt, Iso.inv_hom_id_assoc]
    · have hPb : IsPullback edgeOpIso.inv (pullback.snd (SSet.opFunctor.map p) eOp)
          Mop.projection (𝟙 _) :=
        IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, Iso.inv_comp_eq, hEdge_snd]⟩
      have hEq : (IntervalCorrespondence.intervalEdge y ≫ H) ≫ edgeOpIso.inv =
          IntervalCorrespondence.intervalEdge (((fibOpIso 0).inv).app (op ⦋0⦌) y) ≫ G.hom := by
        calc (IntervalCorrespondence.intervalEdge y ≫ H) ≫ edgeOpIso.inv
            = (IntervalCorrespondence.intervalEdge y ≫ ((fibOpIso 0).inv ▷ (Δ[1] : SSet.{u}))) ≫
                G.hom ≫ (edgeOpIso.hom ≫ edgeOpIso.inv) := by
              simp only [H, Category.assoc]
          _ = IntervalCorrespondence.intervalEdge (((fibOpIso 0).inv).app (op ⦋0⦌) y) ≫ G.hom := by
              rw [hEdgeW y, Iso.hom_inv_id, Category.comp_id]
      exact isCartesianEdge_of_isPullback hPb _ (hEq.symm ▸ hG _)
  have hCartIff := hχ.2.categoricalEquivalences_edgeFunctor_iff eOp hgOp
  have hOpIff : SSet.categoricalEquivalences f ↔ SSet.categoricalEquivalences gOp := by
    refine (SSet.categoricalEquivalences_op_iff f).symm.trans ?_
    constructor
    · intro h
      exact SSet.categoricalEquivalences.comp_mem _ _
        (SSet.categoricalEquivalences.of_isIso _)
        (SSet.categoricalEquivalences.comp_mem _ _ h (SSet.categoricalEquivalences.of_isIso _))
    · intro h
      have hEq : SSet.opFunctor.map f = (fibOpIso 0).hom ≫ gOp ≫ (fibOpIso 1).inv := by
        simp only [gOp, Iso.hom_inv_id_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [hEq]
      exact SSet.categoricalEquivalences.comp_mem _ _
        (SSet.categoricalEquivalences.of_isIso _)
        (SSet.categoricalEquivalences.comp_mem _ _ h (SSet.categoricalEquivalences.of_isIso _))
  exact hOpIff.trans hCartIff

/-- **HTT Warning 3.3.2.4 (arbitrary base compatibility).** Given a biCartesian fibration
`p : E ⟶ S` equipped with a Cartesian classifying functor `χCart : S↑ ⟶ catInfinity.{u}.op` and
a coCartesian classifying functor `χCocart : S↑ ⟶ catInfinity.{u}`, for every edge `e : Δ¹ ⟶ S`,
any coCartesian pushforward `e_!` and Cartesian pullback `e^*` satisfy `e_! ⊣ e^*`, and all four
associated functors (`e_!`, `e^*`, `cartesianEdgeFunctor χCart e`,
`cocartesianEdgeFunctor χCocart e`) are simultaneously categorical equivalences or non-equivalences. -/
theorem dualClassifications_edge_equivalences_tfae {E S : SSet.{u}} {p : E ⟶ S}
    (hp : IsBicartesianFibration p)
    {χCart : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ catInfinity.{u}.op}
    {χCocart : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ catInfinity.{u}}
    (hCart : ClassifiesAsCartesian p χCart) (hCocart : ClassifiesAsCocartesian p χCocart)
    (e : (Δ[1] : SSet.{u}) ⟶ S)
    {e_shriek : pullback p (edgeEndpointPoint e 0) ⟶ pullback p (edgeEndpointPoint e 1)}
    {e_star : pullback p (edgeEndpointPoint e 1) ⟶ pullback p (edgeEndpointPoint e 0)}
    (hl : (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft e_shriek)
    (hr : (IntervalCorrespondence.ofEdge p e).IsAssociatedRight e_star) :
    IsQuasicategoryLeftAdjoint e_shriek e_star ∧
    List.TFAE
      [SSet.categoricalEquivalences e_shriek,
        SSet.categoricalEquivalences e_star,
        SSet.categoricalEquivalences (cartesianEdgeFunctor χCart e),
        SSet.categoricalEquivalences (cocartesianEdgeFunctor χCocart e)] := by
  refine ⟨hp.isQuasicategoryLeftAdjoint_of_associated e hl hr, ?_⟩
  have h12 := hp.categoricalEquivalences_associatedLeft_iff_associatedRight e hl hr
  have h23 := hCart.categoricalEquivalences_edgeFunctor_iff e hr
  have h14 := hCocart.categoricalEquivalences_edgeFunctor_iff e hl
  tfae_finish

/-! ### Section 4: Explicit asymmetric biCartesian witness (`σ₁ : Δ² ⟶ Δ¹`) -/

/-- The concrete asymmetric biCartesian fibration `σ₁ : Δ[2] ⟶ Δ[1]`, sending `0 ↦ 0` and
`1, 2 ↦ 1`. Its strict fibers are `Δ⁰` (over `0`) and `Δ¹` (over `1`). -/
abbrev asymmetricProjection : (Δ[2] : SSet.{u}) ⟶ Δ[1] :=
  stdSimplex.σ (1 : Fin 2)

private def uliftSigmaOrderHom (k : Fin 2) : ULift.{u} (Fin 3) →o ULift.{u} (Fin 2) where
  toFun x := ULift.up ((SimplexCategory.σ k).toOrderHom x.down)
  monotone' _ _ h := (SimplexCategory.σ k).toOrderHom.monotone h

private theorem stdSimplex_σ_eq_nerveMap (k : Fin 2) :
    (stdSimplex.σ k : (Δ[2] : SSet.{u}) ⟶ Δ[1]) =
      (stdSimplex.isoNerve 2).hom ≫
        nerveMap (uliftSigmaOrderHom.{u} k).monotone.functor ≫
        (stdSimplex.isoNerve 1).inv := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  apply stdSimplex.ext
  intro j
  rfl

private theorem isCartesianFibration_stdSimplex_σ_one :
    IsCartesianFibration (stdSimplex.σ (1 : Fin 2) : (Δ[2] : SSet.{u}) ⟶ Δ[1]) := by
  have hFib : (uliftSigmaOrderHom.{u} 1).monotone.functor.IsFibered := by
    apply isFibered_orderHom_of_exists_greatest
    intro ⟨b⟩ ⟨k⟩ hk
    have hk' : k ≤ (SimplexCategory.σ (1 : Fin 2)).toOrderHom b := hk
    by_cases h : k = (SimplexCategory.σ (1 : Fin 2)).toOrderHom b
    · exact ⟨⟨b⟩, le_rfl, congrArg ULift.up h.symm, fun _ hx _ ↦ hx⟩
    · refine ⟨⟨0⟩, Fin.zero_le b, ?_, ?_⟩
      · apply congrArg ULift.up
        fin_cases b <;> fin_cases k <;> simp_all [SimplexCategory.σ, Fin.predAbove]
      · rintro ⟨x⟩ _ hx
        have hx0 : (SimplexCategory.σ (1 : Fin 2)).toOrderHom x ≤
            (SimplexCategory.σ (1 : Fin 2)).toOrderHom 0 := hx
        change x ≤ (0 : Fin 3)
        fin_cases x <;> simp_all [SimplexCategory.σ, Fin.predAbove]
  rw [stdSimplex_σ_eq_nerveMap 1]
  exact isCartesianFibration_comp (isCartesianFibration_of_isIso _)
    (isCartesianFibration_comp ((isCartesianFibration_nerveMap_iff_isFibered _).2 hFib)
      (isCartesianFibration_of_isIso _))

private theorem isCartesianFibration_stdSimplex_σ_zero :
    IsCartesianFibration (stdSimplex.σ (0 : Fin 2) : (Δ[2] : SSet.{u}) ⟶ Δ[1]) := by
  have hFib : (uliftSigmaOrderHom.{u} 0).monotone.functor.IsFibered := by
    apply isFibered_orderHom_of_exists_greatest
    intro ⟨b⟩ ⟨k⟩ hk
    have hk' : k ≤ (SimplexCategory.σ (0 : Fin 2)).toOrderHom b := hk
    by_cases h : k = (SimplexCategory.σ (0 : Fin 2)).toOrderHom b
    · exact ⟨⟨b⟩, le_rfl, congrArg ULift.up h.symm, fun _ hx _ ↦ hx⟩
    · refine ⟨⟨1⟩, ?_, ?_, ?_⟩
      · change (1 : Fin 3) ≤ b
        fin_cases b <;> fin_cases k <;> simp_all [SimplexCategory.σ, Fin.predAbove]
      · apply congrArg ULift.up
        fin_cases b <;> fin_cases k <;> simp_all [SimplexCategory.σ, Fin.predAbove]
      · rintro ⟨x⟩ _ hx
        have hx0 : (SimplexCategory.σ (0 : Fin 2)).toOrderHom x ≤
            (SimplexCategory.σ (0 : Fin 2)).toOrderHom 1 := hx
        change x ≤ (1 : Fin 3)
        fin_cases x <;> simp_all [SimplexCategory.σ, Fin.predAbove]
  rw [stdSimplex_σ_eq_nerveMap 0]
  exact isCartesianFibration_comp (isCartesianFibration_of_isIso _)
    (isCartesianFibration_comp ((isCartesianFibration_nerveMap_iff_isFibered _).2 hFib)
      (isCartesianFibration_of_isIso _))

/-- `asymmetricProjection : Δ[2] ⟶ Δ[1]` is a Cartesian fibration. -/
theorem isCartesianFibration_asymmetricProjection :
    IsCartesianFibration asymmetricProjection.{u} :=
  isCartesianFibration_stdSimplex_σ_one

/-- `asymmetricProjection : Δ[2] ⟶ Δ[1]` is a coCartesian fibration. -/
theorem isCocartesianFibration_asymmetricProjection :
    IsCocartesianFibration asymmetricProjection.{u} := by
  change IsCartesianFibration (SSet.opFunctor.map asymmetricProjection.{u})
  have hRev : SimplexCategory.rev.map (SimplexCategory.σ (0 : Fin 2)) =
      SimplexCategory.σ (1 : Fin 2) := by
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    fin_cases i <;> decide
  have hNat := LeanFormalizations.Quasicategories.stdSimplex_opIso_inv_naturality.{u}
    (SimplexCategory.σ (0 : Fin 2))
  rw [hRev] at hNat
  have hEq : SSet.opFunctor.map asymmetricProjection.{u} =
      (stdSimplex.opIso ⦋2⦌).hom ≫ stdSimplex.σ (0 : Fin 2) ≫ (stdSimplex.opIso ⦋1⦌).inv := by
    change SSet.opFunctor.map (stdSimplex.σ (1 : Fin 2)) = _
    rw [← Category.assoc, Iso.eq_comp_inv]
    calc SSet.opFunctor.map (stdSimplex.σ (1 : Fin 2)) ≫ (stdSimplex.opIso ⦋1⦌).hom
        = (stdSimplex.opIso ⦋2⦌).hom ≫ ((stdSimplex.opIso ⦋2⦌).inv ≫
            SSet.opFunctor.map (stdSimplex.σ (1 : Fin 2))) ≫ (stdSimplex.opIso ⦋1⦌).hom := by
          simp only [Iso.hom_inv_id_assoc, Category.assoc]
      _ = (stdSimplex.opIso ⦋2⦌).hom ≫ stdSimplex.σ (0 : Fin 2) := by
          have hNat' : (stdSimplex.opIso ⦋2⦌).inv ≫ SSet.opFunctor.map (stdSimplex.σ (1 : Fin 2)) =
              stdSimplex.σ (0 : Fin 2) ≫ (stdSimplex.opIso ⦋1⦌).inv := hNat.symm
          rw [hNat', Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hEq]
  exact isCartesianFibration_comp (isCartesianFibration_of_isIso _)
    (isCartesianFibration_comp isCartesianFibration_stdSimplex_σ_zero
      (isCartesianFibration_of_isIso _))

/-- `asymmetricProjection : Δ[2] ⟶ Δ[1]` is a biCartesian fibration. -/
theorem isBicartesianFibration_asymmetricProjection :
    IsBicartesianFibration asymmetricProjection.{u} :=
  ⟨isCartesianFibration_asymmetricProjection, isCocartesianFibration_asymmetricProjection⟩

/-- The strict fiber of `asymmetricProjection` over `0 ∈ Δ[1]` is isomorphic to `Δ[0]`. -/
@[expose] def asymmetricFiberZeroIso :
    correspondenceFiber asymmetricProjection.{u} 0 ≅ Δ[0] := by
  let incl : (Δ[0] : SSet.{u}) ⟶ Δ[2] := SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3))
  have hComm : incl ≫ asymmetricProjection.{u} =
      𝟙 (Δ[0] : SSet.{u}) ≫ SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    apply stdSimplex.ext
    intro j
    change (SimplexCategory.σ (1 : Fin 2)).toOrderHom (0 : Fin 3) = 0
    decide
  let cone := PullbackCone.mk incl (𝟙 (Δ[0] : SSet.{u})) hComm
  let pb : IsPullback incl (𝟙 (Δ[0] : SSet.{u})) asymmetricProjection.{u}
      (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) :=
    IsPullback.of_isLimit (PullbackCone.isLimitAux' cone fun s ↦ by
      refine ⟨s.snd, ?_, Category.comp_id _, fun _ hm₂ ↦ by
        change _ ≫ 𝟙 (Δ[0] : SSet.{u}) = s.snd at hm₂
        rwa [Category.comp_id] at hm₂⟩
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      intro x
      apply stdSimplex.ext
      intro j
      have hCond := congrArg (fun f : s.pt ⟶ Δ[1] ↦ (f.app d x).down.toOrderHom j) s.condition
      change (SimplexCategory.σ (1 : Fin 2)).toOrderHom ((s.fst.app d x).down.toOrderHom j) = 0 at hCond
      have h0 : (s.fst.app d x).down.toOrderHom j = 0 := by
        generalize (s.fst.app d x).down.toOrderHom j = v at hCond ⊢
        fin_cases v <;> simp_all [SimplexCategory.σ, Fin.predAbove]
      exact h0.symm)
  exact pb.isoPullback.symm

/-- The strict fiber of `asymmetricProjection` over `1 ∈ Δ[1]` is isomorphic to `Δ[1]`. -/
@[expose] def asymmetricFiberOneIso :
    correspondenceFiber asymmetricProjection.{u} 1 ≅ Δ[1] := by
  let incl : (Δ[1] : SSet.{u}) ⟶ Δ[2] := stdSimplex.δ (0 : Fin 3)
  let toPt : (Δ[1] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
  have hComm : incl ≫ asymmetricProjection.{u} =
      toPt ≫ SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    apply stdSimplex.ext
    intro j
    change (SimplexCategory.σ (1 : Fin 2)).toOrderHom
      ((SimplexCategory.δ (0 : Fin 3)).toOrderHom (x.down.toOrderHom j)) = 1
    generalize x.down.toOrderHom j = v
    fin_cases v <;> decide
  let cone := PullbackCone.mk incl toPt hComm
  let pb : IsPullback incl toPt asymmetricProjection.{u}
      (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) :=
    IsPullback.of_isLimit (PullbackCone.isLimitAux' cone fun s ↦ by
      let toOne : Fin 3 → Fin 2 := fun v ↦ if v = 1 then 0 else 1
      let liftMap : s.pt ⟶ Δ[1] :=
        { app := fun d ↦ TypeCat.ofHom fun x ↦ ULift.up (SimplexCategory.Hom.mk
            { toFun := fun j ↦ toOne ((s.fst.app d x).down.toOrderHom j)
              monotone' := fun i j hij ↦ by
                have hle := (s.fst.app d x).down.toOrderHom.monotone hij
                have hi := congrArg (fun f : s.pt ⟶ Δ[1] ↦ (f.app d x).down.toOrderHom i) s.condition
                have hj := congrArg (fun f : s.pt ⟶ Δ[1] ↦ (f.app d x).down.toOrderHom j) s.condition
                change (SimplexCategory.σ (1 : Fin 2)).toOrderHom ((s.fst.app d x).down.toOrderHom i) = 1 at hi
                change (SimplexCategory.σ (1 : Fin 2)).toOrderHom ((s.fst.app d x).down.toOrderHom j) = 1 at hj
                have hmono : ∀ a b : Fin 3, a ≤ b →
                    (SimplexCategory.σ (1 : Fin 2)).toOrderHom a = 1 →
                    (SimplexCategory.σ (1 : Fin 2)).toOrderHom b = 1 →
                    toOne a ≤ toOne b := by decide
                exact hmono _ _ hle hi hj })
          naturality := fun d₁ d₂ φ ↦ by
            ext x
            apply stdSimplex.ext
            intro j
            have hNat := congrArg (fun y : (Δ[2] : SSet.{u}).obj d₂ ↦ y.down.toOrderHom j)
              (ConcreteCategory.congr_hom (s.fst.naturality φ) x)
            exact congrArg toOne hNat }
      refine ⟨liftMap, ?_, stdSimplex.isTerminalObj₀.hom_ext _ _, ?_⟩
      · apply SSet.hom_ext
        intro d
        apply ConcreteCategory.hom_ext
        intro x
        apply stdSimplex.ext
        intro j
        have hCond := congrArg (fun f : s.pt ⟶ Δ[1] ↦ (f.app d x).down.toOrderHom j) s.condition
        change (SimplexCategory.σ (1 : Fin 2)).toOrderHom ((s.fst.app d x).down.toOrderHom j) = 1 at hCond
        change (SimplexCategory.δ (0 : Fin 3)).toOrderHom (toOne ((s.fst.app d x).down.toOrderHom j)) =
          (s.fst.app d x).down.toOrderHom j
        generalize (s.fst.app d x).down.toOrderHom j = v at hCond ⊢
        fin_cases v <;> simp_all [toOne, SimplexCategory.σ, SimplexCategory.δ, Fin.predAbove, Fin.succAbove]
      · intro m hm₁ _
        apply SSet.hom_ext
        intro d
        apply ConcreteCategory.hom_ext
        intro x
        apply stdSimplex.ext
        intro j
        have hEq := congrArg (fun f : s.pt ⟶ Δ[2] ↦ (f.app d x).down.toOrderHom j) hm₁
        change (SimplexCategory.δ (0 : Fin 3)).toOrderHom ((m.app d x).down.toOrderHom j) =
          (s.fst.app d x).down.toOrderHom j at hEq
        change (m.app d x).down.toOrderHom j = toOne ((s.fst.app d x).down.toOrderHom j)
        rw [← hEq]
        generalize (m.app d x).down.toOrderHom j = v
        fin_cases v <;> decide)
  exact pb.isoPullback.symm

/-- No map `Δ[0] ⟶ Δ[1]` is a categorical equivalence (since `Ho(Δ[1]) ≃ Fin 2` has two
non-isomorphic objects while `Ho(Δ[0])` has one). -/
theorem not_categoricalEquivalences_from_deltaZero_to_deltaOne
    (f : (Δ[0] : SSet.{u}) ⟶ Δ[1]) : ¬ SSet.categoricalEquivalences f := by
  intro hf
  have hEq : (mapHomotopyCategory f).IsEquivalence :=
    isEquivalence_hoFunctor_map_of_categoricalEquivalences hf
  obtain ⟨a₀, ⟨iso₀⟩⟩ := Functor.EssSurj.mem_essImage (F := mapHomotopyCategory f)
    (HomotopyCategory.mk (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
  obtain ⟨a₁, ⟨iso₁⟩⟩ := Functor.EssSurj.mem_essImage (F := mapHomotopyCategory f)
    (HomotopyCategory.mk (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))
  have ha : a₀ = a₁ := by
    induction a₀ using HomotopyCategory.rec with
    | mk x₀ =>
      induction a₁ using HomotopyCategory.rec with
      | mk x₁ =>
        exact congrArg HomotopyCategory.mk
          (stdSimplex.ext x₀ x₁ fun j ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm)
  have hIso : HomotopyCategory.mk (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≅
      HomotopyCategory.mk (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) :=
    iso₁.symm ≪≫ eqToIso (congrArg (mapHomotopyCategory f).obj ha.symm) ≪≫ iso₀
  obtain ⟨e, _⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom hIso.hom
  have h0 : e.edge.down.toOrderHom 0 = 1 :=
    congrArg (fun x : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ x.down.toOrderHom 0) e.src_eq
  have h1 : e.edge.down.toOrderHom 1 = 0 :=
    congrArg (fun x : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ x.down.toOrderHom 0) e.tgt_eq
  have hmono : e.edge.down.toOrderHom 0 ≤ e.edge.down.toOrderHom 1 :=
    e.edge.down.toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)
  rw [h0, h1] at hmono
  exact (by decide : ¬ ((1 : Fin 2) ≤ 0)) hmono

/-- No map `Δ[1] ⟶ Δ[0]` is a categorical equivalence. -/
theorem not_categoricalEquivalences_from_deltaOne_to_deltaZero
    (g : (Δ[1] : SSet.{u}) ⟶ Δ[0]) : ¬ SSet.categoricalEquivalences g := by
  intro hg
  obtain ⟨f, hA, hB⟩ := (SSet.categoricalEquivalences_iff_exists_inverse g).1 hg
  have hf : SSet.categoricalEquivalences f :=
    (SSet.categoricalEquivalences_iff_exists_inverse f).2 ⟨g, hB, hA⟩
  exact not_categoricalEquivalences_from_deltaZero_to_deltaOne f hf

/-- Neither direction between the strict fibers of `asymmetricProjection` admits any categorical
equivalence. -/
theorem not_exists_categoricalEquivalence_asymmetricFibers :
    (∀ f : correspondenceFiber asymmetricProjection.{u} 0 ⟶
        correspondenceFiber asymmetricProjection.{u} 1, ¬ SSet.categoricalEquivalences f) ∧
    (∀ g : correspondenceFiber asymmetricProjection.{u} 1 ⟶
        correspondenceFiber asymmetricProjection.{u} 0, ¬ SSet.categoricalEquivalences g) := by
  constructor
  · intro f hf
    apply not_categoricalEquivalences_from_deltaZero_to_deltaOne
      (asymmetricFiberZeroIso.{u}.inv ≫ f ≫ asymmetricFiberOneIso.{u}.hom)
    exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
      (SSet.categoricalEquivalences.comp_mem _ _ hf (SSet.categoricalEquivalences.of_isIso _))
  · intro g hg
    apply not_categoricalEquivalences_from_deltaOne_to_deltaZero
      (asymmetricFiberOneIso.{u}.inv ≫ g ≫ asymmetricFiberZeroIso.{u}.hom)
    exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
      (SSet.categoricalEquivalences.comp_mem _ _ hg (SSet.categoricalEquivalences.of_isIso _))

/-- **Concrete asymmetric witness for HTT Warning 3.3.2.4.**
For `asymmetricProjection : Δ[2] ⟶ Δ[1]`:
1. It is both a Cartesian fibration and a coCartesian fibration.
2. Along the nondegenerate edge `𝟙 Δ[1]`, its coCartesian pushforward `e_!` and Cartesian pullback
   `e^*` satisfy `e_! ⊣ e^*`, and neither `e_!` nor `e^*` is a categorical equivalence.
3. It is classified both by a contravariant functor `χCart : (Δ[1])↑ ⟶ catInfinity.{u}.op` and by
   a covariant functor `χCocart : (Δ[1])↑ ⟶ catInfinity.{u}`, and neither
   `cartesianEdgeFunctor χCart (𝟙 Δ[1])` nor `cocartesianEdgeFunctor χCocart (𝟙 Δ[1])` is a
   categorical equivalence. -/
theorem asymmetricProjection_dualClassification_nonEquivalence :
    IsBicartesianFibration asymmetricProjection.{u} ∧
    (∃ (e_shriek : pullback asymmetricProjection.{u} (edgeEndpointPoint (𝟙 Δ[1]) 0) ⟶
          pullback asymmetricProjection.{u} (edgeEndpointPoint (𝟙 Δ[1]) 1))
       (e_star : pullback asymmetricProjection.{u} (edgeEndpointPoint (𝟙 Δ[1]) 1) ⟶
          pullback asymmetricProjection.{u} (edgeEndpointPoint (𝟙 Δ[1]) 0)),
      (IntervalCorrespondence.ofEdge asymmetricProjection.{u} (𝟙 Δ[1])).IsAssociatedLeft e_shriek ∧
      (IntervalCorrespondence.ofEdge asymmetricProjection.{u} (𝟙 Δ[1])).IsAssociatedRight e_star ∧
      IsQuasicategoryLeftAdjoint e_shriek e_star ∧
      ¬ SSet.categoricalEquivalences e_shriek ∧
      ¬ SSet.categoricalEquivalences e_star) ∧
    (∃ χCart : (SSet.uliftFunctor.{u + 1, u}).obj (Δ[1] : SSet.{u}) ⟶ catInfinity.{u}.op,
      ClassifiesAsCartesian asymmetricProjection.{u} χCart ∧
      ¬ SSet.categoricalEquivalences (cartesianEdgeFunctor χCart (𝟙 Δ[1]))) ∧
    (∃ χCocart : (SSet.uliftFunctor.{u + 1, u}).obj (Δ[1] : SSet.{u}) ⟶ catInfinity.{u},
      ClassifiesAsCocartesian asymmetricProjection.{u} χCocart ∧
      ¬ SSet.categoricalEquivalences (cocartesianEdgeFunctor χCocart (𝟙 Δ[1]))) := by
  have hBi := isBicartesianFibration_asymmetricProjection.{u}
  obtain ⟨e_shriek, e_star, hl, hr, hadj⟩ := hBi.exists_adjoint_edge_transitions (𝟙 Δ[1])
  have hNotL : ¬ SSet.categoricalEquivalences e_shriek :=
    not_exists_categoricalEquivalence_asymmetricFibers.{u}.1 e_shriek
  have hNotR : ¬ SSet.categoricalEquivalences e_star :=
    not_exists_categoricalEquivalence_asymmetricFibers.{u}.2 e_star
  obtain ⟨⟨χCart, hCart⟩, ⟨χCocart, hCocart⟩⟩ := exists_dualClassifications_of_interval hBi
  refine ⟨hBi, ⟨e_shriek, e_star, hl, hr, hadj, hNotL, hNotR⟩, ?_, ?_⟩
  · refine ⟨χCart, hCart, fun hEq ↦ hNotR ?_⟩
    exact (hCart.categoricalEquivalences_edgeFunctor_iff (𝟙 Δ[1]) hr).2 hEq
  · refine ⟨χCocart, hCocart, fun hEq ↦ hNotL ?_⟩
    exact (hCocart.categoricalEquivalences_edgeFunctor_iff (𝟙 Δ[1]) hl).2 hEq

/-! ### Section 5: Positive boundary contrast (`C ⊗ Δ¹ ⟶ Δ¹`) -/

/-- The trivial projection `C ⊗ Δ[1] ⟶ Δ[1]` for any simplicial set `C`. -/
abbrev trivialProjection (C : SSet.{u}) : C ⊗ (Δ[1] : SSet.{u}) ⟶ Δ[1] :=
  snd C Δ[1]

/-- For any quasicategory `C`, the trivial projection `C ⊗ Δ[1] ⟶ Δ[1]` is a biCartesian
fibration. -/
theorem isBicartesianFibration_trivialProjection (C : SSet.{u}) [C.Quasicategory] :
    IsBicartesianFibration (trivialProjection C) := by
  let toPtC : C ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from C
  let toPtI : (Δ[1] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from _
  have pb : IsPullback (fst C (Δ[1] : SSet.{u})) (trivialProjection C) toPtC toPtI :=
    IsPullback.of_is_product' (tensorProductIsBinaryProduct C (Δ[1] : SSet.{u}))
      stdSimplex.isTerminalObj₀
  exact ⟨isCartesianFibration_of_isPullback pb (MarkedSSet.isCartesianFibration_toPoint C),
    (isCocartesianFibration_iff_shared _).2
      (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isPullback pb
        (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isTerminal toPtC
          stdSimplex.isTerminalObj₀))⟩

/-- Each strict fiber of `trivialProjection C : C ⊗ Δ[1] ⟶ Δ[1]` is canonically isomorphic to `C`. -/
@[expose] def trivialFiberIso (C : SSet.{u}) (i : Fin 2) :
    correspondenceFiber (trivialProjection C) i ≅ C := by
  let toPtC : C ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from C
  have hComm : IntervalCorrespondence.intervalFace C i ≫ trivialProjection C =
      toPtC ≫ SSet.const (stdSimplex.obj₀Equiv.symm i) := by
    simp only [IntervalCorrespondence.intervalFace, trivialProjection, lift_snd, SSet.comp_const]
  let cone := PullbackCone.mk (IntervalCorrespondence.intervalFace C i) toPtC hComm
  let pb : IsPullback (IntervalCorrespondence.intervalFace C i) toPtC
      (trivialProjection C) (SSet.const (stdSimplex.obj₀Equiv.symm i)) :=
    IsPullback.of_isLimit (PullbackCone.isLimitAux' cone fun s ↦ by
      refine ⟨s.fst ≫ fst C Δ[1], ?_, stdSimplex.isTerminalObj₀.hom_ext _ _, ?_⟩
      · apply CartesianMonoidalCategory.hom_ext
        · change (s.fst ≫ fst C Δ[1]) ≫ (IntervalCorrespondence.intervalFace C i ≫ fst C Δ[1]) =
            s.fst ≫ fst C Δ[1]
          simp only [IntervalCorrespondence.intervalFace, lift_fst, Category.comp_id]
        · change (s.fst ≫ fst C Δ[1]) ≫ (IntervalCorrespondence.intervalFace C i ≫ snd C Δ[1]) =
            s.fst ≫ snd C Δ[1]
          simp only [IntervalCorrespondence.intervalFace, lift_snd]
          rw [SSet.comp_const]
          exact (s.condition.trans (SSet.comp_const _ _)).symm
      · intro m hm₁ _
        have hm₁' : m ≫ IntervalCorrespondence.intervalFace C i = s.fst := hm₁
        calc m = m ≫ 𝟙 C := (Category.comp_id m).symm
          _ = m ≫ (IntervalCorrespondence.intervalFace C i ≫ fst C Δ[1]) := by
              simp only [IntervalCorrespondence.intervalFace, lift_fst]
          _ = (m ≫ IntervalCorrespondence.intervalFace C i) ≫ fst C Δ[1] := by rw [← Category.assoc]
          _ = s.fst ≫ fst C Δ[1] := by rw [hm₁'])
  exact pb.isoPullback.symm

set_option backward.isDefEq.respectTransparency false in
/-- **Positive boundary contrast for HTT Warning 3.3.2.4.**
For any quasicategory `C`, the trivial biCartesian fibration `C ⊗ Δ[1] ⟶ Δ[1]` admits both
literal classifying functors `χCart : (Δ[1])↑ ⟶ catInfinity.{u}.op` and
`χCocart : (Δ[1])↑ ⟶ catInfinity.{u}`, its coCartesian pushforward `e_!` and Cartesian pullback
`e^*` along `𝟙 Δ[1]` are mutually inverse isomorphisms (hence categorical equivalences with
`e_! ⊣ e^*`), and both classifying edge functors are categorical equivalences. -/
theorem trivialProjection_dualClassification_equivalence (C : SSet.{u}) [C.Quasicategory] :
    IsBicartesianFibration (trivialProjection C) ∧
    (∃ (e_shriek : pullback (trivialProjection C) (edgeEndpointPoint (𝟙 Δ[1]) 0) ⟶
          pullback (trivialProjection C) (edgeEndpointPoint (𝟙 Δ[1]) 1))
       (e_star : pullback (trivialProjection C) (edgeEndpointPoint (𝟙 Δ[1]) 1) ⟶
          pullback (trivialProjection C) (edgeEndpointPoint (𝟙 Δ[1]) 0)),
      (IntervalCorrespondence.ofEdge (trivialProjection C) (𝟙 Δ[1])).IsAssociatedLeft e_shriek ∧
      (IntervalCorrespondence.ofEdge (trivialProjection C) (𝟙 Δ[1])).IsAssociatedRight e_star ∧
      IsQuasicategoryLeftAdjoint e_shriek e_star ∧
      e_shriek ≫ e_star = 𝟙 _ ∧
      e_star ≫ e_shriek = 𝟙 _ ∧
      SSet.categoricalEquivalences e_shriek ∧
      SSet.categoricalEquivalences e_star) ∧
    (∃ χCart : (SSet.uliftFunctor.{u + 1, u}).obj (Δ[1] : SSet.{u}) ⟶ catInfinity.{u}.op,
      ClassifiesAsCartesian (trivialProjection C) χCart ∧
      SSet.categoricalEquivalences (cartesianEdgeFunctor χCart (𝟙 Δ[1]))) ∧
    (∃ χCocart : (SSet.uliftFunctor.{u + 1, u}).obj (Δ[1] : SSet.{u}) ⟶ catInfinity.{u},
      ClassifiesAsCocartesian (trivialProjection C) χCocart ∧
      SSet.categoricalEquivalences (cocartesianEdgeFunctor χCocart (𝟙 Δ[1]))) := by
  have hBi := isBicartesianFibration_trivialProjection C
  let p := trivialProjection C
  let M := IntervalCorrespondence.ofEdge p (𝟙 (Δ[1] : SSet.{u}))
  let e_shriek : pullback p (edgeEndpointPoint (𝟙 Δ[1]) 0) ⟶
      pullback p (edgeEndpointPoint (𝟙 Δ[1]) 1) :=
    (trivialFiberIso C 0).hom ≫ (trivialFiberIso C 1).inv
  let e_star : pullback p (edgeEndpointPoint (𝟙 Δ[1]) 1) ⟶
      pullback p (edgeEndpointPoint (𝟙 Δ[1]) 0) :=
    (trivialFiberIso C 1).hom ≫ (trivialFiberIso C 0).inv
  have hLR : e_shriek ≫ e_star = 𝟙 _ := by
    dsimp only [e_shriek, e_star]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]
  have hRL : e_star ≫ e_shriek = 𝟙 _ := by
    dsimp only [e_shriek, e_star]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]
  let pbIdSq : IsPullback (𝟙 (C ⊗ (Δ[1] : SSet.{u}))) p p (𝟙 (Δ[1] : SSet.{u})) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩
  let pbId : C ⊗ (Δ[1] : SSet.{u}) ≅ pullback p (𝟙 (Δ[1] : SSet.{u})) := pbIdSq.isoPullback
  have hpbId_snd : pbId.hom ≫ pullback.snd p (𝟙 Δ[1]) = p := pbIdSq.isoPullback_hom_snd
  have hpbId_fst : pbId.hom ≫ pullback.fst p (𝟙 Δ[1]) = 𝟙 _ := pbIdSq.isoPullback_hom_fst
  have hFaceIncl (i : Fin 2) :
      (trivialFiberIso C i).inv ≫
          ((SimplicialCorrespondence.edgeEndpointFiberIso p (𝟙 Δ[1]) i).inv ≫
            pullback.fst (pullback.snd p (𝟙 Δ[1])) _) =
        IntervalCorrespondence.intervalFace C i ≫ pbId.hom := by
    apply pullback.hom_ext
    · calc ((trivialFiberIso C i).inv ≫
              ((SimplicialCorrespondence.edgeEndpointFiberIso p (𝟙 Δ[1]) i).inv ≫
                pullback.fst (pullback.snd p (𝟙 Δ[1])) _)) ≫ pullback.fst p (𝟙 Δ[1])
          = (trivialFiberIso C i).inv ≫
              (((SimplicialCorrespondence.edgeEndpointFiberIso p (𝟙 Δ[1]) i).inv ≫
                pullback.fst (pullback.snd p (𝟙 Δ[1])) _) ≫ pullback.fst p (𝟙 Δ[1])) := by
            simp only [Category.assoc]
        _ = (trivialFiberIso C i).inv ≫ pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm i)) := by
            rw [Category.assoc, ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst,
              Iso.inv_hom_id_assoc]; rfl
        _ = IntervalCorrespondence.intervalFace C i := by
            unfold trivialFiberIso
            exact IsPullback.isoPullback_hom_fst _
        _ = (IntervalCorrespondence.intervalFace C i ≫ pbId.hom) ≫ pullback.fst p (𝟙 Δ[1]) := by
            rw [Category.assoc, hpbId_fst, Category.comp_id]
    · calc ((trivialFiberIso C i).inv ≫
              ((SimplicialCorrespondence.edgeEndpointFiberIso p (𝟙 Δ[1]) i).inv ≫
                pullback.fst (pullback.snd p (𝟙 Δ[1])) _)) ≫ pullback.snd p (𝟙 Δ[1])
          = (trivialFiberIso C i).inv ≫ (SimplicialCorrespondence.edgeEndpointFiberIso p (𝟙 Δ[1]) i).inv ≫
              (pullback.fst (pullback.snd p (𝟙 Δ[1])) _ ≫ pullback.snd p (𝟙 Δ[1])) := by
            simp only [Category.assoc]
        _ = SSet.const (stdSimplex.obj₀Equiv.symm i) := by
            rw [pullback.condition, ← Category.assoc, SSet.comp_const, SSet.comp_const]
        _ = (IntervalCorrespondence.intervalFace C i ≫ pbId.hom) ≫ pullback.snd p (𝟙 Δ[1]) := by
            rw [Category.assoc, hpbId_snd]
            simp only [p, trivialProjection, IntervalCorrespondence.intervalFace, lift_snd]
  let H_L : pullback p (edgeEndpointPoint (𝟙 Δ[1]) 0) ⊗ (Δ[1] : SSet.{u}) ⟶
      pullback p (𝟙 (Δ[1] : SSet.{u})) :=
    ((trivialFiberIso C 0).hom ▷ (Δ[1] : SSet.{u})) ≫ pbId.hom
  let H_R : pullback p (edgeEndpointPoint (𝟙 Δ[1]) 1) ⊗ (Δ[1] : SSet.{u}) ⟶
      pullback p (𝟙 (Δ[1] : SSet.{u})) :=
    ((trivialFiberIso C 1).hom ▷ (Δ[1] : SSet.{u})) ≫ pbId.hom
  let toPtC : C ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from C
  let : InnerFibration toPtC := (MarkedSSet.isCartesianFibration_toPoint C).innerFibration
  have hCrossCart (c : C _⦋0⦌) :
      IsCartesianEdge (pullback.snd p (𝟙 Δ[1]))
        (IntervalCorrespondence.intervalEdge c ≫ pbId.hom) := by
    have hPb : IsPullback pbId.inv (pullback.snd p (𝟙 Δ[1])) p (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, Iso.inv_comp_eq, hpbId_snd]⟩
    have hEq : (IntervalCorrespondence.intervalEdge c ≫ pbId.hom) ≫ pbId.inv =
        IntervalCorrespondence.intervalEdge c := by
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    apply isCartesianEdge_of_isPullback hPb _
    rw [hEq]
    let toPtI : (Δ[1] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from _
    have pbProd : IsPullback (fst C (Δ[1] : SSet.{u})) p toPtC toPtI :=
      IsPullback.of_is_product' (tensorProductIsBinaryProduct C (Δ[1] : SSet.{u}))
        stdSimplex.isTerminalObj₀
    apply isCartesianEdge_of_isPullback pbProd _
    rw [IntervalCorrespondence.intervalEdge, lift_fst]
    exact isPCartesianEdge_const toPtC c
  have hCrossCocart (c : C _⦋0⦌) :
      IsCocartesianEdge (pullback.snd p (𝟙 Δ[1]))
        (IntervalCorrespondence.intervalEdge c ≫ pbId.hom) := by
    have hPb : IsPullback pbId.inv (pullback.snd p (𝟙 Δ[1])) p (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, Iso.inv_comp_eq, hpbId_snd]⟩
    have hEq : (IntervalCorrespondence.intervalEdge c ≫ pbId.hom) ≫ pbId.inv =
        IntervalCorrespondence.intervalEdge c := by
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    apply isCocartesianEdge_of_isPullback hPb _
    rw [hEq]
    let toPtI : (Δ[1] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from _
    have pbProd : IsPullback (fst C (Δ[1] : SSet.{u})) p toPtC toPtI :=
      IsPullback.of_is_product' (tensorProductIsBinaryProduct C (Δ[1] : SSet.{u}))
        stdSimplex.isTerminalObj₀
    apply isCocartesianEdge_of_isPullback pbProd _
    rw [IntervalCorrespondence.intervalEdge, lift_fst]
    exact (isCocartesianEdge_iff_shared _ _).2
      (LeanFormalizations.Quasicategories.isCocartesianEdge_const toPtC c)
  have hFaceWhisker {A : SSet.{u}} (u : A ⟶ C) (i : Fin 2) :
      IntervalCorrespondence.intervalFace A i ≫ (u ▷ (Δ[1] : SSet.{u})) =
        u ≫ IntervalCorrespondence.intervalFace C i := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [IntervalCorrespondence.intervalFace, Category.assoc, whiskerRight_fst,
        lift_fst_assoc, lift_fst, Category.id_comp, Category.comp_id]
    · simp only [IntervalCorrespondence.intervalFace, Category.assoc, whiskerRight_snd,
        lift_snd, SSet.comp_const]
  have hEdgeWhisker {A : SSet.{u}} (u : A ⟶ C) (x : A _⦋0⦌) :
      IntervalCorrespondence.intervalEdge x ≫ (u ▷ (Δ[1] : SSet.{u})) =
        IntervalCorrespondence.intervalEdge (u.app (op ⦋0⦌) x) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [IntervalCorrespondence.intervalEdge, Category.assoc, whiskerRight_fst,
        lift_fst_assoc, lift_fst, SSet.const_comp]
    · simp only [IntervalCorrespondence.intervalEdge, Category.assoc, whiskerRight_snd, lift_snd]
  have hl : M.IsAssociatedLeft e_shriek := by
    refine ⟨⟨H_L, ?_, ?_, ?_⟩, fun x ↦ ?_⟩
    · dsimp only [H_L, M, IntervalCorrespondence.ofEdge]
      rw [Category.assoc, hpbId_snd]
      exact whiskerRight_snd (trivialFiberIso C 0).hom Δ[1]
    · calc IntervalCorrespondence.intervalFace _ 0 ≫ H_L
          = (trivialFiberIso C 0).hom ≫ (IntervalCorrespondence.intervalFace C 0 ≫ pbId.hom) := by
              dsimp only [H_L]; rw [← Category.assoc, hFaceWhisker, Category.assoc]
        _ = (trivialFiberIso C 0).hom ≫ (trivialFiberIso C 0).inv ≫ M.sourceInclusion := by
              rw [← hFaceIncl 0]; rfl
        _ = M.sourceInclusion := Iso.hom_inv_id_assoc _ _
    · calc IntervalCorrespondence.intervalFace _ 1 ≫ H_L
          = (trivialFiberIso C 0).hom ≫ (IntervalCorrespondence.intervalFace C 1 ≫ pbId.hom) := by
              dsimp only [H_L]; rw [← Category.assoc, hFaceWhisker, Category.assoc]
        _ = e_shriek ≫ M.targetInclusion := by
              rw [← hFaceIncl 1]; rfl
    · dsimp only [H_L, M, IntervalCorrespondence.ofEdge]
      rw [← Category.assoc, hEdgeWhisker]
      exact hCrossCocart _
  have hr : M.IsAssociatedRight e_star := by
    refine ⟨⟨H_R, ?_, ?_, ?_⟩, fun y ↦ ?_⟩
    · dsimp only [H_R, M, IntervalCorrespondence.ofEdge]
      rw [Category.assoc, hpbId_snd]
      exact whiskerRight_snd (trivialFiberIso C 1).hom Δ[1]
    · calc IntervalCorrespondence.intervalFace _ 0 ≫ H_R
          = (trivialFiberIso C 1).hom ≫ (IntervalCorrespondence.intervalFace C 0 ≫ pbId.hom) := by
              dsimp only [H_R]; rw [← Category.assoc, hFaceWhisker, Category.assoc]
        _ = e_star ≫ M.sourceInclusion := by
              rw [← hFaceIncl 0]; rfl
    · calc IntervalCorrespondence.intervalFace _ 1 ≫ H_R
          = (trivialFiberIso C 1).hom ≫ (IntervalCorrespondence.intervalFace C 1 ≫ pbId.hom) := by
              dsimp only [H_R]; rw [← Category.assoc, hFaceWhisker, Category.assoc]
        _ = (trivialFiberIso C 1).hom ≫ (trivialFiberIso C 1).inv ≫ M.targetInclusion := by
              rw [← hFaceIncl 1]; rfl
        _ = M.targetInclusion := Iso.hom_inv_id_assoc _ _
    · dsimp only [H_R, M, IntervalCorrespondence.ofEdge]
      rw [← Category.assoc, hEdgeWhisker]
      exact hCrossCart _
  have hCatL : SSet.categoricalEquivalences e_shriek :=
    SSet.categoricalEquivalences.of_isIso _
  have hCatR : SSet.categoricalEquivalences e_star :=
    SSet.categoricalEquivalences.of_isIso _
  obtain ⟨⟨χCart, hCart⟩, ⟨χCocart, hCocart⟩⟩ := exists_dualClassifications_of_interval hBi
  refine ⟨hBi, ⟨e_shriek, e_star, hl, hr, hBi.isQuasicategoryLeftAdjoint_of_associated (𝟙 Δ[1]) hl hr,
    hLR, hRL, hCatL, hCatR⟩, ?_, ?_⟩
  · exact ⟨χCart, hCart, (hCart.categoricalEquivalences_edgeFunctor_iff (𝟙 Δ[1]) hr).1 hCatR⟩
  · exact ⟨χCocart, hCocart, (hCocart.categoricalEquivalences_edgeFunctor_iff (𝟙 Δ[1]) hl).1 hCatL⟩

end

end HigherToposTheory.BicartesianDualClassification
