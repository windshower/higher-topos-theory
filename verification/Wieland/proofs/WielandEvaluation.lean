import Applied
import HigherToposTheory.Foundations.SimplicialHomotopyGroupsPointedSpheres
import WielandConstantLoopStalk
import HigherToposTheory.Chapter7.WielandPointedMapping
import HigherToposTheory.Chapter7.SingularEvaluationFibers
import HigherToposTheory.Chapter7.WielandLoopNonEquivalence
import LeanFormalizations.Quasicategories.CylinderEndpointInnerFibration

open CategoryTheory Limits HomotopicalAlgebra SSet
open HigherToposTheory HigherToposTheory.WielandProfiniteSite
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen Topology

noncomputable section

namespace WielandFiberTest

set_option backward.isDefEq.respectTransparency false

variable (p : ℕ) [Fact p.Prime] (K : CompactlyGeneratedWeakHausdorff.{0})

local notation "Y" => cgForgetToTop.obj K

def originalEval : projectionTowerOp p ⋙ circleLoopPresheafTop p Y ⟶
    (Functor.const ℕ).obj Y where
  app n := PointedCompactOpen.evaluate (X := TopCat.of (wielandCircle p n)) 0
  naturality {n m} f := by
    apply TopCat.ext
    intro g
    change C(wielandCircle p n, Y) at g
    change (g : C(wielandCircle p n, Y)) ((wielandCircleFunctor p).map (proj (leOfHom f)) (0 : wielandCircle p m)) = g 0
    rw [wielandCircleFunctor_map_proj, map_zero]

theorem originalEval_fibration (n : ℕ) :
    Fibration (TopCat.toSSet.map ((originalEval p K).app n)) := by
  let E := (compactOpenMappingSpaceFunctor Y).mapIso (wielandCircleRealizationIso p n).op
  let X := TopCat.toSSet.obj Y
  let : X.KanComplex := singularSet_kanComplex _
  let : IsIso (PointedCompactOpen.realizedMapping simplicialCircle K) :=
    PointedCompactOpen.realizedMapping_isIso _ _
  have he : TopCat.toSSet.map ((originalEval p K).app n) = TopCat.toSSet.map E.hom ≫
      PointedCompactOpen.realizedMapping simplicialCircle K ≫ evalAtVertex circleBaseVertex X := by
    rw [PointedCompactOpen.realizedMapping_evaluation, ← Functor.map_comp]
    apply congrArg TopCat.toSSet.map
    apply TopCat.ext
    intro g
    change C(wielandCircle p n, Y) at g
    change (g : C(wielandCircle p n, Y)) 0 = g ((wielandCircleRealizationIso p n).hom
      (PointedCompactOpen.realizedVertex simplicialCircle circleBaseVertex))
    rw [wielandCircleRealizationIso_basepoint]
  rw [he]
  have : Fibration (TopCat.toSSet.map E.hom) := by infer_instance
  have : Fibration (PointedCompactOpen.realizedMapping simplicialCircle K) := by infer_instance
  have : Fibration (evalAtVertex circleBaseVertex X) := by infer_instance
  infer_instance

def loopInclusion (x : Y) : loopTower p x ⟶ projectionTowerOp p ⋙ circleLoopPresheafTop p Y where
  app n := PointedCompactOpen.inclusion (X := TopCat.of (wielandCircle p n)) 0 x
  naturality {n m} f := by
    apply TopCat.ext
    intro g
    exact basedPeriodRestriction_val Y (leOfHom f) g

theorem original_colimit_weak
    (ht : ∀ x : Y, ∀ j, ∀ γ : π_ (j + 1) Y x, ∃ k : ℕ, γ ^ (p ^ k) = 1) :
    simplicialGeometricWeakEquivalences
      (colim.map (Functor.whiskerLeft (projectionTowerOp p) (circleLoopConstantSingular p Y))) := by
  let s : (Functor.const ℕ).obj Y ⟶ projectionTowerOp p ⋙ circleLoopPresheafTop p Y :=
    Functor.whiskerLeft (projectionTowerOp p) (circleLoopConstantTop p Y)
  have hs : s ≫ originalEval p K = 𝟙 _ := by
    ext n x
    rfl
  have hp (x : Y) (n : ℕ) :
      IsPullback ((loopInclusion p K x).app n) (TopCat.isTerminalPUnit.from _)
        ((originalEval p K).app n) (TopCat.const x) := by
    have h := PointedCompactOpen.basedMaps_isPullback
      (X := TopCat.of (wielandCircle p n)) 0 x
    exact h
  have e := FilteredEvaluation.singular_section_weak_iff (originalEval p K) s hs
    (originalEval_fibration p K) (fun x ↦ loopTower p x) (loopInclusion p K) hp
  exact e.2 (fun x ↦ loopTower_contractible p x (ht x))

end WielandFiberTest
