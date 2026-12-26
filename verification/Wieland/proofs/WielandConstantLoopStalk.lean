module

public import HigherToposTheory.Chapter7.WielandSpaceStalk
public import HigherToposTheory.Chapter7.WielandLoopSpacePresheaf
import all HigherToposTheory.Chapter4.LimitConeMorphisms
import all HigherToposTheory.Chapter7.SheafStalks

/-! The strict singular colimit test for the original constant-loop edge of HTT
Warning 7.2.2.31, on top of Book commit ae358693. -/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.WielandProfiniteSite

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable (p : ℕ) [Fact p.Prime] (K : TopCat.{0})

private abbrev restrictedArrow :=
  (projectionTowerOp p).prod (𝟭 (ULift.{0} (Fin 2))) ⋙ circleLoopConstantArrow p K

private abbrev restrictedKan (a : ℕ × ULift.{0} (Fin 2)) : ((restrictedArrow p K).obj a).KanComplex :=
  circleLoopConstantArrow_kan p K _

private abbrev restrictedCone := strictKanArrowCone (restrictedArrow p K) (restrictedKan p K)

private theorem tower_cylinder :
    spaceStalkTower p ▷ Δ[1] ≫ circleLoopConstantCylinder p K =
      strictKanArrowDiagram (restrictedArrow p K) (restrictedKan p K) := by
  rw [circleLoopConstantCylinder, ← Category.assoc, ← comp_whiskerRight, spaceStalkTower,
    Functor.map_comp, Category.assoc, Functor.mapIso_hom, ← Functor.map_comp,
    Iso.symm_hom, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id, strictKanArrowDiagram_restrict]

private theorem restrict_edge {F G : (wielandInfinitySheaves p : SSet.{1}) _⦋0⦌} (f : Edge F G)
    (hf : (f.map (wielandInfinitySheaves p).ι).edge = (circleLoopConstantEdge p K).edge) :
    uncurry (SSet.yonedaEquiv.symm
      (((f.map (wielandInfinitySheaves p).ι).map ((pre (spaceStalkTower p)).app spaces)).edge)) =
      strictKanArrowDiagram (restrictedArrow p K) (restrictedKan p K) := by
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hf]
  change uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry (circleLoopConstantCylinder p K))) ≫ _) = _
  rw [Equiv.symm_apply_apply, uncurry_natural_left, uncurry_pre, whisker_exchange_assoc,
    ← uncurry_eq, uncurry_curry, tower_cylinder]

private theorem strictCone_isColimit {F G : (wielandInfinitySheaves p : SSet.{1}) _⦋0⦌} (f : Edge F G)
    (hf : (f.map (wielandInfinitySheaves p).ι).edge = (circleLoopConstantEdge p K).edge) :
    IsColimitTransformation (uncurry (SSet.yonedaEquiv.symm
      (((f.map (wielandInfinitySheaves p).ι).map ((pre (spaceStalkTower p)).app spaces)).edge)))
      (restrictedCone p K) := by
  rw [restrict_edge p K f hf]
  exact ⟨strictKanArrowCone_base _ _, isColimitDiagram_ι₀_strictKanArrowCone _ _,
    isColimitDiagram_ι₁_strictKanArrowCone _ _⟩

private theorem strictCone_apex :
    IsEquivalenceEdge (transformationEdge (restrictedCone p K) (simplicialRightConeVertex TowerIndex)) ↔
      simplicialGeometricWeakEquivalences
        (colim.map (Functor.whiskerLeft (projectionTowerOp p) (circleLoopConstantSingular p K))) := by
  rw [transformationEdge, lift_apex_strictKanArrowCone]
  refine (isEquivalenceEdge_spacesEdgeOfHom_iff _).trans ?_
  change simplicialGeometricWeakEquivalences (colim.map (prodIntervalTransformation (restrictedArrow p K))) ↔ _
  have h : prodIntervalTransformation (restrictedArrow p K) =
      Functor.whiskerLeft (projectionTowerOp p) (circleLoopConstantSingular p K) := by
    exact NatTrans.ext (funext fun n ↦ circleLoopConstantArrow_map p K ((projectionTowerOp p).obj n))
  exact (congrArg (fun α ↦ simplicialGeometricWeakEquivalences (colim.map α)) h).to_iff

/-- For any literal sheaf lift of the original constant-loop inclusion, its space
stalk is an equivalence exactly when the map of strict singular colimits is a
geometric weak equivalence. -/
theorem isIso_spaceStalk_circleLoopConstant_iff {F G : (wielandInfinitySheaves p : SSet.{1}) _⦋0⦌}
    (f : Edge F G)
    (hf : (f.map (wielandInfinitySheaves p).ι).edge = (circleLoopConstantEdge p K).edge) :
    IsIso (homMk (f.map (spaceStalk p))) ↔ simplicialGeometricWeakEquivalences
      (colim.map (Functor.whiskerLeft (projectionTowerOp p) (circleLoopConstantSingular p K))) := by
  obtain ⟨Q, hQ, hq⟩ := spaceStalk_colimitTransformation p f
  have e := hQ.inducesColimitEquivalence_iff.symm.trans
    (strictCone_isColimit p K f hf).inducesColimitEquivalence_iff
  rw [hq] at e
  refine Iff.trans ?_ (e.trans (strictCone_apex p K))
  exact ⟨isIso_homMk_of_edge_eq _ _ (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm,
    isIso_homMk_of_edge_eq _ _ (Equiv.apply_symm_apply SSet.yonedaEquiv _)⟩

/-- The strict singular colimit criterion implies infinite connectivity of the
original sheaf morphism in the Wieland orbit topos. -/
theorem isInfinityConnective_circleLoopConstant_of_colim {F G : (wielandInfinitySheaves p : SSet.{1}) _⦋0⦌}
    (f : Edge F G)
    (hf : (f.map (wielandInfinitySheaves p).ι).edge = (circleLoopConstantEdge p K).edge)
    (h : simplicialGeometricWeakEquivalences
      (colim.map (Functor.whiskerLeft (projectionTowerOp p) (circleLoopConstantSingular p K)))) :
    IsNConnective ⊤ f :=
  isInfinityConnective_of_isIso_spaceStalk p f ((isIso_spaceStalk_circleLoopConstant_iff p K f hf).2 h)

end
end HigherToposTheory.WielandProfiniteSite
