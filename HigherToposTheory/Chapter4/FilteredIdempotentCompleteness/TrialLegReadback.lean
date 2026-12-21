module

public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.TrialLegIntervalFlags
public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FlagRealizationNaturality
public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.AmbientConeComparison
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.TrialLegIntervalFlags
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.TwoTipConeChart
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FlagRealizationNaturality
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredConeWeights
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.AmbientConeComparison
import all HigherToposTheory.Chapter2.CoherentNerveEdge

public section

open CategoryTheory EnrichedCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.EndpointChain

noncomputable section

private abbrev oppositePosetPoint {P : Type u} [PartialOrder P] (p : P) :
    (nerve P).op _⦋0⦌ :=
  SSet.opObjEquiv.symm (ComposableArrows.mk₀ p)

set_option backward.isDefEq.respectTransparency false in
theorem oppositeFlagNerve_postcomp
    {P : Type u} [PartialOrder P] {D E : SmallSimplicialCategory.{u}}
    (φ : oppositeFlags P ⟶ D) (ψ : D ⟶ E) :
    oppositeFlagNerve (φ ≫ ψ) = oppositeFlagNerve φ ≫ simplicialNerveFunctor.map ψ := by
  unfold oppositeFlagNerve
  rw [← Category.assoc, Adjunction.homEquiv_naturality_right]


set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem oppositeFlagNerve_point
    {P : Type u} [PartialOrder P] {D : SmallSimplicialCategory.{u}}
    (φ : oppositeFlags P ⟶ D) (p : P) :
    coherentNerveVertexEquiv D ((oppositeFlagNerve φ).app (op ⦋0⦌) (oppositePosetPoint p)) =
      φ.obj (op ⟨p⟩) := by
  let U := PUnit.{u+1}
  let o : U →o P := ⟨fun _ ↦ p, fun _ _ _ ↦ le_rfl⟩
  let V := oppositeFlags U
  let F : V ⟶ D := oppositeFlagMap o ≫ φ
  let v := oppositePosetPoint (P := U) PUnit.unit
  have h₀ : (SSet.opFunctor.map (nerveMap o.monotone.functor)).app (op ⦋0⦌) v = oppositePosetPoint p := by
    apply SSet.opObjEquiv.injective
    exact ComposableArrows.ext₀ rfl
  have h₁ := ConcreteCategory.congr_hom
    (NatTrans.congr_app (oppositeFlagNerve_naturality o φ) (op ⦋0⦌)) v
  change (oppositeFlagNerve φ).app (op ⦋0⦌)
    ((SSet.opFunctor.map (nerveMap o.monotone.functor)).app (op ⦋0⦌) v) =
      (oppositeFlagNerve F).app (op ⦋0⦌) v at h₁
  rw [h₀] at h₁
  have h₂ : (oppositeFlagNerve φ).app (op ⦋0⦌) (oppositePosetPoint p) =
      (oppositeFlagNerve F).app (op ⦋0⦌) v := h₁
  have h₃ : oppositeFlagNerve F = oppositeFlagNerve (𝟙 V) ≫ simplicialNerveFunctor.map F := by
    rw [← oppositeFlagNerve_postcomp, Category.id_comp]
  rw [h₂, h₃, NatTrans.comp_app_apply, coherentNerveVertexEquiv_naturality]
  let x := coherentNerveVertexEquiv V ((oppositeFlagNerve (𝟙 V)).app (op ⦋0⦌) v)
  have hx : x = op ⟨PUnit.unit⟩ := by
    rcases x with ⟨⟨⟨⟩⟩⟩
    rfl
  exact congrArg F.obj hx


private abbrev BoundInterval := ULift.{u} (Fin 2)
private abbrev BoundFlags := oppositeFlags BoundInterval.{u}
private abbrev boundSource : BoundFlags.{u} := op ⟨ULift.up (1 : Fin 2)⟩
private abbrev boundTarget : BoundFlags.{u} := op ⟨ULift.up (0 : Fin 2)⟩

set_option backward.isDefEq.respectTransparency false in
private def boundFlagEdge : CoherentNerveEdge boundSource.{u} boundTarget.{u} := by
  let f := oppositeBoundIntervalSimplex.{u} ≫ oppositeFlagNerve (𝟙 BoundFlags.{u})
  have h₁ : SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
      oppositeBoundIntervalSimplex.{u}) = oppositePosetPoint (ULift.up (1 : Fin 2)) := by
    apply SSet.opObjEquiv.injective
    exact ComposableArrows.ext₀ rfl
  have h₀ : SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
      oppositeBoundIntervalSimplex.{u}) = oppositePosetPoint (ULift.up (0 : Fin 2)) := by
    apply SSet.opObjEquiv.injective
    exact ComposableArrows.ext₀ rfl
  refine ⟨f, ?_, ?_⟩ <;> dsimp only [f] <;> rw [← Category.assoc, SSet.yonedaEquiv_comp]
  · rw [h₁, oppositeFlagNerve_point]
    rfl
  · rw [h₀, oppositeFlagNerve_point]
    rfl

variable {P : Type u} [PartialOrder P] {D : SmallSimplicialCategory.{u}}

private abbrev flagTip : oppositeFlags (WithTop P) := op ⟨⊤⟩
private abbrev flagStage (p : P) : oppositeFlags (WithTop P) := op ⟨↑p⟩

/-- The charted edge, with its literal labels as enriched endpoints. -/
private def flaggedConeLeg (φ : oppositeFlags (WithTop P) ⟶ D) (p : P) :
    CoherentNerveEdge (φ.obj (flagTip (P := P))) (φ.obj (flagStage p)) :=
  boundFlagEdge.map (oppositeFlagMap (boundInterval p) ≫ φ)

set_option backward.isDefEq.respectTransparency false in
private theorem flaggedConeLeg_hom (φ : oppositeFlags (WithTop P) ⟶ D) (p : P) :
    (flaggedConeLeg φ p).val = chartLeg p ≫ oppositeFlagNerve φ := by
  change (oppositeBoundIntervalSimplex.{u} ≫ oppositeFlagNerve (𝟙 BoundFlags.{u})) ≫
      simplicialNerveFunctor.map (oppositeFlagMap (boundInterval p) ≫ φ) = _
  rw [Category.assoc, ← oppositeFlagNerve_postcomp, Category.id_comp, chartLeg_boundInterval,
    Category.assoc, oppositeFlagNerve_naturality]

set_option backward.isDefEq.respectTransparency false in
private theorem flaggedConeLeg_vertex (φ : oppositeFlags (WithTop P) ⟶ D) (p : P) :
    coherentNerveEdgeEquiv _ _ (flaggedConeLeg φ p) =
      (φ.map (flagTip (P := P)) (flagStage p)).app (op ⦋0⦌)
        ((CategoryTheory.Functor.const _).obj (edge (a := (p : WithTop P)) le_top)) := by
  let i := oppositeFlagMap (boundInterval p)
  change coherentNerveEdgeEquiv _ _ (boundFlagEdge.map (i ≫ φ)) = _
  rw [coherentNerveEdgeEquiv_naturality]
  change (φ.map (flagTip (P := P)) (flagStage p)).app (op ⦋0⦌)
    (SimplicialPresheafDiagram.mapH i (coherentNerveEdgeEquiv _ _ boundFlagEdge)) = _
  exact congrArg ((φ.map (flagTip (P := P)) (flagStage p)).app (op ⦋0⦌))
    (boundInterval_flag p (coherentNerveEdgeEquiv _ _ boundFlagEdge))



section Ambient

variable {P : Type (u + 1)} [PartialOrder P]

private abbrev ambientUnderlyingObj (x : ambientOppositeQuasicategories.{u}) : SSet.{u} :=
  (show SmallQuasicategory.{u}ᵒᵖ from x).unop.1

private abbrev ambientFlagCone (φ : oppositeFlags (WithTop P) ⟶ ambientOppositeQuasicategories.{u}) :
    simplicialLeftCone (nerve P).op ⟶ ambientOppositeCatInfinity.{u} :=
  (topFlagLeftConeChart P).hom ≫ oppositeFlagNerve φ

set_option backward.isDefEq.respectTransparency false in
private theorem ambientFlagCone_leg_hom
    (φ : oppositeFlags (WithTop P) ⟶ ambientOppositeQuasicategories.{u}) (p : P) :
    SSet.yonedaEquiv.symm (catInfinityCoconeEdge (ambientFlagCone φ) (oppositePosetPoint p)).edge =
      (flaggedConeLeg φ p).val := by
  let K := (nerve P).op
  let e := (simplicialJoinStdIso.{u+1} 0 0).inv
  let r : (Δ[0] : SSet.{u+1}) ⟶ K := SSet.yonedaEquiv.symm (oppositePosetPoint p)
  let k := simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u+1}) ×ₘ r)
  change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (e ≫ k ≫ ambientFlagCone φ)) = _
  rw [Equiv.symm_apply_apply, flaggedConeLeg_hom]
  exact (Category.assoc _ _ _).symm.trans (Category.assoc _ _ _)

private theorem coherentEdge_readback
    {x y : ambientOppositeCatInfinity.{u} _⦋0⦌} (f : Edge x y)
    {a b : ambientOppositeQuasicategories.{u}} (e : CoherentNerveEdge a b)
    (ha : coherentNerveVertexEquiv ambientOppositeQuasicategories.{u} x = a)
    (hb : coherentNerveVertexEquiv ambientOppositeQuasicategories.{u} y = b)
    (he : SSet.yonedaEquiv.symm f.edge = e.val) :
    catInfinityUnderlyingMap f ≫ eqToHom (congrArg ambientUnderlyingObj ha) =
      eqToHom (congrArg ambientUnderlyingObj hb) ≫
        ambientOppositeHomVertexMap (coherentNerveEdgeEquiv a b e) := by
  subst a
  subst b
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  unfold catInfinityUnderlyingMap
  dsimp only
  apply congrArg (fun z : CoherentNerveEdge
    (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u} x)
    (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u} y) ↦
      ambientOppositeHomVertexMap (coherentNerveEdgeEquiv _ _ z))
  apply Subtype.ext
  exact he

set_option backward.isDefEq.respectTransparency false in
private theorem ambientFlagCone_apex
    (φ : oppositeFlags (WithTop P) ⟶ ambientOppositeQuasicategories.{u}) :
    coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
      (catInfinityCoconeApex (ambientFlagCone φ)) = φ.obj (flagTip (P := P)) := by
  change coherentNerveVertexEquiv _ (SSet.yonedaEquiv
    (simplicialLeftConePoint.app _ ≫ (topFlagLeftConeChart P).hom ≫ oppositeFlagNerve φ)) = _
  rw [← Category.assoc, topFlagLeftConeChart_apex, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  exact oppositeFlagNerve_point φ ⊤

set_option backward.isDefEq.respectTransparency false in
private theorem ambientFlagCone_stage
    (φ : oppositeFlags (WithTop P) ⟶ ambientOppositeQuasicategories.{u}) (p : P) :
    coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
      ((simplicialLeftConeDiagram.app (nerve P).op ≫ ambientFlagCone φ).app
        (op ⦋0⦌) (oppositePosetPoint p)) = φ.obj (flagStage p) := by
  change coherentNerveVertexEquiv _ ((simplicialLeftConeDiagram.app _ ≫
    (topFlagLeftConeChart P).hom ≫ oppositeFlagNerve φ).app (op ⦋0⦌) (oppositePosetPoint p)) = _
  rw [← Category.assoc, topFlagLeftConeChart_base, NatTrans.comp_app_apply]
  have h : (SSet.opFunctor.map (nerveMap (withTopInclusion P))).app (op ⦋0⦌)
      (oppositePosetPoint p) = oppositePosetPoint (↑p : WithTop P) := by
    apply SSet.opObjEquiv.injective
    exact ComposableArrows.ext₀ rfl
  exact (congrArg (fun v : (nerve (WithTop P)).op _⦋0⦌ ↦
    coherentNerveVertexEquiv _ ((oppositeFlagNerve φ).app (op ⦋0⦌) v)) h).trans
      (oppositeFlagNerve_point φ ↑p)

set_option backward.isDefEq.respectTransparency false in
private theorem ambientFlagCone_leg_readback
    (φ : oppositeFlags (WithTop P) ⟶ ambientOppositeQuasicategories.{u}) (p : P) :
    catInfinityCoconeLeg (ambientFlagCone φ) (oppositePosetPoint p) ≫
        eqToHom (congrArg ambientUnderlyingObj (ambientFlagCone_apex φ)) =
      eqToHom (congrArg ambientUnderlyingObj (ambientFlagCone_stage φ p)) ≫
        ambientOppositeHomVertexMap
          ((φ.map (flagTip (P := P)) (flagStage p)).app (op ⦋0⦌)
            ((CategoryTheory.Functor.const _).obj (edge (a := (p : WithTop P)) le_top))) := by
  have h := coherentEdge_readback (catInfinityCoconeEdge (ambientFlagCone φ) (oppositePosetPoint p))
    (flaggedConeLeg φ p) (ambientFlagCone_apex φ) (ambientFlagCone_stage φ p)
    (ambientFlagCone_leg_hom φ p)
  rw [flaggedConeLeg_vertex] at h
  exact h

end Ambient

end

end HigherToposTheory.EndpointChain
