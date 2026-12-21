module

public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.AmbientTwoTipLabel
public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FlagRealizationNaturality
public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.ActualConeInterval
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.AmbientTwoTipLabel
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FlagRealizationNaturality
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.TwoTipConeChart
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.AmbientOriginalFlagLabel

public section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory.EndpointChain

noncomputable section

variable {P : Type (u + 1)} [PartialOrder P]

private abbrev C := ambientOppositeCatInfinity.{u}
private abbrev D := ambientOppositeQuasicategories.{u}
private abbrev J (P : Type (u + 1)) [PartialOrder P] := (nerve P).op

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A strict marked factorization at the actual weighted cone tip supplies
a coherent trial cone and the required comparison over its original base. -/
private theorem actualMarkedTrialCone
    (c : simplicialLeftCone (J (P := P)) ⟶ C) (tip : D) (T : MarkedSSet.{u+1})
    (e : T ≅ ambientMarkedValue tip)
    (a : globalMarkedConeCoend P (baseMarkedCone (markedPresheafFromTopFlagCone P c)) ⟶ T)
    (b : T ⟶ (markedPresheafFromTopFlagCone P c).value (coneTip P))
    (hb : a ≫ b = originalMarkedConeMap (markedPresheafFromTopFlagCone P c)) :
    let p := simplicialLeftConeDiagram.app (J (P := P)) ≫ c
    ∃ (d : simplicialLeftCone (J (P := P)) ⟶ C) (hd : simplicialLeftConeDiagram.app _ ≫ d = p),
      Nonempty ((simplicialOvercategory p).Edge
        (leftConeVertex p c rfl) (leftConeVertex p d hd)) ∧
      d = (topFlagLeftConeChart P).hom ≫ oppositeFlagNerve
        (ambientLabelOfMarkedPresheaf
          (replaceMarkedConeTip (markedPresheafFromTopFlagCone P c) T a)
          (trialFlagLabelObj (labelFromTopFlagCone P c) tip)
          (trialFlagLabelValue (labelFromTopFlagCone P c) tip T a e)) := by
  dsimp only
  let φ := labelFromTopFlagCone P c
  let G := markedPresheafFromTopFlagCone P c
  let F := replaceMarkedConeTip G T a
  let q := trialFlagLabelObj φ tip
  let j := trialFlagLabelValue φ tip T a e
  let Ψ := comparisonFlagLabel φ tip T a e b hb
  let L := ambientLabelOfMarkedPresheaf F q j
  let d := (topFlagLeftConeChart P).hom ≫ oppositeFlagNerve L
  let U := (topFlagTwoTipChart P).hom ≫ oppositeFlagNerve Ψ
  have hu₀ : simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (J (P := P))) ≫ U = d := by
    dsimp only [U, d]
    rw [← Category.assoc, topFlagTwoTipChart_face₀, Category.assoc]
    let i : WithTop P →o WithTop (WithTop P) :=
      ⟨fun x ↦ ↑x, fun _ _ h ↦ WithTop.coe_le_coe.2 h⟩
    refine (congrArg ((topFlagLeftConeChart P).hom ≫ ·) (oppositeFlagNerve_naturality i Ψ)).trans ?_
    exact congrArg (fun f ↦ (topFlagLeftConeChart P).hom ≫ oppositeFlagNerve f)
      (ambientTwoTipLabel_inner F G (replaceMarkedConeTipComparison G T a b hb)
        q φ.obj j (ambientRestrictionValueIso φ))
  have hu₁ : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (J (P := P))) ≫ U = c := by
    dsimp only [U]
    rw [← Category.assoc, topFlagTwoTipChart_face₁, Category.assoc, oppositeFlagNerve_naturality]
    rw [comparisonFlagLabel_outer]
    exact topFlagLabel_roundtrip P c
  have hface (i : Fin 2) : simplicialLeftConeDiagram.app (J (P := P)) ≫
      simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (J (P := P))) =
        simplicialJoinInr (Δ[1] : SSet.{u+1}) (J (P := P)) := by
    change simplicialJoinInr (Δ[0] : SSet.{u+1}) _ ≫ _ = _
    rw [simplicialJoinInr_naturality]
    exact Category.id_comp _
  have hd : simplicialLeftConeDiagram.app _ ≫ d = simplicialLeftConeDiagram.app _ ≫ c := by
    have h (i : Fin 2) : simplicialLeftConeDiagram.app (J (P := P)) ≫
        (simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (J (P := P))) ≫ U) =
          simplicialJoinInr (Δ[1] : SSet.{u+1}) (J (P := P)) ≫ U :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ U) (hface i))
    exact ((congrArg (simplicialLeftConeDiagram.app _ ≫ ·) hu₀.symm).trans (h 0)).trans
      ((congrArg (simplicialLeftConeDiagram.app _ ≫ ·) hu₁.symm).trans (h 1)).symm
  exact ⟨d, hd, ⟨edgeOfCatInfinityConeInterval _ c d rfl hd U hu₁ hu₀⟩, rfl⟩

end

end HigherToposTheory.EndpointChain
