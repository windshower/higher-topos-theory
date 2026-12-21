module

public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.ShrunkMarkedConeDiagram
public import HigherToposTheory.Chapter3.AmbientMarkedEvaluation
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.ShrunkMarkedConeDiagram
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredConeTrialModel
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.MarkedSmallUniverse
import HigherToposTheory.Chapter3.CatInfinity
import all HigherToposTheory.Chapter3.AmbientMarkedEvaluation

public section

open CategoryTheory Opposite SSet
open HigherToposTheory.MarkedSSet LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.EndpointChain

noncomputable section

private abbrev V := markedUniverseLift.{u}

private instance smallAmbientMarkedValue (x : ambientOppositeQuasicategories.{u}) :
    FunctorToTypes.Small.{u} (ambientMarkedValue x).obj := by
  intro n
  change Small.{u} (ULift.{u+1,u} ((show SmallQuasicategory.{u}ᵒᵖ from x).unop.1.obj n))
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem isNaturallyMarkedQuasicategory_ambientMarkedValue (x : ambientOppositeQuasicategories.{u}) :
    IsNaturallyMarkedQuasicategory (ambientMarkedValue x) := by
  let X := (ambientMarkedValue x).obj
  let hX : X.Quasicategory :=
    (quasicategory_ulift_iff _).2 (show SmallQuasicategory.{u}ᵒᵖ from x).unop.2
  let p := stdSimplex.isTerminalObj₀.from X
  refine ⟨hX, fun e ↦ ?_⟩
  let : X.Quasicategory := hX
  exact mem_natural_iff_invStruct_terminal p (isCartesianFibration_toPoint X) stdSimplex.isTerminalObj₀ e

private abbrev ambientTrialLabel (Q : MarkedSSet.{u}) (hQ : IsNaturallyMarkedQuasicategory Q) :
    ambientOppositeQuasicategories.{u} := op (⟨Q.obj, hQ.1⟩ : SmallQuasicategory.{u})

set_option backward.isDefEq.respectTransparency false in
/-- The chosen small trial's lifted marking is exactly the ambient natural
marking on its representing object. -/
private def ambientTrialMarkingIso (Q : MarkedSSet.{u}) (hQ : IsNaturallyMarkedQuasicategory Q) :
    V.obj Q ≅ ambientMarkedValue (ambientTrialLabel Q hQ) := by
  let X := ambientMarkedValue (ambientTrialLabel Q hQ)
  have hm (e : (Δ[1] : SSet.{u+1}) ⟶ X.obj) : e ∈ (V.obj Q).marked ↔ e ∈ X.marked := by
    change liftEdgePreimage e ∈ Q.marked ↔ e ∈ X.marked
    rw [hQ.2, (isNaturallyMarkedQuasicategory_ambientMarkedValue (ambientTrialLabel Q hQ)).2]
    have he : SSet.yonedaEquiv e = ULift.up (SSet.yonedaEquiv (liftEdgePreimage e)) := by
      rw [← liftEdge_preimage e]
      rfl
    rw [he]
    have hCore := mem_equivalenceCore_uliftFunctor_iff.{u+1,u}
      (SSet.yonedaEquiv (liftEdgePreimage e))
    rw [edge_mem_equivalenceCore_iff, edge_mem_equivalenceCore_iff] at hCore
    exact hCore.symm
  refine ⟨⟨𝟙 _, ?_⟩, ⟨𝟙 _, ?_⟩, ?_, ?_⟩
  · intro e he
    simpa only [Category.comp_id] using (hm e).1 he
  · intro e he
    simpa only [Category.comp_id] using (hm e).2 he
  all_goals
    apply MarkedSSet.hom_ext
    exact Category.id_comp _

set_option backward.isDefEq.respectTransparency false in
private theorem trialFactorization_lift {L N : MarkedSSet.{u+1}}
    [FunctorToTypes.Small.{u} L.obj] [FunctorToTypes.Small.{u} N.obj]
    (t : L ⟶ N) {Q : MarkedSSet.{u}} (a : shrinkMarked L ⟶ Q)
    (b : Q ⟶ shrinkMarked N) (hab : a ≫ b = shrinkMarkedMap t) :
    ((shrinkMarkedIso L).inv ≫ V.map a) ≫
      (V.map b ≫ (shrinkMarkedIso N).hom) = t := by
  rw [Category.assoc, ← Category.assoc (V.map a), ← Functor.map_comp, hab,
    shrinkMarkedIso_naturality, Iso.inv_hom_id_assoc]

end

end HigherToposTheory.EndpointChain
