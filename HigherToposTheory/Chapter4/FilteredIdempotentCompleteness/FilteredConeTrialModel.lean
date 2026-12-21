module

public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.GlobalFilteredConeCoend
public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.MarkedFilteredModel
public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.AmbientConeComparison
import all HigherToposTheory.Chapter3.MarkedDerivedUnit
import all HigherToposTheory.Chapter3.CartesianCategoricalFibrationsArbitraryBase
import all HigherToposTheory.Chapter3.MarkedModelTransport
import all HigherToposTheory.Chapter3.AbsoluteMarkedEquivalences
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.GlobalFilteredConeCoend
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredConeCoend
import LeanFormalizations.Quasicategories.SimplicialCardinalPresentability
import HigherToposTheory.Chapter3.MarkedProjectiveRelativeNerve

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories HigherToposTheory.MarkedSSet
open scoped Simplicial

universe u

namespace HigherToposTheory.EndpointChain

noncomputable section

/-- Fibrant marked values are quasicategories with exactly the equivalence
edges marked. -/
abbrev IsNaturallyMarkedQuasicategory (X : MarkedSSet.{u}) : Prop :=
  X.obj.Quasicategory ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X.obj,
    e ∈ X.marked ↔ Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct

private def naturallyMarkedIso (X : MarkedSSet.{u}) (h : IsNaturallyMarkedQuasicategory X) :
    let _ : X.obj.Quasicategory := h.1
    X ≅ (MarkedSSet.naturalOverPoint X.obj).left := by
  let : X.obj.Quasicategory := h.1
  let p := stdSimplex.isTerminalObj₀.from X.obj
  let hp := isCartesianFibration_toPoint X.obj
  have hm (e : (Δ[1] : SSet.{u}) ⟶ X.obj) :
      e ∈ (MarkedSSet.naturalOverPoint X.obj).left.marked ↔ e ∈ X.marked :=
    (mem_natural_iff_invStruct_terminal p hp stdSimplex.isTerminalObj₀ e).trans (h.2 e).symm
  refine ⟨⟨𝟙 _, ?_⟩, ⟨𝟙 _, ?_⟩, ?_, ?_⟩
  · intro e he
    exact (Category.comp_id e).symm ▸ (hm e).2 he
  · intro e he
    exact (Category.comp_id e).symm ▸ (hm e).1 he
  all_goals
    apply MarkedSSet.hom_ext
    exact Category.comp_id (𝟙 X.obj)

set_option backward.isDefEq.respectTransparency false in
private theorem categoricalEquivalence_of_absolute_of_naturallyMarked
    {X Y : MarkedSSet.{u}} (hX : IsNaturallyMarkedQuasicategory X)
    (hY : IsNaturallyMarkedQuasicategory Y) (f : X ⟶ Y)
    (hf : MarkedSSet.absoluteCartesianEquivalences f) : categoricalEquivalences f.hom := by
  let : X.obj.Quasicategory := hX.1
  let : Y.obj.Quasicategory := hY.1
  obtain ⟨model, _, hmodel, -⟩ := MarkedSSet.exists_absoluteMarkedModelCategory.{u}
  let : ModelCategory MarkedSSet.{u} := model
  let : MarkedSSet.absoluteCartesianEquivalences.{u}.ContainsIdentities := by
    rw [← hmodel]
    infer_instance
  let : MarkedSSet.absoluteCartesianEquivalences.{u}.RespectsIso := by
    rw [← hmodel]
    infer_instance
  let A := MarkedSSet.naturalOverPoint X.obj
  let B := MarkedSSet.naturalOverPoint Y.obj
  let f' : A ⟶ B := Over.homMk ((naturallyMarkedIso X hX).inv ≫ f ≫ (naturallyMarkedIso Y hY).hom)
    (MarkedSSet.isTerminalSharpPoint.hom_ext _ _)
  have h' : MarkedSSet.absoluteCartesianEquivalences f'.left := by
    exact MarkedSSet.absoluteCartesianEquivalences.comp_mem _ _
      (MorphismProperty.of_isIso _ _) (MarkedSSet.absoluteCartesianEquivalences.comp_mem _ _
        hf (MorphismProperty.of_isIso _ _))
  have hu : f'.left.hom = f.hom := by
    change 𝟙 _ ≫ f.hom ≫ 𝟙 _ = f.hom
    simp only [Category.id_comp, Category.comp_id]
  rw [← hu]
  exact (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
    (MarkedSSet.categoricalEquivalences_of_absolute_naturalPoint
      (isCartesianFibration_toPoint X.obj) (isCartesianFibration_toPoint Y.obj) f' h')

variable {P : Type u} [PartialOrder P] [CategoryTheory.IsFiltered P]

def globalBoundLeg (F : MarkedSimplicialPresheafDiagram (oppositeFlags P)) (p : P) :
    F.value (op ⟨p⟩) ⟶ globalMarkedConeCoend P F := by
  change (boundedRestriction p F).value (boundedMaximum p) ⟶ globalMarkedConeCoend P F
  exact boundedMarkedConeCoendSection p (boundedRestriction p F) ≫ boundedCoendToGlobal p F

set_option backward.isDefEq.respectTransparency false in
/-- A filtered ordinary marked colimit has a naturally marked trial object
over a given naturally marked target. Marked stage equivalences yield finite
factorization through their original cocone legs. -/
theorem exists_trial_of_markedColimit {J : Type u} [SmallCategory J] [CategoryTheory.IsFiltered J]
    {D : J ⥤ MarkedSSet.{u}} {c : Cocone D} (hc : IsColimit c)
    (S : J → MarkedSSet.{u}) (hS : ∀ j, IsNaturallyMarkedQuasicategory (S j))
    (s : ∀ j, S j ⟶ D.obj j) (hs : ∀ j, MarkedSSet.absoluteCartesianEquivalences (s j))
    {N : MarkedSSet.{u}} (hN : IsNaturallyMarkedQuasicategory N) (t : c.pt ⟶ N) :
    ∃ (Q : MarkedSSet.{u}) (a : c.pt ⟶ Q) (b : Q ⟶ N)
      (hQ : IsNaturallyMarkedQuasicategory Q),
      a ≫ b = t ∧
      ∀ (A : SSet.{u}) [A.Finite] (f : A ⟶ Q.obj),
        ∃ (p : J) (g : A ⟶ (S p).obj),
          let _ : Q.obj.Quasicategory := hQ.1
          functionSpaceIsoClass (g ≫ (s p ≫ c.ι.app p ≫ a).hom) = functionSpaceIsoClass f := by
  let C := (Functor.const J).obj N
  let m : D ⟶ C := c.ι ≫ (Functor.const J).map t
  obtain ⟨M, _, hW, _, hFib⟩ := RelativeNerve.exists_markedProjectiveDiagramModel J
  let : ModelCategory (J ⥤ MarkedSSet.{u}) := M
  let : IsFibrant C := (hFib C).2 ⟨fun _ ↦ hN.1, fun _ ↦ hN.2⟩
  let R := factorizationData (trivialCofibrations _) (fibrations _) m
  let : Fibration R.p := (fibration_iff _).2 R.hp
  have hR : IsFibrant R.Z := isFibrant_of_fibration R.p
  have hRp (p : J) : IsNaturallyMarkedQuasicategory (R.Z.obj p) :=
    ⟨((hFib R.Z).1 hR).1 p, ((hFib R.Z).1 hR).2 p⟩
  have hw : ∀ p, MarkedSSet.absoluteCartesianEquivalences (R.i.app p) := by
    have h : weakEquivalences _ R.i := (weakEquivalence_iff _).1 ((mem_trivialCofibrations_iff _).1 R.hi).2
    rw [hW] at h
    exact h
  let Q := colimit R.Z
  let a : c.pt ⟶ Q := hc.desc ⟨Q, R.i ≫ (colimit.cocone R.Z).ι⟩
  let b : Q ⟶ N := colimit.desc R.Z ⟨N, R.p⟩
  have hQ : IsNaturallyMarkedQuasicategory Q :=
    quasicategory_and_marked_iff_of_filtered_isColimit (colimit.isColimit R.Z)
      (fun p ↦ (hRp p).1) (fun p ↦ (hRp p).2)
  have ha (p : J) : c.ι.app p ≫ a = R.i.app p ≫ colimit.ι R.Z p := hc.fac _ p
  refine ⟨Q, a, b, hQ, ?_, ?_⟩
  · apply hc.hom_ext
    intro p
    change c.ι.app p ≫ (a ≫ b) = c.ι.app p ≫ t
    rw [← Category.assoc, ha, Category.assoc]
    have hb : colimit.ι R.Z p ≫ b = R.p.app p := colimit.ι_desc _ _
    rw [hb]
    exact congrArg (fun k : D ⟶ C ↦ k.app p) R.fac
  · intro A _ f
    let : Q.obj.Quasicategory := hQ.1
    let : Fact (Cardinal.aleph0.{u}).IsRegular := ⟨Cardinal.isRegular_aleph0⟩
    let : IsCardinalFiltered J Cardinal.aleph0.{u} := (isCardinalFiltered_aleph0_iff.{u} J).2 inferInstance
    obtain ⟨p, g, hg⟩ := LeanFormalizations.Quasicategories.exists_factor_of_isKappaSmall
      (isColimitOfPreserves MarkedSSet.forget (colimit.isColimit R.Z))
      ((isKappaSmall_aleph0_iff A).2 inferInstance) f
    change A ⟶ (R.Z.obj p).obj at g
    change g ≫ (colimit.ι R.Z p).hom = f at hg
    let u := s p ≫ R.i.app p
    let : (R.Z.obj p).obj.Quasicategory := (hRp p).1
    have hq : MarkedSSet.absoluteCartesianEquivalences u :=
      MarkedSSet.absoluteCartesianEquivalences.comp_mem _ _
        (hs p) (hw p)
    have hu : categoricalEquivalences u.hom :=
      categoricalEquivalence_of_absolute_of_naturallyMarked (hS p) (hRp p) _ hq
    let : (S p).obj.Quasicategory := (hS p).1
    obtain ⟨r, _, hr⟩ := (categoricalEquivalences_iff_exists_inverse u.hom).1 hu
    refine ⟨p, g ≫ r, ?_⟩
    change functionSpaceIsoClass ((g ≫ r) ≫ (s p ≫ c.ι.app p ≫ a).hom) = functionSpaceIsoClass f
    have hm : s p ≫ c.ι.app p ≫ a = u ≫ colimit.ι R.Z p := by
      rw [ha, ← Category.assoc]
    rw [hm, MarkedSSet.comp_hom, Category.assoc, ← Category.assoc r,
      ← Category.assoc g, ← post_functionSpaceIsoClass, ← pre_functionSpaceIsoClass,
      hr, pre_functionSpaceIsoClass, Category.comp_id, post_functionSpaceIsoClass, hg]

end

end HigherToposTheory.EndpointChain
