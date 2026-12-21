module

public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.ShrunkMarkedConeCylinder
public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredConeTrialModel
public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredCoendSmall
public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredPosetConeChart
public import Mathlib.CategoryTheory.Limits.Final
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredCoendSmall
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredConeTrialModel
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredConeCoend
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredPosetConeChart
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.ShrunkMarkedConeCylinder
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.MarkedSmallUniverse
import HigherToposTheory.Chapter3.CatInfinity

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.MarkedSSet LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.EndpointChain

noncomputable section

private abbrev L := markedUniverseLift.{u}
private abbrev Lff := fullyFaithfulMarkedUniverseLift.{u}

set_option backward.isDefEq.respectTransparency false in
/-- Shrink the values and legs of the given ordinary marked cocone. -/
def shrinkMarkedCocone {J : Type u} [SmallCategory J] {D : J ⥤ MarkedSSet.{u+1}}
    [∀ j, FunctorToTypes.Small.{u} (D.obj j).obj]
    (c : Cocone D) [FunctorToTypes.Small.{u} c.pt.obj] :
    Cocone (shrinkMarkedDiagram D) where
  pt := shrinkMarked c.pt
  ι := ⟨fun j ↦ shrinkMarkedMap (show D.obj j ⟶ c.pt from c.ι.app j), by
    intro j k f
    apply Lff.map_injective
    apply (cancel_mono (shrinkMarkedIso c.pt).hom).1
    change L.map (shrinkMarkedMap (D.map f) ≫ shrinkMarkedMap (show D.obj k ⟶ c.pt from c.ι.app k)) ≫
      (shrinkMarkedIso c.pt).hom = L.map (shrinkMarkedMap (show D.obj j ⟶ c.pt from c.ι.app j) ≫ 𝟙 _) ≫
      (shrinkMarkedIso c.pt).hom
    rw [Category.comp_id, CategoryTheory.Functor.map_comp, Category.assoc,
      shrinkMarkedIso_naturality, ← Category.assoc, shrinkMarkedIso_naturality,
      Category.assoc, shrinkMarkedIso_naturality]
    exact congrArg ((shrinkMarkedIso (D.obj j)).hom ≫ ·)
      ((c.ι.naturality f).trans (Category.comp_id _))⟩

/-- The small marked comparison reflects the colimit property and retains
the literal shrunken cocone legs. -/
def isColimit_shrinkMarkedCocone {J : Type u} [SmallCategory J] {D : J ⥤ MarkedSSet.{u+1}}
    [∀ j, FunctorToTypes.Small.{u} (D.obj j).obj] {c : Cocone D}
    [FunctorToTypes.Small.{u} c.pt.obj] (hc : IsColimit c) : IsColimit (shrinkMarkedCocone c) := by
  let : L.Full := Lff.full
  let : L.Faithful := Lff.faithful
  let e := shrinkMarkedDiagramLiftIso D
  apply isColimitOfReflects L
  refine (IsColimit.precomposeHomEquiv e c).symm hc |>.ofIsoColimit
    (Cocone.ext (shrinkMarkedIso c.pt).symm fun j ↦ ?_)
  apply (cancel_mono (shrinkMarkedIso c.pt).hom).1
  change ((shrinkMarkedIso (D.obj j)).hom ≫ c.ι.app j ≫ (shrinkMarkedIso c.pt).inv) ≫
    (shrinkMarkedIso c.pt).hom = L.map (shrinkMarkedMap (show D.obj j ⟶ c.pt from c.ι.app j)) ≫ (shrinkMarkedIso c.pt).hom
  rw [shrinkMarkedIso_naturality]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
theorem isNaturallyMarkedQuasicategory_shrink (X : MarkedSSet.{u+1})
    [FunctorToTypes.Small.{u} X.obj] (h : IsNaturallyMarkedQuasicategory X) :
    IsNaturallyMarkedQuasicategory (shrinkMarked X) := by
  let E := shrinkUniverseComparison X.obj
  let : X.obj.Quasicategory := h.1
  let : InnerFibration E.hom := ⟨innerFibrations.of_isIso _⟩
  have hLift : (SSet.uliftFunctor.{u+1,u}.obj (shrinkMarked X).obj).Quasicategory :=
    SSet.quasicategory_of_innerFibration E.hom
  refine ⟨(quasicategory_ulift_iff _).1 hLift, fun e ↦ ?_⟩
  change liftEdge e ≫ E.hom ∈ X.marked ↔ Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct
  rw [h.2]
  have hLiftEdge : SSet.yonedaEquiv (liftEdge e) = ULift.up (SSet.yonedaEquiv e) := rfl
  rw [SSet.yonedaEquiv_comp, hLiftEdge]
  let t := Edge.mk' (X := (SSet.uliftFunctor.{u+1,u}).obj (shrinkMarked X).obj)
    (ULift.up (SSet.yonedaEquiv e))
  have hCore := mem_equivalenceCore_uliftFunctor_iff.{u+1,u} (SSet.yonedaEquiv e)
  rw [edge_mem_equivalenceCore_iff, edge_mem_equivalenceCore_iff] at hCore
  refine (Iff.intro ?_ ?_).trans hCore
  · rintro ⟨I⟩
    refine ⟨(I.map E.inv).ofEq ?_⟩
    rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, ← NatTrans.comp_app_apply, E.hom_inv_id, NatTrans.id_app]
    rfl
  · rintro ⟨I⟩
    exact ⟨(I.map E.hom).ofEq rfl⟩

section Trial

variable {P : Type (u + 1)} [PartialOrder P] [Small.{u} P] [CategoryTheory.IsFiltered P]

private abbrev stage (F : MarkedSimplicialPresheafDiagram (oppositeFlags P)) (p : P) :=
  F.value (op ⟨p⟩)

private instance smallRaw (F : MarkedSimplicialPresheafDiagram (oppositeFlags P))
    [hF : ∀ p, FunctorToTypes.Small.{u} (stage F p).obj] :
    FunctorToTypes.Small.{u} (globalMarkedConeCoend P F).obj :=
  small_globalMarkedConeCoend F fun x ↦ hF (unop x).val

private instance smallBound (F : MarkedSimplicialPresheafDiagram (oppositeFlags P))
    [hF : ∀ p, FunctorToTypes.Small.{u} (stage F p).obj] (p : P) :
    FunctorToTypes.Small.{u} ((boundedMarkedCoendDiagram F).obj p).obj :=
  small_globalMarkedConeCoend (boundedRestriction p F) fun x ↦ hF (unop x).val.val

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- With a small final presentation of the bounded coend diagram, keep the
exact shrunken map to the chosen target and the original bound legs. -/
private theorem exists_trialOfShrunkMarkedCone
    {J : Type u} [SmallCategory J] [CategoryTheory.IsFiltered J] (j : J ⥤ P) [j.Final]
    (F : MarkedSimplicialPresheafDiagram (oppositeFlags P))
    [hF : ∀ p, FunctorToTypes.Small.{u} (stage F p).obj]
    (hS : ∀ p, IsNaturallyMarkedQuasicategory (stage F p))
    {N : MarkedSSet.{u+1}} [FunctorToTypes.Small.{u} N.obj]
    (hN : IsNaturallyMarkedQuasicategory N) (t : globalMarkedConeCoend P F ⟶ N) :
    ∃ (Q : MarkedSSet.{u}) (a : shrinkMarked (globalMarkedConeCoend P F) ⟶ Q)
      (b : Q ⟶ shrinkMarked N) (hQ : IsNaturallyMarkedQuasicategory Q),
      a ≫ b = shrinkMarkedMap t ∧
      ∀ (A : SSet.{u}) [A.Finite] (f : A ⟶ Q.obj),
        ∃ (k : J) (g : A ⟶ (shrinkMarked (stage F (j.obj k))).obj),
          let _ : Q.obj.Quasicategory := hQ.1
          functionSpaceIsoClass (g ≫ (shrinkMarkedMap (globalBoundLeg F (j.obj k)) ≫ a).hom) =
            functionSpaceIsoClass f := by
  let c := (boundedMarkedCoendCocone F).whisker j
  let hc : IsColimit c :=
    (CategoryTheory.Functor.Final.isColimitWhiskerEquiv j _).symm (isColimit_boundedMarkedCoendCocone F)
  let : ∀ k : J, FunctorToTypes.Small.{u} ((j ⋙ boundedMarkedCoendDiagram F).obj k).obj :=
    fun k ↦ smallBound F (j.obj k)
  let : ∀ k : J, FunctorToTypes.Small.{u} ((boundedRestriction (j.obj k) F).value
    (boundedMaximum (j.obj k))).obj := fun k ↦ hF (j.obj k)
  let : FunctorToTypes.Small.{u} c.pt.obj := smallRaw F
  let : ∀ k : J, FunctorToTypes.Small.{u} (boundedMarkedConeCoend (j.obj k)
    (boundedRestriction (j.obj k) F)).obj := fun k ↦ smallBound F (j.obj k)
  let S (k : J) := shrinkMarked (stage F (j.obj k))
  let s (k : J) : S k ⟶ (shrinkMarkedDiagram (j ⋙ boundedMarkedCoendDiagram F)).obj k :=
    shrinkMarkedMap (boundedMarkedConeCoendSection (j.obj k) (boundedRestriction (j.obj k) F))
  have hs (k : J) : absoluteCartesianEquivalences (s k) := by
    let p := j.obj k
    let H := boundedRestriction p F
    let : FunctorToTypes.Small.{u} (boundedMarkedConeCoend p H).obj := smallBound F p
    let : FunctorToTypes.Small.{u} (H.value (boundedMaximum p)).obj := hF p
    exact absoluteCartesianEquivalence_shrink_of_marked_retraction
      (boundedMarkedConeCoendSection p H) (boundedMarkedConeCoendProjection p H)
      (boundedMarkedConeCoendCylinder p H)
      (MarkedSSet.hom_ext (boundedConeCoendCylinder_zero p H.diagram))
      (MarkedSSet.hom_ext (boundedConeCoendCylinder_one p H.diagram))
      (MarkedSSet.hom_ext (boundedConeCoendSection_projection p H.diagram))
  obtain ⟨Q, a, b, hQ, hab, h⟩ := exists_trial_of_markedColimit
    (isColimit_shrinkMarkedCocone hc) S
    (fun k ↦ isNaturallyMarkedQuasicategory_shrink _ (hS (j.obj k))) s hs
    (isNaturallyMarkedQuasicategory_shrink _ hN) (shrinkMarkedMap t)
  refine ⟨Q, a, b, hQ, hab, ?_⟩
  intro A _ f
  obtain ⟨k, g, hg⟩ := h A f
  refine ⟨k, g, ?_⟩
  have hm : shrinkMarkedMap (globalBoundLeg F (j.obj k)) =
      s k ≫ (shrinkMarkedCocone c).ι.app k := by
    apply Lff.map_injective
    apply (cancel_mono (shrinkMarkedIso (globalMarkedConeCoend P F)).hom).1
    have hleg : globalBoundLeg F (j.obj k) = boundedMarkedConeCoendSection (j.obj k)
        (boundedRestriction (j.obj k) F) ≫ boundedCoendToGlobal (j.obj k) F := rfl
    rw [shrinkMarkedIso_naturality, hleg, Functor.map_comp, Category.assoc]
    change _ = L.map (shrinkMarkedMap (boundedMarkedConeCoendSection (j.obj k)
      (boundedRestriction (j.obj k) F))) ≫ L.map (shrinkMarkedMap (boundedCoendToGlobal (j.obj k) F)) ≫ _
    rw [shrinkMarkedIso_naturality, ← Category.assoc (L.map _)]
    exact congrArg (· ≫ boundedCoendToGlobal (j.obj k) F)
      (shrinkMarkedIso_naturality (boundedMarkedConeCoendSection (j.obj k)
        (boundedRestriction (j.obj k) F))).symm
  rw [hm]
  exact hg

end Trial

end

end HigherToposTheory.EndpointChain
