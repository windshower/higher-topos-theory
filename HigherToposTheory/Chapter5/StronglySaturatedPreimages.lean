module

public import HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
public import HigherToposTheory.Chapter5.PresheafAmbient
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import HigherToposTheory.Chapter5.PresheafSequentialColimits

/-!
# Inverse images of strongly saturated edge classes

[HTT Remark 5.5.4.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=496),
printed p. 478. These comparisons use postcomposition on the actual
simplicial set of arrows, including its small colimit diagrams.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open HigherToposTheory.LocalEquivalences
open scoped Simplicial

universe u w

namespace HigherToposTheory

noncomputable section

variable {C D : SSet.{u}} (F : C ⟶ D)

set_option backward.isDefEq.respectTransparency false in
private theorem arrowSquare_postcomp (s : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    arrowCoherentPushoutSquare (s ≫ (ihom (Δ[1] : SSet.{u})).map F) =
      arrowCoherentPushoutSquare s ≫ F := by
  simp only [arrowCoherentPushoutSquare, arrowCoherentSquare_eq, uncurry_natural_right,
    Category.assoc]

private theorem evalAtVertex_postcomp (x : (Δ[1] : SSet.{u}) _⦋0⦌) :
    (ihom (Δ[1] : SSet.{u})).map F ≫ evalAtVertex x D = evalAtVertex x C ≫ F := by
  rw [← Category.id_comp ((ihom (Δ[1] : SSet.{u})).map F), comp_evalAtVertex, uncurry_natural_right,
    ← Category.assoc, ← comp_evalAtVertex, Category.id_comp]

private theorem small_pushoutShape : FunctorToTypes.Small.{w} (Λ[2, 0] : SSet.{u}) := by
  rintro ⟨d⟩
  have h : Function.Injective (((Λ[2, 0] : (Δ[2] : SSet.{u}).Subcomplex).ι).app (op d)) :=
    (mono_iff_injective _).1 inferInstance
  let : Finite ((Δ[2] : SSet.{u}).obj (op d)) := inferInstance
  let : Finite ((Λ[2, 0] : SSet.{u}).obj (op d)) := Finite.of_injective _ h
  infer_instance

private theorem evalColimit_exists {K S : SSet.{u}}
    (hD : PresheafAmbient.AdmitsSmallColimits.{w,u} D) [FunctorToTypes.Small.{w} K]
    (q : simplicialRightCone K ⟶ (ihom S).obj D) (x : S _⦋0⦌) :
    ∃ q' : simplicialRightCone K ⟶ D,
      simplicialRightConeDiagram.app K ≫ q' =
        (simplicialRightConeDiagram.app K ≫ q) ≫ evalAtVertex x D ∧ IsColimitDiagram q' :=
  @hD K inferInstance ((simplicialRightConeDiagram.app K ≫ q) ≫ evalAtVertex x D)

/-- Postcomposition by a small-colimit-preserving functor preserves the
original small colimit cones in the arrow quasicategory. -/
theorem isColimitDiagram_postcomp_arrows [C.Quasicategory] [D.Quasicategory]
    (hC : PresheafAmbient.AdmitsSmallColimits.{w,u} C)
    (hD : PresheafAmbient.AdmitsSmallColimits.{w,u} D)
    (hF : PresheafAmbient.PreservesSmallColimits.{w,u} F)
    {K : SSet.{u}} [FunctorToTypes.Small.{w} K] {q : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hq : IsColimitDiagram q) :
    IsColimitDiagram (q ≫ (ihom (Δ[1] : SSet.{u})).map F) := by
  apply (isColimitDiagram_functorSimplicialSet_iff _ (evalColimit_exists hD _)).2
  intro x
  have hEval : ((q ≫ (ihom (Δ[1] : SSet.{u})).map F) ≫ evalAtVertex x D) =
      (q ≫ evalAtVertex x C) ≫ F :=
    (Category.assoc q _ _).trans ((congrArg (q ≫ ·) (evalAtVertex_postcomp F x)).trans
      (Category.assoc q _ _).symm)
  have hSource := (isColimitDiagram_functorSimplicialSet_iff q (evalColimit_exists hC q)).1 hq x
  exact (congrArg (fun c : simplicialRightCone K ⟶ D ↦ IsColimitDiagram c) hEval).mpr (hF _ hSource)

/-- Pulling an original edge class back along a small-colimit-preserving
functor preserves strong saturation. -/
theorem LocalEquivalences.IsStronglySaturated.preimage [C.Quasicategory] [D.Quasicategory]
    (hC : PresheafAmbient.AdmitsSmallColimits.{w,u} C)
    (hD : PresheafAmbient.AdmitsSmallColimits.{w,u} D)
    (hF : PresheafAmbient.PreservesSmallColimits.{w,u} F)
    {W : Set ((Δ[1] : SSet.{u}) ⟶ D)} (hW : IsStronglySaturated.{u,w} W) :
    IsStronglySaturated.{u,w} ((· ≫ F) ⁻¹' W) where
  pushout {s} hs h0 := by
    let : FunctorToTypes.Small.{w} (Λ[2, 0] : SSet.{u}) := small_pushoutShape
    have hs' : IsColimitDiagram (arrowCoherentPushoutSquare (s ≫ (ihom (Δ[1] : SSet.{u})).map F)) := by
      rw [arrowSquare_postcomp]
      exact hF _ hs
    have h0' : edgeOfArrowVertex ((s ≫ (ihom (Δ[1] : SSet.{u})).map F).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)) ∈ W := by
      simp only [NatTrans.comp_app_apply, postcomp_arrow_vertex]
      exact h0
    simpa only [Set.mem_preimage, NatTrans.comp_app_apply, postcomp_arrow_vertex] using hW.pushout hs' h0'
  colimit {K q} hK hq h0 := by
    let : FunctorToTypes.Small.{w} K := hK
    have hq' := isColimitDiagram_postcomp_arrows F hC hD hF hq
    have h0' (x : K _⦋0⦌) : edgeOfArrowVertex
        ((simplicialRightConeDiagram.app K ≫ (q ≫ (ihom (Δ[1] : SSet.{u})).map F)).app (op ⦋0⦌) x) ∈ W := by
      simp only [← Category.assoc, NatTrans.comp_app_apply, postcomp_arrow_vertex]
      exact h0 x
    have hApex : edgeOfArrowVertex ((q ≫ (ihom (Δ[1] : SSet.{u})).map F).app (op ⦋0⦌)
        (simplicialRightConeVertex K)) =
        edgeOfArrowVertex (q.app (op ⦋0⦌) (simplicialRightConeVertex K)) ≫ F :=
      postcomp_arrow_vertex F _
    exact (congrArg (· ∈ W) hApex).mp (hW.colimit hK hq' h0')
  twoOfThree s := by
    simpa only [Set.mem_preimage, Category.assoc] using hW.twoOfThree (s ≫ F)

private theorem isLocalEquivalence_empty_of_equivalenceEdge [D.Quasicategory] {f : (Δ[1] : SSet.{u}) ⟶ D}
    (hf : IsEquivalenceEdge f) :
    LocalEquivalences.IsLocalEquivalence ∅ f := by
  intro z _
  apply (isIso_nativePrecomposition_iff_representedEdge z f).1
  unfold nativePrecomposition
  apply (isIso_reverseEdgeTransport_iff_geometricRestriction _ _ _).2
  apply (geometric_overSections_iff_opUnder z f).2
  let : D.op.Quasicategory := quasicategory_op
  exact simplicialGeometricWeakEquivalences_of_homotopyInverse
    ((isEquivalenceEdge_iff_underSections (edgeOp f)).1 (isEquivalenceEdge_op_iff.2 hf) _)

/-- The edges carried to equivalences by the original colimit-preserving
functor form a strongly saturated class. -/
theorem isStronglySaturated_equivalenceKernel [C.Quasicategory] [D.Quasicategory]
    (hC : PresheafAmbient.AdmitsSmallColimits.{w,u} C)
    (hD : PresheafAmbient.AdmitsSmallColimits.{w,u} D)
    (hF : PresheafAmbient.PreservesSmallColimits.{w,u} F) :
    IsStronglySaturated.{u,w} {f | IsEquivalenceEdge (f ≫ F)} := by
  have he : ({f | IsEquivalenceEdge f} : Set ((Δ[1] : SSet.{u}) ⟶ D)) =
      {f | LocalEquivalences.IsLocalEquivalence ∅ f} := by
    ext f
    exact ⟨isLocalEquivalence_empty_of_equivalenceEdge, isEquivalenceEdge_of_isLocalEquivalence_empty⟩
  have hW : IsStronglySaturated.{u,w} ({f | IsEquivalenceEdge f} : Set ((Δ[1] : SSet.{u}) ⟶ D)) := by
    rw [he]
    exact isStronglySaturated_isLocalEquivalence
      (fun _ hK p ↦ @hD _ hK p) ∅
  exact hW.preimage F hC hD hF

end

end HigherToposTheory
