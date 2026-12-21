module

import all HigherToposTheory.Chapter6.SpacesDescent.OriginalCartesianMate
import all HigherToposTheory.Chapter5.AssociatedIntervalComposition

open CategoryTheory Limits SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

open IntervalCorrespondence

set_option backward.isDefEq.respectTransparency false

variable {C : SSet.{u}} [C.Quasicategory] (σ : (Δ[2] : SSet.{u}) ⟶ C)

local notation "p" => arrowEndpoint C 1
local notation:max "E[" i "]" => stdSimplex.δ i ≫ σ
local notation:max "V[" i "]" => simplicialOvercategory (triangleVertex σ i)
local notation:max "ι[" i "]" => overcategoryToFixedTargetArrowFiber (triangleVertex σ i)

omit [C.Quasicategory] in
private theorem triangleFacePoint (i : Fin 3) (j : Fin 2) :
    edgeEndpointPoint E[i] j = triangleVertex σ (i.succAbove j) := by
  simpa only [SSet.const_comp] using triangleVertex_face σ i j

private def sliceFaceChart (i : Fin 3) (j : Fin 2) :
    V[i.succAbove j] ⟶ simplicialOvercategory (edgeEndpointPoint E[i] j) :=
  eqToHom (congrArg simplicialOvercategory (triangleFacePoint σ i j).symm)

private instance (i : Fin 3) (j : Fin 2) : IsIso (sliceFaceChart σ i j) :=
  inferInstanceAs (IsIso (eqToHom _))

private abbrev presentedEdge (i : Fin 3) :=
  triangleEdge p σ (fun j => V[j]) (fun j => ι[j])
    (fun j => categoricalEquivalences_overcategoryToFixedTargetArrowFiber (triangleVertex σ j)) i

omit [C.Quasicategory] in
private theorem compareSlicePoint {v w : (Δ[0] : SSet.{u}) ⟶ C} (h : v = w) :
    eqToHom (congrArg simplicialOvercategory h) ≫ overcategoryToFixedTargetArrowFiber w ≫
      pullback.fst p w = overcategoryToFixedTargetArrowFiber v ≫ pullback.fst p v := by
  subst w
  rw [eqToHom_refl, Category.id_comp]

omit [C.Quasicategory] in
private theorem compareTriangleFiber (i : Fin 3) (j : Fin 2) :
    ι[i.succAbove j] ≫ (triangleEdgeFiberIso p σ i j).inv ≫ pullback.fst _ _ =
      sliceFaceChart σ i j ≫ overcategoryToFixedTargetArrowFiber (edgeEndpointPoint E[i] j) ≫
        (SimplicialCorrespondence.edgeEndpointFiberIso p E[i] j).inv ≫ pullback.fst _ _ := by
  apply pullback.hom_ext
  · have hA := congrArg ((triangleEdgeFiberIso p σ i j).inv ≫ ·) (triangleEdgeFiberIso_hom_fst p σ i j)
    simp only [Iso.inv_hom_id_assoc] at hA
    have hB := congrArg ((SimplicialCorrespondence.edgeEndpointFiberIso p E[i] j).inv ≫ ·)
      (SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst p E[i] j)
    simp only [Iso.inv_hom_id_assoc] at hB
    simp only [Category.assoc]
    exact (congrArg (ι[i.succAbove j] ≫ ·) hA).symm.trans
      ((compareSlicePoint (triangleFacePoint σ i j).symm).symm.trans
        (congrArg (fun k => sliceFaceChart σ i j ≫ overcategoryToFixedTargetArrowFiber _ ≫ k) hB))
  · simp only [Category.assoc, pullback.condition, SSet.comp_const]

private theorem sourceIncluded (i : Fin 3) :
    (presentedEdge σ i).sourceInclusion = sliceFaceChart σ i 0 ≫ (slicePullbackCorrespondence E[i]).sourceInclusion := by
  change (ι[i.succAbove 0] ≫ (triangleEdgeFiberIso p σ i 0).inv) ≫ pullback.fst _ _ =
    sliceFaceChart σ i 0 ≫ (overcategoryToFixedTargetArrowFiber _ ≫
      (SimplicialCorrespondence.edgeEndpointFiberIso p E[i] 0).inv) ≫ pullback.fst _ _
  simp only [Category.assoc]
  exact compareTriangleFiber σ i 0

private theorem targetIncluded (i : Fin 3) :
    (presentedEdge σ i).targetInclusion = sliceFaceChart σ i 1 ≫ (slicePullbackCorrespondence E[i]).targetInclusion := by
  change (ι[i.succAbove 1] ≫ (triangleEdgeFiberIso p σ i 1).inv) ≫ pullback.fst _ _ =
    sliceFaceChart σ i 1 ≫ (overcategoryToFixedTargetArrowFiber _ ≫
      (SimplicialCorrespondence.edgeEndpointFiberIso p E[i] 1).inv) ≫ pullback.fst _ _
  simp only [Category.assoc]
  exact compareTriangleFiber σ i 1

/-- Compare the actual slice reindexing with its presentation on one
specified face of the coherent triangle. -/
theorem associatedRight_presentedTriangleEdge (i : Fin 3)
    (g : simplicialOvercategory (edgeEndpointPoint E[i] 1) ⟶ simplicialOvercategory (edgeEndpointPoint E[i] 0))
    (hg : (slicePullbackCorrespondence E[i]).IsAssociatedRight g) :
    (presentedEdge σ i).IsAssociatedRight (sliceFaceChart σ i 1 ≫ g ≫ inv (sliceFaceChart σ i 0)) := by
  obtain ⟨H, hH⟩ := hg
  obtain ⟨G, hG⟩ := IntervalCorrespondence.Cylinder.precomp (slicePullbackCorrespondence E[i]) H (sliceFaceChart σ i 1)
  refine ⟨⟨G.hom, G.over, ?_, ?_⟩, fun z => ?_⟩
  · rw [G.atSource, sourceIncluded]
    simp only [Category.assoc, IsIso.inv_hom_id_assoc]
  · exact G.atTarget.trans (targetIncluded σ i).symm
  · rw [hG]
    exact hH _

/-- Cartesian reindexing composes along the supplied triangle of actual
edges, with the equality transports for their slice endpoints explicit. -/
theorem sliceReindexing_comp_triangle (hp : IsCartesianFibration p)
    (g₂ : simplicialOvercategory (edgeEndpointPoint E[2] 1) ⟶ simplicialOvercategory (edgeEndpointPoint E[2] 0))
    (g₀ : simplicialOvercategory (edgeEndpointPoint E[0] 1) ⟶ simplicialOvercategory (edgeEndpointPoint E[0] 0))
    (g₁ : simplicialOvercategory (edgeEndpointPoint E[1] 1) ⟶ simplicialOvercategory (edgeEndpointPoint E[1] 0))
    (h₂ : (slicePullbackCorrespondence E[2]).IsAssociatedRight g₂)
    (h₀ : (slicePullbackCorrespondence E[0]).IsAssociatedRight g₀)
    (h₁ : (slicePullbackCorrespondence E[1]).IsAssociatedRight g₁)
    (ht : edgeEndpointPoint E[1] 1 = edgeEndpointPoint E[0] 1)
    (hm : edgeEndpointPoint E[0] 0 = edgeEndpointPoint E[2] 1)
    (hs : edgeEndpointPoint E[2] 0 = edgeEndpointPoint E[1] 0) :
    AreHomotopic g₁ (eqToHom (congrArg simplicialOvercategory ht) ≫ g₀ ≫
      eqToHom (congrArg simplicialOvercategory hm) ≫ g₂ ≫ eqToHom (congrArg simplicialOvercategory hs)) := by
  have hcomp := isAssociatedRight_triangleEdge_comp p σ (fun j => V[j]) (fun j => ι[j])
    (fun j => categoricalEquivalences_overcategoryToFixedTargetArrowFiber (triangleVertex σ j)) hp
    (associatedRight_presentedTriangleEdge σ 2 g₂ h₂) (associatedRight_presentedTriangleEdge σ 0 g₀ h₀)
  let : V[0].Quasicategory := quasicategory_simplicialOvercategory _
  have hc : IsCartesianFibration (presentedEdge σ 1).projection :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p E[1]) hp
  have hh := (presentedEdge σ 1).areHomotopic_of_isAssociatedRight hc
    (associatedRight_presentedTriangleEdge σ 1 g₁ h₁) hcomp
  have hc' := (hh.comp_left (inv (sliceFaceChart σ 1 1))).comp_right (sliceFaceChart σ 1 0)
  simp only [Category.assoc, IsIso.inv_hom_id_assoc, IsIso.inv_hom_id, Category.comp_id] at hc'
  simpa only [sliceFaceChart, inv_eqToHom, eqToHom_trans_assoc, eqToHom_trans] using hc'

end
end HigherToposTheory
