module

import HigherToposTheory.Chapter5.SpacesCotensorPoints

/-!
The naturality statement applies to the values of a cone of diagrams of spheres: a class which
becomes constant along an edge of the indexing simplicial set gives a sphere which extends to the
simplex after this restriction.
-/

open CategoryTheory HigherToposTheory Limits MonoidalClosed Opposite SSet
open scoped Simplicial

universe u

example : List Lean.Name := [
  ``homotopy_fixedSource_transport,
  ``spacesEdge_eq_spacesEdgeOfHom,
  ``simplicialLeftConeLeg_source,
  ``simplicialLeftConeLeg_target,
  ``boundaryULiftIso_hom_boundaryLastVertex]

example {B : SSet.{u + 1}} {k : ℕ} {P G : B ⟶ spaces.{u}}
    (Q : simplicialLeftCone (∂Δ[k] : SSet.{u + 1}) ⟶ (ihom B).obj spaces.{u})
    (hP : simplicialLeftConePoint.app _ ≫ Q = SSet.const (functionSpaceVertexEquiv B _ P))
    (hG : simplicialLeftConeDiagram.app _ ≫ Q = SSet.const (functionSpaceVertexEquiv B _ G))
    {b b' : B _⦋0⦌} (e : Edge b b')
    (g : (∂Δ[k] : SSet.{u}) ⟶ (spaces.vertexEquiv (G.app (op ⦋0⦌) b)).obj)
    (c : π₀ (spaces.vertexEquiv (P.app (op ⦋0⦌) b)).obj)
    (hc : conePointClass (boundaryULiftIso k) _ (comp_evalAtVertex_eq_const hP b)
      (comp_evalAtVertex_eq_const hG b) c = simplicialMapClass g)
    (hnull : ∃ x, conePointClass (boundaryULiftIso k) _ (comp_evalAtVertex_eq_const hP b')
      (comp_evalAtVertex_eq_const hG b') (mapπ₀ (spacesHom (e.map P)).hom c) =
        simplicialMapClass (SSet.const x)) :
    ∃ h : Δ[k] ⟶ (spaces.vertexEquiv (G.app (op ⦋0⦌) b')).obj,
      (boundary k).ι ≫ h = g ≫ (spacesHom (e.map G)).hom := by
  have := (spaces.vertexEquiv (G.app (op ⦋0⦌) b')).property
  rw [exists_simplex_extension_iff_simplicialMapClass_eq_const]
  obtain ⟨x, hx⟩ := hnull
  refine ⟨x, ?_⟩
  rw [← hx, conePointClass_evalAtVertex_naturality _ Q hP hG, hc, simplicialMapClasses_map_class]
