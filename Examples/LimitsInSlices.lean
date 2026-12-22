module

import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import HigherToposTheory.Chapter7.SheafSliceLimits

/-!
# Cotensors by spheres in slices of sheaves, and limits that depend on the slice

Let `G` be a sheaf of spaces on `X` and `a` an object of the slice over `G`. The cotensor of `a` by
the sphere `∂Δ[n]` exists in the slice, and the functor `F ↦ F(- ∩ V)` carries it to the cotensor of
the restricted object over the restricted sheaf.

The ambient cone of a cone in a slice has one more object, the base of the slice, and it cannot be
left out: the identity of the vertex `0` of `Δ¹` is a final object of the slice over `0`, but its
image `0` is not a final object of `Δ¹`. So the projection from a slice does not preserve the limit
of the empty diagram.
-/

open CategoryTheory HigherToposTheory LeanFormalizations.Quasicategories Opposite SSet
  TopologicalSpace
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.LimitsInSlices

variable {X : Type (u + 1)} [TopologicalSpace X]

private instance (n : ℕ) : FunctorToTypes.Small.{u} (∂Δ[n] : SSet.{u + 1}) := by
  intro d
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ((∂Δ[n] : SSet.{u + 1}).obj d)
  exact Small.mk' (e.trans (Equiv.ulift : ULift.{u} (Fin m) ≃ Fin m).symm)

/-- Cotensors by spheres exist in the slice over a sheaf of spaces, and restriction to `V`
preserves them. -/
theorem exists_sphereCotensor (G : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (a : (simplicialOvercategory (SSet.const G : (Δ[0] : SSet.{u + 1}) ⟶ _)) _⦋0⦌) (n : ℕ)
    (V : Opens X) :
    ∃ q : HigherToposTheory.simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n] : SSet.{u + 1}) ⟶ _,
      HigherToposTheory.simplicialJoinInr _ _ ≫ q = SSet.const a ∧ IsLimitDiagram q ∧
        HigherToposTheory.simplicialJoinInr _ _ ≫ q ≫ pointSliceMap (infSheaves V spaces.{u}) G =
          SSet.const ((pointSliceMap (infSheaves V spaces.{u}) G).app (op ⦋0⦌) a) ∧
        IsLimitDiagram (q ≫ pointSliceMap (infSheaves V spaces.{u}) G) := by
  obtain ⟨q, hq, hlim⟩ := exists_limitDiagram_overcategory_sheavesOfSpace G
    (SSet.const a : (∂Δ[n] : SSet.{u + 1}) ⟶ _)
  refine ⟨q, hq, hlim, ?_, isLimitDiagram_comp_pointSliceMap_infSheaves V G hlim⟩
  rw [← Category.assoc, hq, SSet.const_comp]

/-- The vertex `0` of `Δ¹`. -/
def zero : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

/-- **The projection of a slice does not preserve limits of the empty diagram.** The identity of
`0` is final in the slice of `Δ¹` over `0`, but `0` is not final in `Δ¹`. -/
theorem isFinal_slice_and_not_isFinal :
    letI := quasicategory_stdSimplex.{u} 1
    IsFinal _ (overcategoryVertex (Edge.id zero.{u})) ∧ ¬ IsFinal (Δ[1] : SSet.{u}) zero := by
  let := quasicategory_stdSimplex.{u} 1
  refine ⟨isFinal_overcategoryVertex_id _, fun h ↦ ?_⟩
  obtain ⟨e, h₁, h₀⟩ := h.exists_hom (stdSimplex.obj₀Equiv.symm 1)
  have hle : stdSimplex.asOrderHom e 0 ≤ stdSimplex.asOrderHom e 1 :=
    (stdSimplex.asOrderHom e).monotone (by decide)
  have h₁' := congrArg (fun x : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ x 0) h₁
  have h₀' := congrArg (fun x : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ x 0) h₀
  change e 0 = 1 at h₁'
  change e 1 = 0 at h₀'
  change e 0 ≤ e 1 at hle
  rw [h₁', h₀'] at hle
  exact absurd hle (by decide)

end HigherToposTheory.Examples.LimitsInSlices
