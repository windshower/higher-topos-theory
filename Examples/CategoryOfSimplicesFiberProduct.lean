module

import HigherToposTheory.Chapter6.CategoryOfSimplicesFiberProduct

/-!
An object of the fiber product of `Δ ⥤ SSet` and `Over K ⥤ SSet` need not come from a simplex
on the nose. The top subcomplex of `Δ[n]` is a simplicial set different from `Δ[n]` with an
isomorphism to it, so a simplex `σ : Δ[n] ⟶ K` also gives the object `(⦋n⦌, ⊤ ⟶ Δ[n] ⟶ K)`
whose structure isomorphism is not an identity. The inverse of the equivalence sends it back
to `σ`.

In the fiber product with an equality of objects, the vertex `0` of `Δ[1]`, viewed over `⦋0⦌`,
is the image of exactly one simplex of `Δ[1]`, namely that vertex. The arrow from it to the
identity of `Δ[1]` given by the inclusion of the vertex comes from exactly one morphism of
`Δ/Δ[1]`.
-/

open CategoryTheory Limits SSet HigherToposTheory
open scoped Simplicial

namespace CategoryOfSimplicesFiberProductExamples

noncomputable section

variable {K : SSet.{0}} {n : ℕ} (σ : (Δ[n] : SSet.{0}) ⟶ K)

/-- The simplex `σ`, presented through the top subcomplex of `Δ[n]`. -/
private def topPresentation : CategoricalPullback SSet.stdSimplex.{0} (Over.forget K) where
  fst := ⦋n⦌
  snd := Over.mk ((⊤ : (Δ[n] : SSet.{0}).Subcomplex).ι ≫ σ)
  iso := (Subcomplex.topIso _).symm

/-- The inverse of the equivalence recovers the simplex `σ`. -/
example : (CategoryOfSimplices.fiberProductEquivalence K).inverse.obj (topPresentation σ) =
    CategoryOfSimplices.mk σ :=
  rfl

/-- The vertex `0` of `Δ[1]` as an object of the fiber product with an equality of objects. -/
private def vertexZero :
    (strictPullbackObjects SSet.stdSimplex.{0} (Over.forget (Δ[1] : SSet.{0}))).FullSubcategory :=
  ⟨⟨⦋0⦌, Over.mk (stdSimplex.δ (1 : Fin 2)), Iso.refl _⟩, rfl, rfl⟩

/-- The identity of `Δ[1]` as an object of the fiber product with an equality of objects. -/
private def edge :
    (strictPullbackObjects SSet.stdSimplex.{0} (Over.forget (Δ[1] : SSet.{0}))).FullSubcategory :=
  ⟨⟨⦋1⦌, Over.mk (𝟙 _), Iso.refl _⟩, rfl, rfl⟩

/-- Exactly one simplex of `Δ[1]` goes to `vertexZero`, namely the vertex `0`. -/
example (x : CategoryOfSimplices (Δ[1] : SSet.{0})) :
    (CategoryOfSimplices.toStrictFiberProduct _).obj x = vertexZero ↔
      x = CategoryOfSimplices.mk (stdSimplex.δ (1 : Fin 2)) := by
  constructor
  · intro hx
    exact (CategoryOfSimplices.bijective_toStrictFiberProduct_obj _).1 hx
  · rintro rfl
    rfl

/-- The face inclusion `⦋0⦌ ⟶ ⦋1⦌` missing `1`, together with the same map over `Δ[1]`, is a
morphism from `vertexZero` to `edge`. -/
private def vertexToEdge : vertexZero ⟶ edge :=
  ObjectProperty.homMk
    { fst := SimplexCategory.δ 1
      snd := Over.homMk (stdSimplex.δ (1 : Fin 2)) (Category.comp_id _)
      w := by
        simp [vertexZero, edge]
        rfl }

/-- The morphism `vertexToEdge` comes from exactly one morphism of `Δ/Δ[1]`. -/
example :
    ∃! g : CategoryOfSimplices.mk (stdSimplex.δ (1 : Fin 2)) ⟶
        CategoryOfSimplices.mk (𝟙 (Δ[1] : SSet.{0})),
      (CategoryOfSimplices.toStrictFiberProduct _).map g = vertexToEdge := by
  obtain ⟨g, hg⟩ := (CategoryOfSimplices.toStrictFiberProduct _).map_surjective
    (X := CategoryOfSimplices.mk (stdSimplex.δ (1 : Fin 2)))
    (Y := CategoryOfSimplices.mk (𝟙 (Δ[1] : SSet.{0}))) vertexToEdge
  exact ⟨g, hg, fun g' hg' ↦ (CategoryOfSimplices.toStrictFiberProduct _).map_injective
    (hg'.trans hg.symm)⟩

end

end CategoryOfSimplicesFiberProductExamples
