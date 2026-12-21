module

import HigherToposTheory

open CategoryTheory CategoryTheory.Limits HigherToposTheory
open HigherToposTheory.ReedyCategory
open scoped Simplicial

namespace HigherToposTheoryTests.CosimplicialSimplexReedy

private abbrev front : simplexLatchingIndex 2 :=
  simplexLatchingFace (SimplexCategory.δ (2 : Fin 3)) (by intro h; have := congrArg SimplexCategory.len h; contradiction)

private abbrev back : simplexLatchingIndex 2 :=
  simplexLatchingFace (SimplexCategory.δ (0 : Fin 3)) (by intro h; have := congrArg SimplexCategory.len h; contradiction)

private noncomputable abbrev frontLeg :
    Δ[1] ⟶ colimit (simplexLatchingDiagram.{0} 2) :=
  colimit.ι (simplexLatchingDiagram 2) front

private noncomputable abbrev backLeg :
    Δ[1] ⟶ colimit (simplexLatchingDiagram.{0} 2) :=
  colimit.ι (simplexLatchingDiagram 2) back

private noncomputable abbrev toTriangle :
    colimit (simplexLatchingDiagram.{0} 2) ⟶ Δ[2] :=
  latchingMap SSet.stdSimplex simplexReedyCategory ⦋2⦌

private theorem front_into_triangle :
    frontLeg ≫ toTriangle = SSet.stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) :=
  latchingMap_ι _ _ _ front

private theorem back_into_triangle :
    backLeg ≫ toTriangle = SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) :=
  latchingMap_ι _ _ _ back

-- The two edges move vertex zero to different vertices of the triangle.
example :
    ((frontLeg ≫ (simplexLatchingIsoBoundary 2).hom ≫ (SSet.boundary 2).ι).app
      (Opposite.op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (1 : Fin 2)))) 0 = 0 ∧
    ((backLeg ≫ (simplexLatchingIsoBoundary 2).hom ≫ (SSet.boundary 2).ι).app
      (Opposite.op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (1 : Fin 2)))) 0 = 1 := by
  rw [simplexLatchingIsoBoundary_hom_ι]
  change ((frontLeg ≫ toTriangle).app (Opposite.op ⦋0⦌)
    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (1 : Fin 2)))) 0 = 0 ∧
    ((backLeg ≫ toTriangle).app (Opposite.op ⦋0⦌)
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (1 : Fin 2)))) 0 = 1
  rw [front_into_triangle, back_into_triangle]
  exact ⟨rfl, rfl⟩

-- The same middle vertex, presented through the two different edge legs,
-- already agrees in the native colimit.
example :
    SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ frontLeg =
      SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ backLeg := by
  let : Mono toTriangle := by
    change Mono (latchingMap SSet.stdSimplex.{0} simplexReedyCategory ⦋2⦌)
    rw [← simplexLatchingIsoBoundary_hom_ι]
    infer_instance
  apply (cancel_mono toTriangle).mp
  rw [Category.assoc, Category.assoc, front_into_triangle, back_into_triangle,
    ← SSet.stdSimplex.map_comp, ← SSet.stdSimplex.map_comp]
  congr 1
  ext i : 3
  fin_cases i
  rfl

-- The degree-zero calculation gives the empty boundary, and the same public
-- replacement theorem checks the relative map and augmentation in degree two.
example (m : SimplexCategoryᵒᵖ) : IsEmpty ((colimit (simplexLatchingDiagram.{0} 0)).obj m) := by
  refine ⟨fun x ↦ ?_⟩
  let y := (simplexLatchingIsoBoundary 0).hom.app m x
  have hy : y.val ∈ (SSet.boundary 0).obj m := y.property
  simp only [SSet.boundary_zero, Subfunctor.bot_obj, Set.mem_empty_iff_false] at hy

open HomotopicalAlgebra

example :
    letI := kanQuillenModelCategory.{0}
    Cofibration (relativeLatchingMap (initial.to SSet.stdSimplex.{0})
      simplexReedyCategory ⦋2⦌) ∧ WeakEquivalence (simplexTerminalAugmentation.{0}.app ⦋2⦌) := by
  let := kanQuillenModelCategory.{0}
  exact ⟨stdSimplex_reedyCofibrantReplacement.1 2,
    (weakEquivalence_iff _).2 (stdSimplex_reedyCofibrantReplacement.2 ⦋2⦌)⟩

end HigherToposTheoryTests.CosimplicialSimplexReedy
