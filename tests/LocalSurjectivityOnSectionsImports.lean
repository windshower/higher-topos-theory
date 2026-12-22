module

import HigherToposTheory.Chapter7.LocalSurjectivityOnSections
import HigherToposTheory.Chapter7.SheafLimits

/-!
A `module` import of `HigherToposTheory.Chapter7.LocalSurjectivityOnSections` exposes its public
declarations. Together with the evaluation functors of `SheafLimits` it suffices to compute the
constant spheres of a sheaf over an open subset.
-/

open CategoryTheory HigherToposTheory SSet TopologicalSpace Opposite
open scoped Simplicial

universe u

example : List Lean.Name :=
  [``exists_restriction_mem_range_of_injective_comp,
    ``IsEffectiveEpimorphism.exists_restriction_mem_range,
    ``HasTrivialHomotopyGroup.exists_restriction_mem_range_constantSpheres,
    ``IsNConnective.exists_restriction_mem_range,
    ``IsNConnective.exists_restriction_mem_range_constantSpheres,
    ``IsConstantConeMorphism.conePointClass_apexEdge]

-- A morphism of cones of sheaves gives, on the sections over `V`, the classes of constant spheres.
example {X : Type (u + 1)} [TopologicalSpace X] {j : ℕ}
    {F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[j + 1] : SSet.{u + 1}) ⟶
      (sheavesOfSpace X spaces.{u} : SSet.{u + 1})}
    {κ : simplicialJoin (Δ[1] : SSet.{u + 1}) (∂Δ[j + 1] : SSet.{u + 1}) ⟶
      (sheavesOfSpace X spaces.{u} : SSet.{u + 1})}
    (hκ : IsConstantConeMorphism F q κ) (V : Opens X) (ha hF)
    (b : (spaces.vertexEquiv ((sheafEvaluation spaces.{u} V).app (op ⦋0⦌) F)).obj _⦋0⦌) :
    conePointClass (K := (∂Δ[j + 1] : SSet.{u})) (boundaryULiftIso.{u} (j + 1))
      (q ≫ sheafEvaluation spaces.{u} V) ha hF
      (π₀.mk ((spacesHom (hκ.comp (sheafEvaluation spaces.{u} V)).apexEdge).hom.app _ b)) =
        simplicialMapClass (SSet.const b) :=
  (hκ.comp (sheafEvaluation spaces.{u} V)).conePointClass_apexEdge _ ha hF b
