module

import HigherToposTheory.Chapter7.LocalBoundaryFillers

/-!
A `module` import of `HigherToposTheory.Chapter7.LocalBoundaryFillers` exposes its public
declarations, and the evaluation of a cone has the form needed by the factorization theorem.
-/

open CategoryTheory HigherToposTheory SSet TopologicalSpace
open scoped Simplicial

universe u

example : List Lean.Name :=
  [``IsNConnective.exists_local_boundary_filler, ``IsNConnective.exists_cover_boundary_extension,
    ``HasTrivialHomotopyGroup.exists_local_boundary_filler, ``mapπ₀_sheafSectionsMap_comp,
    ``mapπ₀_sheafSectionsRestriction_comp]

-- The evaluation of the cotensor of a sheaf can be used in the factorization theorem.
example {X : Type (u + 1)} [TopologicalSpace X]
    {F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} {n : ℕ}
    (hF : HasTrivialHomotopyGroup F n) (x : X) (A : Type u)
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
      (sheavesOfSpace X spaces.{u} : SSet.{u + 1})}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const F) (hlim : IsLimitDiagram q)
    (φ : HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)) ⟶
      HomotopyCategory.mk (skyscraperSheaf x A)) :
    ∃ χ, HomotopyCategory.homMk (sphereEvaluation q hq) ≫ χ = φ :=
  hF.exists_sphereEvaluation_comp_eq isCartesianFibration_arrowTarget_sheavesOfSpace_spaces
    isFinal_openSubterminal_top hq hlim (yonedaEquiv_symm_sphereEvaluation_edge q hq)
    (isTruncatedObject_skyscraperSheaf x A) φ
