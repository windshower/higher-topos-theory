module

import HigherToposTheory.Chapter6.ConnectivityInvariance
import all Examples.LocalBoundaryFillers

/-!
# The isomorphism of the walking isomorphism is `∞`-connective

The walking isomorphism has two distinct objects `x₀` and `x₁`. Its morphism `x₀ ⟶ x₁` is not an
identity, but the square with vertical maps `x₀ ⟶ x₁` and `x₁ = x₁` in the homotopy category makes
it equivalent to the identity of `x₁`. So it is `n`-connective for every `n`, including `n = ∞`.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.ConnectivityInvariance

/-- Every object of the walking isomorphism is final. -/
theorem isFinal_coherentIso (x : coherentIso.{u} _⦋0⦌) : IsFinal coherentIso.{u} x := by
  intro n f _
  have sq : CommSq f (SSet.boundary (n + 1)).ι (Limits.terminal.from coherentIso.{u})
    (Limits.terminal.from _) := ⟨Subsingleton.elim _ _⟩
  have := (coherentIso.rlp_terminal_from _
    (MorphismProperty.monomorphisms.infer_property (SSet.boundary.{u} (n + 1)).ι)).sq_hasLift sq
  exact ⟨sq.lift, sq.fac_left⟩

/-- The two objects are different, and the morphism between them is `n`-connective for all `n`. -/
example (n : WithBot (WithTop ℕ)) :
    coherentIso.x₀.{u} ≠ coherentIso.x₁ ∧ IsNConnective n coherentIso.hom.{u} := by
  have : IsIso (HomotopyCategory.homMk coherentIso.hom.{u}) :=
    (isIso_homMk_iff_nonempty_invStruct _).2 ⟨coherentIso.invStructHom⟩
  refine ⟨coherentIso_x₀_ne_x₁, (isNConnective_iff_of_commSq
    (asIso (HomotopyCategory.homMk coherentIso.hom)) (Iso.refl _) ?_ n).2
      (LocalBoundaryFillers.isNConnective_id_of_isFinal (isFinal_coherentIso coherentIso.x₁) n)⟩
  rw [HomotopyCategory.homMk_id]
  rfl

end HigherToposTheory.Examples.ConnectivityInvariance
