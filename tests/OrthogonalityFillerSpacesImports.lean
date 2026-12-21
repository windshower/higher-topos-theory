module

import HigherToposTheory.Chapter5.OrthogonalityFillerSpaces

/-!
The filler-space characterization of orthogonality (HTT Remark 5.2.8.2) and the presentation of
the square `Q` (HTT Notation 5.2.8.21) are available from their module alone. Left orthogonality
supplies a filler of every square with the given vertical sides.
-/

open CategoryTheory HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

example {C : SSet.{u}} [C.Quasicategory] {f g : (Δ[1] : SSet.{u}) ⟶ C} (h : IsOrthogonal f g)
    (σ : (squareExtensionBoundary : SSet.{u}) ⟶ C)
    (hf : SSet.ι₀ ≫ squareExtensionBoundaryIso.hom ≫ σ = f)
    (hg : SSet.ι₁ ≫ squareExtensionBoundaryIso.hom ≫ σ = g) :
    Nonempty ((Δ[0] : SSet.{u}) ⟶ squareExtensionFiber σ) := by
  obtain ⟨s, _⟩ := (isOrthogonal_iff_contractible_squareExtensionFiber.1 h) σ hf hg
  exact ⟨s⟩

example : List Lean.Name :=
  [``squareExtensionBoundary_eq_iSup_face, ``yonedaEquiv_ι₀_squareExtensionBoundaryIso,
    ``yonedaEquiv_ι₁_squareExtensionBoundaryIso,
    ``isOrthogonal_of_contractible_squareExtensionFiber,
    ``contractible_squareExtensionFiber_of_isOrthogonal,
    ``isOrthogonal_iff_contractible_squareExtensionFiber, ``squareExtensionBoundary,
    ``mem_squareExtensionBoundary, ``squareExtensionBoundaryIso]
