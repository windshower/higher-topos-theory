module

import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter5.FactorizationLocalization
import HigherToposTheory.Chapter5.OrthogonalityFillerSpaces

/-!
Two squares in the walking arrow `Δ[1]`, read through HTT Remark 5.2.8.2.

The first square has the nonidentity edge `0 → 1` on both vertical sides and the identities of
`0` and `1` on the horizontal sides. A filler would be an edge from `1` to `0`, so its space of
fillers is empty and the nonidentity edge is not left orthogonal to itself.

The second square restricts a degenerate tetrahedron. Its edge `0 → 1` is the nonidentity edge
and its edge `2 → 3` is the identity of `1`, which is an equivalence. Orthogonality against an
equivalence then gives a contractible space of fillers.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

namespace HigherToposTheory.Examples.OrthogonalityFillerSpaces

/-- The square given by the first projection of `Δ[1] ⊗ Δ[1]`. -/
def projectionSquare : (squareExtensionBoundary : SSet.{0}) ⟶ Δ[1] :=
  squareExtensionBoundaryIso.inv ≫ fst (Δ[1] : SSet.{0}) Δ[1]

theorem projectionSquare_ι₀ :
    SSet.ι₀ ≫ squareExtensionBoundaryIso.hom ≫ projectionSquare = 𝟙 (Δ[1] : SSet.{0}) := by
  rw [projectionSquare, Iso.hom_inv_id_assoc, ι₀_fst]

theorem projectionSquare_ι₁ :
    SSet.ι₁ ≫ squareExtensionBoundaryIso.hom ≫ projectionSquare = 𝟙 (Δ[1] : SSet.{0}) := by
  rw [projectionSquare, Iso.hom_inv_id_assoc, ι₁_fst]

/-- The first projection square has no filler: it would send vertex `1` of `Δ[3]` to `1` and
vertex `2` to `0`. -/
theorem projectionSquare_no_filler :
    IsEmpty ((Δ[0] : SSet.{0}) ⟶ squareExtensionFiber projectionSquare) := by
  refine ⟨fun t ↦ ?_⟩
  let d := (squareExtensionFiberHomEquiv projectionSquare t).val
  let t₀ := SSet.stdSimplex.isTerminalObj₀.from (Δ[3] : SSet.{0})
  let g := lift (𝟙 (Δ[3] : SSet.{0})) t₀ ≫ d
  have h : squareExtensionBoundary.ι ≫ g = projectionSquare := by
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, Category.comp_id]
    have h' : squareExtensionBoundary.ι ≫ t₀ =
        SSet.stdSimplex.isTerminalObj₀.from (squareExtensionBoundary : SSet.{0}) :=
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [h']
    have hf : lift squareExtensionBoundary.ι (SSet.stdSimplex.isTerminalObj₀.from _) =
        lift (𝟙 (squareExtensionBoundary : SSet.{0}))
          (SSet.stdSimplex.isTerminalObj₀.from _) ≫ (squareExtensionBoundary.ι ▷ Δ[0]) := by
      rw [lift_whiskerRight, Category.id_comp]
    rw [hf, Category.assoc]
    change _ ≫ (squareExtensionBoundary.ι ▷ (Δ[0] : SSet.{0})) ≫ d = _
    rw [(squareExtensionFiberHomEquiv projectionSquare t).property, lift_fst_assoc,
      Category.id_comp]
  have hl : stdSimplex.δ (2 : Fin 4) ≫ g = stdSimplex.σ (1 : Fin 2) := by
    rw [← triangle10_squareExtensionBoundaryIso, Category.assoc, Category.assoc, h,
      projectionSquare, Iso.hom_inv_id_assoc]
    exact lift_fst _ _
  have hr : stdSimplex.δ (1 : Fin 4) ≫ g = stdSimplex.σ (0 : Fin 2) := by
    rw [← triangle01_squareExtensionBoundaryIso, Category.assoc, Category.assoc, h,
      projectionSquare, Iso.hom_inv_id_assoc]
    exact lift_fst _ _
  have hl' : SSet.yonedaEquiv g (1 : Fin 4) = (1 : Fin 2) := by
    have e := congrArg (fun a : (Δ[2] : SSet.{0}) ⟶ Δ[1] ↦ SSet.yonedaEquiv a (1 : Fin 3)) hl
    rw [stdSimplex.yonedaEquiv_δ_comp] at e
    exact e
  have hr' : SSet.yonedaEquiv g (2 : Fin 4) = (0 : Fin 2) := by
    have e := congrArg (fun a : (Δ[2] : SSet.{0}) ⟶ Δ[1] ↦ SSet.yonedaEquiv a (1 : Fin 3)) hr
    rw [stdSimplex.yonedaEquiv_δ_comp] at e
    exact e
  have hle : SSet.yonedaEquiv g (1 : Fin 4) ≤ SSet.yonedaEquiv g (2 : Fin 4) :=
    (SSet.stdSimplex.asOrderHom (SSet.yonedaEquiv g)).monotone (by decide)
  rw [hl', hr'] at hle
  exact (by decide : ¬ ((1 : Fin 2) ≤ 0)) hle

/-- The nonidentity edge of the walking arrow is not left orthogonal to itself. -/
theorem not_isOrthogonal_id :
    ¬ IsOrthogonal (𝟙 (Δ[1] : SSet.{0})) (𝟙 (Δ[1] : SSet.{0})) := by
  intro h
  obtain ⟨s, _⟩ := contractible_squareExtensionFiber_of_isOrthogonal h projectionSquare
    projectionSquare_ι₀ projectionSquare_ι₁
  exact projectionSquare_no_filler.false s

/-- The tetrahedron of the walking arrow with vertices `0, 1, 1, 1`. -/
def collapsedTetrahedron : (Δ[3] : SSet.{0}) ⟶ Δ[1] :=
  stdSimplex.σ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2)

/-- The square obtained by restricting `collapsedTetrahedron`. -/
def collapsedSquare : (squareExtensionBoundary : SSet.{0}) ⟶ Δ[1] :=
  squareExtensionBoundary.ι ≫ collapsedTetrahedron

theorem collapsedSquare_ι₀ :
    SSet.ι₀ ≫ squareExtensionBoundaryIso.hom ≫ collapsedSquare = 𝟙 (Δ[1] : SSet.{0}) := by
  apply SSet.yonedaEquiv.injective
  rw [collapsedSquare, ← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp,
    Category.assoc, yonedaEquiv_ι₀_squareExtensionBoundaryIso]
  apply stdSimplex.ext
  intro i
  fin_cases i <;> rfl

theorem collapsedSquare_ι₁ :
    SSet.ι₁ ≫ squareExtensionBoundaryIso.hom ≫ collapsedSquare =
      SSet.const (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{0}) _⦋0⦌) := by
  apply SSet.yonedaEquiv.injective
  rw [collapsedSquare, ← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp,
    Category.assoc, yonedaEquiv_ι₁_squareExtensionBoundaryIso]
  apply stdSimplex.ext
  intro i
  fin_cases i <;> rfl

/-- The collapsed square, from the nonidentity edge to the identity of `1`, has a contractible
space of fillers. -/
theorem collapsedSquare_contractible :
    HasSimplicialHomotopyInverse
      (SSet.stdSimplex.isTerminalObj₀.from (squareExtensionFiber collapsedSquare)) :=
  contractible_squareExtensionFiber_of_isOrthogonal
    (isOrthogonal_of_isEquivalenceEdge_right (isEquivalenceEdge_const _)) collapsedSquare
    collapsedSquare_ι₀ collapsedSquare_ι₁

end HigherToposTheory.Examples.OrthogonalityFillerSpaces
