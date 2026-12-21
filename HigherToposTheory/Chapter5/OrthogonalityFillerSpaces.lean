module

public import HigherToposTheory.Chapter5.FullFactorizationSystem
import all HigherToposTheory.Chapter5.FactorizationSystems
import all HigherToposTheory.Chapter5.SquareExtensionSpace
import all HigherToposTheory.Chapter5.FullFactorizationSystem

/-!
# Orthogonality through spaces of fillers

[HTT Remark 5.2.8.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=388) and
[HTT Notation 5.2.8.21](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=394)
(April 2017, printed pp. 370 and 376, PDF pp. 388 and 394).

Notation 5.2.8.21 names the subcomplex `Q` of `Δ[3]`. In the Book it is
`squareExtensionBoundary`, with membership `mem_squareExtensionBoundary` and the isomorphism
`squareExtensionBoundaryIso` with `Δ[1] ⊗ Δ[1]`. This module adds
`squareExtensionBoundary_eq_iSup_face`, which presents `Q` as the union of the faces of `Δ[3]`
that do not contain both vertices `1` and `2`. It also records which edges of `Δ[3]` carry the two
vertical sides of a square `Q ⟶ C`.

Remark 5.2.8.2 is `isOrthogonal_iff_contractible_squareExtensionFiber`. A square from `f` to `g`
is a map `σ : Q ⟶ C` whose edge `0 → 1` is `f` and whose edge `2 → 3` is `g`. The space of fillers
is the strict fiber `squareExtensionFiber σ` of `Fun(Δ³, C) → Fun(Q, C)` over `σ`. This is the
model of HTT Lemma 5.2.8.22. Contractibility of a space is the same condition as in the Book's
Definition 5.2.8.1: the map to `Δ[0]` has a simplicial homotopy inverse.

The direction from fillers to orthogonality, `isOrthogonal_of_contractible_squareExtensionFiber`,
lives in `Chapter5/FullFactorizationSystem`, where it also proves
`orthogonal_of_trivialKanFibrations_factorizationLongEdge`. It rests on a private comparison of
the right mapping space in the Book's iterated slice `(C_{A/})_{/Y}` with the strict fiber over a
square. Each step of that comparison is an equivalence, so it also gives the converse here: the
diagonal and the two triangles of an arbitrary square are read as vertices of the iterated slice,
and the square built from these vertices is the given one. The private helpers of
`Chapter5/SquareExtensionSpace`, `Chapter5/FactorizationSystems` and
`Chapter5/FullFactorizationSystem` are reused through `import all`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open Opposite SimplexCategory SSet LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Notation 5.2.8.21 -/

/-- **HTT Notation 5.2.8.21.** The subcomplex `Q = squareExtensionBoundary` of `Δ[3]` is the union
of the faces of `Δ[3]` that do not contain the edge `Δ^{1,2}`, that is, of the faces whose vertex
sets omit `1` or omit `2`. -/
theorem squareExtensionBoundary_eq_iSup_face :
    squareExtensionBoundary.{u} =
      ⨆ (S : Finset (Fin 4)) (_ : ¬ ({1, 2} : Finset (Fin 4)) ⊆ S), stdSimplex.face S := by
  apply le_antisymm
  · refine sup_le ?_ ?_
    · exact le_iSup₂_of_le (({1} : Finset (Fin 4))ᶜ) (by decide) le_rfl
    · exact le_iSup₂_of_le (({2} : Finset (Fin 4))ᶜ) (by decide) le_rfl
  · refine iSup₂_le fun S hS ↦ ?_
    have h : (1 : Fin 4) ∉ S ∨ (2 : Fin 4) ∉ S := by
      simpa [Finset.insert_subset_iff, imp_iff_not_or] using hS
    rcases h with h | h
    · refine le_trans ?_ le_sup_left
      rw [stdSimplex.face_le_face_iff]
      intro i hi
      simp only [Finset.mem_compl, Finset.mem_singleton]
      rintro rfl
      exact h hi
    · refine le_trans ?_ le_sup_right
      rw [stdSimplex.face_le_face_iff]
      intro i hi
      simp only [Finset.mem_compl, Finset.mem_singleton]
      rintro rfl
      exact h hi

private theorem δ₀_triangle01 :
    stdSimplex.δ (0 : Fin 3) ≫ SimplicialSquareGluing.triangle01.{u} = SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> (with_unfolding_all rfl)
  · apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i <;> (with_unfolding_all rfl)

/-- Under `squareExtensionBoundaryIso`, the side `SSet.ι₀` of the product square is the edge
`0 → 1` of `Δ[3]`. -/
theorem yonedaEquiv_ι₀_squareExtensionBoundaryIso :
    SSet.yonedaEquiv (SSet.ι₀ ≫ squareExtensionBoundaryIso.{u}.hom ≫ squareExtensionBoundary.ι) =
      stdSimplex.edge 3 0 1 (by decide) := by
  rw [← triangle10_top, Category.assoc, triangle10_squareExtensionBoundaryIso]
  apply stdSimplex.ext
  intro i
  fin_cases i <;> rfl

/-- Under `squareExtensionBoundaryIso`, the side `SSet.ι₁` of the product square is the edge
`2 → 3` of `Δ[3]`. -/
theorem yonedaEquiv_ι₁_squareExtensionBoundaryIso :
    SSet.yonedaEquiv (SSet.ι₁ ≫ squareExtensionBoundaryIso.{u}.hom ≫ squareExtensionBoundary.ι) =
      stdSimplex.edge 3 2 3 (by decide) := by
  rw [← δ₀_triangle01, Category.assoc, triangle01_squareExtensionBoundaryIso]
  apply stdSimplex.ext
  intro i
  fin_cases i <;> rfl

/-! ### Remark 5.2.8.2 -/

/-- The diagonal of a square read as a vertex of the undercategory at a chosen source. -/
private def squareDiagonalVertex {C : SSet.{u}} (σ : (squareExtensionBoundary : SSet.{u}) ⟶ C)
    (a : C _⦋0⦌)
    (ha : stdSimplex.δ (1 : Fin 2) ≫ SSet.ι₀ ≫ squareExtensionBoundaryIso.hom ≫ σ =
      SSet.const a) :
    (underPoint a) _⦋0⦌ :=
  (simplicialUndercategoryVertexEquiv (SSet.const a)).symm
    ⟨(simplicialJoinStdIso 0 0).hom ≫ SimplicialSquareGluing.diagonal ≫
        squareExtensionBoundaryIso.hom ≫ σ, by
      rw [← Category.assoc, simplicialJoinInl_joinStdIso00, ← ha,
        ← SimplicialSquareGluing.δ₁_triangle10_assoc, ← triangle10_top, Category.assoc,
        dsimp% stdSimplex.δ_comp_δ_self_assoc (n := 0) (i := 1)]⟩

/-- The left leg of the frame `Δ⁰ ⋆ Δ⁰ ⋆ Δ⁰` is the long edge of `Δ[2]`. -/
private theorem frameLeft_frameStd_hom :
    frameLeft (Δ[0] : SSet.{u}) ≫ (frameStd 0).hom =
      (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ (1 : Fin 3) := by
  rw [← cancel_epi (simplicialJoinStdIso 0 0).inv, Iso.inv_hom_id_assoc, ← Category.assoc,
    ← frameStd_zero_diagonal, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- A triangle whose long edge is the diagonal at `y`, read as a vertex of `(C_{a/})_{/y}`. -/
private def squareTriangleVertex {C : SSet.{u}} (a : C _⦋0⦌) (y : (underPoint a) _⦋0⦌)
    (t : (Δ[2] : SSet.{u}) ⟶ C)
    (ht : (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ (1 : Fin 3) ≫ t = diagonalFrame a y) :
    (underOverPoint y) _⦋0⦌ :=
  SSet.yonedaEquiv ((underOverFrameEquiv a y).symm ⟨(frameStd 0).hom ≫ t, by
    rw [← Category.assoc, frameLeft_frameStd_hom, Category.assoc, ht]⟩)

private theorem doubleSliceSquareTriangle_squareTriangleVertex {C : SSet.{u}} (a : C _⦋0⦌)
    (y : (underPoint a) _⦋0⦌) (t : (Δ[2] : SSet.{u}) ⟶ C)
    (ht : (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ (1 : Fin 3) ≫ t = diagonalFrame a y) :
    doubleSliceSquareTriangle a y (squareTriangleVertex a y t ht) = t := by
  rw [doubleSliceSquareTriangle, squareTriangleVertex, ← SSet.yonedaEquiv_symm_zero,
    Equiv.symm_apply_apply, Equiv.apply_symm_apply, Iso.inv_hom_id_assoc]

/-- **HTT Remark 5.2.8.2**, from orthogonality to fillers. If `f` is left orthogonal to `g`, then
every square from `f` to `g` has a contractible space of fillers. -/
theorem contractible_squareExtensionFiber_of_isOrthogonal {C : SSet.{u}} [C.Quasicategory]
    {f g : (Δ[1] : SSet.{u}) ⟶ C} (hfg : IsOrthogonal f g)
    (σ : (squareExtensionBoundary : SSet.{u}) ⟶ C)
    (hf : SSet.ι₀ ≫ squareExtensionBoundaryIso.hom ≫ σ = f)
    (hg : SSet.ι₁ ≫ squareExtensionBoundaryIso.hom ≫ σ = g) :
    HasSimplicialHomotopyInverse (stdSimplex.isTerminalObj₀.from (squareExtensionFiber σ)) := by
  let a := edgeSource f
  have ha : stdSimplex.δ (1 : Fin 2) ≫ SSet.ι₀ ≫ squareExtensionBoundaryIso.hom ≫ σ =
      SSet.const a := by
    rw [hf]
    exact delta_one_comp_eq_const_edgeSource f
  let y := squareDiagonalVertex σ a ha
  let t10 := SimplicialSquareGluing.triangle10 ≫ squareExtensionBoundaryIso.hom ≫ σ
  let t01 := SimplicialSquareGluing.triangle01 ≫ squareExtensionBoundaryIso.hom ≫ σ
  have hy : diagonalFrame a y = (simplicialJoinStdIso 0 0).hom ≫
      SimplicialSquareGluing.diagonal ≫ squareExtensionBoundaryIso.hom ≫ σ := by
    change (simplicialUndercategoryVertexEquiv (SSet.const a)
      ((simplicialUndercategoryVertexEquiv (SSet.const a)).symm _)).val = _
    rw [Equiv.apply_symm_apply]
  have h10 : (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ (1 : Fin 3) ≫ t10 =
      diagonalFrame a y := by
    rw [hy, SimplicialSquareGluing.δ₁_triangle10_assoc]
  have h01 : (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ (1 : Fin 3) ≫ t01 =
      diagonalFrame a y := by
    rw [hy, SimplicialSquareGluing.δ₁_triangle01_assoc]
  let v := squareTriangleVertex a y t10 h10
  let w := squareTriangleVertex a y t01 h01
  have hv₀ : doubleSliceSquareTriangle a y v = t10 :=
    doubleSliceSquareTriangle_squareTriangleVertex a y t10 h10
  have hw₀ : doubleSliceSquareTriangle a y w = t01 :=
    doubleSliceSquareTriangle_squareTriangleVertex a y t01 h01
  have hσ : doubleSliceSquare a y v w = σ := by
    apply (cancel_epi squareExtensionBoundaryIso.hom).1
    rw [doubleSliceSquare, Iso.hom_inv_id_assoc]
    symm
    apply SimplicialSquareGluing.glue_unique
    · exact hv₀.symm
    · exact hw₀.symm
  have hv : (simplicialOvercategoryProjection (SSet.const y)).app (op ⦋0⦌) v =
      edgeToUndercategoryVertex f := by
    apply (simplicialUndercategoryVertexEquiv (SSet.const a)).injective
    apply Subtype.ext
    rw [edgeToUndercategoryVertex, Equiv.apply_symm_apply]
    have e := underOverFrame_leftEdge a y v
    change stdSimplex.δ (2 : Fin 3) ≫ doubleSliceSquareTriangle a y v = _ at e
    rw [hv₀, ← Category.assoc, triangle10_top, hf] at e
    exact ((Iso.eq_inv_comp _).1 e).symm
  have hw : overcategoryVertexToEdge y w ≫ simplicialUndercategoryProjection (SSet.const a) =
      g := by
    rw [← underOverFrame_rightEdge a y w]
    change stdSimplex.δ (0 : Fin 3) ≫ doubleSliceSquareTriangle a y w = g
    rw [hw₀, ← Category.assoc, δ₀_triangle01, hg]
  have h := (rightMappingSpace_contractible_iff_squareExtensionFiber a y v w).1
    (hfg y v w hv hw)
  rwa [hσ] at h

/-- **HTT Remark 5.2.8.2.** Let `f` and `g` be edges of a quasicategory `C`. Then `f` is left
orthogonal to `g` exactly when every square `σ : Q ⟶ C` from `f` to `g` has a contractible space
of fillers. Here `f` is the edge `0 → 1` of `σ` and `g` is its edge `2 → 3`
(`yonedaEquiv_ι₀_squareExtensionBoundaryIso`, `yonedaEquiv_ι₁_squareExtensionBoundaryIso`). The
space of fillers is the strict fiber `squareExtensionFiber σ` of HTT Lemma 5.2.8.22, and a space is
contractible when its map to `Δ[0]` has a simplicial homotopy inverse. -/
theorem isOrthogonal_iff_contractible_squareExtensionFiber {C : SSet.{u}} [C.Quasicategory]
    {f g : (Δ[1] : SSet.{u}) ⟶ C} :
    IsOrthogonal f g ↔
      ∀ σ : (squareExtensionBoundary : SSet.{u}) ⟶ C,
        SSet.ι₀ ≫ squareExtensionBoundaryIso.hom ≫ σ = f →
        SSet.ι₁ ≫ squareExtensionBoundaryIso.hom ≫ σ = g →
        HasSimplicialHomotopyInverse (stdSimplex.isTerminalObj₀.from (squareExtensionFiber σ)) :=
  ⟨fun hfg σ hf hg ↦ contractible_squareExtensionFiber_of_isOrthogonal hfg σ hf hg,
    isOrthogonal_of_contractible_squareExtensionFiber⟩

end

end HigherToposTheory
