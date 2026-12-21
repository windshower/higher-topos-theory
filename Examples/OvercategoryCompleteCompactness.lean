module

import HigherToposTheory.Chapter5.OvercategoryCompleteCompactness
import HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter2.RightMappingSpaces

/-!
The Yoneda image of the walking arrow is a nonconstant diagram. The cone
from the first vertex gives an actual completely compact slice object.
The colimit shapes in this example are small in universe zero, with an
independently varying universe for presheaf values.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe w

namespace OvercategoryCompleteCompactnessExamples

noncomputable section

private abbrev I : SSet.{w} := Δ[1]
private abbrev J : SSet.{w+1} := Δ[1]
private abbrev P := printedPresheaves (I.{w})

private def walkingArrow : J.{w} ⟶ P.{w} :=
  (uliftStdIso.{w, w+1} ⦋1⦌).inv ≫ printedYonedaEmbedding I

private def initialCone : HigherToposTheory.simplicialJoin (Δ[0] : SSet.{w+1}) J ⟶ J :=
  (HigherToposTheory.simplicialJoinStdIso 0 1).hom ≫ stdSimplex.map (SimplexCategory.σ (0 : Fin 2))

private theorem initialCone_restriction :
    HigherToposTheory.simplicialJoinInr (Δ[0] : SSet.{w+1}) J ≫ initialCone = 𝟙 J := by
  rw [initialCone, ← Category.assoc, HigherToposTheory.simplicialJoinStdIso_inr, ← stdSimplex.map_comp]
  have eq : AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌ = SimplexCategory.δ (0 : Fin 3) := by
    ext i
    fin_cases i <;> rfl
  rw [eq, SimplexCategory.δ_comp_σ_self' (i := (0 : Fin 2)) (j := 0) (by decide),
    CategoryTheory.Functor.map_id]

private def sliceVertex : (simplicialOvercategory walkingArrow.{w}) _⦋0⦌ :=
  (simplicialOvercategoryVertexEquiv walkingArrow).symm
    ⟨initialCone ≫ walkingArrow, by rw [← Category.assoc, initialCone_restriction, Category.id_comp]⟩

private abbrev zero : J.{w} _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
private abbrev one : J.{w} _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
private abbrev smallZero : I.{w} _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

private theorem sliceVertex_projection :
    (simplicialOvercategoryProjection walkingArrow.{w}).app (op ⦋0⦌) sliceVertex =
      printedYonedaVertex smallZero.{w} := by
  have h := simplicialOvercategoryProjection_homEquiv walkingArrow.{w}
    (SSet.yonedaEquiv.symm sliceVertex)
  rw [← simplicialOvercategoryVertexEquiv_apply_val] at h
  dsimp only [sliceVertex] at h
  rw [Equiv.apply_symm_apply] at h
  have h' := congrArg SSet.yonedaEquiv h
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h'
  have eq : AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌ ≫ SimplexCategory.σ (0 : Fin 2) =
      SimplexCategory.δ (1 : Fin 2) := by
    ext i
    fin_cases i
    rfl
  have apex : HigherToposTheory.simplicialJoinInl Δ[0] J ≫ initialCone =
      (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{w+1}) ⟶ J) := by
    rw [initialCone, ← Category.assoc, HigherToposTheory.simplicialJoinStdIso_inl,
      ← stdSimplex.map_comp, eq]
    rfl
  change _ = SSet.yonedaEquiv
    (HigherToposTheory.simplicialJoinInl Δ[0] J ≫ initialCone ≫ walkingArrow) at h'
  rw [← Category.assoc, apex, SSet.yonedaEquiv_comp] at h'
  have hδ : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{w+1}) ⟶ J) =
      zero := by rw [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const]
  rw [hδ] at h'
  exact h'

private theorem nonconstant :
    walkingArrow.{w}.app (op ⦋0⦌) zero ≠ walkingArrow.{w}.app (op ⦋0⦌) one := by
  intro eq
  let : J.{w}.Quasicategory := quasicategory_stdSimplex 1
  let L := SSet.uliftFunctor.{w+1,w}.obj I
  let : L.Quasicategory := (quasicategory_ulift_iff _).2 (quasicategory_stdSimplex 1)
  let f := printedYonedaEmbedding I.{w}
  let s : L _⦋0⦌ := ULift.up (stdSimplex.obj₀Equiv.symm 1)
  let t : L _⦋0⦌ := ULift.up smallZero
  have hf := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap f).1
    (printedYonedaEmbedding_isFullyFaithful I) s t
  have ht : f.app (op ⦋0⦌) s = f.app (op ⦋0⦌) t := eq.symm
  let e := (rightMappingSpaceStdSimplexEquiv (f.app (op ⦋0⦌) s) (f.app (op ⦋0⦌) t) 0).symm
    ⟨SSet.const (f.app (op ⦋0⦌) s), SSet.comp_const _ _, (SSet.comp_const _ _).trans (congrArg SSet.const ht)⟩
  obtain ⟨inv, _, _⟩ := hf
  let edge := rightMappingSpaceStdSimplexEquiv s t 0 (e ≫ inv)
  let a := SSet.yonedaEquiv (edge.val ≫ (uliftStdIso.{w,w+1} ⦋1⦌).hom)
  have h₀ : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{w+1}) ⟶ Δ[1]) ≫
      (edge.val ≫ (uliftStdIso.{w,w+1} ⦋1⦌).hom) = SSet.const one := by
    have eq₀ : AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (1 : Fin 2) := by
      ext i
      fin_cases i
      rfl
    rw [show (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{w+1}) ⟶ Δ[1]) =
      stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) from congrArg _ eq₀.symm]
    rw [reassoc_of% edge.property.1, SSet.const_comp]
    rfl
  have h₁ : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{w+1}) ⟶ Δ[1]) ≫
      (edge.val ≫ (uliftStdIso.{w,w+1} ⦋1⦌).hom) = SSet.const zero := by
    have eq₁ : AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (0 : Fin 2) := by
      ext i
      fin_cases i
      rfl
    rw [show (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{w+1}) ⟶ Δ[1]) =
      stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) from congrArg _ eq₁.symm]
    rw [reassoc_of% edge.property.2, SSet.const_comp]
    rfl
  have hle : a 0 ≤ a 1 := stdSimplex.monotone_apply a (by decide)
  have hs : a 0 = 1 := by
    have hh := (stdSimplex.yonedaEquiv_δ_comp (edge.val ≫ (uliftStdIso.{w,w+1} ⦋1⦌).hom) 1)
    rw [h₀] at hh
    exact congrArg (fun x : J _⦋0⦌ ↦ x 0) hh.symm
  have ht' : a 1 = 0 := by
    have hh := (stdSimplex.yonedaEquiv_δ_comp (edge.val ≫ (uliftStdIso.{w,w+1} ⦋1⦌).hom) 0)
    rw [h₁] at hh
    exact congrArg (fun x : J _⦋0⦌ ↦ x 0) hh.symm
  rw [hs, ht'] at hle
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) hle

private theorem widenSmall (K : SSet.{w+1}) [h : FunctorToTypes.Small.{0} K] :
    FunctorToTypes.Small.{w} K := fun n ↦ by
  exact @small_lift.{w+1,w,0} (K.obj n) (h n)

/-- The original cone over the nonconstant diagram gives a completely
compact object in the literal slice, with colimit sizes fixed in universe zero. -/
example :
    walkingArrow.{w}.app (op ⦋0⦌) zero ≠ walkingArrow.{w}.app (op ⦋0⦌) one ∧
      IsCompletelyCompact.{0,w+1} sliceVertex.{w} := by
  refine ⟨nonconstant, IsCompletelyCompact.overcategory ?_ walkingArrow sliceVertex ?_⟩
  · intro K hK d
    let : FunctorToTypes.Small.{w} K := widenSmall K
    exact exists_colimitDiagram_functorSpaces d
  · rw [sliceVertex_projection]
    intro K hK c hc
    let : FunctorToTypes.Small.{w} K := widenSmall K
    exact isCompletelyCompact_printedYonedaVertex smallZero c hc

end

end OvercategoryCompleteCompactnessExamples
