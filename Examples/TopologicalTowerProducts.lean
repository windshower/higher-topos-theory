module

import HigherToposTheory.Chapter7.TopologicalTowerProducts
import Mathlib.Topology.Instances.Nat

/-!
The closed initial segments `{0, …, n}` of the discrete natural numbers
give a nonconstant inclusion tower. Its original product cocone with the
unit interval sends distinct stage points to their ambient product points
and preserves the interval coordinate along transitions.
-/

open CategoryTheory Limits MonoidalCategory Set Topology unitInterval
open scoped Simplicial
open HigherToposTheory.TopologicalTowerProducts

namespace TopologicalTowerProductsExamples

noncomputable section

private def stage (n : ℕ) : Set ℕ := {k | k ≤ n}

private theorem stage_monotone : Monotone stage :=
  fun _ _ h _ hx ↦ hx.trans h

private theorem stage_cover : (⋃ n, stage n) = univ :=
  eq_univ_of_forall fun k ↦ mem_iUnion.2 ⟨k, Nat.le_refl k⟩

private theorem stage_finalTopology (U : Set ℕ) :
    IsOpen U ↔ ∀ n, IsOpen (Subtype.val ⁻¹' U : Set (stage n)) :=
  ⟨fun h _ ↦ h.preimage continuous_subtype_val, fun _ ↦ isOpen_discrete U⟩

private abbrev interval := TopCat.of I

private abbrev atZero : stage 0 := ⟨0, Nat.le_refl 0⟩
private abbrev atOne : stage 1 := ⟨1, Nat.le_refl 1⟩
private abbrev zeroAtOne : stage 1 := ⟨0, Nat.zero_le 1⟩

private abbrev productTower :=
  subsetTower stage stage_monotone ⋙ (tensoringRight TopCat.{0}).obj interval

private abbrev productCocone :=
  ((tensoringRight TopCat.{0}).obj interval).mapCocone (subsetTowerCocone stage stage_monotone)

example :
    Nonempty (IsColimit productCocone) ∧
      productCocone.ι.app 0 (atZero, (0 : I)) = ((0 : ℕ), (0 : I)) ∧
      productCocone.ι.app 1 (atOne, (1 : I)) = ((1 : ℕ), (1 : I)) ∧
      productTower.map (homOfLE (by decide : (0 : ℕ) ≤ 1)) (atZero, (1 : I)) =
        (zeroAtOne, (1 : I)) ∧
      (1 : ℕ) ∉ stage 0 := by
  exact ⟨subsetTowerCocone_product_isColimit stage stage_monotone stage_cover stage_finalTopology
    interval, subsetTowerCocone_product_ι_apply _ _ _ _ _ _,
    subsetTowerCocone_product_ι_apply _ _ _ _ _ _, rfl, by change ¬ (1 : ℕ) ≤ 0; decide⟩

example :
    Nonempty (IsColimit (((tensoringRight TopCat.{0}).obj (SimplexCategory.toTop.{0}.obj ⦋1⦌)).mapCocone
      (subsetTowerCocone stage stage_monotone))) :=
  subsetTowerCocone_productSimplex_isColimit stage stage_monotone stage_cover stage_finalTopology ⦋1⦌

end

end TopologicalTowerProductsExamples
