module

import HigherToposTheory.Chapter7.SheafBasisEquivalences

/-!
A `module` import of `HigherToposTheory.Chapter7.SheafBasisEquivalences` exposes the description of
sheaves by a basis closed under intersections.
-/

open CategoryTheory HigherToposTheory SSet TopologicalSpace
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

example : List Lean.Name :=
  [``IsSheaf.isLimitDiagram_posetCone_basis, ``IsSheaf.isPointwiseRightKanExtension_basis]

-- The basis may consist of all open subsets contained in a member of a given open cover.
example {X : Type u} [TopologicalSpace X] {C : SSet.{u}} [C.Quasicategory] {ι : Type u}
    (U : ι → Opens X) (hU : ∀ x, ∃ i, x ∈ U i) {F G : (sheavesOfSpace X C : SSet.{u}) _⦋0⦌}
    {f : Edge F G} (hf : ∀ i, ∀ V ≤ U i, IsIso (homMk (sheafValueMap f V))) : IsIso (homMk f) := by
  refine isIso_homMk_of_forall_mem_basis (B := Set.ofPred fun V ↦ ∃ i, V ≤ U i)
    (Opens.isBasis_iff_nbhd.2 fun {W x} hx ↦ ?_)
    (fun V ⟨i, hV⟩ W _ ↦ ⟨i, inf_le_left.trans hV⟩) fun V ⟨i, hV⟩ ↦ hf i V hV
  obtain ⟨i, hi⟩ := hU x
  exact ⟨W ⊓ U i, ⟨i, inf_le_right⟩, ⟨hx, hi⟩, inf_le_left⟩
