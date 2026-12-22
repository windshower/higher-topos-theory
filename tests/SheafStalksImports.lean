module

import HigherToposTheory.Chapter7.SheafStalks

/-!
A `module` import of `HigherToposTheory.Chapter7.SheafStalks` exposes the stalks of a morphism of
sheaves of spaces and the theorem that they detect equivalences, and is enough to use them.
-/

open HigherToposTheory SSet TopologicalSpace
open CategoryTheory (IsIso)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

example : List Lean.Name :=
  [``sheafTransformation, ``openNhdsNerve, ``IsStalkTransformation, ``IsStalkEquivalence,
    ``exists_isStalkTransformation, ``IsStalkTransformation.isStalkEquivalence_iff,
    ``IsStalkTransformation.base_zero, ``IsStalkTransformation.base_one,
    ``isStalkEquivalence_of_forall_exists, ``isStalkEquivalence_of_isIso,
    ``HasCoveringDimLE.isIso_homMk_of_isBasis,
    ``isIso_homMk_iff_forall_isStalkEquivalence, ``isEquivalenceEdge_iff_of_areHomotopic]

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {n : ℕ}
  {F G : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}

-- One choice of the map of stalks at every point is enough.
example (hX : HasCoveringDimLE X n) (f : Edge F G)
    (h : ∀ x, ∃ Q, IsStalkTransformation f x Q ∧
      IsEquivalenceEdge (transformationEdge Q (simplicialRightConeVertex _))) : IsIso (homMk f) :=
  hX.isIso_homMk_iff_forall_isStalkEquivalence.2 fun x ↦
    have ⟨_, hQ, hQ'⟩ := h x
    hQ.isStalkEquivalence_iff.2 hQ'

-- A morphism which is an equivalence on stalks away from a point, and on arbitrarily small
-- neighbourhoods of that point, is an equivalence.
example (hX : HasCoveringDimLE X n) (f : Edge F G) (x : ULift.{u + 1} X)
    (h : ∀ y ≠ x, IsStalkEquivalence f y)
    (hx : ∀ V : Opens (ULift.{u + 1} X), x ∈ V →
      ∃ W ≤ V, x ∈ W ∧ IsIso (homMk (sheafValueMap f W))) : IsIso (homMk f) :=
  hX.isIso_homMk_iff_forall_isStalkEquivalence.2 fun y ↦ by
    by_cases hy : y = x
    · exact hy ▸ isStalkEquivalence_of_forall_exists hx
    · exact h y hy
