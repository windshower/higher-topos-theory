module

import HigherToposTheory.Chapter7.CylinderNeighborhoodRetraction
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# A moving relative cylinder section
-/

open Set unitInterval

namespace HigherToposTheory.CylinderNeighborhoodRetractionExamples

private def neighborhood : Set (ℝ × I) :=
  { z | |z.1| < 1 ∨ (z.2 : ℝ) < 1 / 2 }

private theorem isOpen_neighborhood : IsOpen neighborhood :=
  (isOpen_lt continuous_fst.abs continuous_const).union
    (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)

private def base : C(ℝ, ℝ) :=
  ⟨fun x ↦ x + 3, continuous_id.add continuous_const⟩

-- The section is the inclusion of the given neighborhood. The extension fixes
-- the whole prescribed vertical fiber and the entire bottom. At a different
-- base point it moves the top into the given neighborhood.
example :
    ∃ D : CylinderNeighborhoodRetraction ({0} : Set ℝ) neighborhood,
      (∀ x : ℝ, D.extend (ContinuousMap.subtypeVal neighborhood) (x, (0 : I)) = (x, 0)) ∧
      (∀ t : I, D.extend (ContinuousMap.subtypeVal neighborhood) (0, t) = (0, t)) ∧
      D.extend (ContinuousMap.subtypeVal neighborhood) (2, (1 : I)) ≠ (2, 1) ∧
      (base.comp ContinuousMap.fst).comp (D.extend (ContinuousMap.subtypeVal neighborhood)) =
        base.comp ContinuousMap.fst := by
  have hBottom (x : ℝ) : (x, (0 : I)) ∈ neighborhood := by
    right
    norm_num
  have hVertical (x : ℝ) (hx : x ∈ ({0} : Set ℝ)) (t : I) : (x, t) ∈ neighborhood := by
    have hx' : x = 0 := hx
    subst x
    left
    norm_num
  obtain ⟨D⟩ := exists_cylinderNeighborhoodRetraction isClosed_singleton isOpen_neighborhood
    hBottom hVertical
  refine ⟨D, ?_, ?_, ?_, D.extend_over_base (ContinuousMap.subtypeVal neighborhood)
    (base.comp ContinuousMap.fst) base rfl⟩
  · intro x
    exact D.extend_apply_of_mem_subgraph _ (D.bottom_mem_subgraph x)
  · intro t
    exact D.extend_apply_of_mem_subgraph _ (D.vertical_mem_subgraph (mem_singleton 0) t)
  · intro he
    change (D.intoNeighborhood (2, (1 : I))).val = (2, 1) at he
    have hmem : ((2, (1 : I)) : ℝ × I) ∈ neighborhood :=
      he ▸ (D.intoNeighborhood (2, (1 : I))).property
    norm_num [neighborhood] at hmem

end HigherToposTheory.CylinderNeighborhoodRetractionExamples
