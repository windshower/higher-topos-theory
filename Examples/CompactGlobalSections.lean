module

import Examples.CoherentGlobalSections
import all Examples.CoherentGlobalSections
import HigherToposTheory.Chapter7.CompactGlobalSections
import Mathlib.Topology.UnitInterval

/-!
# Global sections on compact Hausdorff spaces and filtered colimits

We use the sheaves `sₙ` of `Examples.CoherentGlobalSections`, given by an increasing sequence
`φ₀ ⊆ φ₁ ⊆ ⋯` of proper open subsets: the sections of `sₙ` over `V` are a point if `V ⊆ φₙ`, and
empty otherwise.

* On the unit interval let `φₙ` be the set of all `x > 1 / (n + 1)`. By
  [HTT Corollary 7.3.4.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=794) the colimit of
  the `sₙ` has no global section.
  The unit interval has no basis of compact open subsets, so the result for coherent spaces does
  not apply.
* On the discrete space of natural numbers let `φₙ` be the set of all `x < n`. This space is locally
  compact and Hausdorff, but `Γ` does not preserve filtered colimits. So compactness cannot be
  omitted.
-/

open CategoryTheory Opposite SSet TopologicalSpace
open HigherToposTheory HigherToposTheory.Examples.CoherentGlobalSections
open scoped Simplicial unitInterval

namespace Examples.CompactGlobalSections

noncomputable section

/-! ### The unit interval -/

/-- The unit interval, in the universe of the diagrams of small spaces. -/
abbrev J : Type 1 := ULift.{1} I

/-- The unit interval is not coherent: a compact open subset is closed, so it is empty or the whole
interval, and these sets do not form a basis. -/
theorem not_prespectralSpace : ¬ PrespectralSpace J := fun h ↦ by
  have hne : (⟨0⟩ : J) ≠ ⟨1⟩ := fun h ↦ zero_ne_one (congrArg ULift.down h)
  obtain ⟨V, ⟨hVo, hVc⟩, h0, hV⟩ := h.isTopologicalBasis.exists_subset_of_mem_open
    (show (⟨0⟩ : J) ∈ ({⟨1⟩}ᶜ : Set J) from hne) isOpen_compl_singleton
  have : ConnectedSpace J := Homeomorph.ulift.symm.surjective.connectedSpace
    Homeomorph.ulift.symm.continuous
  have huniv := (show IsClopen V from ⟨hVc.isClosed, hVo⟩).eq_univ ⟨_, h0⟩
  exact hV (huniv ▸ Set.mem_univ (⟨1⟩ : J)) rfl

/-- The open subsets `x > 1 / (n + 1)`. -/
def tails : N →o Opens J where
  toFun n := ⟨{x | 1 / ((n.down : ℝ) + 1) < x.down}, isOpen_lt continuous_const
    (continuous_subtype_val.comp continuous_uliftDown)⟩
  monotone' _ _ h x hx := (Nat.one_div_le_one_div h).trans_lt (show _ < (x.down : ℝ) from hx)

theorem mem_tails {n : N} {x : J} : x ∈ tails n ↔ 1 / ((n.down : ℝ) + 1) < x.down := Iff.rfl

theorem tails_ne_top (n : N) : tails n ≠ ⊤ := fun h ↦ by
  have h0 : (1 : ℝ) / (n.down + 1) < 0 := mem_tails.1 (h ▸ Opens.mem_top (⟨0⟩ : J))
  exact not_lt_of_ge (by positivity) h0

/-- The sheaves given by the subsets `x > 1 / (n + 1)` of the unit interval have a colimit, and this
colimit has no global section. -/
example : ∃ q : simplicialRightCone (nerve N) ⟶ (sheavesOfSpace J spaces.{0} : SSet.{1}),
    simplicialRightConeDiagram.app (nerve N) ≫ q = sheafSequence tails ∧
      IsColimitDiagram q ∧ IsEmpty ((sheafSections (colimitConeApex q) ⊤) _⦋0⦌) := by
  have hΓ := isSmallKappaContinuous_sheafGlobalSections_of_t2Space_ulift.{0, 0} I
  obtain ⟨q, hq, hcolim⟩ := hΓ.domain.exists_colimit isKappaFiltered_N (sheafSequence tails)
  exact ⟨q, hq, hcolim, isEmpty_sections_of_isColimitDiagram tails
    (fun n h ↦ tails_ne_top n (top_le_iff.1 h)) q hq
    (hΓ.preserves_colimit isKappaFiltered_N q hcolim)⟩

/-! ### A discrete space -/

/-- The finite subsets `x < n` of the discrete space of natural numbers. -/
def initialSegments : N →o Opens N where
  toFun n := ⟨{x | x.down < n.down}, isOpen_discrete _⟩
  monotone' _ _ h _ hx := lt_of_lt_of_le hx h

theorem mem_initialSegments {n x : N} : x ∈ initialSegments n ↔ x.down < n.down := Iff.rfl

/-- On the discrete space of natural numbers, `Γ` does not preserve filtered colimits. -/
theorem not_isSmallKappaContinuous_sheafGlobalSections_nat :
    ¬ IsSmallKappaContinuous.{1, 0, 0} (sheafGlobalSections N spaces.{0})
    Cardinal.aleph0 := by
  have : PrespectralSpace N := ⟨isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.1)
    fun x _ hx _ ↦ ⟨{x}, ⟨isOpen_discrete _, isCompact_singleton⟩, rfl,
      Set.singleton_subset_iff.2 hx⟩⟩
  refine not_isSmallKappaContinuous_sheafGlobalSections initialSegments
    (fun x ↦ ⟨⟨x.down + 1⟩, Nat.lt_succ_self _⟩) fun n h ↦ ?_
  exact lt_irrefl n.down (mem_initialSegments.1 (h ▸ Opens.mem_top n))

end

end Examples.CompactGlobalSections
