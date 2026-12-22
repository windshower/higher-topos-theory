module

import HigherToposTheory.Chapter4.SpacesColimitExistence
import HigherToposTheory.Chapter7.SheafKSheafEquivalence
import HigherToposTheory.Chapter7.SheafLimits
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Examples for the equivalence of sheaves and `K`-sheaves

1. The ∞-category of spaces satisfies the assumptions of HTT Corollary 7.3.4.10: it has small limits
   and colimits, and its filtered colimits are left exact, for every choice of colimit functors.
2. So sheaves and `K`-sheaves of spaces on the real line are equivalent.
3. On the unit interval, a sheaf and the corresponding `K`-sheaf have the same global sections. At a
   point `x`, the value of the `K`-sheaf is the stalk, the colimit over all open sets that contain
   `x`.
-/

open CategoryTheory Opposite SSet TopologicalSpace
open HigherToposTheory HigherToposTheory.CompactOrOpen HigherToposTheory.KSheafLocality
open HigherToposTheory.FunctorFilteredColimits
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)
open scoped Simplicial

universe u

namespace Examples.SheafKSheafEquivalence

/-! ### Spaces -/

theorem admitsSmallColimits_spaces : AdmitsSmallColimits.{u} spaces.{u} :=
  fun {_} _ d ↦ exists_colimitDiagram_spaces d

theorem filteredColimitsAreLeftExact_spaces : FilteredColimitsAreLeftExact.{u + 1, u} spaces.{u} :=
  hasLeftExactFilteredColimits_spaces.filteredColimitsAreLeftExact admitsFiniteColimits_op_spaces

/-- The printed form of HTT Corollary 7.3.4.10 for sheaves of spaces on the real line. -/
example : SSet.categoricalEquivalences (restrictionToSheaves (ULift.{1} ℝ) spaces.{0}) ∧
    SSet.categoricalEquivalences (restrictionToKSheaves (ULift.{1} ℝ) spaces.{0}
      (hasLeftExactFilteredColimits_of_admitsSmallColimits admitsSmallColimits_spaces
        filteredColimitsAreLeftExact_spaces)) :=
  categoricalEquivalences_restrictions_of_admitsSmallColimits.{0, 1} ℝ spaces.{0}
    admitsSmallColimits_spaces admitsSmallLimits_spaces filteredColimitsAreLeftExact_spaces

/-- The equivalence between sheaves and `K`-sheaves of spaces on the real line. -/
example : SSet.categoricalEquivalences
    (sheavesToKSheaves (ULift.{1} ℝ) spaces.{0} hasLeftExactFilteredColimits_spaces) :=
  categoricalEquivalences_sheavesToKSheaves_spaces ℝ

/-! ### Global sections and stalks -/

/-- The unit interval, in the universe of the simplices of `spaces.{0}`. -/
abbrev interval : Type 1 := ULift.{1} unitInterval

/-- On the unit interval, a sheaf and the corresponding `K`-sheaf have the same global sections. -/
example (F : (sheavesOfSpace interval spaces.{0} : SSet.{1}) _⦋0⦌) :
    (kSheafDiagram ((sheavesToKSheaves interval spaces.{0}
      hasLeftExactFilteredColimits_spaces).app (op ⦋0⦌) F)).app (op ⦋0⦌)
        (compactVertex ⟨Set.univ, isCompact_univ⟩) = sheafValue F ⊤ :=
  kSheafDiagram_sheavesToKSheaves_of_isCompact _ F ⊤ isCompact_univ

/-- At a point `x`, the value of the `K`-sheaf of a sheaf `F` is the stalk of `F`: there is a
colimit diagram with this cone point over all open sets that contain `x`. -/
example (F : (sheavesOfSpace interval spaces.{0} : SSet.{1}) _⦋0⦌) (x : interval) :
    ∃ q : simplicialRightCone (nerve (posetSub fun U : Opens interval ↦ {x} ⊆ (U : Set _))ᵒᵖ) ⟶
        spaces.{0},
      simplicialRightConeDiagram.app _ ≫ q = nerveMap (posetSubIncl _) ≫ sheafDiagram F ∧
      IsColimitDiagram q ∧ colimitConeApex q =
        (kSheafDiagram ((sheavesToKSheaves interval spaces.{0}
          hasLeftExactFilteredColimits_spaces).app (op ⦋0⦌) F)).app (op ⦋0⦌)
            (compactVertex ⟨{x}, isCompact_singleton⟩) :=
  exists_isColimitDiagram_sheavesToKSheaves _ F ⟨{x}, isCompact_singleton⟩

end Examples.SheafKSheafEquivalence
