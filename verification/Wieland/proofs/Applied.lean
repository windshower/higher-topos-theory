import HigherToposTheory.Chapter7.FilteredSingularContractibility
import HigherToposTheory.Chapter7.WielandPeriodColimits

open CategoryTheory Limits HigherToposTheory HigherToposTheory.WielandProfiniteSite
open scoped Topology

noncomputable section

namespace WielandFiberTest

variable (p : ℕ) [Fact p.Prime] {K : Type} [TopologicalSpace K] (x : K)

def loopTower : ℕ ⥤ TopCat.{0} where
  obj n := TopCat.of (basedPeriodLoops p n x)
  map f := TopCat.ofHom (basedPeriodRestriction p x (leOfHom f))
  map_id n := by
    change TopCat.ofHom (basedPeriodRestriction p x (le_refl n)) = _
    rw [basedPeriodRestriction_refl]
    rfl
  map_comp f g := by
    exact congrArg TopCat.ofHom (basedPeriodRestriction_comp (p := p) (x := x)
      (leOfHom f) (leOfHom g)).symm

theorem loopTower_contractible
    (ht : ∀ j, ∀ γ : π_ (j + 1) K x, ∃ k : ℕ, γ ^ (p ^ k) = 1) :
    IsWeaklyContractible (colimit (loopTower p x ⋙ TopCat.toSSet)) := by
  apply isWeaklyContractible_colimit_singular_of_eventually_null _ (fun n ↦ constantPeriodLoop p n x)
  · intro n y
    obtain ⟨k, hk⟩ := basedPeriodRestriction_eventually_constant_component (n := n) (ht 0)
      (ZerothHomotopy.mk y)
    exact ⟨n + k, homOfLE (Nat.le_add_right n k), Quotient.exact hk⟩
  · intro n j a
    obtain ⟨k, hk⟩ := basedPeriodRestriction_eventually_homotopic_const (n := n) (ht j) a
    exact ⟨n + k, homOfLE (Nat.le_add_right n k), hk⟩

end WielandFiberTest
