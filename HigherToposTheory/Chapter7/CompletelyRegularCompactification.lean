module

public import Mathlib.Topology.Category.CompHaus.Basic
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Completely regular spaces as compact Hausdorff subspaces

[HTT Definition 7.3.1.12 and Remark 7.3.1.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=772).
The chosen compact Hausdorff space is the Stone–Čech compactification, and
the inclusion of the exhibited subspace is the original Stone–Čech unit.
-/

public section

open Set Topology unitInterval

universe u v

namespace HigherToposTheory.CompletelyRegularCompactification

variable {X : Type u} [TopologicalSpace X]

/-- **HTT Definition 7.3.1.12.** Singletons are closed and each point
outside a closed set is separated from it by a continuous map to the unit
interval. -/
@[expose]
def IsCompletelyRegular (X : Type u) [TopologicalSpace X] : Prop :=
  (∀ x : X, IsClosed ({x} : Set X)) ∧
    ∀ (x : X) (s : Set X), IsClosed s → x ∉ s →
      ∃ f : C(X, I), f x = 0 ∧ EqOn f 1 s

/-- The closed-singleton condition in HTT gives the separation convention
of Mathlib's `T35Space` class. -/
theorem isCompletelyRegular_iff_t35Space : IsCompletelyRegular X ↔ T35Space X := by
  constructor
  · rintro ⟨h₁, hSep⟩
    have : T1Space X := ⟨h₁⟩
    have hReg : CompletelyRegularSpace X := ⟨by
      intro x s hs hx
      obtain ⟨f, hZero, hOne⟩ := hSep x s hs hx
      exact ⟨f, f.continuous, hZero, hOne⟩⟩
    exact { toT0Space := inferInstance, toCompletelyRegularSpace := hReg }
  · intro h
    refine ⟨fun _ ↦ isClosed_singleton, ?_⟩
    intro x s hs hx
    obtain ⟨f, hContinuous, hZero, hOne⟩ :=
      CompletelyRegularSpace.completely_regular x s hs hx
    exact ⟨⟨f, hContinuous⟩, hZero, hOne⟩

/-- The homeomorphism onto the actual image of the Stone–Čech unit. -/
noncomputable def stoneCechRangeHomeomorph [T35Space X] :
    X ≃ₜ Set.range (stoneCechUnit : X → StoneCech X) :=
  (isEmbedding_stoneCechUnit (X := X)).toHomeomorph

@[simp]
theorem stoneCechRangeHomeomorph_apply_coe [T35Space X] (x : X) :
    (stoneCechRangeHomeomorph x : StoneCech X) = stoneCechUnit x := by
  rw [stoneCechRangeHomeomorph, IsEmbedding.toHomeomorph_apply_coe]

@[simp]
theorem stoneCechRangeHomeomorph_symm_apply [T35Space X] (x : X) :
    stoneCechRangeHomeomorph.symm ⟨stoneCechUnit x, Set.mem_range_self x⟩ = x :=
  (isEmbedding_stoneCechUnit (X := X)).toHomeomorph_symm_apply x

/-- Any given homeomorphism to a compact Hausdorff subspace transfers
HTT complete regularity to the original source space. -/
theorem isCompletelyRegular_of_subspace_homeomorph {K : CompHaus.{v}} {s : Set K}
    (e : X ≃ₜ s) : IsCompletelyRegular X :=
  isCompletelyRegular_iff_t35Space.2 (IsEmbedding.subtypeVal.comp e.isEmbedding).t35Space

/-- **HTT Remark 7.3.1.13.** A completely regular space is homeomorphic
to a subspace of a compact Hausdorff space, and conversely. The forward
witness uses the actual Stone–Čech unit and its image. -/
theorem isCompletelyRegular_iff_homeomorphic_to_compactHausdorff_subspace :
    IsCompletelyRegular X ↔ ∃ (K : CompHaus.{u}) (s : Set K), Nonempty (X ≃ₜ s) := by
  constructor
  · intro h
    have : T35Space X := isCompletelyRegular_iff_t35Space.1 h
    exact ⟨CompHaus.of (StoneCech X), Set.range stoneCechUnit, ⟨stoneCechRangeHomeomorph⟩⟩
  · rintro ⟨_, _, ⟨e⟩⟩
    exact isCompletelyRegular_of_subspace_homeomorph e

end HigherToposTheory.CompletelyRegularCompactification
