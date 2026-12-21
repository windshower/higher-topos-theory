module

import Mathlib.Data.Nat.Basic
import Mathlib.Data.Set.Lattice.Order

/-!
Degreewise shape of a mixed simplex in the bounded join. The virtual chain
is recorded by its first and last subsets, and the physical chain by its
vertex support. A pure block is handled by the join's empty augmentation.
-/

open Set

namespace BoundedJoinFiltration

structure Shape (n : ℕ) where
  first : Set ℕ
  last : Set ℕ
  physical : Set ℕ

namespace Shape

def Piece {n : ℕ} (s : Shape n) (j : ℕ) : Prop :=
  (∀ k ∈ s.last, k ≤ j) ∧ ∀ k ∈ s.physical, j ≤ k

def Boundary {n : ℕ} (s : Shape n) : Prop :=
  n ∉ s.physical ∨ s.first.Nonempty ∨
    ∃ k, 0 < k ∧ k < n ∧ k ∉ s.last ∧ k ∉ s.physical

def Earlier {n : ℕ} (s : Shape n) (j : ℕ) : Prop :=
  ∃ i, j < i ∧ i ≤ n ∧ s.Piece i

def Facets {n : ℕ} (s : Shape n) (j : ℕ) : Prop :=
  s.first.Nonempty ∨ ∃ k, 0 < k ∧ k < j ∧ k ∉ s.last

def PhysicalBoundary {n : ℕ} (s : Shape n) (j : ℕ) : Prop :=
  ∃ k, j ≤ k ∧ k ≤ n ∧ k ∉ s.physical

/-- At the next tail, the intersection with the common boundary and all earlier
tails is exactly the joined cell boundary. -/
theorem intersection {n j : ℕ} {s : Shape n} (hj : 0 < j) (hj' : j < n)
    (hs : s.Piece j) :
    s.Boundary ∨ s.Earlier j ↔ s.Facets j ∨ s.PhysicalBoundary j := by
  constructor
  · rintro ((hn | hf | ⟨k, hk₀, hk₁, hkv, hkp⟩) | ⟨i, hi, _, hpiece⟩)
    · exact Or.inr ⟨n, hj'.le, le_rfl, hn⟩
    · exact Or.inl (Or.inl hf)
    · by_cases h : k < j
      · exact Or.inl (Or.inr ⟨k, hk₀, h, hkv⟩)
      · exact Or.inr ⟨k, Nat.le_of_not_gt h, hk₁.le, hkp⟩
    · exact Or.inr ⟨j, le_rfl, hj'.le, fun hjp ↦ (Nat.not_lt_of_ge (hpiece.2 j hjp)) hi⟩
  · rintro ((hf | ⟨k, hk₀, hk, hkv⟩) | ⟨k, hkj, hkn, hkp⟩)
    · exact Or.inl (Or.inr (Or.inl hf))
    · exact Or.inl (Or.inr (Or.inr ⟨k, hk₀, hk.trans hj', hkv,
        fun hh ↦ (Nat.not_lt_of_ge (hs.2 k hh)) hk⟩))
    · by_cases he : k = j
      · subst k
        exact Or.inr ⟨j+1, Nat.lt_succ_self j, hj',
          fun a ha ↦ (hs.1 a ha).trans (Nat.le_succ j),
          fun a ha ↦ Nat.lt_of_le_of_ne (hs.2 a ha) (fun ee ↦ hkp (ee ▸ ha))⟩
      · by_cases he' : k = n
        · subst k
          exact Or.inl (Or.inl hkp)
        · exact Or.inl (Or.inr (Or.inr ⟨k, hj.trans_le hkj, Nat.lt_of_le_of_ne hkn he',
            fun hv ↦ he (le_antisymm (hs.1 k hv) hkj), hkp⟩))

end Shape

end BoundedJoinFiltration
