module

import HigherToposTheory.Chapter7.HypercompleteSheaves
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.Topology
import Mathlib.Topology.Compactness.Paracompact

/-!
# A hypercomplete example with an open subset which is not paracompact

Let `X` be the space of ordinals `≤ ω₁` with the order topology. It is compact and Hausdorff of
covering dimension `0`, so `Shv(X)` is hypercomplete by
`HasCoveringDimLE.hypercompletion_eq_top_of_paracompactSpace`. The open subset of countable ordinals
is not paracompact. So `HasCoveringDimLE.hypercompletion_sheavesOfSpace_eq_top`, which assumes that
all open subsets are paracompact, does not apply to `X`.

To see that the space of countable ordinals is not paracompact, consider a locally finite open
refinement of the cover by the sets of ordinals `≤ a`, for countable `a`. Only finitely many members
meet a compact interval `[0, x]`, so all of these are contained in `[0, y)` for some countable `y >
x`. Iterating `x ↦ y` gives an increasing sequence. Its supremum is countable, and a member which
contains it also contains a term `x` of the sequence, which is a contradiction.
-/

open HigherToposTheory Ordinal Set SSet TopologicalSpace
open scoped Topology

namespace HigherToposTheory.Examples.HypercompleteSheavesOrdinal

/-- The space of countable ordinals. -/
abbrev Countables : Type 1 := Iio (ω₁ : Ordinal.{0})

/-- The space of ordinals `≤ ω₁`. -/
abbrev Closed : Type 1 := Iic (ω₁ : Ordinal.{0})

theorem add_one_lt {a : Ordinal.{0}} (h : a < ω₁) : a + 1 < ω₁ :=
  (Cardinal.isSuccLimit_omega 1).add_one_lt h

/-- Closed intervals of countable ordinals are compact. -/
theorem isCompact_le (x : Countables) : IsCompact {z : Countables | z.1 ≤ x.1} := by
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
  convert (isCompact_Icc : IsCompact (Icc (0 : Ordinal.{0}) x.1)) using 1
  ext z
  exact ⟨fun ⟨w, hw, h⟩ ↦ ⟨zero_le, h ▸ hw⟩, fun h ↦ ⟨⟨z, h.2.trans_lt x.2⟩, h.2, rfl⟩⟩

/-- The space of countable ordinals is not paracompact. -/
theorem not_paracompactSpace_countables : ¬ ParacompactSpace Countables := by
  intro h
  obtain ⟨v, hvo, hv, hvf, hvu⟩ := precise_refinement
    (fun a : Countables ↦ {z : Countables | z.1 < a.1 + 1})
    (fun a ↦ isOpen_Iio.preimage continuous_subtype_val)
    (iUnion_eq_univ_iff.2 fun x ↦ ⟨x, lt_add_one x.1⟩)
  have step (x : Countables) : ∃ y : Countables, x.1 < y.1 ∧
      ∀ a, (v a ∩ {z | z.1 ≤ x.1}).Nonempty → ∀ z ∈ v a, z.1 < y.1 := by
    let T := {a | (v a ∩ {z : Countables | z.1 ≤ x.1}).Nonempty}
    have hT : T.Finite := hvf.finite_nonempty_inter_compact (isCompact_le x)
    have : Countable T := hT.countable
    have hs : ⨆ a : T, (a.1.1 + 1) < ω₁ := iSup_lt_omega_one fun a ↦ add_one_lt a.1.2
    have hbdd : BddAbove (range fun a : T ↦ a.1.1 + 1) := ⟨ω₁, by
      rintro _ ⟨a, rfl⟩
      exact (add_one_lt a.1.2).le⟩
    refine ⟨⟨max x.1 (⨆ a : T, (a.1.1 + 1)) + 1, add_one_lt (max_lt x.2 hs)⟩,
      (le_max_left _ _).trans_lt (lt_add_one _), fun a ha z hz ↦ ?_⟩
    exact ((hvu a hz).le.trans ((le_ciSup hbdd (⟨a, ha⟩ : T)).trans (le_max_right _ _))).trans_lt
      (lt_add_one _)
  choose g hg hgv using step
  let s : ℕ → Countables := Nat.rec ⟨0, omega_pos 1⟩ fun _ x ↦ g x
  have hs (n : ℕ) : s (n + 1) = g (s n) := rfl
  have hmono : Monotone fun n ↦ (s n).1 := monotone_nat_of_le_succ fun n ↦ (hg (s n)).le
  have hbdd : BddAbove (range fun n ↦ (s n).1) := ⟨ω₁, by rintro _ ⟨n, rfl⟩; exact (s n).2.le⟩
  let p : Countables := ⟨⨆ n, (s n).1, iSup_lt_omega_one fun n ↦ (s n).2⟩
  have hlim : Filter.Tendsto s Filter.atTop (𝓝 p) :=
    tendsto_subtype_rng.2 (tendsto_atTop_ciSup hmono hbdd)
  obtain ⟨a, ha⟩ := iUnion_eq_univ_iff.1 hv p
  obtain ⟨n, hn⟩ := (hlim.eventually ((hvo a).mem_nhds ha)).exists
  have h₁ : p.1 < (s (n + 1)).1 := hs n ▸ hgv (s n) a ⟨s n, hn, le_refl (s n).1⟩ p ha
  exact h₁.not_ge (le_ciSup hbdd (n + 1))

instance : CompactSpace Closed := by
  rw [← isCompact_iff_compactSpace]
  convert (isCompact_Icc : IsCompact (Icc (0 : Ordinal.{0}) ω₁)) using 1
  exact Set.ext fun z ↦ ⟨fun h ↦ ⟨zero_le, h⟩, fun h ↦ h.2⟩

instance : TotallyDisconnectedSpace Closed := by
  have : TotallySeparatedSpace Closed := by
    have hclopen (a : Closed) : IsClopen {z : Closed | z.1 ≤ a.1} := by
      refine ⟨isClosed_Iic.preimage continuous_subtype_val, ?_⟩
      have h : {z : Closed | z.1 ≤ a.1} = {z : Closed | z.1 < a.1 + 1} := by
        ext z
        exact (Order.lt_add_one_iff (x := z.1) (y := a.1)).symm
      rw [h]
      exact isOpen_Iio.preimage continuous_subtype_val
    refine totallySeparatedSpace_iff_exists_isClopen.2 fun x y hxy ↦ ?_
    rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.2 hxy) with h | h
    · exact ⟨_, hclopen x, le_refl x.1, not_le.2 h⟩
    · exact ⟨_, (hclopen y).compl, not_le.2 h, not_not.2 (le_refl y.1)⟩
  infer_instance

/-- The space of ordinals `≤ ω₁` has covering dimension `0`. -/
theorem hasCoveringDimLE_closed : HasCoveringDimLE Closed 0 :=
  hasCoveringDimLE_zero_of_compact_t2_totallyDisconnected _

/-- The open subset of countable ordinals in the space of ordinals `≤ ω₁`. -/
def countables : Opens Closed := ⟨{x | x.1 < ω₁}, isOpen_Iio.preimage continuous_subtype_val⟩

/-- It is not paracompact. -/
theorem not_paracompactSpace_opens : ¬ ParacompactSpace countables := by
  intro h
  let e : Countables ≃ₜ countables :=
    { toFun x := ⟨⟨x.1, le_of_lt (mem_Iio.1 x.2)⟩, x.2⟩
      invFun x := ⟨x.1.1, x.2⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  exact not_paracompactSpace_countables e.isClosedEmbedding.paracompactSpace

/-- Sheaves of spaces on the space of ordinals `≤ ω₁` form a hypercomplete infinity-topos. -/
example : hypercompletion (sheavesOfSpace (ULift.{2} Closed) spaces.{1} : SSet.{2}) = ⊤ :=
  hasCoveringDimLE_closed.hypercompletion_eq_top_of_paracompactSpace

end HigherToposTheory.Examples.HypercompleteSheavesOrdinal
