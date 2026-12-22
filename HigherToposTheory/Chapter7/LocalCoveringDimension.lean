module

public import HigherToposTheory.Chapter7.CoveringDimension
public import HigherToposTheory.Chapter7.CoveringDimensionSpheres
public import Mathlib.Topology.InductiveDimension.Classes

import HigherToposTheory.Chapter7.SphereExtensionHomotopyDimension
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Disjointed
import Mathlib.Order.Zorn
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.UnitInterval

/-!
# Covering dimension is local

* `HasSphereExtensionProperty.of_locallyFinite_isClosed`: the extension property for maps to a
  sphere can be tested on the members of a locally finite closed cover.
* `HasCoveringDimLE.of_locallyFinite_isClosed`: the locally finite sum theorem. If a paracompact
  Hausdorff space is the union of a locally finite family of closed subsets of covering dimension at
  most `n`, then it has covering dimension at most `n`.
* `HasCoveringDimLE.of_isOpen`: let `X` be a regular Hausdorff space of covering dimension at most
  `n`. Then every paracompact open subset of `X` has covering dimension at most `n`.
* `HasCoveringDimLE.opens`: the case where all open subsets of `X` are paracompact.
* `hasCoveringDimLE_zero_of_zeroDimensionalSpace`: a second countable space with a basis of clopen
  subsets has covering dimension at most `0`.
* `coveringDim_real`: the real line has covering dimension `1`, by the sum theorem for the intervals
  `[m, m + 1]` with `m` an integer.

For the sum theorem we use the characterization of covering dimension by extension of maps to the
sphere `Sⁿ` (`hasCoveringDimLE_iff_hasSphereExtensionProperty`). A map from a closed subset is
extended over the members of the family by Zorn's lemma. The extensions over unions of members are
continuous because the family is locally finite. For finite families the theorem is
`HasCoveringDimLE.iUnion_finset_isClosed`, whose proof refines covers and does not use spheres.

A paracompact open subset `U` of a regular space is the union of a locally finite family of closed
subsets of `U`, each contained in a closed subset of `X` which lies in `U`. These have covering
dimension at most `n` by `HasCoveringDimLE.of_isClosed`.
-/

public section

open Set TopologicalSpace Topology

universe u v

namespace HigherToposTheory

/-- **Extension over a locally finite closed cover.** Let `K` be a locally finite closed cover of
`X` whose members have the extension property for maps to the sphere `Sⁿ`. Then `X` has this
property. -/
theorem HasSphereExtensionProperty.of_locallyFinite_isClosed {X : Type u} [TopologicalSpace X]
    {ι : Type v} {K : ι → Set X} (hK : LocallyFinite K) (hKc : ∀ i, IsClosed (K i))
    (hcov : ⋃ i, K i = univ) {n : ℕ} (hn : ∀ i, HasSphereExtensionProperty (K i) n) :
    HasSphereExtensionProperty X n := by
  classical
  intro A hA f₀ hf₀
  let Sph := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  obtain ⟨s₀, hs₀⟩ := (NormedSpace.sphere_nonempty
    (x := (0 : EuclideanSpace ℝ (Fin (n + 1)))) (r := 1)).2 zero_le_one
  let F₀ : X → Sph := fun x ↦ if h : x ∈ A then f₀ ⟨x, h⟩ else ⟨s₀, hs₀⟩
  have hF₀ (a : A) : F₀ a = f₀ a := dite_eq_left a.2
  have hF₀c : ContinuousOn F₀ A := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hf₀.congr fun a ↦ (hF₀ a).symm
  -- Partial extensions over `A` and the members of the cover with index in a set `J`.
  let D (J : Set ι) : Set X := A ∪ ⋃ j : J, K j
  have hD (J : Set ι) : IsClosed (D J) := hA.union
    ((hK.comp_injective Subtype.val_injective).isClosed_iUnion fun j ↦ hKc j)
  have hKD {J : Set ι} {j : ι} (hj : j ∈ J) : K j ⊆ D J := fun x hx ↦
    Or.inr (mem_iUnion.2 ⟨⟨j, hj⟩, hx⟩)
  have hDmono {J J' : Set ι} (h : J ⊆ J') : D J ⊆ D J' :=
    union_subset subset_union_left (iUnion_subset fun j ↦ hKD (h j.2))
  let P := {p : Set ι × (X → Sph) // ContinuousOn p.2 (D p.1) ∧ EqOn p.2 F₀ A}
  let r (p q : P) : Prop := p.1.1 ⊆ q.1.1 ∧ EqOn q.1.2 p.1.2 (D p.1.1)
  have hchain (c : Set P) (hc : IsChain r c) : ∃ ub, ∀ p ∈ c, r p ub := by
    let J : Set ι := ⋃ p ∈ c, p.1.1
    let f (x : X) : Sph :=
      if h : ∃ p ∈ c, x ∈ D p.1.1 then h.choose.1.2 x else F₀ x
    have hf {p : P} (hp : p ∈ c) {x : X} (hx : x ∈ D p.1.1) : f x = p.1.2 x := by
      have h : ∃ p ∈ c, x ∈ D p.1.1 := ⟨p, hp, hx⟩
      have hfx : f x = h.choose.1.2 x := dite_eq_left h
      obtain ⟨hq, hxq⟩ := h.choose_spec
      rw [hfx]
      by_cases hpq : h.choose = p
      · rw [hpq]
      · rcases hc hq hp hpq with h' | h'
        · exact (h'.2 hxq).symm
        · exact h'.2 hx
    have hfA : EqOn f F₀ A := fun x hx ↦ by
      by_cases h : ∃ p ∈ c, x ∈ D p.1.1
      · obtain ⟨p, hp, hxp⟩ := h
        rw [hf hp hxp, p.2.2 hx]
      · exact dite_eq_right h
    have hfc : ContinuousOn f (D J) := by
      refine (hF₀c.congr hfA).union_of_isClosed
        ((hK.comp_injective Subtype.val_injective).continuousOn_iUnion (fun j ↦ hKc j)
          fun j ↦ ?_) hA
          ((hK.comp_injective Subtype.val_injective).isClosed_iUnion fun j ↦ hKc j)
      obtain ⟨p, hp, hj⟩ := mem_iUnion₂.1 j.2
      exact (p.2.1.mono (hKD hj)).congr fun x hx ↦ hf hp (hKD hj hx)
    exact ⟨⟨(J, f), hfc, hfA⟩, fun p hp ↦
      ⟨fun j hj ↦ mem_iUnion₂.2 ⟨p, hp, hj⟩, fun x hx ↦ hf hp hx⟩⟩
  obtain ⟨⟨⟨J, f⟩, hfc, hfA⟩, hmax⟩ := exists_maximal_of_chains_bounded hchain
    fun {a b c} hab hbc ↦ ⟨hab.1.trans hbc.1, fun x hx ↦
      (hbc.2 (hDmono hab.1 hx)).trans (hab.2 hx)⟩
  -- A maximal partial extension is defined on all members.
  have hJ (i : ι) : i ∈ J := by
    obtain ⟨g, hg, hgf⟩ := hn i (Subtype.val ⁻¹' D J) ((hD J).preimage continuous_subtype_val)
      (fun x ↦ f x.1.1) (hfc.comp_continuous
        (continuous_subtype_val.comp continuous_subtype_val) fun x ↦ x.2)
    let f' (x : X) : Sph := if h : x ∈ K i then g ⟨x, h⟩ else f x
    have hf'K : ContinuousOn f' (K i) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine hg.congr fun x ↦ ?_
      have hx : f' x = g x := dite_eq_left x.2
      exact hx.symm
    have hf'D : EqOn f' f (D J) := fun x hx ↦ by
      by_cases h : x ∈ K i
      · exact (dite_eq_left h).trans (hgf ⟨⟨x, h⟩, hx⟩)
      · exact dite_eq_right h
    have hD' : D (insert i J) ⊆ D J ∪ K i := by
      refine union_subset (subset_union_left.trans subset_union_left) (iUnion_subset fun j ↦ ?_)
      obtain ⟨j, rfl | hj⟩ := j
      · exact subset_union_right
      · exact (hKD hj).trans subset_union_left
    let q : P := ⟨(insert i J, f'),
      ((hfc.congr hf'D).union_of_isClosed hf'K (hD J) (hKc i)).mono hD',
      fun x hx ↦ (hf'D (Or.inl hx)).trans (hfA hx)⟩
    exact (hmax q ⟨subset_insert i J, hf'D⟩).1 (mem_insert i J)
  have hDJ : D J = univ := univ_subset_iff.1 (hcov.ge.trans (iUnion_subset fun i ↦ hKD (hJ i)))
  rw [hDJ, continuousOn_univ] at hfc
  exact ⟨f, hfc, fun a ↦ (hfA a.2).trans (hF₀ a)⟩

/-- **Locally finite sum theorem for covering dimension.** If a paracompact Hausdorff space is the
union of a locally finite family of closed subsets of covering dimension at most `n`, then it has
covering dimension at most `n`. -/
theorem HasCoveringDimLE.of_locallyFinite_isClosed {X : Type u} [TopologicalSpace X] [T2Space X]
    [ParacompactSpace X] {ι : Type v} {K : ι → Set X} (hK : LocallyFinite K)
    (hKc : ∀ i, IsClosed (K i)) (hcov : ⋃ i, K i = univ) {n : ℕ}
    (hn : ∀ i, HasCoveringDimLE (K i) n) : HasCoveringDimLE X n := by
  have (i : ι) : ParacompactSpace (K i) := (hKc i).isClosedEmbedding_subtypeVal.paracompactSpace
  exact (hasCoveringDimLE_iff_hasSphereExtensionProperty n).2 (.of_locallyFinite_isClosed hK hKc
    hcov fun i ↦ (hasCoveringDimLE_iff_hasSphereExtensionProperty n).1 (hn i))

/-- **Covering dimension of open subsets.** Let `X` be a regular Hausdorff space, for example a
paracompact Hausdorff space, of covering dimension at most `n`. Then every open subset of `X` which
is paracompact has covering dimension at most `n`. -/
theorem HasCoveringDimLE.of_isOpen {X : Type u} [TopologicalSpace X] [T2Space X] [RegularSpace X]
    {n : ℕ} (hX : HasCoveringDimLE X n) {U : Set X} (hU : IsOpen U) [ParacompactSpace U] :
    HasCoveringDimLE U n := by
  have key (x : U) : ∃ V : Set X, IsOpen V ∧ x.1 ∈ V ∧ closure V ⊆ U := by
    obtain ⟨C, ⟨hxC, hC⟩, hCU⟩ := (closed_nhds_basis x.1).mem_iff.1 (hU.mem_nhds x.2)
    exact ⟨interior C, isOpen_interior, mem_interior_iff_mem_nhds.2 hxC,
      (closure_minimal interior_subset hC).trans hCU⟩
  choose V hV hxV hVU using key
  obtain ⟨W, hW, hWcov, hWlf, hWV⟩ := precise_refinement (fun x ↦ (Subtype.val : U → X) ⁻¹' V x)
    (fun x ↦ (hV x).preimage continuous_subtype_val)
    (eq_univ_of_forall fun x ↦ mem_iUnion.2 ⟨x, hxV x⟩)
  refine .of_locallyFinite_isClosed hWlf.closure (fun x ↦ isClosed_closure)
    (univ_subset_iff.1 (hWcov.ge.trans (iUnion_mono fun x ↦ subset_closure))) fun x ↦ ?_
  have hsub : closure (W x) ⊆ Subtype.val ⁻¹' closure (V x) := closure_minimal
    ((hWV x).trans (preimage_mono subset_closure))
    (isClosed_closure.preimage continuous_subtype_val)
  obtain ⟨C, hC, hCW⟩ := isClosed_induced_iff.1 (isClosed_closure (s := W x))
  have hcl : IsClosed (Subtype.val '' closure (W x) : Set X) := by
    have h : (Subtype.val '' closure (W x) : Set X) = C ∩ closure (V x) := by
      refine Subset.antisymm ?_ fun y hy ↦ ⟨⟨y, hVU x hy.2⟩, hCW ▸ hy.1, rfl⟩
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨by rwa [← hCW] at hy, hsub hy⟩
    rw [h]
    exact hC.inter isClosed_closure
  exact (hX.of_isClosed hcl).of_homeomorph
    (IsEmbedding.subtypeVal.homeomorphImage (closure (W x))).symm

/-- Let `X` be a Hausdorff space all of whose open subsets are paracompact, for example a metrizable
space. If `X` has covering dimension at most `n`, then so does every open subset of `X`. -/
theorem HasCoveringDimLE.opens {X : Type u} [TopologicalSpace X] [T2Space X]
    [∀ U : Opens X, ParacompactSpace U] {n : ℕ} (hX : HasCoveringDimLE X n) (U : Opens X) :
    HasCoveringDimLE U n :=
  have : ParacompactSpace X :=
    (Homeomorph.Set.univ X).symm.isClosedEmbedding.paracompactSpace (Y := (⊤ : Opens X))
  hX.of_isOpen U.isOpen

/-- A second countable space with a basis of clopen subsets has covering dimension at most `0`. -/
theorem hasCoveringDimLE_zero_of_zeroDimensionalSpace (Y : Type u) [TopologicalSpace Y]
    [SecondCountableTopology Y] [ZeroDimensionalSpace Y] : HasCoveringDimLE Y 0 := by
  intro α U hU hcov
  cases isEmpty_or_nonempty Y with
  | inl h => exact ⟨U, hU, hcov, fun _ ↦ subset_rfl, fun _ _ ↦ Set.eq_empty_of_isEmpty _⟩
  | inr h =>
    have key (y : Y) : ∃ (a : α) (C : Set Y), IsClopen C ∧ y ∈ C ∧ C ⊆ U a := by
      obtain ⟨a, ha⟩ := Set.mem_iUnion.1 (hcov.ge (Set.mem_univ y))
      obtain ⟨C, hC, hyC, hCU⟩ := exists_isClopen_mem_of_isOpen (hU a) ha
      exact ⟨a, C, hC, hyC, hCU⟩
    choose a C hC hyC hCU using key
    obtain ⟨s, hs, hsC⟩ :=
      TopologicalSpace.countable_cover_nhds fun y ↦ (hC y).isOpen.mem_nhds (hyC y)
    have hne : s.Nonempty := by
      by_contra hs'
      rw [Set.not_nonempty_iff_eq_empty.1 hs', Set.biUnion_empty] at hsC
      exact Set.empty_ne_univ hsC
    obtain ⟨y, rfl⟩ := hs.exists_eq_range hne
    let D : ℕ → Set Y := disjointed fun n ↦ C (y n)
    have hD (n : ℕ) : IsOpen (D n) := by
      simp only [D, disjointed_apply, Finset.sup_eq_iSup]
      exact (hC _).isOpen.sdiff ((Finset.finite_toSet (Finset.Iio n)).isClosed_biUnion
        fun i _ ↦ (hC (y i)).isClosed)
    refine ⟨fun b ↦ ⋃ (n : ℕ) (_ : a (y n) = b), D n,
      fun b ↦ isOpen_iUnion fun n ↦ isOpen_iUnion fun _ ↦ hD n, ?_, fun b ↦ ?_, fun f hf ↦ ?_⟩
    · refine Set.eq_univ_of_forall fun z ↦ ?_
      have hz : z ∈ ⋃ n, D n := by
        rw [iUnion_disjointed, ← Set.biUnion_range (f := y) (g := C), hsC]
        trivial
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hz
      exact Set.mem_iUnion.2 ⟨a (y n), Set.mem_iUnion₂.2 ⟨n, rfl, hn⟩⟩
    · refine Set.iUnion₂_subset fun n hn ↦ ?_
      exact ((disjointed_subset _ n).trans (hCU (y n))).trans (hn ▸ subset_rfl)
    · refine Set.eq_empty_of_forall_notMem fun z hz ↦ ?_
      obtain ⟨m, hm, hzm⟩ := Set.mem_iUnion₂.1 (Set.mem_iInter.1 hz 0)
      obtain ⟨n, hn, hzn⟩ := Set.mem_iUnion₂.1 (Set.mem_iInter.1 hz 1)
      obtain rfl : m = n := by
        by_contra hmn
        exact Set.disjoint_left.1 (disjoint_disjointed _ hmn) hzm hzn
      exact Fin.zero_ne_one (hf (hm.symm.trans hn))

/-- The real line has covering dimension at most `1`: it is the union of the locally finite family
of the intervals `[m, m + 1]`, where `m` is an integer. -/
theorem hasCoveringDimLE_one_real : HasCoveringDimLE ℝ 1 := by
  refine .of_locallyFinite_isClosed (K := fun m : ℤ ↦ Icc (m : ℝ) (m + 1)) (fun x ↦ ?_)
    (fun _ ↦ isClosed_Icc)
    (iUnion_eq_univ_iff.2 fun x ↦ ⟨⌊x⌋, Int.floor_le x, (Int.lt_floor_add_one x).le⟩)
    fun m ↦ hasCoveringDimLE_one_unitInterval.of_homeomorph
      (iccHomeoI (m : ℝ) (m + 1) (by linarith)).symm
  refine ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith),
    (Set.finite_Icc (⌊x⌋ - 3) (⌊x⌋ + 3)).subset ?_⟩
  rintro m ⟨y, ⟨hmy, hym⟩, hxy, hyx⟩
  have h₁ := Int.floor_le x
  have h₂ := Int.lt_floor_add_one x
  constructor
  · have h : ((⌊x⌋ - 3 : ℤ) : ℝ) < m := by push_cast; linarith
    exact (Int.cast_lt.1 h).le
  · have h : (m : ℝ) < ((⌊x⌋ + 3 : ℤ) : ℝ) := by push_cast; linarith
    exact (Int.cast_lt.1 h).le

/-- The real line has covering dimension exactly `1`. -/
theorem coveringDim_real : coveringDim ℝ = ((1 : ℕ∞) : WithBot ℕ∞) :=
  coveringDim_eq_of_hasCoveringDimLE (n := 0) hasCoveringDimLE_one_real
    fun h ↦ not_hasFiniteCoveringDimLE_zero ℝ h.toFinite

end HigherToposTheory
