module

public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Semicontinuity.Michael
import Mathlib.Topology.UrysohnsLemma

/-!
# A subgraph retraction inside a cylinder neighborhood

The final step of [HTT Lemma 7.1.5.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=727)
extends a relative section from a given open neighborhood of the bottom and the
cylinder on a closed subspace. A continuous positive strip height is obtained
by applying the partition of unity selection theorem to the admissible heights.
Clamping the interval parameter to a larger height on the closed subspace
gives the retraction used in the proof. Normality is automatic for a
paracompact Hausdorff space.
-/

public section

open Set unitInterval

universe u v w

namespace HigherToposTheory

variable {X : Type u} [TopologicalSpace X]

/-- A height whose closed subgraph lies in the prescribed cylinder neighborhood. -/
structure CylinderNeighborhoodRetraction (A : Set X) (U : Set (X × I)) where
  height : C(X, I)
  positive : ∀ x, 0 < height x
  on_closed : ∀ x ∈ A, height x = 1
  subgraph_subset : { z : X × I | z.2 ≤ height z.1 } ⊆ U

namespace CylinderNeighborhoodRetraction

variable {A : Set X} {U : Set (X × I)}

/-- The given closed subgraph of the height function. -/
abbrev subgraph (D : CylinderNeighborhoodRetraction A U) : Set (X × I) :=
  { z | z.2 ≤ D.height z.1 }

theorem isClosed_subgraph (D : CylinderNeighborhoodRetraction A U) : IsClosed D.subgraph :=
  isClosed_le continuous_snd (D.height.continuous.comp continuous_fst)

@[simp]
theorem bottom_mem_subgraph (D : CylinderNeighborhoodRetraction A U) (x : X) :
    (x, 0) ∈ D.subgraph :=
  (D.positive x).le

theorem vertical_mem_subgraph (D : CylinderNeighborhoodRetraction A U) {x : X}
    (hx : x ∈ A) (t : I) : (x, t) ∈ D.subgraph := by
  change t ≤ D.height x
  rw [D.on_closed x hx]
  exact t.property.2

/-- The literal retraction is `(x,t) ↦ (x,min(t,height x))`. -/
@[expose]
def retract (D : CylinderNeighborhoodRetraction A U) : C(X × I, D.subgraph) := by
  let r : X × I → X × I := fun z ↦ (z.1, min z.2 (D.height z.1))
  have hr (z : X × I) : r z ∈ D.subgraph := by
    change min z.2 (D.height z.1) ≤ D.height z.1
    exact min_le_right _ _
  have hc : Continuous r :=
    continuous_fst.prodMk (continuous_snd.min (D.height.continuous.comp continuous_fst))
  exact ⟨fun z ↦ ⟨r z, hr z⟩, hc.subtype_mk hr⟩

@[simp]
theorem retract_apply (D : CylinderNeighborhoodRetraction A U) (z : X × I) :
    (D.retract z).val = (z.1, min z.2 (D.height z.1)) :=
  rfl

theorem retract_fixes_subgraph (D : CylinderNeighborhoodRetraction A U) {z : X × I}
    (hz : z ∈ D.subgraph) : (D.retract z).val = z := by
  rw [retract_apply, min_eq_left hz]

/-- The original neighborhood map induced by the closed-subgraph retraction. -/
@[expose]
def intoNeighborhood (D : CylinderNeighborhoodRetraction A U) : C(X × I, U) :=
  (ContinuousMap.inclusion D.subgraph_subset).comp D.retract

@[simp]
theorem intoNeighborhood_apply (D : CylinderNeighborhoodRetraction A U) (z : X × I) :
    (D.intoNeighborhood z).val = (z.1, min z.2 (D.height z.1)) :=
  rfl

variable {E : Type v} [TopologicalSpace E] {Y : Type w} [TopologicalSpace Y]

/-- Extend a map on the given open neighborhood by the actual vertical retraction. -/
@[expose]
def extend (D : CylinderNeighborhoodRetraction A U) (f : C(U, E)) : C(X × I, E) :=
  f.comp D.intoNeighborhood

theorem extend_apply_of_mem_subgraph (D : CylinderNeighborhoodRetraction A U)
    (f : C(U, E)) {z : X × I} (hz : z ∈ D.subgraph) :
    D.extend f z = f ⟨z, D.subgraph_subset hz⟩ := by
  change f (D.intoNeighborhood z) = _
  exact congrArg f (Subtype.ext (D.retract_fixes_subgraph hz))

/-- An original map over a base remains over that same base after extension. -/
theorem extend_over_base (D : CylinderNeighborhoodRetraction A U) (f : C(U, E))
    (p : C(E, Y)) (q : C(X, Y))
    (hf : p.comp f = (q.comp ContinuousMap.fst).comp (ContinuousMap.subtypeVal U)) :
    p.comp (D.extend f) = q.comp ContinuousMap.fst := by
  ext z
  change p (f (D.intoNeighborhood z)) = q z.1
  have h : p (f (D.intoNeighborhood z)) = q (D.intoNeighborhood z).val.1 :=
    congrFun (congrArg (fun g : C(U, Y) ↦ (g : U → Y)) hf) (D.intoNeighborhood z)
  rwa [intoNeighborhood_apply] at h

end CylinderNeighborhoodRetraction

private def admissibleStripHeights (U : Set (X × I)) (x : X) : Set ℝ :=
  { r | 0 < r ∧ r ≤ 1 ∧ ∀ (t : I), (t : ℝ) ≤ r → (x, t) ∈ U }

private theorem admissibleStripHeights_hasOpenLowerSections {U : Set (X × I)} (hU : IsOpen U) :
    HasOpenLowerSections (admissibleStripHeights U) := by
  rw [hasOpenLowerSections_iff_isOpen]
  intro r
  rw [isOpen_iff_mem_nhds]
  intro x hx
  let T : Set I := { t | (t : ℝ) ≤ r }
  have hT : IsCompact T := (isClosed_le continuous_subtype_val continuous_const).isCompact
  have hprod : ({x} : Set X) ×ˢ T ⊆ U := by
    rintro ⟨y, t⟩ ⟨hy, ht⟩
    have hy' : y = x := hy
    subst y
    exact hx.2.2 t ht
  obtain ⟨V, W, hV, _, hxV, hTW, hVW⟩ := generalized_tube_lemma isCompact_singleton hT hU hprod
  apply Filter.mem_of_superset (hV.mem_nhds (hxV (mem_singleton x)))
  exact fun y hy ↦ ⟨hx.1, hx.2.1, fun t ht ↦ hVW ⟨hy, hTW ht⟩⟩

private theorem admissibleStripHeights_nonempty {U : Set (X × I)} (hU : IsOpen U) {x : X}
    (hx : (x, (0 : I)) ∈ U) : (admissibleStripHeights U x).Nonempty := by
  obtain ⟨V, W, _, hxV, hW, h0W, hVW⟩ := mem_nhds_prod_iff'.1 (hU.mem_nhds hx)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hW.mem_nhds h0W)
  refine ⟨min (ε / 2) 1, lt_min (half_pos hε) zero_lt_one, min_le_right _ _, fun t ht ↦
    hVW ⟨hxV, hball ?_⟩⟩
  change dist (t : ℝ) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg t.property.1]
  exact lt_of_le_of_lt (ht.trans (min_le_left _ _)) (half_lt_self hε)

omit [TopologicalSpace X] in
private theorem admissibleStripHeights_convex (U : Set (X × I)) (x : X) :
    Convex ℝ (admissibleStripHeights U x) :=
  convex_iff_ordConnected.2 ⟨fun _ ha _ hb _ ht ↦
    ⟨ha.1.trans_le ht.1, ht.2.trans hb.2.1, fun t ht' ↦ hb.2.2 t (ht'.trans ht.2)⟩⟩

private theorem isOpen_fullStrips {U : Set (X × I)} (hU : IsOpen U) :
    IsOpen { x : X | ∀ t : I, (x, t) ∈ U } := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hprod : ({x} : Set X) ×ˢ (univ : Set I) ⊆ U := by
    rintro ⟨y, t⟩ ⟨hy, _⟩
    have hy' : y = x := hy
    exact hy'.symm ▸ hx t
  obtain ⟨V, W, hV, _, hxV, hUW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hU hprod
  exact Filter.mem_of_superset (hV.mem_nhds (hxV (mem_singleton x)))
    fun _ hy t ↦ hVW ⟨hy, hUW (mem_univ t)⟩

/-- The topological extension step of HTT Lemma 7.1.5.7 on the original cylinder
and its given open neighborhood. -/
theorem exists_cylinderNeighborhoodRetraction [ParacompactSpace X] [NormalSpace X]
    {A : Set X} (hA : IsClosed A) {U : Set (X × I)} (hU : IsOpen U)
    (hBottom : ∀ x : X, (x, (0 : I)) ∈ U)
    (hVertical : ∀ x ∈ A, ∀ t : I, (x, t) ∈ U) :
    Nonempty (CylinderNeighborhoodRetraction A U) := by
  let V : Set X := { x | ∀ t : I, (x, t) ∈ U }
  have hV : IsOpen V := isOpen_fullStrips hU
  have hAV : A ⊆ V := hVertical
  obtain ⟨f, hf, hfv⟩ := (admissibleStripHeights_hasOpenLowerSections hU).exists_continuous_selection
    (fun x ↦ admissibleStripHeights_nonempty hU (hBottom x))
    (admissibleStripHeights_convex U)
  obtain ⟨g, hg₀, hg₁, hgb⟩ := exists_continuous_zero_one_of_isClosed hV.isClosed_compl hA
    (disjoint_left.2 fun x hxV hxA ↦ hxV (hAV hxA))
  let h : C(X, I) :=
    ⟨fun x ↦ ⟨max (f x) (g x), (hfv x).1.le.trans (le_max_left _ _),
      max_le (hfv x).2.1 (hgb x).2⟩, (hf.max g.continuous).subtype_mk _⟩
  refine ⟨⟨h, fun x ↦ (hfv x).1.trans_le (le_max_left _ _), ?_, ?_⟩⟩
  · intro x hx
    apply Subtype.ext
    change max (f x) (g x) = 1
    rw [show g x = 1 from hg₁ hx, max_eq_right (hfv x).2.1]
  · rintro ⟨x, t⟩ ht
    by_cases hx : x ∈ V
    · exact hx t
    · have ht' : (t : ℝ) ≤ max (f x) (g x) := ht
      rw [show g x = 0 from hg₀ hx, max_eq_left (hfv x).1.le] at ht'
      exact (hfv x).2.2 t ht'

end HigherToposTheory
