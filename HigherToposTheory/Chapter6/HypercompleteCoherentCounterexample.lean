module

public import HigherToposTheory.Chapter5.KappaCompactLeftFibrations
public import HigherToposTheory.Chapter6.HypercompletionWhitehead
public import HigherToposTheory.Chapter7.CoherentGlobalSections
public import HigherToposTheory.Chapter7.SheafStalks
public import HigherToposTheory.Chapter7.StrictSheavesOfSpace
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Topology.Spectral.Basic

import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter4.ColimitSectionCriterion
import all HigherToposTheory.Chapter4.FilteredPointedRightCones
import HigherToposTheory.Chapter4.NaturalJoinMappingComparison
import HigherToposTheory.Chapter4.PointedColimitSectionCriterion
import HigherToposTheory.Chapter4.StrictKanPullbacks
import HigherToposTheory.Chapter5.Filtered
import HigherToposTheory.Chapter5.FilteredColimitLimitDiagrams
import HigherToposTheory.Chapter5.KappaContinuity
import HigherToposTheory.Chapter5.OrdinaryNerveFiltered
import HigherToposTheory.Chapter5.PointwiseColimitDiagrams
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import all HigherToposTheory.Chapter5.PrintedYonedaLimits
import all HigherToposTheory.Chapter5.PrintedYonedaMapping
import HigherToposTheory.Chapter5.SmallKanColimitSubdiagrams
import all HigherToposTheory.Chapter5.StrictArrowDiagrams
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import all HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter6.ConnectivityInvariance
import HigherToposTheory.Chapter6.SpacesPullbacks
import all HigherToposTheory.Chapter6.SquareShapeComparison
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter7.FibreLocalFillers
import all HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections
import HigherToposTheory.Chapter7.HypercompleteSheaves
import HigherToposTheory.Chapter7.InfinityConnectiveSheaves
import HigherToposTheory.Chapter7.LocalFillersHomotopyGroups
import HigherToposTheory.Chapter7.LocalSimplicialExtensions
import HigherToposTheory.Chapter7.PosetConeCofinality
import HigherToposTheory.Chapter7.PullbackSquareFibres
import HigherToposTheory.Chapter7.RelativeLocalFillers
import HigherToposTheory.Chapter7.SheafLimits
import HigherToposTheory.Chapter7.SheafSectionsMapClasses
import HigherToposTheory.Chapter7.SkyscraperSheaves
import HigherToposTheory.Chapter7.StrictSheafGlobalSections
import HigherToposTheory.Chapter7.StrictSheafPresentations
import HigherToposTheory.Chapter7.StrictSheafPullbacks
import LeanFormalizations.Quasicategories.CofinalComposition
import LeanFormalizations.Quasicategories.Cofinality
import LeanFormalizations.Quasicategories.ConeApexLeftAnodyne
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.KanPullbackCospans
import LeanFormalizations.Quasicategories.PrescribedEquivalenceExtension
import LeanFormalizations.Quasicategories.SimplicialCardinalPresentability
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Bases
import Mathlib.Topology.Compactness.Compact

/-!
# Hypercomplete sheaves on coherent spaces and failure of Deligne's theorem

Formalization of **HTT Counterexample 6.5.4.5** and **HTT Remark 6.5.4.7** (April 9, 2017,
[PDF pp. 702–703](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=702),
printed pp. 684–685).
-/

public section

open CategoryTheory Limits Opposite SSet TopologicalSpace
open scoped Simplicial Topology

universe u v w

namespace HigherToposTheory.HypercompleteCoherentCounterexample

/-! ### Section 1: The three-point space `S` and coherent product space `X = ℕ → S` -/

/-- The three-point space `S = {x, y, z}` of HTT Counterexample 6.5.4.5. -/
inductive ThreePt : Type where
  | x
  | y
  | z
deriving DecidableEq

/-- The finite poset `OctaPoset n = Fin (n + 1) × Bool` whose nerve is the simplicial `n`-sphere
(the `(n + 1)`-fold join of `S⁰`). -/
structure OctaPoset (n : ℕ) : Type where
  coord : Fin (n + 1)
  side : Bool
deriving DecidableEq

private theorem OctaPoset.ext {n : ℕ} {a b : OctaPoset n}
    (hc : a.coord = b.coord) (hs : a.side = b.side) : a = b := by
  cases a; cases b; cases hc; cases hs; rfl

noncomputable section

namespace ThreePt

instance : Fintype ThreePt where
  elems := {x, y, z}
  complete p := by cases p <;> simp

/-- The specialization order on `ThreePt`: `x ≤ y` and `x ≤ z`, with `y` and `z` incomparable. -/
@[expose]
def le (a b : ThreePt) : Prop :=
  a = x ∨ a = b

instance : PartialOrder ThreePt where
  le := ThreePt.le
  le_refl a := Or.inr rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | rfl
    · exact Or.inl rfl
    · exact hbc
  le_antisymm a b hab hba := by
    rcases hab with rfl | rfl
    · rcases hba with rfl | rfl <;> rfl
    · rfl

/-- The open subset `S⁺ = {x, y} ⊆ S`. -/
@[expose] def plusSet : Set ThreePt := {x, y}

/-- The open subset `S⁻ = {x, z} ⊆ S`. -/
@[expose] def minusSet : Set ThreePt := {x, z}

/-- The topology on `ThreePt` whose open sets are the lower sets (equivalently, generated by
`S⁺ = {x, y}` and `S⁻ = {x, z}`). -/
instance instTopologicalSpace : TopologicalSpace ThreePt where
  IsOpen U := ∀ a b : ThreePt, a ≤ b → b ∈ U → a ∈ U
  isOpen_univ _ _ _ _ := trivial
  isOpen_inter U V hU hV a b hab h := ⟨hU a b hab h.1, hV a b hab h.2⟩
  isOpen_sUnion S hS a b hab h := by
    rcases Set.mem_sUnion.mp h with ⟨U, hUS, hbU⟩
    exact Set.mem_sUnion.mpr ⟨U, hUS, hS U hUS a b hab hbU⟩

theorem isOpen_iff_x_mem {U : Set ThreePt} :
    IsOpen U ↔ (U.Nonempty → ThreePt.x ∈ U) := by
  constructor
  · intro hU ⟨b, hb⟩
    exact hU x b (Or.inl rfl) hb
  · intro h a b hab hb
    rcases hab with rfl | rfl
    · exact h ⟨b, hb⟩
    · exact hb

theorem isOpen_plusSet : IsOpen plusSet :=
  isOpen_iff_x_mem.mpr fun _ ↦ Or.inl rfl

theorem isOpen_minusSet : IsOpen minusSet :=
  isOpen_iff_x_mem.mpr fun _ ↦ Or.inl rfl

/-- The topology on `ThreePt` coincides with the topology generated by `{S⁺, S⁻}`. -/
theorem topologicalSpace_eq_generateFrom :
    instTopologicalSpace = TopologicalSpace.generateFrom {plusSet, minusSet} := by
  apply le_antisymm
  · refine TopologicalSpace.le_generateFrom_iff_subset_isOpen.mpr fun U hU ↦ ?_
    rcases hU with rfl | rfl
    · exact isOpen_plusSet
    · exact isOpen_minusSet
  · intro U hU
    rw [isOpen_iff_x_mem] at hU
    by_cases hne : U.Nonempty
    · have hx : x ∈ U := hU hne
      by_cases hy : y ∈ U <;> by_cases hz : z ∈ U
      · have hEq : U = Set.univ := by
          ext p; cases p <;> simp [hx, hy, hz]
        rw [hEq]; exact TopologicalSpace.GenerateOpen.univ
      · have hEq : U = plusSet := by
          ext p; cases p <;> simp [plusSet, hx, hy, hz]
        rw [hEq]; exact TopologicalSpace.GenerateOpen.basic _ (Or.inl rfl)
      · have hEq : U = minusSet := by
          ext p; cases p <;> simp [minusSet, hx, hy, hz]
        rw [hEq]; exact TopologicalSpace.GenerateOpen.basic _ (Or.inr rfl)
      · have hEq : U = plusSet ∩ minusSet := by
          ext p; cases p <;> simp [plusSet, minusSet, hx, hy, hz]
        rw [hEq]
        exact TopologicalSpace.GenerateOpen.inter _ _
          (TopologicalSpace.GenerateOpen.basic _ (Or.inl rfl))
          (TopologicalSpace.GenerateOpen.basic _ (Or.inr rfl))
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      exact @isOpen_empty _ (TopologicalSpace.generateFrom _)

end ThreePt

/-- The infinite product space `X = ℕ → ThreePt` of HTT Counterexample 6.5.4.5. -/
abbrev CoherentSpace : Type := ℕ → ThreePt

/-- Basic open cylinder sets in `CoherentSpace = ℕ → ThreePt`. -/
@[expose] def basicCylinder (I : Finset ℕ) (V : ℕ → Set ThreePt) : Set CoherentSpace :=
  Set.pi (I : Set ℕ) V

theorem isOpen_basicCylinder {I : Finset ℕ} {V : ℕ → Set ThreePt} (hV : ∀ i ∈ I, IsOpen (V i)) :
    IsOpen (basicCylinder I V) :=
  isOpen_set_pi I.finite_toSet hV

theorem isCompact_basicCylinder (I : Finset ℕ) (V : ℕ → Set ThreePt) :
    IsCompact (basicCylinder I V) := by
  classical
  have hEq : basicCylinder I V =
      Set.univ.pi (fun i ↦ if i ∈ I then V i else Set.univ) := by
    ext f
    simp [basicCylinder, Set.mem_pi]
  rw [hEq]
  exact isCompact_univ_pi fun i ↦ (Set.toFinite _).isCompact

/-- The collection of basic open cylinder sets in `CoherentSpace`. -/
private def cylinderBasis : Set (Set CoherentSpace) :=
  {U | ∃ (I : Finset ℕ) (V : ℕ → Set ThreePt), (∀ i ∈ I, IsOpen (V i)) ∧ U = basicCylinder I V}

private theorem isTopologicalBasis_cylinderBasis :
    IsTopologicalBasis cylinderBasis := by
  classical
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨I, V, hV, rfl⟩
    exact isOpen_basicCylinder hV
  · intro f U hfU hU
    rw [isOpen_pi_iff] at hU
    obtain ⟨I, V, hV, hsub⟩ := hU f hfU
    exact ⟨basicCylinder I V, ⟨I, V, fun i hi ↦ (hV i hi).1, rfl⟩,
      fun i hi ↦ (hV i hi).2, hsub⟩

private theorem isCompact_of_mem_cylinderBasis {U : Set CoherentSpace} (hU : U ∈ cylinderBasis) :
    IsCompact U := by
  rcases hU with ⟨I, V, _, rfl⟩
  exact isCompact_basicCylinder I V

private theorem inter_mem_cylinderBasis {U₁ U₂ : Set CoherentSpace}
    (h₁ : U₁ ∈ cylinderBasis) (h₂ : U₂ ∈ cylinderBasis) :
    U₁ ∩ U₂ ∈ cylinderBasis := by
  classical
  rcases h₁ with ⟨I₁, V₁, hV₁, rfl⟩
  rcases h₂ with ⟨I₂, V₂, hV₂, rfl⟩
  refine ⟨I₁ ∪ I₂, fun i ↦ (if i ∈ I₁ then V₁ i else Set.univ) ∩
      (if i ∈ I₂ then V₂ i else Set.univ), ?_, ?_⟩
  · intro i _
    refine IsOpen.inter ?_ ?_
    · split_ifs with h
      · exact hV₁ i h
      · exact isOpen_univ
    · split_ifs with h
      · exact hV₂ i h
      · exact isOpen_univ
  · ext f
    simp only [Set.mem_inter_iff, basicCylinder, Set.mem_pi, Finset.mem_coe, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩ i _
      constructor
      · split_ifs with hi1
        · exact h1 i hi1
        · trivial
      · split_ifs with hi2
        · exact h2 i hi2
        · trivial
    · intro h
      refine ⟨fun i hi1 ↦ ?_, fun i hi2 ↦ ?_⟩
      · have := (h i (Or.inl hi1)).1
        simpa [hi1] using this
      · have := (h i (Or.inr hi2)).2
        simpa [hi2] using this

/-- Every compact open subset of `CoherentSpace` is a finite union of basic open cylinders. -/
private theorem exists_finset_cylinderBasis_of_isCompact_isOpen {U : Set CoherentSpace}
    (hUo : IsOpen U) (hUc : IsCompact U) :
    ∃ s : Finset (Set CoherentSpace), (∀ B ∈ s, B ∈ cylinderBasis) ∧ U = ⋃ B ∈ s, B := by
  classical
  have hcov : ∀ f ∈ U, ∃ B ∈ cylinderBasis, f ∈ B ∧ B ⊆ U := fun f hf ↦
    isTopologicalBasis_cylinderBasis.exists_subset_of_mem_open hf hUo
  choose B hB_mem hfB hB_sub using hcov
  let ι := {f // f ∈ U}
  have hopen : ∀ x : ι, IsOpen (B x.1 x.2) := fun x ↦
    isTopologicalBasis_cylinderBasis.isOpen (hB_mem x.1 x.2)
  have hsubU : U ⊆ ⋃ x : ι, B x.1 x.2 := fun f hf ↦
    Set.mem_iUnion.mpr ⟨⟨f, hf⟩, hfB f hf⟩
  obtain ⟨t, ht⟩ := hUc.elim_finite_subcover (fun x : ι ↦ B x.1 x.2) hopen hsubU
  refine ⟨t.image (fun x ↦ B x.1 x.2), ?_, ?_⟩
  · intro C hC
    rcases Finset.mem_image.mp hC with ⟨x, _, rfl⟩
    exact hB_mem x.1 x.2
  · apply Set.Subset.antisymm
    · intro f hf
      rcases Set.mem_iUnion₂.mp (ht hf) with ⟨x, hx, hfx⟩
      exact Set.mem_iUnion₂.mpr ⟨B x.1 x.2, Finset.mem_image_of_mem _ hx, hfx⟩
    · intro f hf
      rcases Set.mem_iUnion₂.mp hf with ⟨C, hC, hfC⟩
      rcases Finset.mem_image.mp hC with ⟨x, _, rfl⟩
      exact hB_sub x.1 x.2 hfC

/-- `CoherentSpace = ℕ → ThreePt` is compact (by Tychonoff's theorem). -/
theorem compactSpace_coherentSpace : CompactSpace CoherentSpace :=
  inferInstance

/-- `CoherentSpace = ℕ → ThreePt` is quasi-separated (intersections of compact opens are
compact). -/
theorem quasiSeparatedSpace_coherentSpace : QuasiSeparatedSpace CoherentSpace where
  inter_isCompact U V hUo hUc hVo hVc := by
    classical
    obtain ⟨s₁, hs₁, rfl⟩ := exists_finset_cylinderBasis_of_isCompact_isOpen hUo hUc
    obtain ⟨s₂, hs₂, rfl⟩ := exists_finset_cylinderBasis_of_isCompact_isOpen hVo hVc
    have hEq : (⋃ A ∈ s₁, A) ∩ (⋃ B ∈ s₂, B) = ⋃ p ∈ s₁ ×ˢ s₂, p.1 ∩ p.2 := by
      ext f
      simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop, Finset.mem_product]
      constructor
      · rintro ⟨⟨A, hA, hfA⟩, ⟨B, hB, hfB⟩⟩
        exact ⟨(A, B), ⟨hA, hB⟩, hfA, hfB⟩
      · rintro ⟨⟨A, B⟩, ⟨hA, hB⟩, hfA, hfB⟩
        exact ⟨⟨A, hA, hfA⟩, ⟨B, hB, hfB⟩⟩
    rw [hEq]
    exact s₁.product s₂ |>.isCompact_biUnion fun p hp ↦
      isCompact_of_mem_cylinderBasis
        (inter_mem_cylinderBasis (hs₁ p.1 (Finset.mem_product.mp hp).1)
          (hs₂ p.2 (Finset.mem_product.mp hp).2))

/-- `CoherentSpace = ℕ → ThreePt` is prespectral (compact opens form a topological basis). -/
theorem prespectralSpace_coherentSpace : PrespectralSpace CoherentSpace where
  isTopologicalBasis := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro U ⟨hUo, _⟩
      exact hUo
    · intro f U hfU hUo
      obtain ⟨B, hB, hfB, hBU⟩ :=
        isTopologicalBasis_cylinderBasis.exists_subset_of_mem_open hfU hUo
      exact ⟨B, ⟨isTopologicalBasis_cylinderBasis.isOpen hB, isCompact_of_mem_cylinderBasis hB⟩,
        hfB, hBU⟩

/-- The finite quotient space `StagePoset n = Fin (n + 1) → ThreePt`. -/
abbrev StagePoset (n : ℕ) : Type := Fin (n + 1) → ThreePt

/-- In `StagePoset n`, the product topology coincides with the Alexandrov lower-set topology. -/
theorem isOpen_stagePoset_iff {n : ℕ} {W : Set (StagePoset n)} :
    IsOpen W ↔ ∀ p q : StagePoset n, p ≤ q → q ∈ W → p ∈ W := by
  constructor
  · intro hW p q hpq hqW
    rw [isOpen_pi_iff] at hW
    obtain ⟨I, V, hV, hsub⟩ := hW q hqW
    refine hsub fun i hi ↦ ?_
    exact (hV i hi).1 (p i) (q i) (hpq i) (hV i hi).2
  · intro hlower
    rw [isOpen_pi_iff]
    intro p hpW
    refine ⟨Finset.univ, fun i ↦ Set.Iic (p i), ?_, ?_⟩
    · intro i _
      refine ⟨?_, Set.self_mem_Iic⟩
      intro a b hab hb
      exact le_trans hab hb
    · intro q hq
      exact hlower q p (fun i ↦ hq i (Finset.mem_univ i)) hpW

/-- The principal open subset `U_p = {q ≤ p}` of `StagePoset n`. -/
@[expose] def principalOpen {n : ℕ} (p : StagePoset n) : Opens (StagePoset n) :=
  ⟨{q | q ≤ p}, isOpen_stagePoset_iff.mpr fun _ _ h₁ h₂ ↦ le_trans h₁ h₂⟩

/-- Projection `CoherentSpace → StagePoset n` onto the first `n + 1` coordinates. -/
@[expose] def stageProj (n : ℕ) : C(CoherentSpace, StagePoset n) :=
  ⟨fun f i ↦ f i.1, continuous_pi fun i ↦ continuous_apply i.1⟩

/-- Continuous section `StagePoset n → CoherentSpace` padding remaining coordinates by `ThreePt.x`. -/
@[expose] def stageSect (n : ℕ) : C(StagePoset n, CoherentSpace) where
  toFun p k := if h : k < n + 1 then p ⟨k, h⟩ else ThreePt.x
  continuous_toFun := continuous_pi fun k ↦ by
    by_cases h : k < n + 1
    · have : (fun p : StagePoset n ↦ if hk : k < n + 1 then p ⟨k, hk⟩ else ThreePt.x) =
          fun p ↦ p ⟨k, h⟩ := funext fun p ↦ by simp [h]
      rw [this]
      exact continuous_apply (⟨k, h⟩ : Fin (n + 1))
    · have : (fun p : StagePoset n ↦ if hk : k < n + 1 then p ⟨k, hk⟩ else ThreePt.x) =
          fun _ ↦ ThreePt.x := funext fun p ↦ by simp [h]
      rw [this]
      exact continuous_const

theorem stageProj_comp_stageSect (n : ℕ) (p : StagePoset n) :
    stageProj n (stageSect n p) = p := by
  ext i
  change (if h : i.1 < n + 1 then p ⟨i.1, h⟩ else ThreePt.x) = p i
  simp [i.2]

/-- If `f ∈ U` for an open set `U ⊆ CoherentSpace`, then replacing all coordinates `≥ n + 1` by
`ThreePt.x` keeps the point in `U`. -/
theorem stageSect_stageProj_mem {n : ℕ} {U : Opens CoherentSpace} {f : CoherentSpace}
    (hf : f ∈ U) : stageSect n (stageProj n f) ∈ U := by
  have hU := U.isOpen
  rw [isOpen_pi_iff] at hU
  obtain ⟨I, V, hV, hsub⟩ := hU f hf
  refine hsub fun k hk ↦ ?_
  change (if h : k < n + 1 then f k else ThreePt.x) ∈ V k
  split_ifs
  · exact (hV k hk).2
  · exact ThreePt.isOpen_iff_x_mem.mp (hV k hk).1 ⟨f k, (hV k hk).2⟩

/-- The miracle adjunction on opens: `stageSect n ⁻¹' U ≤ W ↔ U ≤ stageProj n ⁻¹' W`. -/
theorem stageSect_preimage_le_iff {n : ℕ} (U : Opens CoherentSpace) (W : Opens (StagePoset n)) :
    Opens.comap (stageSect n) U ≤ W ↔ U ≤ Opens.comap (stageProj n) W := by
  constructor
  · intro h f hfU
    exact h (stageSect_stageProj_mem hfU)
  · intro h p hp
    have := h hp
    rwa [Opens.mem_comap, stageProj_comp_stageSect] at this

/-- Dropping the last coordinate `StagePoset (n + 1) → StagePoset n`. -/
@[expose] def stageDrop (n : ℕ) : C(StagePoset (n + 1), StagePoset n) :=
  ⟨fun p i ↦ p i.castSucc, continuous_pi fun i ↦ continuous_apply i.castSucc⟩

/-- Padding with `ThreePt.x` in the last coordinate `StagePoset n → StagePoset (n + 1)`. -/
@[expose] def stagePad (n : ℕ) : C(StagePoset n, StagePoset (n + 1)) :=
  ⟨fun p i ↦ Fin.lastCases ThreePt.x p i,
    continuous_pi fun i ↦ by
      refine Fin.lastCases ?_ ?_ i
      · simp only [Fin.lastCases_last]
        exact continuous_const
      · intro j
        simp only [Fin.lastCases_castSucc]
        exact continuous_apply j⟩

theorem stageDrop_comp_stagePad (n : ℕ) (p : StagePoset n) :
    stageDrop n (stagePad n p) = p := by
  ext i
  simp [stageDrop, stagePad]

theorem stagePad_comp_stageDrop_le (n : ℕ) (q : StagePoset (n + 1)) :
    stagePad n (stageDrop n q) ≤ q := by
  intro i
  refine Fin.lastCases ?_ ?_ i
  · exact Or.inl (by simp [stagePad])
  · intro j; exact Or.inr (by simp [stagePad, stageDrop])

theorem stageSect_succ_comp_stagePad (n : ℕ) (p : StagePoset n) :
    stageSect (n + 1) (stagePad n p) = stageSect n p := by
  ext k
  change (if h : k < n + 1 + 1 then Fin.lastCases ThreePt.x p ⟨k, h⟩ else ThreePt.x) =
    (if h : k < n + 1 then p ⟨k, h⟩ else ThreePt.x)
  split_ifs with h1 h2
  · have hEq : (⟨k, h1⟩ : Fin (n + 2)) = (⟨k, h2⟩ : Fin (n + 1)).castSucc := rfl
    rw [hEq, Fin.lastCases_castSucc]
  · have hkeq : k = n + 1 := by omega
    subst hkeq
    have hEq : (⟨n + 1, h1⟩ : Fin (n + 2)) = Fin.last (n + 1) := rfl
    rw [hEq, Fin.lastCases_last]
  · omega
  · rfl

/-! ### Section 2: Octahedral spheres and affine `ℤ/2`-simplicial sets -/

instance (n : ℕ) : PartialOrder (OctaPoset n) where
  le a b := a.coord < b.coord ∨ (a.coord = b.coord ∧ a.side = b.side)
  lt a b := a.coord < b.coord
  le_refl a := Or.inr ⟨rfl, rfl⟩
  le_trans a b c hab hbc := by
    rcases hab with h1 | ⟨h1, h2⟩
    · rcases hbc with h3 | ⟨h3, _⟩
      · exact Or.inl (lt_trans h1 h3)
      · exact Or.inl (h3 ▸ h1)
    · rcases hbc with h3 | ⟨h3, h4⟩
      · exact Or.inl (h1.symm ▸ h3)
      · exact Or.inr ⟨h1.trans h3, h2.trans h4⟩
  le_antisymm a b hab hba := by
    cases a; cases b
    rcases hab with h1 | ⟨h1, h2⟩
    · rcases hba with h3 | ⟨h3, _⟩
      · exact (lt_asymm h1 h3).elim
      · exact (ne_of_lt h1 h3.symm).elim
    · simp only at h1 h2; subst h1; subst h2; rfl
  lt_iff_le_not_ge a b := by
    constructor
    · intro h
      refine ⟨Or.inl h, ?_⟩
      rintro (h1 | ⟨h1, _⟩)
      · exact lt_asymm h h1
      · exact ne_of_lt h h1.symm
    · rintro ⟨h1 | ⟨h1, h2⟩, hnot⟩
      · exact h1
      · exact (hnot (Or.inr ⟨h1.symm, h2.symm⟩)).elim

/-- The subposet of `OctaPoset n` assigned to a point `p ∈ StagePoset n`. At `(x, ..., x)` this is
all of `OctaPoset n`; at any other `p`, it is a cone with a greatest element. -/
@[expose] def octaSubset (n : ℕ) (p : StagePoset n) : Set (OctaPoset n) :=
  {v | (∀ j : Fin (n + 1), j < v.coord → p j = ThreePt.x) ∧
    (p v.coord = ThreePt.x ∨
      (v.side = true ∧ p v.coord = ThreePt.y) ∨
      (v.side = false ∧ p v.coord = ThreePt.z))}

theorem octaSubset_mono {n : ℕ} {p q : StagePoset n} (hpq : p ≤ q) :
    octaSubset n q ⊆ octaSubset n p := by
  intro v ⟨hprev, hcurr⟩
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · rcases hpq j with h | h
    · exact h
    · exact h.trans (hprev j hj)
  · rcases hpq v.coord with h | h
    · exact Or.inl h
    · rwa [h]

theorem octaSubset_allX (n : ℕ) :
    octaSubset n (fun _ ↦ ThreePt.x) = Set.univ := by
  ext v
  simp [octaSubset]

/-- Equatorial inclusion `OctaPoset n ↪ OctaPoset (n + 1)`. -/
@[expose] def octaCastSucc (n : ℕ) : OctaPoset n →o OctaPoset (n + 1) where
  toFun v := ⟨v.coord.castSucc, v.side⟩
  monotone' a b hab := by
    rcases hab with h | ⟨h1, h2⟩
    · exact Or.inl (Fin.castSucc_lt_castSucc_iff.mpr h)
    · exact Or.inr ⟨congrArg Fin.castSucc h1, h2⟩

theorem octaCastSucc_mem_octaSubset {n : ℕ} (q : StagePoset (n + 1)) {v : OctaPoset n}
    (hv : v ∈ octaSubset n (stageDrop n q)) :
    octaCastSucc n v ∈ octaSubset (n + 1) q := by
  refine ⟨fun j hj ↦ ?_, hv.2⟩
  have hlt : j.1 < n + 1 := lt_trans hj v.coord.2
  have hjeq : j = (⟨j.1, hlt⟩ : Fin (n + 1)).castSucc := rfl
  rw [hjeq]
  exact hv.1 ⟨j.1, hlt⟩ hj

/-- If `p ≠ (x, ..., x)`, then `octaSubset n p` has a greatest element. -/
theorem exists_greatest_octaSubset {n : ℕ} {p : StagePoset n} (hp : p ≠ fun _ ↦ ThreePt.x) :
    ∃ top ∈ octaSubset n p, ∀ v ∈ octaSubset n p, v ≤ top := by
  classical
  have hex : ∃ k : ℕ, ∃ hk : k < n + 1, p ⟨k, hk⟩ ≠ ThreePt.x := by
    by_contra h
    push Not at h
    exact hp (funext fun i ↦ h i.1 i.2)
  let k := Nat.find hex
  obtain ⟨hk, hpk⟩ := Nat.find_spec hex
  have hmin : ∀ j : Fin (n + 1), j < ⟨k, hk⟩ → p j = ThreePt.x := by
    intro j hj
    by_contra hne
    exact Nat.find_min hex hj ⟨j.2, hne⟩
  have hcases : p ⟨k, hk⟩ = ThreePt.y ∨ p ⟨k, hk⟩ = ThreePt.z := by
    cases h : p ⟨k, hk⟩
    · exact (hpk h).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hcases with hy | hz
  · refine ⟨⟨⟨k, hk⟩, true⟩, ⟨hmin, Or.inr (Or.inl ⟨rfl, hy⟩)⟩, ?_⟩
    intro v ⟨hvprev, hvcurr⟩
    by_cases hlt : v.coord < ⟨k, hk⟩
    · exact Or.inl hlt
    · have hle : ⟨k, hk⟩ ≤ v.coord := not_lt.mp hlt
      rcases eq_or_lt_of_le hle with heq | hgt
      · refine Or.inr ⟨heq.symm, ?_⟩
        rw [← heq, hy] at hvcurr
        rcases hvcurr with h | ⟨hs, _⟩ | ⟨_, h⟩
        · exact (ThreePt.noConfusion h)
        · exact hs
        · exact (ThreePt.noConfusion h)
      · exact (hpk (hvprev ⟨k, hk⟩ hgt)).elim
  · refine ⟨⟨⟨k, hk⟩, false⟩, ⟨hmin, Or.inr (Or.inr ⟨rfl, hz⟩)⟩, ?_⟩
    intro v ⟨hvprev, hvcurr⟩
    by_cases hlt : v.coord < ⟨k, hk⟩
    · exact Or.inl hlt
    · have hle : ⟨k, hk⟩ ≤ v.coord := not_lt.mp hlt
      rcases eq_or_lt_of_le hle with heq | hgt
      · refine Or.inr ⟨heq.symm, ?_⟩
        rw [← heq, hz] at hvcurr
        rcases hvcurr with h | ⟨_, h⟩ | ⟨hs, _⟩
        · exact (ThreePt.noConfusion h)
        · exact (ThreePt.noConfusion h)
        · exact hs
      · exact (hpk (hvprev ⟨k, hk⟩ hgt)).elim

/-- Concrete simplicial set (nerve) of a subset `S ⊆ OctaPoset n`, lifted to universe `u`. -/
@[expose] def octaNerve (n : ℕ) (S : Set (OctaPoset n)) : SSet.{u} where
  obj d := ULift.{u} {f : Fin (d.unop.len + 1) →o OctaPoset n // ∀ i, f i ∈ S}
  map φ := TypeCat.ofHom fun x ↦
    ULift.up ⟨x.down.1.comp φ.unop.toOrderHom, fun i ↦ x.down.2 (φ.unop.toOrderHom i)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Inclusion of `octaNerve` induced by subset inclusion. -/
@[expose] def octaNerveIncl {n : ℕ} {S T : Set (OctaPoset n)} (hST : S ⊆ T) :
    octaNerve.{u} n S ⟶ octaNerve.{u} n T where
  app _ := TypeCat.ofHom fun x ↦ ULift.up ⟨x.down.1, fun i ↦ hST (x.down.2 i)⟩
  naturality _ _ _ := rfl

/-- Equatorial inclusion `octaNerve n S ⟶ octaNerve (n + 1) T`. -/
@[expose] def octaNerveCastSucc {n : ℕ} {S : Set (OctaPoset n)} {T : Set (OctaPoset (n + 1))}
    (h : ∀ v ∈ S, octaCastSucc n v ∈ T) :
    octaNerve.{u} n S ⟶ octaNerve.{u} (n + 1) T where
  app _ := TypeCat.ofHom fun x ↦ ULift.up ⟨(octaCastSucc n).comp x.down.1, fun i ↦ h _ (x.down.2 i)⟩
  naturality _ _ _ := rfl

/-! #### Free, reduced, and affine `ℤ/2`-simplicial sets and Moore's Kan fibration theorem -/

/-- Augmentation homomorphism `(α →₀ ZMod 2) →+ ZMod 2` summing all coefficients. -/
@[expose] def finsuppAug {α : Type u} : (α →₀ ZMod 2) →+ ZMod 2 where
  toFun v := v.sum fun _ c ↦ c
  map_zero' := Finsupp.sum_zero_index
  map_add' _ _ := Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

@[simp] theorem finsuppAug_single {α : Type u} (a : α) (c : ZMod 2) :
    finsuppAug (Finsupp.single a c) = c := by
  simp [finsuppAug, Finsupp.sum_single_index]

@[simp] theorem finsuppAug_mapDomain {α β : Type u} (f : α → β) (v : α →₀ ZMod 2) :
    finsuppAug (Finsupp.mapDomain f v) = finsuppAug v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [Finsupp.mapDomain_add, map_add, map_add, hx, hy]
  | single a c => simp [Finsupp.mapDomain_single]

/-- Free simplicial `ℤ/2`-vector space on a simplicial set `K`. -/
@[expose] def freeF2 (K : SSet.{u}) : SSet.{u} where
  obj d := K.obj d →₀ ZMod 2
  map φ := TypeCat.ofHom fun v ↦ Finsupp.mapDomain (K.map φ) v
  map_id d := ConcreteCategory.hom_ext _ _ fun v ↦ by
    change Finsupp.mapDomain (K.map (𝟙 d)) v = v
    rw [K.map_id]
    exact Finsupp.mapDomain_id
  map_comp φ ψ := ConcreteCategory.hom_ext _ _ fun v ↦ by
    change Finsupp.mapDomain (K.map (φ ≫ ψ)) v =
      Finsupp.mapDomain (K.map ψ) (Finsupp.mapDomain (K.map φ) v)
    have hcomp : (K.map (φ ≫ ψ) : _ → _) = (K.map ψ : _ → _) ∘ (K.map φ : _ → _) :=
      funext fun x ↦ ConcreteCategory.congr_hom (K.map_comp φ ψ) x
    rw [hcomp, Finsupp.mapDomain_comp]

/-- Functoriality of `freeF2`. -/
@[expose] def freeF2Map {K L : SSet.{u}} (f : K ⟶ L) : freeF2 K ⟶ freeF2 L where
  app d := TypeCat.ofHom fun v ↦ Finsupp.mapDomain (f.app d) v
  naturality d₁ d₂ φ := ConcreteCategory.hom_ext _ _ fun v ↦ by
    change Finsupp.mapDomain (f.app d₂) (Finsupp.mapDomain (K.map φ) v) =
      Finsupp.mapDomain (L.map φ) (Finsupp.mapDomain (f.app d₁) v)
    have h1 : Finsupp.mapDomain (f.app d₂) (Finsupp.mapDomain (K.map φ) v) =
        Finsupp.mapDomain ((f.app d₂ : _ → _) ∘ (K.map φ : _ → _)) v :=
      (Finsupp.mapDomain_comp (f := K.map φ) (g := f.app d₂)).symm
    have h2 : Finsupp.mapDomain (L.map φ) (Finsupp.mapDomain (f.app d₁) v) =
        Finsupp.mapDomain ((L.map φ : _ → _) ∘ (f.app d₁ : _ → _)) v :=
      (Finsupp.mapDomain_comp (f := f.app d₁) (g := L.map φ)).symm
    rw [h1, h2]
    congr 1
    funext x
    exact ConcreteCategory.congr_hom (f.naturality φ) x

/-- Reduced simplicial `ℤ/2`-vector space `ker(aug : freeF2 K → ℤ/2)`. -/
@[expose] def reducedF2 (K : SSet.{u}) : SSet.{u} where
  obj d := {v : K.obj d →₀ ZMod 2 // finsuppAug v = 0}
  map φ := TypeCat.ofHom fun v ↦ ⟨Finsupp.mapDomain (K.map φ) v.1, by rw [finsuppAug_mapDomain, v.2]⟩
  map_id d := ConcreteCategory.hom_ext _ _ fun v ↦ Subtype.ext <| by
    change Finsupp.mapDomain (K.map (𝟙 d)) v.1 = v.1
    rw [K.map_id]
    exact Finsupp.mapDomain_id
  map_comp φ ψ := ConcreteCategory.hom_ext _ _ fun v ↦ Subtype.ext <| by
    change Finsupp.mapDomain (K.map (φ ≫ ψ)) v.1 =
      Finsupp.mapDomain (K.map ψ) (Finsupp.mapDomain (K.map φ) v.1)
    have hcomp : (K.map (φ ≫ ψ) : _ → _) = (K.map ψ : _ → _) ∘ (K.map φ : _ → _) :=
      funext fun x ↦ ConcreteCategory.congr_hom (K.map_comp φ ψ) x
    rw [hcomp, Finsupp.mapDomain_comp]

/-- Affine `ℤ/2`-simplicial set `{v ∈ freeF2 K | aug v = 1}`. -/
@[expose] def affineF2 (K : SSet.{u}) : SSet.{u} where
  obj d := {v : K.obj d →₀ ZMod 2 // finsuppAug v = 1}
  map φ := TypeCat.ofHom fun v ↦ ⟨Finsupp.mapDomain (K.map φ) v.1, by rw [finsuppAug_mapDomain, v.2]⟩
  map_id d := ConcreteCategory.hom_ext _ _ fun v ↦ Subtype.ext <| by
    change Finsupp.mapDomain (K.map (𝟙 d)) v.1 = v.1
    rw [K.map_id]
    exact Finsupp.mapDomain_id
  map_comp φ ψ := ConcreteCategory.hom_ext _ _ fun v ↦ Subtype.ext <| by
    change Finsupp.mapDomain (K.map (φ ≫ ψ)) v.1 =
      Finsupp.mapDomain (K.map ψ) (Finsupp.mapDomain (K.map φ) v.1)
    have hcomp : (K.map (φ ≫ ψ) : _ → _) = (K.map ψ : _ → _) ∘ (K.map φ : _ → _) :=
      funext fun x ↦ ConcreteCategory.congr_hom (K.map_comp φ ψ) x
    rw [hcomp, Finsupp.mapDomain_comp]

/-- Functoriality of `affineF2`. -/
@[expose] def affineF2Map {K L : SSet.{u}} (f : K ⟶ L) : affineF2 K ⟶ affineF2 L where
  app d := TypeCat.ofHom fun v ↦ ⟨Finsupp.mapDomain (f.app d) v.1, by rw [finsuppAug_mapDomain, v.2]⟩
  naturality d₁ d₂ φ := ConcreteCategory.hom_ext _ _ fun v ↦ Subtype.ext <| by
    change Finsupp.mapDomain (f.app d₂) (Finsupp.mapDomain (K.map φ) v.1) =
      Finsupp.mapDomain (L.map φ) (Finsupp.mapDomain (f.app d₁) v.1)
    have h1 : Finsupp.mapDomain (f.app d₂) (Finsupp.mapDomain (K.map φ) v.1) =
        Finsupp.mapDomain ((f.app d₂ : _ → _) ∘ (K.map φ : _ → _)) v.1 :=
      (Finsupp.mapDomain_comp (f := K.map φ) (g := f.app d₂)).symm
    have h2 : Finsupp.mapDomain (L.map φ) (Finsupp.mapDomain (f.app d₁) v.1) =
        Finsupp.mapDomain ((L.map φ : _ → _) ∘ (f.app d₁ : _ → _)) v.1 :=
      (Finsupp.mapDomain_comp (f := f.app d₁) (g := L.map φ)).symm
    rw [h1, h2]
    congr 1
    funext x
    exact ConcreteCategory.congr_hom (f.naturality φ) x

theorem affineF2Map_id (K : SSet.{u}) : affineF2Map (𝟙 K) = 𝟙 (affineF2 K) :=
  NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext Finsupp.mapDomain_id)

theorem affineF2Map_comp {K L M : SSet.{u}} (f : K ⟶ L) (g : L ⟶ M) :
    affineF2Map (f ≫ g) = affineF2Map f ≫ affineF2Map g :=
  NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun v ↦ Subtype.ext <| by
    change Finsupp.mapDomain ((g.app d : _ → _) ∘ (f.app d : _ → _)) v.1 =
      Finsupp.mapDomain (g.app d) (Finsupp.mapDomain (f.app d) v.1)
    exact Finsupp.mapDomain_comp)

/-- Canonical unit `K ⟶ affineF2 K` sending a simplex `x` to `1 · x`. -/
@[expose] def affineF2Unit (K : SSet.{u}) : K ⟶ affineF2 K where
  app _ := TypeCat.ofHom fun x ↦ ⟨Finsupp.single x 1, finsuppAug_single x 1⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext Finsupp.mapDomain_single.symm

private theorem yonedaEquiv_δ_comp {A : SSet.{u}} {n : ℕ} (j : Fin (n + 2))
    (g : (Δ[n + 1] : SSet.{u}) ⟶ A) :
    SSet.yonedaEquiv (stdSimplex.δ j ≫ g) = A.δ j (SSet.yonedaEquiv g) := by
  have hnat := ConcreteCategory.congr_hom (g.naturality (SimplexCategory.δ j).op)
    (SSet.yonedaEquiv (𝟙 (Δ[n + 1] : SSet.{u})))
  exact hnat

/-- Moore's theorem for simplicial abelian groups: every horn `Λ[n + 1, k] ⟶ A` in a simplicial
abelian group admits a filler `Δ[n + 1] ⟶ A`. -/
private theorem moore_horn_filler {A : SSet.{u}}
    (grp : ∀ d : SimplexCategoryᵒᵖ, AddCommGroup (A.obj d))
    (hmap_add : ∀ {d₁ d₂} (φ : d₁ ⟶ d₂) (x y : A.obj d₁),
      @HAdd.hAdd _ _ _ (@instHAdd _ (grp d₂).toAdd) (A.map φ x) (A.map φ y) =
        A.map φ (@HAdd.hAdd _ _ _ (@instHAdd _ (grp d₁).toAdd) x y))
    (hmap_neg : ∀ {d₁ d₂} (φ : d₁ ⟶ d₂) (x : A.obj d₁),
      @Neg.neg _ (grp d₂).toNeg (A.map φ x) = A.map φ (@Neg.neg _ (grp d₁).toNeg x))
    {n : ℕ} {k : Fin (n + 2)} (f : (Λ[n + 1, k] : SSet.{u}) ⟶ A) :
    ∃ g : (Δ[n + 1] : SSet.{u}) ⟶ A, Λ[n + 1, k].ι ≫ g = f := by
  classical
  let := grp
  have hmap_sub : ∀ {d₁ d₂} (φ : d₁ ⟶ d₂) (x y : A.obj d₁),
      A.map φ (x - y) = A.map φ x - A.map φ y := fun φ x y ↦ by
    rw [sub_eq_add_neg, sub_eq_add_neg, ← hmap_add, ← hmap_neg]
  have hmap_zero : ∀ {d₁ d₂} (φ : d₁ ⟶ d₂), A.map φ 0 = 0 := fun φ ↦ by
    have h := hmap_sub φ 0 0
    simpa using h
  -- Non-dependent face table `faceVal : Fin (n + 2) → A _⦋n⦌`
  let faceVal : Fin (n + 2) → A _⦋n⦌ := fun j ↦
    if hjk : j ≠ k then SSet.yonedaEquiv (SSet.horn.ι k j hjk ≫ f) else 0
  have faceVal_eq : ∀ (j : Fin (n + 2)) (hj : j ≠ k),
      faceVal j = SSet.yonedaEquiv (SSet.horn.ι k j hj ≫ f) := fun j hj ↦ by
    simp [faceVal, hj]
  have hfill_of_faces : ∀ z : A _⦋n + 1⦌,
      (∀ (j : Fin (n + 2)), j ≠ k → A.δ j z = faceVal j) →
      Λ[n + 1, k].ι ≫ SSet.yonedaEquiv.symm z = f := by
    intro z hz
    apply SSet.horn.hom_ext
    intro j hj
    have happ : ∀ φ : Λ[n + 1, k].toSSet ⟶ A,
        φ.app (op ⦋n⦌) (SSet.horn.face k j hj) = SSet.yonedaEquiv (SSet.horn.ι k j hj ≫ φ) :=
      fun _ ↦ rfl
    rw [happ, happ, ← Category.assoc, SSet.horn.ι_ι, yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
      ← faceVal_eq j hj]
    exact hz j hj
  cases n with
  | zero =>
    let j₀ : Fin 2 := if k = 0 then 1 else 0
    have hj₀ : j₀ ≠ k := by fin_cases k <;> decide
    refine ⟨SSet.yonedaEquiv.symm (A.σ 0 (faceVal j₀)), hfill_of_faces _ fun j hj ↦ ?_⟩
    have hjeq : j = j₀ := by fin_cases k <;> fin_cases j <;> simp [j₀] at hj ⊢
    rw [hjeq]
    by_cases h0 : j₀ = 0
    · rw [h0]
      exact A.δ_comp_σ_self_apply 0 (faceVal _)
    · have h1 : j₀ = 1 := by
        fin_cases k <;> simp [j₀] at h0 ⊢
      rw [h1]
      exact A.δ_comp_σ_succ_apply 0 (faceVal _)
  | succ m =>
    have hcompat : ∀ (i j : Fin (m + 2)), i ≤ j → j.succ ≠ k → i.castSucc ≠ k →
        A.δ i (faceVal j.succ) = A.δ j (faceVal i.castSucc) := by
      intro i j hij hj hi
      rw [faceVal_eq _ hj, faceVal_eq _ hi,
          ← yonedaEquiv_δ_comp i (SSet.horn.ι k j.succ hj ≫ f),
          ← yonedaEquiv_δ_comp j (SSet.horn.ι k i.castSucc hi ≫ f)]
      congr 1
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      apply Mono.right_cancellation _ _ (f := Λ[m + 2, k].ι)
      rw [Category.assoc, Category.assoc, SSet.horn.ι_ι, SSet.horn.ι_ι]
      exact CosimplicialObject.δ_comp_δ stdSimplex hij
    have hδ_δ : ∀ (i j : Fin (m + 2)), i ≤ j → ∀ z : A _⦋m + 2⦌,
        A.δ i (A.δ j.succ z) = A.δ j (A.δ i.castSucc z) := fun i j hij z ↦ by
      have h := congrArg (fun φ : ⦋m⦌ ⟶ ⦋m + 2⦌ ↦ A.map φ.op z) (SimplexCategory.δ_comp_δ hij)
      simpa [SimplicialObject.δ, op_comp, A.map_comp] using h
    have hδ_σ_self : ∀ (r : Fin (m + 2)) (x : A _⦋m + 1⦌), A.δ r.castSucc (A.σ r x) = x :=
      fun r x ↦ A.δ_comp_σ_self_apply r x
    have hδ_σ_succ : ∀ (r : Fin (m + 2)) (x : A _⦋m + 1⦌), A.δ r.succ (A.σ r x) = x :=
      fun r x ↦ A.δ_comp_σ_succ_apply r x
    have hδ_σ_lt : ∀ (i r : Fin (m + 1)), i ≤ r → ∀ x : A _⦋m + 1⦌,
        A.δ i.castSucc.castSucc (A.σ r.succ x) = A.σ r (A.δ i.castSucc x) := by
      intro i r hir x
      have h := congrArg (fun φ : ⦋m + 1⦌ ⟶ ⦋m + 1⦌ ↦ A.map φ.op x)
        (SimplexCategory.δ_comp_σ_of_le (i := i.castSucc) (j := r) (Fin.castSucc_le_castSucc_iff.mpr hir))
      simpa [SimplicialObject.δ, SimplicialObject.σ, op_comp, A.map_comp] using h
    have hδ_σ_gt : ∀ (i r : Fin (m + 1)), r ≤ i → ∀ x : A _⦋m + 1⦌,
        A.δ i.succ.succ (A.σ r.castSucc x) = A.σ r (A.δ i.succ x) := by
      intro i r hri x
      have h := congrArg (fun φ : ⦋m + 1⦌ ⟶ ⦋m + 1⦌ ↦ A.map φ.op x)
        (SimplexCategory.δ_comp_σ_of_gt (i := i.succ) (j := r)
          (Fin.castSucc_lt_succ_iff.mpr hri))
      simpa [SimplicialObject.δ, SimplicialObject.σ, op_comp, A.map_comp] using h
    have hpass1 : ∀ r : ℕ, r ≤ k.1 →
        ∃ w : A _⦋m + 2⦌, ∀ (i : Fin (m + 3)), i.1 < r → i ≠ k →
          A.δ i w = faceVal i := by
      intro r
      induction r with
      | zero =>
        intro _
        exact ⟨0, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩
      | succ r ih =>
        intro hrk
        obtain ⟨w, hw⟩ := ih (Nat.le_of_succ_le hrk)
        have hrm : r < m + 2 := by omega
        let rFin : Fin (m + 2) := ⟨r, hrm⟩
        have hrne : rFin.castSucc ≠ k := by
          intro h; have := congrArg Fin.val h; simp [rFin] at this; omega
        let w' : A _⦋m + 2⦌ := w + A.σ rFin (faceVal rFin.castSucc - A.δ rFin.castSucc w)
        refine ⟨w', fun i hi hik ↦ ?_⟩
        change A.map (SimplexCategory.δ i).op (w + _) = _
        rw [← hmap_add]
        change A.δ i w + A.δ i (A.σ rFin (faceVal rFin.castSucc - A.δ rFin.castSucc w)) = _
        by_cases heq : i = rFin.castSucc
        · rw [heq, hδ_σ_self]; abel
        · have hilt : i.1 < r := by
            have : i.1 ≠ r := fun h ↦ heq (Fin.ext h)
            omega
          have hiw : A.δ i w = faceVal i := hw i hilt hik
          rw [hiw]
          suffices hzero : A.δ i (A.σ rFin (faceVal rFin.castSucc - A.δ rFin.castSucc w)) = 0 by
            rw [hzero, add_zero]
          have hrpos : 0 < r := Nat.pos_of_ne_zero (by omega)
          let rPrev : Fin (m + 1) := ⟨r - 1, by omega⟩
          have hrEq : rFin = rPrev.succ := Fin.ext (by simp [rFin, rPrev]; omega)
          let iPrev : Fin (m + 1) := ⟨i.1, by omega⟩
          have hiEq : i = iPrev.castSucc.castSucc := Fin.ext rfl
          have hi_le : iPrev ≤ rPrev := by simp [Fin.le_iff_val_le_val, iPrev, rPrev]; omega
          have hi_le2 : iPrev.castSucc ≤ rPrev.castSucc :=
            Fin.castSucc_le_castSucc_iff.mpr hi_le
          have hrSuccEq : rFin.castSucc = rPrev.castSucc.succ := by
            apply Fin.ext; simp [rFin, rPrev]; omega
          rw [hiEq, hrEq, hδ_σ_lt iPrev rPrev hi_le]
          change A.σ rPrev (A.map _ (_ - _)) = 0
          rw [hmap_sub]
          have h1 : A.δ iPrev.castSucc (faceVal rPrev.succ.castSucc) =
              A.δ rPrev.castSucc (faceVal iPrev.castSucc.castSucc) := by
            have hcomp := hcompat iPrev.castSucc rPrev.castSucc hi_le2
              (by simpa [hrSuccEq] using hrne) (hiEq ▸ hik)
            simpa [hrEq, hrSuccEq] using hcomp
          have h2 : A.δ iPrev.castSucc (A.δ rPrev.succ.castSucc w) =
              A.δ rPrev.castSucc (A.δ iPrev.castSucc.castSucc w) := by
            have hcomp := hδ_δ iPrev.castSucc rPrev.castSucc hi_le2 w
            simpa [hrEq, hrSuccEq] using hcomp
          change A.σ rPrev (A.δ iPrev.castSucc (faceVal rPrev.succ.castSucc) -
            A.δ iPrev.castSucc (A.δ rPrev.succ.castSucc w)) = 0
          rw [h1, h2, ← hiEq, hiw, sub_self]
          exact hmap_zero _
    have hpass2 : ∀ d : ℕ, d ≤ m + 2 - k.1 →
        ∃ u : A _⦋m + 2⦌,
          (∀ (i : Fin (m + 3)), i ≠ k →
            (i.1 < k.1 ∨ m + 2 - d < i.1) → A.δ i u = faceVal i) := by
      intro d
      induction d with
      | zero =>
        intro _
        obtain ⟨w, hw⟩ := hpass1 k.1 le_rfl
        refine ⟨w, fun i hik h ↦ ?_⟩
        rcases h with hlt | hgt
        · exact hw i hlt hik
        · omega
      | succ d ih =>
        intro hd
        obtain ⟨u, hu⟩ := ih (Nat.le_of_succ_le hd)
        let r : ℕ := m + 2 - d
        have hrgt : k.1 < r := by omega
        have hrle : r < m + 3 := by omega
        have hrpos : 0 < r := by omega
        let rFin : Fin (m + 2) := ⟨r - 1, by omega⟩
        have hrSucc : rFin.succ = ⟨r, hrle⟩ := Fin.ext (by simp [rFin]; omega)
        have hrne : rFin.succ ≠ k := by
          intro h; have := congrArg Fin.val h; rw [hrSucc] at this; simp at this; omega
        let u' : A _⦋m + 2⦌ := u + A.σ rFin (faceVal rFin.succ - A.δ rFin.succ u)
        refine ⟨u', fun i hik hcond ↦ ?_⟩
        change A.map (SimplexCategory.δ i).op (u + _) = _
        rw [← hmap_add]
        change A.δ i u + A.δ i (A.σ rFin (faceVal rFin.succ - A.δ rFin.succ u)) = _
        by_cases heq : i = rFin.succ
        · rw [heq, hδ_σ_succ]; abel
        · have hiold : i.1 < k.1 ∨ r < i.1 := by
            rcases hcond with hlt | hgt
            · exact Or.inl hlt
            · right
              have hne : i.1 ≠ r := fun h ↦ heq (by rw [hrSucc]; exact Fin.ext h)
              omega
          have hiu : A.δ i u = faceVal i := hu i hik hiold
          rw [hiu]
          suffices hzero : A.δ i (A.σ rFin (faceVal rFin.succ - A.δ rFin.succ u)) = 0 by
            rw [hzero, add_zero]
          rcases hiold with hilt | higt
          · let iPrev : Fin (m + 1) := ⟨i.1, by omega⟩
            let rPrev : Fin (m + 1) := ⟨r - 2, by omega⟩
            have hiEq : i = iPrev.castSucc.castSucc := Fin.ext rfl
            have hrEq : rFin = rPrev.succ := Fin.ext (by simp [rFin, rPrev]; omega)
            have hi_le : iPrev ≤ rPrev := by simp [Fin.le_iff_val_le_val, iPrev, rPrev]; omega
            have hi_le2 : iPrev.castSucc ≤ rFin := by
              simp [Fin.le_iff_val_le_val, iPrev, rFin]; omega
            rw [hiEq, hrEq, hδ_σ_lt iPrev rPrev hi_le]
            change A.σ rPrev (A.map _ (_ - _)) = 0
            rw [hmap_sub]
            have h1 : A.δ iPrev.castSucc (faceVal rPrev.succ.succ) =
                A.δ rPrev.succ (faceVal iPrev.castSucc.castSucc) := by
              simpa [hrEq] using hcompat iPrev.castSucc rFin hi_le2 hrne (hiEq ▸ hik)
            have h2 : A.δ iPrev.castSucc (A.δ rPrev.succ.succ u) =
                A.δ rPrev.succ (A.δ iPrev.castSucc.castSucc u) := by
              simpa [hrEq] using hδ_δ iPrev.castSucc rFin hi_le2 u
            change A.σ rPrev (A.δ iPrev.castSucc (faceVal rPrev.succ.succ) -
              A.δ iPrev.castSucc (A.δ rPrev.succ.succ u)) = 0
            rw [h1, h2, ← hiEq, hiu, sub_self]
            exact hmap_zero _
          · let rPrev : Fin (m + 1) := ⟨r - 1, by omega⟩
            let iPrev : Fin (m + 1) := ⟨i.1 - 2, by omega⟩
            have hrEq : rFin = rPrev.castSucc := Fin.ext rfl
            have hiEq : i = iPrev.succ.succ := Fin.ext (by simp [iPrev]; omega)
            have hri : rPrev ≤ iPrev := by simp [Fin.le_iff_val_le_val, rPrev, iPrev]; omega
            rw [hiEq, hrEq, hδ_σ_gt iPrev rPrev hri]
            change A.σ rPrev (A.map _ (_ - _)) = 0
            rw [hmap_sub]
            let rVal : Fin (m + 2) := ⟨r, by omega⟩
            have hrValEq : rVal.castSucc = rFin.succ := Fin.ext (by simp [rVal, rFin]; omega)
            have hle4 : rVal ≤ iPrev.succ := by simp [Fin.le_iff_val_le_val, rVal, iPrev]; omega
            have h1 : A.δ iPrev.succ (faceVal rPrev.castSucc.succ) =
                A.δ rVal (faceVal iPrev.succ.succ) := by
              have hcomp' := hcompat rVal iPrev.succ hle4 (hiEq ▸ hik) (hrValEq ▸ hrne)
              simpa [hrEq, hrValEq] using hcomp'.symm
            have h2 : A.δ iPrev.succ (A.δ rPrev.castSucc.succ u) =
                A.δ rVal (A.δ iPrev.succ.succ u) := by
              have hcomp' := hδ_δ rVal iPrev.succ hle4 u
              simpa [hrEq, hrValEq] using hcomp'.symm
            change A.σ rPrev (A.δ iPrev.succ (faceVal rPrev.castSucc.succ) -
              A.δ iPrev.succ (A.δ rPrev.castSucc.succ u)) = 0
            rw [h1, h2, ← hiEq, hiu, sub_self]
            exact hmap_zero _
    obtain ⟨u, hu⟩ := hpass2 (m + 2 - k.1) le_rfl
    refine ⟨SSet.yonedaEquiv.symm u, hfill_of_faces u fun j hj ↦ hu j hj ?_⟩
    have : j.1 ≠ k.1 := fun h ↦ hj (Fin.ext h)
    omega

/-- Every degreewise surjective homomorphism of simplicial abelian groups has the right lifting
property with respect to all horn inclusions (i.e., is a Kan fibration). -/
private theorem kanFibration_of_simplicialAddGroup_surjective {A B : SSet.{u}}
    (grpA : ∀ d : SimplexCategoryᵒᵖ, AddCommGroup (A.obj d))
    (grpB : ∀ d : SimplexCategoryᵒᵖ, AddCommGroup (B.obj d))
    (hA_add : ∀ {d₁ d₂} (φ : d₁ ⟶ d₂) (x y : A.obj d₁),
      @HAdd.hAdd _ _ _ (@instHAdd _ (grpA d₂).toAdd) (A.map φ x) (A.map φ y) =
        A.map φ (@HAdd.hAdd _ _ _ (@instHAdd _ (grpA d₁).toAdd) x y))
    (hA_neg : ∀ {d₁ d₂} (φ : d₁ ⟶ d₂) (x : A.obj d₁),
      @Neg.neg _ (grpA d₂).toNeg (A.map φ x) = A.map φ (@Neg.neg _ (grpA d₁).toNeg x))
    (p : A ⟶ B)
    (hp_add : ∀ d (x y : A.obj d),
      @HAdd.hAdd _ _ _ (@instHAdd _ (grpB d).toAdd) (p.app d x) (p.app d y) =
        p.app d (@HAdd.hAdd _ _ _ (@instHAdd _ (grpA d).toAdd) x y))
    (hp_neg : ∀ d (x : A.obj d),
      @Neg.neg _ (grpB d).toNeg (p.app d x) = p.app d (@Neg.neg _ (grpA d).toNeg x))
    (hsurj : ∀ d, Function.Surjective (p.app d)) :
    ∀ (n : ℕ) (k : Fin (n + 2)), HasLiftingProperty (SSet.horn (n + 1) k).ι p := by
  let := grpA
  let := grpB
  have hA_sub : ∀ {d₁ d₂} (φ : d₁ ⟶ d₂) (x y : A.obj d₁),
      A.map φ (x - y) = A.map φ x - A.map φ y := fun φ x y ↦ by
    rw [sub_eq_add_neg, sub_eq_add_neg, ← hA_add, ← hA_neg]
  have hp_sub : ∀ d (x y : A.obj d), p.app d (x - y) = p.app d x - p.app d y := fun d x y ↦ by
    rw [sub_eq_add_neg, sub_eq_add_neg, ← hp_add, ← hp_neg]
  have hp_zero : ∀ d, p.app d 0 = 0 := fun d ↦ by
    have h := hp_sub d 0 0; simpa using h
  intro n k
  refine ⟨fun {f g} sq ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := hsurj (op ⦋n + 1⦌) (SSet.yonedaEquiv g)
  let g₀ : (Δ[n + 1] : SSet.{u}) ⟶ A := SSet.yonedaEquiv.symm x₀
  have hg₀ : g₀ ≫ p = g := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hx₀]
  let pHom (d : SimplexCategoryᵒᵖ) : A.obj d →+ B.obj d :=
    { toFun := p.app d
      map_zero' := hp_zero d
      map_add' := fun x y ↦ (hp_add d x y).symm }
  let K : SSet.{u} :=
    { obj := fun d ↦ (pHom d).ker
      map := fun φ ↦ TypeCat.ofHom fun a ↦ ⟨A.map φ a.1, by
        change p.app _ (A.map φ a.1) = 0
        have := ConcreteCategory.congr_hom (p.naturality φ) a.1
        change p.app _ (A.map φ a.1) = B.map φ (p.app _ a.1) at this
        have ha : p.app _ a.1 = 0 := a.2
        rw [this, ha]
        have hnat0 := ConcreteCategory.congr_hom (p.naturality φ) 0
        change p.app _ (A.map φ 0) = B.map φ (p.app _ 0) at hnat0
        rw [hp_zero] at hnat0
        have hA0 : A.map φ 0 = 0 := by have := hA_sub φ 0 0; simpa using this
        rw [← hnat0, hA0, hp_zero]⟩
      map_id := fun d ↦ ConcreteCategory.hom_ext _ _ fun a ↦
        Subtype.ext (ConcreteCategory.congr_hom (A.map_id d) a.1)
      map_comp := fun φ ψ ↦ ConcreteCategory.hom_ext _ _ fun a ↦
        Subtype.ext (ConcreteCategory.congr_hom (A.map_comp φ ψ) a.1) }
  let grpK : ∀ d, AddCommGroup (K.obj d) := fun d ↦ inferInstanceAs (AddCommGroup (pHom d).ker)
  let f' : (Λ[n + 1, k] : SSet.{u}) ⟶ K :=
    { app := fun d ↦ TypeCat.ofHom fun x ↦ ⟨f.app d x - (Λ[n + 1, k].ι ≫ g₀).app d x, by
        change p.app d (f.app d x - (Λ[n + 1, k].ι ≫ g₀).app d x) = 0
        rw [hp_sub]
        have h1 : p.app d (f.app d x) = (f ≫ p).app d x := rfl
        have h2 : p.app d ((Λ[n + 1, k].ι ≫ g₀).app d x) =
            (Λ[n + 1, k].ι ≫ g₀ ≫ p).app d x := rfl
        rw [h1, h2, hg₀, sq.w, sub_self]⟩
      naturality := fun d₁ d₂ φ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext <| by
        change f.app d₂ (Λ[n + 1, k].toSSet.map φ x) -
            (Λ[n + 1, k].ι ≫ g₀).app d₂ (Λ[n + 1, k].toSSet.map φ x) =
          A.map φ (f.app d₁ x - (Λ[n + 1, k].ι ≫ g₀).app d₁ x)
        rw [hA_sub]
        have h1 := ConcreteCategory.congr_hom (f.naturality φ) x
        have h2 := ConcreteCategory.congr_hom ((Λ[n + 1, k].ι ≫ g₀).naturality φ) x
        exact congrArg₂ (· - ·) h1 h2 }
  obtain ⟨hK, hhK⟩ := moore_horn_filler grpK
    (fun φ x y ↦ Subtype.ext (hA_add φ x.1 y.1))
    (fun φ x ↦ Subtype.ext (hA_neg φ x.1)) f'
  let l : (Δ[n + 1] : SSet.{u}) ⟶ A :=
    { app := fun d ↦ TypeCat.ofHom fun x ↦ (hK.app d x).1 + g₀.app d x
      naturality := fun d₁ d₂ φ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
        change (hK.app d₂ ((Δ[n + 1] : SSet.{u}).map φ x)).1 +
            g₀.app d₂ ((Δ[n + 1] : SSet.{u}).map φ x) =
          A.map φ ((hK.app d₁ x).1 + g₀.app d₁ x)
        rw [← hA_add]
        have h1 := congrArg Subtype.val (ConcreteCategory.congr_hom (hK.naturality φ) x)
        have h2 := ConcreteCategory.congr_hom (g₀.naturality φ) x
        exact congrArg₂ (· + ·) h1 h2 }
  refine ⟨⟨l, ?_, ?_⟩⟩
  · exact NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
      have h1 := congrArg Subtype.val (ConcreteCategory.congr_hom (NatTrans.congr_app hhK d) x)
      change ((Λ[n + 1, k].ι ≫ hK).app d x).1 + g₀.app d (Λ[n + 1, k].ι.app d x) = f.app d x
      rw [h1]
      change (f.app d x - g₀.app d (Λ[n + 1, k].ι.app d x)) + g₀.app d (Λ[n + 1, k].ι.app d x) =
        f.app d x
      abel)
  · exact NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
      change p.app d ((hK.app d x).1 + g₀.app d x) = g.app d x
      have hzero : p.app d (hK.app d x).1 = 0 := (hK.app d x).2
      rw [← hp_add, hzero, zero_add]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hg₀ d) x)

/-- Construct `SSet.KanComplex A` from horn filling for every `Λ[n + 1, k] ⟶ A`. -/
private theorem kanComplex_of_horn_filler {A : SSet.{u}}
    (h : ∀ (n : ℕ) (k : Fin (n + 2)) (f : (Λ[n + 1, k] : SSet.{u}) ⟶ A),
      ∃ g : (Δ[n + 1] : SSet.{u}) ⟶ A, Λ[n + 1, k].ι ≫ g = f) :
    A.KanComplex := by
  apply SSet.KanComplex.iff.2
  intro n k faces compatible
  obtain ⟨g, hg⟩ := h n k compatible.desc
  refine ⟨g, fun j hj ↦ ?_⟩
  calc
    stdSimplex.δ j ≫ g = SSet.horn.ι k j hj ≫ (Λ[n + 1, k].ι ≫ g) := by simp
    _ = faces j hj := hg ▸ compatible.ι_desc j hj

/-- Every `reducedF2 K` is a Kan complex. -/
theorem kanComplex_reducedF2 (K : SSet.{u}) : (reducedF2 K).KanComplex := by
  let grp : ∀ d, AddCommGroup ((reducedF2 K).obj d) := fun d ↦
    inferInstanceAs (AddCommGroup (finsuppAug (α := K.obj d)).ker)
  exact kanComplex_of_horn_filler fun _ _ f ↦ moore_horn_filler grp
    (fun φ x y ↦ Subtype.ext Finsupp.mapDomain_add.symm)
    (fun φ x ↦ Subtype.ext (map_neg (Finsupp.mapDomain.addMonoidHom (K.map φ)) x.1).symm) f

/-- Translation isomorphism `affineF2 K ≅ reducedF2 K` given a basepoint `x₀ : K _⦋0⦌`. -/
@[expose] def affineF2IsoReducedF2 {K : SSet.{u}} (x₀ : K _⦋0⦌) :
    affineF2 K ≅ reducedF2 K where
  hom :=
    { app := fun d ↦ TypeCat.ofHom fun v ↦
        ⟨v.1 - Finsupp.single (K.map (SimplexCategory.const d.unop ⦋0⦌ 0).op x₀) 1, by
          rw [map_sub, v.2, finsuppAug_single, sub_self]⟩
      naturality := fun d₁ d₂ φ ↦ ConcreteCategory.hom_ext _ _ fun v ↦ Subtype.ext <| by
        change Finsupp.mapDomain (K.map φ) v.1 -
            Finsupp.single (K.map (SimplexCategory.const d₂.unop ⦋0⦌ 0).op x₀) 1 =
          Finsupp.mapDomain (K.map φ)
            (v.1 - Finsupp.single (K.map (SimplexCategory.const d₁.unop ⦋0⦌ 0).op x₀) 1)
        rw [Finsupp.mapDomain_sub, Finsupp.mapDomain_single]
        congr 2
        have hcomp : (SimplexCategory.const d₁.unop ⦋0⦌ 0).op ≫ φ =
            (SimplexCategory.const d₂.unop ⦋0⦌ 0).op := by
          conv_lhs => rw [← φ.op_unop]
          rw [← op_comp]
          congr 1
        have := ConcreteCategory.congr_hom (K.map_comp (SimplexCategory.const d₁.unop ⦋0⦌ 0).op φ) x₀
        rw [hcomp] at this
        exact this }
  inv :=
    { app := fun d ↦ TypeCat.ofHom fun v ↦
        ⟨v.1 + Finsupp.single (K.map (SimplexCategory.const d.unop ⦋0⦌ 0).op x₀) 1, by
          rw [map_add, v.2, finsuppAug_single, zero_add]⟩
      naturality := fun d₁ d₂ φ ↦ ConcreteCategory.hom_ext _ _ fun v ↦ Subtype.ext <| by
        change Finsupp.mapDomain (K.map φ) v.1 +
            Finsupp.single (K.map (SimplexCategory.const d₂.unop ⦋0⦌ 0).op x₀) 1 =
          Finsupp.mapDomain (K.map φ)
            (v.1 + Finsupp.single (K.map (SimplexCategory.const d₁.unop ⦋0⦌ 0).op x₀) 1)
        rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single]
        congr 2
        have hcomp : (SimplexCategory.const d₁.unop ⦋0⦌ 0).op ≫ φ =
            (SimplexCategory.const d₂.unop ⦋0⦌ 0).op := by
          conv_lhs => rw [← φ.op_unop]
          rw [← op_comp]
          congr 1
        have := ConcreteCategory.congr_hom (K.map_comp (SimplexCategory.const d₁.unop ⦋0⦌ 0).op φ) x₀
        rw [hcomp] at this
        exact this }
  hom_inv_id := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun v ↦ Subtype.ext <| by
    change (v.1 - _) + _ = v.1; abel)
  inv_hom_id := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun v ↦ Subtype.ext <| by
    change (v.1 + _) - _ = v.1; abel)

/-- Every `affineF2 K` is a Kan complex. -/
theorem kanComplex_affineF2 (K : SSet.{u}) : (affineF2 K).KanComplex := by
  by_cases hne : Nonempty (K _⦋0⦌)
  · obtain ⟨x₀⟩ := hne
    have : (reducedF2 K).KanComplex := kanComplex_reducedF2 K
    let e := affineF2IsoReducedF2 x₀
    refine kanComplex_of_horn_filler fun n k f ↦ ?_
    obtain ⟨l, hl⟩ := SSet.KanComplex.hornFilling (f ≫ e.hom)
    refine ⟨l ≫ e.inv, ?_⟩
    rw [← Category.assoc, ← hl, Category.assoc, e.hom_inv_id, Category.comp_id]
  · refine kanComplex_of_horn_filler fun n k f ↦ ?_
    exfalso
    have h0 : ∃ j : Fin (n + 2), j ≠ k := by
      by_cases hk : k = 0
      · refine ⟨1, fun h ↦ ?_⟩
        rw [hk] at h
        exact absurd (congrArg Fin.val h) (by simp)
      · exact ⟨0, Ne.symm hk⟩
    obtain ⟨j, hj⟩ := h0
    let v := (SSet.yonedaEquiv (SSet.horn.ι k j hj ≫ f))
    let v0 : (affineF2 K) _⦋0⦌ :=
      (affineF2 K).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op v
    have hsupp : v0.1.support.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hempty
      have h1 := v0.2
      rw [hempty, map_zero] at h1
      exact zero_ne_one h1
    obtain ⟨x, _⟩ := hsupp
    exact hne ⟨x⟩

/-! #### Cones, extra degeneracies, Mayer–Vietoris surjectivity, and `n`-connectivity -/

/-- For a subset `S ⊆ OctaPoset n` with a greatest element `top ∈ S`, appending `top` at the last
coordinate sends an `m`-simplex of `octaNerve n S` to an `(m + 1)`-simplex. -/
private def octaConeSimplex {n m : ℕ} {S : Set (OctaPoset n)} {top : OctaPoset n}
    (htop : top ∈ S) (hmax : ∀ v ∈ S, v ≤ top)
    (x : (octaNerve.{u} n S) _⦋m⦌) : (octaNerve.{u} n S) _⦋m + 1⦌ :=
  let f : Fin (m + 2) →o OctaPoset n :=
    { toFun := Fin.lastCases top x.down.1
      monotone' := fun i j hij ↦ by
        revert hij
        refine Fin.lastCases (fun hij ↦ ?_) (fun i' hij ↦ ?_) i
        · have hj : j = Fin.last (m + 1) := le_antisymm (Fin.le_last j) hij
          subst hj
          simp
        · revert hij
          refine Fin.lastCases (fun _ ↦ ?_) (fun j' hij ↦ ?_) j
          · simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
            exact hmax _ (x.down.2 i')
          · simp only [Fin.lastCases_castSucc]
            exact x.down.1.monotone (Fin.castSucc_le_castSucc_iff.mp hij) }
  ULift.up ⟨f, fun i ↦ by
    change Fin.lastCases top x.down.1 i ∈ S
    by_cases hi : i = Fin.last (m + 1)
    · subst hi; rw [Fin.lastCases_last]; exact htop
    · obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hi
      rw [Fin.lastCases_castSucc]; exact x.down.2 i'⟩

private theorem octaConeSimplex_δ_last {n m : ℕ} {S : Set (OctaPoset n)} {top : OctaPoset n}
    (htop : top ∈ S) (hmax : ∀ v ∈ S, v ≤ top) (x : (octaNerve.{u} n S) _⦋m⦌) :
    (octaNerve.{u} n S).δ (Fin.last (m + 1)) (octaConeSimplex htop hmax x) = x := by
  apply ULift.ext; apply Subtype.ext; apply OrderHom.ext; funext i
  change Fin.lastCases top x.down.1 ((Fin.last (m + 1)).succAbove i) = x.down.1 i
  rw [Fin.succAbove_last, Fin.lastCases_castSucc]

private theorem octaConeSimplex_δ_castSucc {n m : ℕ} {S : Set (OctaPoset n)} {top : OctaPoset n}
    (htop : top ∈ S) (hmax : ∀ v ∈ S, v ≤ top) (i : Fin (m + 2))
    (x : (octaNerve.{u} n S) _⦋m + 1⦌) :
    (octaNerve.{u} n S).δ i.castSucc (octaConeSimplex htop hmax x) =
      octaConeSimplex htop hmax ((octaNerve.{u} n S).δ i x) := by
  apply ULift.ext; apply Subtype.ext; apply OrderHom.ext; funext j
  change (Fin.lastCases (motive := fun _ ↦ OctaPoset n) top x.down.1 (i.castSucc.succAbove j)) =
    (Fin.lastCases (motive := fun _ ↦ OctaPoset n) top (fun (t : Fin (m + 1)) ↦ x.down.1 (i.succAbove t)) j)
  by_cases hj : j = Fin.last (m + 1)
  · subst hj
    rw [Fin.lastCases_last]
    have hEq : i.castSucc.succAbove (Fin.last (m + 1)) = Fin.last (m + 2) := by
      rw [Fin.succAbove_of_le_castSucc]
      · rfl
      · exact Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i)
    rw [hEq, Fin.lastCases_last]
  · obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj
    rw [Fin.lastCases_castSucc]
    have hEq : i.castSucc.succAbove j'.castSucc = (i.succAbove j').castSucc := by
      by_cases h : j'.castSucc < i
      · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr h),
            Fin.succAbove_of_castSucc_lt _ _ h]
      · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr (not_lt.mp h)),
            Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h)]
        rfl
    rw [hEq, Fin.lastCases_castSucc]

private theorem octaConeSimplex_δ_zero_deg0 {n : ℕ} {S : Set (OctaPoset n)} {top : OctaPoset n}
    (htop : top ∈ S) (hmax : ∀ v ∈ S, v ≤ top) (x : (octaNerve.{u} n S) _⦋0⦌) :
    (octaNerve.{u} n S).δ 0 (octaConeSimplex htop hmax x) =
      ULift.up ⟨OrderHom.const _ top, fun _ ↦ htop⟩ := by
  apply ULift.ext; apply Subtype.ext; apply OrderHom.ext; funext j
  have hj : j = 0 := Fin.eq_zero j
  subst hj
  change Fin.lastCases top x.down.1 ((0 : Fin 2).succAbove 0) = top
  have hEq : (0 : Fin 2).succAbove 0 = Fin.last 1 := rfl
  rw [hEq, Fin.lastCases_last]

/-- Linear extra degeneracy `reducedF2 (octaNerve n S) _⦋m⦌ → reducedF2 (octaNerve n S) _⦋m + 1⦌`
induced by a greatest element `top ∈ S`. -/
private def reducedF2Cone {n m : ℕ} {S : Set (OctaPoset n)} {top : OctaPoset n}
    (htop : top ∈ S) (hmax : ∀ v ∈ S, v ≤ top)
    (v : (reducedF2 (octaNerve.{u} n S)) _⦋m⦌) : (reducedF2 (octaNerve.{u} n S)) _⦋m + 1⦌ :=
  ⟨Finsupp.mapDomain (octaConeSimplex htop hmax) v.1, by rw [finsuppAug_mapDomain, v.2]⟩

private theorem reducedF2Cone_δ_last {n m : ℕ} {S : Set (OctaPoset n)} {top : OctaPoset n}
    (htop : top ∈ S) (hmax : ∀ v ∈ S, v ≤ top) (v : (reducedF2 (octaNerve.{u} n S)) _⦋m⦌) :
    (reducedF2 (octaNerve.{u} n S)).δ (Fin.last (m + 1)) (reducedF2Cone htop hmax v) = v := by
  apply Subtype.ext
  change Finsupp.mapDomain ((octaNerve.{u} n S).δ (Fin.last (m + 1)))
      (Finsupp.mapDomain (octaConeSimplex htop hmax) v.1) = v.1
  rw [← Finsupp.mapDomain_comp]
  have hcomp : ((octaNerve.{u} n S).δ (Fin.last (m + 1)) : _ → _) ∘ octaConeSimplex htop hmax = id :=
    funext fun x ↦ octaConeSimplex_δ_last htop hmax x
  rw [hcomp, Finsupp.mapDomain_id]

private theorem reducedF2Cone_δ_castSucc {n m : ℕ} {S : Set (OctaPoset n)} {top : OctaPoset n}
    (htop : top ∈ S) (hmax : ∀ v ∈ S, v ≤ top) (i : Fin (m + 2))
    (v : (reducedF2 (octaNerve.{u} n S)) _⦋m + 1⦌) :
    (reducedF2 (octaNerve.{u} n S)).δ i.castSucc (reducedF2Cone htop hmax v) =
      reducedF2Cone htop hmax ((reducedF2 (octaNerve.{u} n S)).δ i v) := by
  apply Subtype.ext
  change Finsupp.mapDomain ((octaNerve.{u} n S).δ i.castSucc)
      (Finsupp.mapDomain (octaConeSimplex htop hmax) v.1) =
    Finsupp.mapDomain (octaConeSimplex htop hmax)
      (Finsupp.mapDomain ((octaNerve.{u} n S).δ i) v.1)
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  congr 1
  funext x
  exact octaConeSimplex_δ_castSucc htop hmax i x

private theorem reducedF2Cone_δ_zero_deg0 {n : ℕ} {S : Set (OctaPoset n)} {top : OctaPoset n}
    (htop : top ∈ S) (hmax : ∀ v ∈ S, v ≤ top) (v : (reducedF2 (octaNerve.{u} n S)) _⦋0⦌) :
    ((reducedF2 (octaNerve.{u} n S)).δ 0 (reducedF2Cone htop hmax v)).1 = 0 := by
  change Finsupp.mapDomain ((octaNerve.{u} n S).δ 0)
      (Finsupp.mapDomain (octaConeSimplex htop hmax) v.1) = 0
  rw [← Finsupp.mapDomain_comp]
  let c0 : (octaNerve.{u} n S) _⦋0⦌ := ULift.up ⟨OrderHom.const _ top, fun _ ↦ htop⟩
  have hcomp : ((octaNerve.{u} n S).δ 0 : _ → _) ∘ octaConeSimplex htop hmax = fun _ ↦ c0 :=
    funext fun x ↦ octaConeSimplex_δ_zero_deg0 htop hmax x
  rw [hcomp]
  have hconst : ∀ w : (octaNerve.{u} n S) _⦋0⦌ →₀ ZMod 2,
      Finsupp.mapDomain (fun _ ↦ c0) w = Finsupp.single c0 (finsuppAug w) := by
    intro w
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [Finsupp.mapDomain_add, map_add, Finsupp.single_add, hx, hy]
    | single a c => simp [Finsupp.mapDomain_single]
  rw [hconst v.1, v.2, Finsupp.single_zero]

/-- Helper: checking equality of maps `∂Δ[m + 1] ⟶ A` from agreement on all `m + 2` faces. -/
private theorem boundary_ext_of_δ {A : SSet.{u}} {m : ℕ} (z : A _⦋m + 1⦌)
    (g : (∂Δ[m + 1] : SSet.{u}) ⟶ A)
    (h : ∀ j : Fin (m + 2), A.δ j z = SSet.yonedaEquiv (SSet.boundary.ι j ≫ g)) :
    (SSet.boundary (m + 1)).ι ≫ SSet.yonedaEquiv.symm z = g := by
  apply SSet.boundary.hom_ext
  intro j
  apply SSet.yonedaEquiv.injective
  rw [← Category.assoc, SSet.boundary.ι_ι, yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  exact h j

/-- Helper: boundary extension in `reducedF2 K` from boundary extension in `affineF2 K` (and vice
versa) when `K _⦋0⦌` is nonempty. -/
private theorem reducedF2_boundary_ext_iff_affineF2 {K : SSet.{u}} (x₀ : K _⦋0⦌) (k : ℕ) :
    (∀ g : (∂Δ[k] : SSet.{u}) ⟶ reducedF2 K,
      ∃ h : (Δ[k] : SSet.{u}) ⟶ reducedF2 K, (SSet.boundary k).ι ≫ h = g) ↔
    (∀ g : (∂Δ[k] : SSet.{u}) ⟶ affineF2 K,
      ∃ h : (Δ[k] : SSet.{u}) ⟶ affineF2 K, (SSet.boundary k).ι ≫ h = g) := by
  let e := affineF2IsoReducedF2 x₀
  constructor
  · intro hR g
    obtain ⟨h, hh⟩ := hR (g ≫ e.hom)
    refine ⟨h ≫ e.inv, ?_⟩
    rw [← Category.assoc, hh, Category.assoc, e.hom_inv_id, Category.comp_id]
  · intro hA g
    obtain ⟨h, hh⟩ := hA (g ≫ e.inv)
    refine ⟨h ≫ e.hom, ?_⟩
    rw [← Category.assoc, hh, Category.assoc, e.inv_hom_id, Category.comp_id]

/-- Whenever `S ⊆ OctaPoset n` has a greatest element, every boundary map
`∂Δ[k] ⟶ reducedF2 (octaNerve n S)` extends to `Δ[k]` (in ALL degrees `k : ℕ`). -/
private theorem exists_boundary_extension_reducedF2_of_greatest {n : ℕ} {S : Set (OctaPoset n)}
    {top : OctaPoset n} (htop : top ∈ S) (hmax : ∀ v ∈ S, v ≤ top) (k : ℕ)
    (g : (∂Δ[k] : SSet.{u}) ⟶ reducedF2 (octaNerve.{u} n S)) :
    ∃ h : (Δ[k] : SSet.{u}) ⟶ reducedF2 (octaNerve.{u} n S),
      (SSet.boundary k).ι ≫ h = g := by
  let A := reducedF2 (octaNerve.{u} n S)
  let : A.KanComplex := kanComplex_reducedF2 _
  cases k with
  | zero =>
    refine ⟨SSet.yonedaEquiv.symm ⟨0, map_zero _⟩, ?_⟩
    exact SSet.boundary.hom_ext₀
  | succ m =>
    -- Fill the horn `Λ[m + 1, last] ↪ ∂Δ[m + 1] ⟶ A`
    have hle : Λ[m + 1, Fin.last (m + 1)] ≤ ∂Δ[m + 1] := by
      intro d s hs
      rcases d with ⟨⟨d⟩⟩
      rw [SSet.mem_horn_iff] at hs
      rw [SSet.mem_boundary_iff_notMem_range]
      by_contra h
      push Not at h
      have hsub : Set.range (stdSimplex.objEquiv s) ∪ {Fin.last (m + 1)} = Set.univ := by
        ext j; simp only [Set.mem_union, Set.mem_univ, iff_true]
        exact Or.inl (h j)
      exact hs hsub
    let inc : (Λ[m + 1, Fin.last (m + 1)] : SSet.{u}) ⟶ (∂Δ[m + 1] : SSet.{u}) :=
      SSet.Subcomplex.homOfLE hle
    obtain ⟨h₀, hh₀⟩ := SSet.KanComplex.hornFilling (inc ≫ g)
    let z₀ : A _⦋m + 1⦌ := SSet.yonedaEquiv h₀
    let gface : Fin (m + 2) → A _⦋m⦌ := fun j ↦ SSet.yonedaEquiv (SSet.boundary.ι j ≫ g)
    have hmatch : ∀ i : Fin (m + 1), A.δ i.castSucc z₀ = gface i.castSucc := by
      intro i
      have hne : i.castSucc ≠ Fin.last (m + 1) := Fin.castSucc_ne_last i
      have h1 : SSet.horn.ι (Fin.last (m + 1)) i.castSucc hne ≫ inc =
          SSet.boundary.ι i.castSucc := by
        apply Mono.right_cancellation _ _ (f := (SSet.boundary (m + 1)).ι)
        rw [Category.assoc, SSet.Subcomplex.homOfLE_ι, SSet.horn.ι_ι, SSet.boundary.ι_ι]
      have h2 := congrArg (SSet.horn.ι (Fin.last (m + 1)) i.castSucc hne ≫ ·) hh₀
      rw [← Category.assoc, h1, ← Category.assoc, SSet.horn.ι_ι] at h2
      have h3 := congrArg SSet.yonedaEquiv h2
      rw [yonedaEquiv_δ_comp] at h3
      exact h3.symm
    let φ : A _⦋m⦌ := ⟨(gface (Fin.last (m + 1))).1 - (A.δ (Fin.last (m + 1)) z₀).1, by
      rw [map_sub, (gface (Fin.last (m + 1))).2, (A.δ (Fin.last (m + 1)) z₀).2, sub_self]⟩
    let c : A _⦋m + 1⦌ := reducedF2Cone htop hmax φ
    let z : A _⦋m + 1⦌ := ⟨z₀.1 + c.1, by rw [map_add, z₀.2, c.2, add_zero]⟩
    refine ⟨SSet.yonedaEquiv.symm z, boundary_ext_of_δ z g fun j ↦ ?_⟩
    apply Subtype.ext
    have hδ_add : (A.δ j z).1 = (A.δ j z₀).1 + (A.δ j c).1 := Finsupp.mapDomain_add
    rw [hδ_add]
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [reducedF2Cone_δ_last htop hmax φ]
      change (A.δ (Fin.last (m + 1)) z₀).1 + ((gface (Fin.last (m + 1))).1 -
        (A.δ (Fin.last (m + 1)) z₀).1) = (gface (Fin.last (m + 1))).1
      abel
    · rw [hmatch i]
      suffices h0 : (A.δ i.castSucc c).1 = 0 by rw [h0, add_zero]
      cases m with
      | zero =>
        have hi0 : i = 0 := Fin.eq_zero i
        subst hi0
        exact reducedF2Cone_δ_zero_deg0 htop hmax φ
      | succ m' =>
        rw [reducedF2Cone_δ_castSucc htop hmax i φ]
        suffices hφ0 : (A.δ i φ).1 = 0 by
          change Finsupp.mapDomain (octaConeSimplex htop hmax) (A.δ i φ).1 = 0
          rw [hφ0, Finsupp.mapDomain_zero]
        have hδ_sub : (A.δ i φ).1 =
            (A.δ i (gface (Fin.last (m' + 2)))).1 - (A.δ i (A.δ (Fin.last (m' + 2)) z₀)).1 :=
          Finsupp.mapDomain_sub
        rw [hδ_sub]
        have hcomp_g : A.δ i (gface (Fin.last (m' + 2))) =
            A.δ (Fin.last (m' + 1)) (gface i.castSucc) := by
          rw [← yonedaEquiv_δ_comp i (SSet.boundary.ι (Fin.last (m' + 2)) ≫ g),
              ← yonedaEquiv_δ_comp (Fin.last (m' + 1)) (SSet.boundary.ι i.castSucc ≫ g)]
          congr 1
          rw [← Category.assoc, ← Category.assoc]
          congr 1
          apply Mono.right_cancellation _ _ (f := (SSet.boundary (m' + 2)).ι)
          rw [Category.assoc, Category.assoc, SSet.boundary.ι_ι, SSet.boundary.ι_ι]
          exact CosimplicialObject.δ_comp_δ stdSimplex (i := i) (j := Fin.last (m' + 1))
            (Fin.le_last i)
        have hcomp_z : A.δ i (A.δ (Fin.last (m' + 2)) z₀) =
            A.δ (Fin.last (m' + 1)) (A.δ i.castSucc z₀) := by
          have h := congrArg (fun ψ : ⦋m'⦌ ⟶ ⦋m' + 2⦌ ↦ A.map ψ.op z₀)
            (SimplexCategory.δ_comp_δ (i := i) (j := Fin.last (m' + 1)) (Fin.le_last i))
          simpa [SimplicialObject.δ, op_comp, A.map_comp] using h
        rw [hcomp_g, hcomp_z, hmatch i, sub_self]

/-- Whenever `S ⊆ OctaPoset n` has a greatest element, every boundary map
`∂Δ[k] ⟶ affineF2 (octaNerve n S)` extends to `Δ[k]` (in ALL degrees `k : ℕ`). -/
theorem exists_boundary_extension_affineF2_of_greatest {n : ℕ} {S : Set (OctaPoset n)}
    {top : OctaPoset n} (htop : top ∈ S) (hmax : ∀ v ∈ S, v ≤ top) (k : ℕ)
    (g : (∂Δ[k] : SSet.{u}) ⟶ affineF2 (octaNerve.{u} n S)) :
    ∃ h : (Δ[k] : SSet.{u}) ⟶ affineF2 (octaNerve.{u} n S),
      (SSet.boundary k).ι ≫ h = g := by
  let x₀ : (octaNerve.{u} n S) _⦋0⦌ := ULift.up ⟨OrderHom.const _ top, fun _ ↦ htop⟩
  exact (reducedF2_boundary_ext_iff_affineF2 x₀ k).mp
    (exists_boundary_extension_reducedF2_of_greatest htop hmax k) g

/-- The upper hemisphere cone `C⁺_{n+1} = octaSubset (n + 1) (x, ..., x, y)`. -/
@[expose] def octaConePlus (n : ℕ) : Set (OctaPoset (n + 1)) :=
  octaSubset (n + 1) (Fin.lastCases ThreePt.y fun _ ↦ ThreePt.x)

/-- The lower hemisphere cone `C⁻_{n+1} = octaSubset (n + 1) (x, ..., x, z)`. -/
@[expose] def octaConeMinus (n : ℕ) : Set (OctaPoset (n + 1)) :=
  octaSubset (n + 1) (Fin.lastCases ThreePt.z fun _ ↦ ThreePt.x)

private theorem octaConePlus_greatest (n : ℕ) :
    ⟨Fin.last (n + 1), true⟩ ∈ octaConePlus n ∧
      ∀ v ∈ octaConePlus n, v ≤ (⟨Fin.last (n + 1), true⟩ : OctaPoset (n + 1)) := by
  refine ⟨⟨fun j hj ↦ ?_, Or.inr (Or.inl ⟨rfl, Fin.lastCases_last ..⟩)⟩, fun v hv ↦ ?_⟩
  · obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hj)
    simp only [Fin.lastCases_castSucc]
  · by_cases hlt : v.coord < Fin.last (n + 1)
    · exact Or.inl hlt
    · have heq : v.coord = Fin.last (n + 1) := le_antisymm (Fin.le_last _) (not_lt.mp hlt)
      refine Or.inr ⟨heq, ?_⟩
      have hv2 := hv.2
      dsimp only at hv2
      rw [heq, Fin.lastCases_last] at hv2
      rcases hv2 with h | ⟨hs, _⟩ | ⟨_, h⟩
      · exact ThreePt.noConfusion h
      · exact hs
      · exact ThreePt.noConfusion h

private theorem octaConeMinus_greatest (n : ℕ) :
    ⟨Fin.last (n + 1), false⟩ ∈ octaConeMinus n ∧
      ∀ v ∈ octaConeMinus n, v ≤ (⟨Fin.last (n + 1), false⟩ : OctaPoset (n + 1)) := by
  refine ⟨⟨fun j hj ↦ ?_, Or.inr (Or.inr ⟨rfl, Fin.lastCases_last ..⟩)⟩, fun v hv ↦ ?_⟩
  · obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hj)
    simp only [Fin.lastCases_castSucc]
  · by_cases hlt : v.coord < Fin.last (n + 1)
    · exact Or.inl hlt
    · have heq : v.coord = Fin.last (n + 1) := le_antisymm (Fin.le_last _) (not_lt.mp hlt)
      refine Or.inr ⟨heq, ?_⟩
      have hv2 := hv.2
      dsimp only at hv2
      rw [heq, Fin.lastCases_last] at hv2
      rcases hv2 with h | ⟨_, h⟩ | ⟨hs, _⟩
      · exact ThreePt.noConfusion h
      · exact ThreePt.noConfusion h
      · exact hs

private theorem mem_octaConePlus_and_minus_iff {n : ℕ} (v : OctaPoset (n + 1)) :
    (v ∈ octaConePlus n ∧ v ∈ octaConeMinus n) ↔ ∃ w : OctaPoset n, octaCastSucc n w = v := by
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hlt : v.coord < Fin.last (n + 1)
    · obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hlt)
      refine ⟨⟨j, v.side⟩, ?_⟩
      cases v
      exact OctaPoset.ext hj rfl
    · have heq : v.coord = Fin.last (n + 1) := le_antisymm (Fin.le_last _) (not_lt.mp hlt)
      have hv1 := h1.2; dsimp only at hv1; rw [heq, Fin.lastCases_last] at hv1
      have hv2 := h2.2; dsimp only at hv2; rw [heq, Fin.lastCases_last] at hv2
      have ht : v.side = true := by
        rcases hv1 with h | ⟨hs, _⟩ | ⟨_, h⟩
        · exact ThreePt.noConfusion h
        · exact hs
        · exact ThreePt.noConfusion h
      have hf : v.side = false := by
        rcases hv2 with h | ⟨_, h⟩ | ⟨hs, _⟩
        · exact ThreePt.noConfusion h
        · exact ThreePt.noConfusion h
        · exact hs
      rw [ht] at hf; exact Bool.noConfusion hf
  · rintro ⟨w, rfl⟩
    refine ⟨⟨fun j hj ↦ ?_, Or.inl (by change Fin.lastCases ThreePt.y _ w.coord.castSucc = ThreePt.x; simp)⟩,
            ⟨fun j hj ↦ ?_, Or.inl (by change Fin.lastCases ThreePt.z _ w.coord.castSucc = ThreePt.x; simp)⟩⟩
    · obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt (lt_trans hj (Fin.castSucc_lt_last _)))
      simp only [Fin.lastCases_castSucc]
    · obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt (lt_trans hj (Fin.castSucc_lt_last _)))
      simp only [Fin.lastCases_castSucc]

/-- Every simplex of `octaNerve (n + 1) Set.univ` lies in `octaConePlus n` or `octaConeMinus n`. -/
private theorem octaNerve_succ_dichotomy {n : ℕ} {d : SimplexCategoryᵒᵖ}
    (x : (octaNerve.{u} (n + 1) Set.univ).obj d) :
    (∀ i, x.down.1 i ∈ octaConePlus n) ∨ (∀ i, x.down.1 i ∈ octaConeMinus n) := by
  by_cases hplus : ∀ i, x.down.1 i ∈ octaConePlus n
  · exact Or.inl hplus
  · right
    push Not at hplus
    obtain ⟨i₀, hi₀⟩ := hplus
    have hi₀_coord : x.down.1 i₀ = ⟨Fin.last (n + 1), false⟩ := by
      by_cases hlt : (x.down.1 i₀).coord < Fin.last (n + 1)
      · exfalso; apply hi₀
        obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hlt)
        exact ((mem_octaConePlus_and_minus_iff _).mpr
          ⟨⟨j, (x.down.1 i₀).side⟩, OctaPoset.ext hj rfl⟩).1
      · have heq : (x.down.1 i₀).coord = Fin.last (n + 1) :=
          le_antisymm (Fin.le_last _) (not_lt.mp hlt)
        cases hs : (x.down.1 i₀).side
        · exact OctaPoset.ext heq hs
        · exfalso; apply hi₀
          have hEq : x.down.1 i₀ = ⟨Fin.last (n + 1), true⟩ := OctaPoset.ext heq hs
          rw [hEq]
          exact (octaConePlus_greatest n).1
    intro i
    by_cases hlt : (x.down.1 i).coord < Fin.last (n + 1)
    · obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hlt)
      exact ((mem_octaConePlus_and_minus_iff _).mpr
        ⟨⟨j, (x.down.1 i).side⟩, OctaPoset.ext hj rfl⟩).2
    · have heq : (x.down.1 i).coord = Fin.last (n + 1) :=
        le_antisymm (Fin.le_last _) (not_lt.mp hlt)
      -- Compare `i` and `i₀` to deduce `(x.down.1 i).side = false`!
      have hside : (x.down.1 i).side = false := by
        rcases le_total i i₀ with hle | hle
        · have hm := x.down.1.monotone hle
          rw [hi₀_coord] at hm
          rcases hm with hlt' | ⟨_, hs⟩
          · exact (ne_of_lt hlt' heq).elim
          · exact hs
        · have hm := x.down.1.monotone hle
          rw [hi₀_coord] at hm
          rcases hm with hlt' | ⟨_, hs⟩
          · exact (not_lt.mpr (Fin.le_last _) (heq ▸ hlt')).elim
          · exact hs.symm
      have hEq : x.down.1 i = ⟨Fin.last (n + 1), false⟩ := OctaPoset.ext heq hside
      rw [hEq]
      exact (octaConeMinus_greatest n).1

private theorem octaCastSucc_injective (n : ℕ) : Function.Injective (octaCastSucc n) := by
  intro a b h
  have hc : a.coord.castSucc = b.coord.castSucc := congrArg OctaPoset.coord h
  have hs : a.side = b.side := congrArg (OctaPoset.side (n := n + 1)) h
  exact OctaPoset.ext (Fin.castSucc_inj.mp hc) hs

/-- Degreewise Mayer–Vietoris exactness for `reducedF2`: the sum map
`reducedF2 C⁺ × reducedF2 C⁻ → reducedF2 S^{n+1}` is surjective with kernel `reducedF2 S^n`. -/
private theorem reducedF2_mayerVietoris_surjective (n : ℕ) (d : SimplexCategoryᵒᵖ)
    (w : (reducedF2 (octaNerve.{u} (n + 1) Set.univ)).obj d) :
    ∃ (a : (reducedF2 (octaNerve.{u} (n + 1) (octaConePlus n))).obj d)
      (b : (reducedF2 (octaNerve.{u} (n + 1) (octaConeMinus n))).obj d),
      Finsupp.mapDomain ((octaNerveIncl (Set.subset_univ _)).app d) a.1 +
        Finsupp.mapDomain ((octaNerveIncl (Set.subset_univ _)).app d) b.1 = w.1 := by
  classical
  let iPlus := (octaNerveIncl.{u} (S := octaConePlus n) (Set.subset_univ _)).app d
  let iMinus := (octaNerveIncl.{u} (S := octaConeMinus n) (Set.subset_univ _)).app d
  -- Split any `v : freeF2 S^{n+1}` into `a₀ ∈ freeF2 C⁺` and `b₀ ∈ freeF2 C⁻`
  have hfree : ∀ v : (octaNerve.{u} (n + 1) Set.univ).obj d →₀ ZMod 2,
      ∃ (a₀ : (octaNerve.{u} (n + 1) (octaConePlus n)).obj d →₀ ZMod 2)
        (b₀ : (octaNerve.{u} (n + 1) (octaConeMinus n)).obj d →₀ ZMod 2),
        Finsupp.mapDomain iPlus a₀ + Finsupp.mapDomain iMinus b₀ = v := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero => exact ⟨0, 0, by simp⟩
    | add x y hx hy =>
      obtain ⟨ax, bx, hxy1⟩ := hx
      obtain ⟨ay, by_, hxy2⟩ := hy
      refine ⟨ax + ay, bx + by_, ?_⟩
      rw [Finsupp.mapDomain_add, Finsupp.mapDomain_add]
      calc (Finsupp.mapDomain iPlus ax + Finsupp.mapDomain iPlus ay) +
            (Finsupp.mapDomain iMinus bx + Finsupp.mapDomain iMinus by_)
          = (Finsupp.mapDomain iPlus ax + Finsupp.mapDomain iMinus bx) +
            (Finsupp.mapDomain iPlus ay + Finsupp.mapDomain iMinus by_) := by abel
        _ = x + y := by rw [hxy1, hxy2]
    | single s c =>
      rcases octaNerve_succ_dichotomy s with hp | hm
      · let sP : (octaNerve.{u} (n + 1) (octaConePlus n)).obj d := ULift.up ⟨s.down.1, hp⟩
        refine ⟨Finsupp.single sP c, 0, ?_⟩
        rw [Finsupp.mapDomain_single, Finsupp.mapDomain_zero, add_zero]
        rfl
      · let sM : (octaNerve.{u} (n + 1) (octaConeMinus n)).obj d := ULift.up ⟨s.down.1, hm⟩
        refine ⟨0, Finsupp.single sM c, ?_⟩
        rw [Finsupp.mapDomain_zero, Finsupp.mapDomain_single, zero_add]
        rfl
  obtain ⟨a₀, b₀, hab⟩ := hfree w.1
  have haug_sum : finsuppAug a₀ + finsuppAug b₀ = 0 := by
    have h := congrArg finsuppAug hab
    rw [map_add, finsuppAug_mapDomain, finsuppAug_mapDomain, w.2] at h
    exact h
  by_cases ha0 : finsuppAug a₀ = 0
  · have hb0 : finsuppAug b₀ = 0 := by rw [ha0, zero_add] at haug_sum; exact haug_sum
    exact ⟨⟨a₀, ha0⟩, ⟨b₀, hb0⟩, hab⟩
  · -- `finsuppAug a₀ = 1` and `finsuppAug b₀ = 1`: shift both by a common simplex in `C⁺ ∩ C⁻`!
    have hval1 : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
    have ha1 : finsuppAug a₀ = 1 := hval1 _ ha0
    have hb1 : finsuppAug b₀ = 1 := by
      rw [ha1] at haug_sum
      have : ∀ b : ZMod 2, (1 : ZMod 2) + b = 0 → b = 1 := by decide
      exact this _ haug_sum
    let v0 : OctaPoset (n + 1) := octaCastSucc n ⟨0, true⟩
    have hv0 : v0 ∈ octaConePlus n ∧ v0 ∈ octaConeMinus n :=
      (mem_octaConePlus_and_minus_iff v0).mpr ⟨⟨0, true⟩, rfl⟩
    let sP : (octaNerve.{u} (n + 1) (octaConePlus n)).obj d :=
      ULift.up ⟨OrderHom.const _ v0, fun _ ↦ hv0.1⟩
    let sM : (octaNerve.{u} (n + 1) (octaConeMinus n)).obj d :=
      ULift.up ⟨OrderHom.const _ v0, fun _ ↦ hv0.2⟩
    refine ⟨⟨a₀ + Finsupp.single sP 1, by rw [map_add, ha1, finsuppAug_single]; decide⟩,
            ⟨b₀ + Finsupp.single sM 1, by rw [map_add, hb1, finsuppAug_single]; decide⟩, ?_⟩
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
        Finsupp.mapDomain_single]
    have hEq : iPlus sP = iMinus sM := rfl
    rw [hEq]
    have h2 : Finsupp.single (iMinus sM) (1 : ZMod 2) + Finsupp.single (iMinus sM) 1 = 0 := by
      rw [← Finsupp.single_add]; exact Finsupp.single_zero _
    calc (Finsupp.mapDomain iPlus a₀ + Finsupp.single (iMinus sM) 1) +
          (Finsupp.mapDomain iMinus b₀ + Finsupp.single (iMinus sM) 1)
        = (Finsupp.mapDomain iPlus a₀ + Finsupp.mapDomain iMinus b₀) +
          (Finsupp.single (iMinus sM) 1 + Finsupp.single (iMinus sM) 1) := by abel
      _ = w.1 := by rw [hab, h2, add_zero]

private theorem reducedF2_mayerVietoris_ker (n : ℕ) (d : SimplexCategoryᵒᵖ)
    (a : (reducedF2 (octaNerve.{u} (n + 1) (octaConePlus n))).obj d)
    (b : (reducedF2 (octaNerve.{u} (n + 1) (octaConeMinus n))).obj d)
    (h : Finsupp.mapDomain ((octaNerveIncl (Set.subset_univ _)).app d) a.1 +
        Finsupp.mapDomain ((octaNerveIncl (Set.subset_univ _)).app d) b.1 = 0) :
    ∃ c : (reducedF2 (octaNerve.{u} n Set.univ)).obj d,
      Finsupp.mapDomain ((octaNerveCastSucc (fun v _ ↦
          ((mem_octaConePlus_and_minus_iff _).mpr ⟨v, rfl⟩).1)).app d) c.1 = a.1 ∧
      Finsupp.mapDomain ((octaNerveCastSucc (fun v _ ↦
          ((mem_octaConePlus_and_minus_iff _).mpr ⟨v, rfl⟩).2)).app d) c.1 = b.1 := by
  classical
  let iPlus := (octaNerveIncl.{u} (S := octaConePlus n) (Set.subset_univ _)).app d
  let iMinus := (octaNerveIncl.{u} (S := octaConeMinus n) (Set.subset_univ _)).app d
  have hEq : Finsupp.mapDomain iPlus a.1 = Finsupp.mapDomain iMinus b.1 := by
    ext x
    have hx := DFunLike.congr_fun h x
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply] at hx
    have : ∀ p q : ZMod 2, p + q = 0 → p = q := by decide
    exact this _ _ hx
  have hiPlus_inj : Function.Injective iPlus := by
    intro x y hxy
    apply ULift.ext; apply Subtype.ext
    exact congrArg (fun t ↦ t.down.1) hxy
  have hiMinus_inj : Function.Injective iMinus := by
    intro x y hxy
    apply ULift.ext; apply Subtype.ext
    exact congrArg (fun t ↦ t.down.1) hxy
  -- Every simplex in `a.1.support` also lies in `octaConeMinus n`, hence comes from `OctaPoset n`.
  have hsupp_a : ∀ s ∈ a.1.support, ∀ t, s.down.1 t ∈ octaConeMinus n := by
    intro s hs
    have hne : Finsupp.mapDomain iPlus a.1 (iPlus s) ≠ 0 := by
      have happ := Finsupp.mapDomain_apply_of_injective hiPlus_inj a.1 s
      rw [happ]
      exact Finsupp.mem_support_iff.mp hs
    rw [hEq] at hne
    have hmem : iPlus s ∈ (Finsupp.mapDomain iMinus b.1).support :=
      Finsupp.mem_support_iff.mpr hne
    obtain ⟨s', _, hs'⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hmem)
    intro t
    have hfun : s.down.1 = s'.down.1 := congrArg (fun u ↦ u.down.1) hs'.symm
    rw [hfun]
    exact s'.down.2 t
  let jP := (octaNerveCastSucc.{u} (n := n) (S := Set.univ) (T := octaConePlus n)
      (fun v _ ↦ ((mem_octaConePlus_and_minus_iff _).mpr ⟨v, rfl⟩).1)).app d
  let jM := (octaNerveCastSucc.{u} (n := n) (S := Set.univ) (T := octaConeMinus n)
      (fun v _ ↦ ((mem_octaConePlus_and_minus_iff _).mpr ⟨v, rfl⟩).2)).app d
  have hjP_inj : Function.Injective jP := by
    intro x y hxy
    apply ULift.ext; apply Subtype.ext; ext t
    exact octaCastSucc_injective n (congrArg (fun u ↦ u.down.1 t) hxy)
  have hjM_inj : Function.Injective jM := by
    intro x y hxy
    apply ULift.ext; apply Subtype.ext; ext t
    exact octaCastSucc_injective n (congrArg (fun u ↦ u.down.1 t) hxy)
  -- Pull back `a.1` along `jP` using `Finsupp.comapDomain`
  let c0 : (octaNerve.{u} n Set.univ).obj d →₀ ZMod 2 :=
    Finsupp.comapDomain jP a.1 (Set.injOn_of_injective hjP_inj)
  have hc_a : Finsupp.mapDomain jP c0 = a.1 := by
    ext s
    by_cases hs : s ∈ a.1.support
    · have hmem : ∀ t, ∃ w : OctaPoset n, octaCastSucc n w = s.down.1 t := fun t ↦
        (mem_octaConePlus_and_minus_iff _).mp ⟨s.down.2 t, hsupp_a s hs t⟩
      choose w hw using hmem
      have hw_mono : Monotone w := by
        intro t₁ t₂ ht
        have hle := s.down.1.monotone ht
        rw [← hw t₁, ← hw t₂] at hle
        rcases hle with hlt | ⟨h1, h2⟩
        · exact Or.inl (Fin.castSucc_lt_castSucc_iff.mp hlt)
        · exact Or.inr ⟨Fin.castSucc_inj.mp h1, h2⟩
      let u : (octaNerve.{u} n Set.univ).obj d := ULift.up ⟨⟨w, hw_mono⟩, fun _ ↦ trivial⟩
      have hju : jP u = s := by
        apply ULift.ext; apply Subtype.ext; ext t; exact hw t
      have happ := Finsupp.mapDomain_apply_of_injective hjP_inj c0 u
      rw [← hju, happ, Finsupp.comapDomain_apply]
    · have ha0 : a.1 s = 0 := Finsupp.notMem_support_iff.mp hs
      rw [ha0]
      by_cases hrange : ∃ u, jP u = s
      · obtain ⟨u, rfl⟩ := hrange
        have happ := Finsupp.mapDomain_apply_of_injective hjP_inj c0 u
        rw [happ, Finsupp.comapDomain_apply, ha0]
      · refine Finsupp.notMem_support_iff.mp fun hm ↦ ?_
        obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hm)
        exact hrange ⟨u, hu⟩
  have hc_aug : finsuppAug c0 = 0 := by
    have := congrArg finsuppAug hc_a
    rw [finsuppAug_mapDomain, a.2] at this
    exact this
  have hc_b : Finsupp.mapDomain jM c0 = b.1 := by
    apply Finsupp.mapDomain_injective hiMinus_inj
    rw [← hEq, ← hc_a, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    rfl
  exact ⟨⟨c0, hc_aug⟩, hc_a, hc_b⟩

/-- **`n`-connectivity of `reducedF2 (octaNerve n Set.univ)`**: for every `k ≤ n`, every map
`∂Δ[k] ⟶ reducedF2 (octaNerve n Set.univ)` extends to `Δ[k]`. -/
private theorem exists_boundary_extension_reducedF2_octaSphere (n : ℕ) :
    ∀ k : ℕ, k ≤ n →
      ∀ g : (∂Δ[k] : SSet.{u}) ⟶ reducedF2 (octaNerve.{u} n Set.univ),
        ∃ h : (Δ[k] : SSet.{u}) ⟶ reducedF2 (octaNerve.{u} n Set.univ),
          (SSet.boundary k).ι ≫ h = g := by
  induction n with
  | zero =>
    intro k hk g
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    exact ⟨SSet.yonedaEquiv.symm ⟨0, map_zero _⟩, SSet.boundary.hom_ext₀⟩
  | succ n ih =>
    intro k hk g
    cases k with
    | zero =>
      exact ⟨SSet.yonedaEquiv.symm ⟨0, map_zero _⟩, SSet.boundary.hom_ext₀⟩
    | succ j =>
      have hj : j ≤ n := Nat.le_of_succ_le_succ hk
      let S := reducedF2 (octaNerve.{u} (n + 1) Set.univ)
      let CP := reducedF2 (octaNerve.{u} (n + 1) (octaConePlus n))
      let CM := reducedF2 (octaNerve.{u} (n + 1) (octaConeMinus n))
      let S0 := reducedF2 (octaNerve.{u} n Set.univ)
      let : S.KanComplex := kanComplex_reducedF2 _
      let iP : octaNerve.{u} (n + 1) (octaConePlus n) ⟶ octaNerve.{u} (n + 1) Set.univ :=
        octaNerveIncl (Set.subset_univ _)
      let iM : octaNerve.{u} (n + 1) (octaConeMinus n) ⟶ octaNerve.{u} (n + 1) Set.univ :=
        octaNerveIncl (Set.subset_univ _)
      let jP : octaNerve.{u} n Set.univ ⟶ octaNerve.{u} (n + 1) (octaConePlus n) :=
        octaNerveCastSucc (fun v _ ↦ ((mem_octaConePlus_and_minus_iff _).mpr ⟨v, rfl⟩).1)
      let jM : octaNerve.{u} n Set.univ ⟶ octaNerve.{u} (n + 1) (octaConeMinus n) :=
        octaNerveCastSucc (fun v _ ↦ ((mem_octaConePlus_and_minus_iff _).mpr ⟨v, rfl⟩).2)
      -- Step 1: Fill the horn `Λ[j + 1, last] ↪ ∂Δ[j + 1] ⟶ S`
      have hle : Λ[j + 1, Fin.last (j + 1)] ≤ ∂Δ[j + 1] := by
        intro d s hs
        rcases d with ⟨⟨d⟩⟩
        rw [SSet.mem_horn_iff] at hs
        rw [SSet.mem_boundary_iff_notMem_range]
        by_contra h
        push Not at h
        have hsub : Set.range (stdSimplex.objEquiv s) ∪ {Fin.last (j + 1)} = Set.univ := by
          ext t; simp only [Set.mem_union, Set.mem_univ, iff_true]
          exact Or.inl (h t)
        exact hs hsub
      let inc : (Λ[j + 1, Fin.last (j + 1)] : SSet.{u}) ⟶ (∂Δ[j + 1] : SSet.{u}) :=
        SSet.Subcomplex.homOfLE hle
      obtain ⟨h₀, hh₀⟩ := SSet.KanComplex.hornFilling (inc ≫ g)
      let z₀ : S _⦋j + 1⦌ := SSet.yonedaEquiv h₀
      let gface : Fin (j + 2) → S _⦋j⦌ := fun t ↦ SSet.yonedaEquiv (SSet.boundary.ι t ≫ g)
      have hmatch : ∀ i : Fin (j + 1), S.δ i.castSucc z₀ = gface i.castSucc := by
        intro i
        have hne : i.castSucc ≠ Fin.last (j + 1) := Fin.castSucc_ne_last i
        have h1 : SSet.horn.ι (Fin.last (j + 1)) i.castSucc hne ≫ inc =
            SSet.boundary.ι i.castSucc := by
          apply Mono.right_cancellation _ _ (f := (SSet.boundary (j + 1)).ι)
          rw [Category.assoc, SSet.Subcomplex.homOfLE_ι, SSet.horn.ι_ι, SSet.boundary.ι_ι]
        have h2 := congrArg (SSet.horn.ι (Fin.last (j + 1)) i.castSucc hne ≫ ·) hh₀
        rw [← Category.assoc, h1, ← Category.assoc, SSet.horn.ι_ι] at h2
        have h3 := congrArg SSet.yonedaEquiv h2
        rw [yonedaEquiv_δ_comp] at h3
        exact h3.symm
      -- Step 2: Single remaining discrepancy `φ` on face `Fin.last (j + 1)`
      let φ : S _⦋j⦌ := ⟨(gface (Fin.last (j + 1))).1 - (S.δ (Fin.last (j + 1)) z₀).1, by
        rw [map_sub, (gface (Fin.last (j + 1))).2, (S.δ (Fin.last (j + 1)) z₀).2, sub_self]⟩
      obtain ⟨α, β, hαβ⟩ := reducedF2_mayerVietoris_surjective n (op ⦋j⦌) φ
      have htopP := octaConePlus_greatest n
      have htopM := octaConeMinus_greatest n
      -- Helper: apply `iP` and `iM` on `reducedF2`
      let mapP (d : SimplexCategoryᵒᵖ) (v : CP.obj d) : S.obj d :=
        ⟨Finsupp.mapDomain (iP.app d) v.1, by rw [finsuppAug_mapDomain, v.2]⟩
      let mapM (d : SimplexCategoryᵒᵖ) (v : CM.obj d) : S.obj d :=
        ⟨Finsupp.mapDomain (iM.app d) v.1, by rw [finsuppAug_mapDomain, v.2]⟩
      have hmapP_δ : ∀ {m : ℕ} (t : Fin (m + 2)) (v : CP _⦋m + 1⦌),
          S.δ t (mapP _ v) = mapP _ (CP.δ t v) := fun t v ↦ Subtype.ext <| by
        change Finsupp.mapDomain ((octaNerve.{u} (n + 1) Set.univ).δ t)
            (Finsupp.mapDomain (iP.app _) v.1) =
          Finsupp.mapDomain (iP.app _)
            (Finsupp.mapDomain ((octaNerve.{u} (n + 1) (octaConePlus n)).δ t) v.1)
        rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
        rfl
      have hmapM_δ : ∀ {m : ℕ} (t : Fin (m + 2)) (v : CM _⦋m + 1⦌),
          S.δ t (mapM _ v) = mapM _ (CM.δ t v) := fun t v ↦ Subtype.ext <| by
        change Finsupp.mapDomain ((octaNerve.{u} (n + 1) Set.univ).δ t)
            (Finsupp.mapDomain (iM.app _) v.1) =
          Finsupp.mapDomain (iM.app _)
            (Finsupp.mapDomain ((octaNerve.{u} (n + 1) (octaConeMinus n)).δ t) v.1)
        rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
        rfl
      -- Step 3: Case split on `j = 0` vs `j = m + 1`
      cases j with
      | zero =>
        let A : CP _⦋1⦌ := reducedF2Cone htopP.1 htopP.2 α
        let B : CM _⦋1⦌ := reducedF2Cone htopM.1 htopM.2 β
        let z : S _⦋1⦌ := ⟨z₀.1 + (mapP _ A).1 + (mapM _ B).1, by
          rw [map_add, map_add, z₀.2, (mapP _ A).2, (mapM _ B).2]; decide⟩
        refine ⟨SSet.yonedaEquiv.symm z, boundary_ext_of_δ z g fun t ↦ ?_⟩
        apply Subtype.ext
        have hδz : (S.δ t z).1 = (S.δ t z₀).1 + (S.δ t (mapP _ A)).1 + (S.δ t (mapM _ B)).1 := by
          change Finsupp.mapDomain _ (z₀.1 + (mapP _ A).1 + (mapM _ B).1) = _
          rw [Finsupp.mapDomain_add, Finsupp.mapDomain_add]
          rfl
        rw [hδz, hmapP_δ, hmapM_δ]
        refine Fin.lastCases ?_ (fun i ↦ ?_) t
        · have h1P : CP.δ (Fin.last 1) A = α := reducedF2Cone_δ_last htopP.1 htopP.2 α
          have h1M : CM.δ (Fin.last 1) B = β := reducedF2Cone_δ_last htopM.1 htopM.2 β
          rw [h1P, h1M, add_assoc]
          change (S.δ (Fin.last 1) z₀).1 + (Finsupp.mapDomain (iP.app _) α.1 +
            Finsupp.mapDomain (iM.app _) β.1) = (gface (Fin.last 1)).1
          rw [hαβ]
          change (S.δ (Fin.last 1) z₀).1 + ((gface (Fin.last 1)).1 - (S.δ (Fin.last 1) z₀).1) =
            (gface (Fin.last 1)).1
          abel
        · have hi0 : i = 0 := Fin.eq_zero i
          subst hi0
          have h0P : (CP.δ (0 : Fin 1).castSucc A).1 = 0 := reducedF2Cone_δ_zero_deg0 htopP.1 htopP.2 α
          have h0M : (CM.δ (0 : Fin 1).castSucc B).1 = 0 := reducedF2Cone_δ_zero_deg0 htopM.1 htopM.2 β
          have hP0 : (mapP (op ⦋0⦌) (CP.δ (0 : Fin 1).castSucc A)).1 = 0 := by
            change Finsupp.mapDomain _ (CP.δ (0 : Fin 1).castSucc A).1 = 0
            rw [h0P, Finsupp.mapDomain_zero]
          have hM0 : (mapM (op ⦋0⦌) (CM.δ (0 : Fin 1).castSucc B)).1 = 0 := by
            change Finsupp.mapDomain _ (CM.δ (0 : Fin 1).castSucc B).1 = 0
            rw [h0M, Finsupp.mapDomain_zero]
          rw [hP0, hM0, add_zero, add_zero]
          exact congrArg Subtype.val (hmatch 0)
      | succ m =>
        -- All `m + 2` faces of `φ` vanish, so `(CP.δ i α, CM.δ i β)` lies in `ker = S0`!
        have hφ_δ : ∀ i : Fin (m + 2), (S.δ i φ).1 = 0 := by
          intro i
          have hδ_sub : (S.δ i φ).1 =
              (S.δ i (gface (Fin.last (m + 2)))).1 - (S.δ i (S.δ (Fin.last (m + 2)) z₀)).1 :=
            Finsupp.mapDomain_sub
          rw [hδ_sub]
          have hcomp_g : S.δ i (gface (Fin.last (m + 2))) =
              S.δ (Fin.last (m + 1)) (gface i.castSucc) := by
            rw [← yonedaEquiv_δ_comp i (SSet.boundary.ι (Fin.last (m + 2)) ≫ g),
                ← yonedaEquiv_δ_comp (Fin.last (m + 1)) (SSet.boundary.ι i.castSucc ≫ g)]
            congr 1
            rw [← Category.assoc, ← Category.assoc]
            congr 1
            apply Mono.right_cancellation _ _ (f := (SSet.boundary (m + 2)).ι)
            rw [Category.assoc, Category.assoc, SSet.boundary.ι_ι, SSet.boundary.ι_ι]
            exact CosimplicialObject.δ_comp_δ stdSimplex (i := i) (j := Fin.last (m + 1))
              (Fin.le_last i)
          have hcomp_z : S.δ i (S.δ (Fin.last (m + 2)) z₀) =
              S.δ (Fin.last (m + 1)) (S.δ i.castSucc z₀) := by
            have h := congrArg (fun ψ : ⦋m⦌ ⟶ ⦋m + 2⦌ ↦ S.map ψ.op z₀)
              (SimplexCategory.δ_comp_δ (i := i) (j := Fin.last (m + 1)) (Fin.le_last i))
            simpa [SimplicialObject.δ, op_comp, S.map_comp] using h
          rw [hcomp_g, hcomp_z, hmatch i, sub_self]
        have hker_face : ∀ i : Fin (m + 2),
            ∃ c : S0 _⦋m⦌,
              Finsupp.mapDomain (jP.app (op ⦋m⦌)) c.1 = (CP.δ i α).1 ∧
              Finsupp.mapDomain (jM.app (op ⦋m⦌)) c.1 = (CM.δ i β).1 := by
          intro i
          apply reducedF2_mayerVietoris_ker n (op ⦋m⦌) (CP.δ i α) (CM.δ i β)
          have h1 : Finsupp.mapDomain (iP.app (op ⦋m⦌)) (CP.δ i α).1 +
              Finsupp.mapDomain (iM.app (op ⦋m⦌)) (CM.δ i β).1 = (S.δ i φ).1 := by
            have h0 := congrArg (Finsupp.mapDomain ((octaNerve.{u} (n + 1) Set.univ).δ i)) hαβ
            rw [Finsupp.mapDomain_add, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp] at h0
            have hPeq : ((octaNerve.{u} (n + 1) Set.univ).δ i : _ → _) ∘ (iP.app (op ⦋m + 1⦌) : _ → _) =
                (iP.app (op ⦋m⦌) : _ → _) ∘ ((octaNerve.{u} (n + 1) (octaConePlus n)).δ i : _ → _) :=
              funext fun _ ↦ rfl
            have hMeq : ((octaNerve.{u} (n + 1) Set.univ).δ i : _ → _) ∘ (iM.app (op ⦋m + 1⦌) : _ → _) =
                (iM.app (op ⦋m⦌) : _ → _) ∘ ((octaNerve.{u} (n + 1) (octaConeMinus n)).δ i : _ → _) :=
              funext fun _ ↦ rfl
            rw [hPeq, hMeq, Finsupp.mapDomain_comp, Finsupp.mapDomain_comp] at h0
            exact h0
          rw [h1, hφ_δ i]
        choose cface hcP hcM using hker_face
        -- Assemble `cface` into a boundary map `∂Δ[m + 1] ⟶ S0`!
        let jP_red : S0 ⟶ CP :=
          { app := fun d ↦ TypeCat.ofHom fun v ↦
              ⟨Finsupp.mapDomain (jP.app d) v.1, by rw [finsuppAug_mapDomain, v.2]⟩
            naturality := fun d₁ d₂ ψ ↦ ConcreteCategory.hom_ext _ _ fun v ↦ Subtype.ext <| by
              change Finsupp.mapDomain (jP.app d₂) (Finsupp.mapDomain _ v.1) =
                Finsupp.mapDomain _ (Finsupp.mapDomain (jP.app d₁) v.1)
              rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
              congr 1 }
        have hjP_inj : ∀ d, Function.Injective (jP_red.app d) := by
          intro d x y hxy
          apply Subtype.ext
          have hval : Finsupp.mapDomain (jP.app d) x.1 = Finsupp.mapDomain (jP.app d) y.1 :=
            congrArg Subtype.val hxy
          refine Finsupp.mapDomain_injective ?_ hval
          intro u v huv
          apply ULift.ext; apply Subtype.ext; ext t
          exact octaCastSucc_injective n (congrArg (fun r ↦ r.down.1 t) huv)
        -- Build `∂Δ[m + 1] ⟶ S0` as the pullback of `∂Δ[m + 1] ⟶ Δ[m + 1] ⟶ CP` along `jP_red`
        have hlift_bdry : ∀ (d : SimplexCategoryᵒᵖ) (x : (SSet.boundary.{u} (m + 1)).toSSet.obj d),
            ∃ u : S0.obj d, jP_red.app d u = (SSet.yonedaEquiv.symm α).app d x.1 := by
          intro d x
          rcases d with ⟨⟨d⟩⟩
          -- `x` belongs to `∂Δ[m + 1]`, so it misses some vertex `i : Fin (m + 2)`
          obtain ⟨i, hi⟩ : ∃ i : Fin (m + 2), i ∉ Set.range (stdSimplex.objEquiv x.1) :=
            (SSet.mem_boundary_iff_notMem_range x.1).mp x.2
          have hex : ∀ t : Fin (d + 1), ∃ u : Fin (m + 1),
              i.succAbove u = stdSimplex.objEquiv x.1 t := fun t ↦
            Fin.exists_succAbove_eq (fun heq ↦ hi ⟨t, heq⟩)
          choose f hf using hex
          have hf_mono : Monotone f := by
            intro t₁ t₂ ht
            have hle : stdSimplex.objEquiv x.1 t₁ ≤ stdSimplex.objEquiv x.1 t₂ :=
              (stdSimplex.objEquiv x.1).toOrderHom.monotone ht
            rw [← hf t₁, ← hf t₂] at hle
            exact Fin.succAbove_le_succAbove_iff.mp hle
          let φ_ord : ⦋d⦌ ⟶ ⦋m⦌ := SimplexCategory.Hom.mk ⟨f, hf_mono⟩
          have hfac : φ_ord ≫ SimplexCategory.δ i = stdSimplex.objEquiv x.1 := by
            ext t
            exact congrArg Fin.val (hf t)
          refine ⟨S0.map φ_ord.op (cface i), ?_⟩
          have hnat : jP_red.app (op ⦋d⦌) (S0.map φ_ord.op (cface i)) =
              CP.map φ_ord.op (jP_red.app (op ⦋m⦌) (cface i)) := Subtype.ext <| by
            change Finsupp.mapDomain (jP.app (op ⦋d⦌)) (Finsupp.mapDomain _ (cface i).1) =
              Finsupp.mapDomain _ (Finsupp.mapDomain (jP.app (op ⦋m⦌)) (cface i).1)
            rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
            congr 1
          rw [hnat]
          have hcP' : jP_red.app (op ⦋m⦌) (cface i) = CP.δ i α := Subtype.ext (hcP i)
          rw [hcP']
          have hcomp := ConcreteCategory.congr_hom
            (CP.map_comp (SimplexCategory.δ i).op φ_ord.op) α
          rw [← op_comp, hfac] at hcomp
          exact hcomp.symm
        choose g0_app hg0_app using hlift_bdry
        let g0 : (∂Δ[m + 1] : SSet.{u}) ⟶ S0 :=
          { app := fun d ↦ TypeCat.ofHom (g0_app d)
            naturality := fun d₁ d₂ ψ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
              apply hjP_inj d₂
              change jP_red.app d₂ (g0_app d₂ ((SSet.boundary.{u} (m + 1)).toSSet.map ψ x)) =
                jP_red.app d₂ (S0.map ψ (g0_app d₁ x))
              rw [hg0_app]
              have hnat := ConcreteCategory.congr_hom (jP_red.naturality ψ) (g0_app d₁ x)
              change jP_red.app d₂ (S0.map ψ (g0_app d₁ x)) = CP.map ψ (jP_red.app d₁ (g0_app d₁ x))
                at hnat
              rw [hnat, hg0_app]
              have hnat2 := ConcreteCategory.congr_hom ((SSet.yonedaEquiv.symm α).naturality ψ) x.1
              exact hnat2 }
        -- Apply IH at `n` (`m + 1 ≤ n`!) to extend `g0 : ∂Δ[m + 1] ⟶ S0` to `γ : Δ[m + 1] ⟶ S0`!
        obtain ⟨hγ, hhγ⟩ := ih (m + 1) hj g0
        let γ : S0 _⦋m + 1⦌ := SSet.yonedaEquiv hγ
        -- Check `CP.δ i (jP_red γ) = CP.δ i α` and `CM.δ i (jM_red γ) = CM.δ i β`!
        let jM_red : S0 ⟶ CM :=
          { app := fun d ↦ TypeCat.ofHom fun v ↦
              ⟨Finsupp.mapDomain (jM.app d) v.1, by rw [finsuppAug_mapDomain, v.2]⟩
            naturality := fun d₁ d₂ ψ ↦ ConcreteCategory.hom_ext _ _ fun v ↦ Subtype.ext <| by
              change Finsupp.mapDomain (jM.app d₂) (Finsupp.mapDomain _ v.1) =
                Finsupp.mapDomain _ (Finsupp.mapDomain (jM.app d₁) v.1)
              rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
              congr 1 }
        have hγ_δ : ∀ i : Fin (m + 2), S0.δ i γ = cface i := by
          intro i
          apply hjP_inj (op ⦋m⦌)
          have h1 : jP_red.app (op ⦋m⦌) (S0.δ i γ) =
              SSet.yonedaEquiv (SSet.boundary.ι i ≫ (SSet.boundary (m + 1)).ι ≫ hγ ≫ jP_red) := by
            rw [← Category.assoc, SSet.boundary.ι_ι, yonedaEquiv_δ_comp]
            have hγ_app : SSet.yonedaEquiv (hγ ≫ jP_red) = jP_red.app (op ⦋m + 1⦌) γ := by
              change (hγ ≫ jP_red).app (op ⦋m + 1⦌) (SSet.stdSimplex.objMk .id) = _
              rfl
            rw [hγ_app]
            exact Subtype.ext <| by
              change Finsupp.mapDomain (jP.app (op ⦋m⦌)) (Finsupp.mapDomain _ γ.1) =
                Finsupp.mapDomain _ (Finsupp.mapDomain (jP.app (op ⦋m + 1⦌)) γ.1)
              rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
              congr 1
          rw [h1, ← Category.assoc (SSet.boundary (m + 1)).ι, hhγ]
          have hg0_comp : g0 ≫ jP_red = (SSet.boundary (m + 1)).ι ≫ SSet.yonedaEquiv.symm α :=
            NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ hg0_app d x)
          rw [hg0_comp, ← Category.assoc, SSet.boundary.ι_ι, yonedaEquiv_δ_comp,
              Equiv.apply_symm_apply]
          exact Subtype.ext (hcP i).symm
        let α' : CP _⦋m + 1⦌ := ⟨α.1 - (jP_red.app _ γ).1, by
          rw [map_sub, α.2, (jP_red.app _ γ).2, sub_self]⟩
        let β' : CM _⦋m + 1⦌ := ⟨β.1 - (jM_red.app _ γ).1, by
          rw [map_sub, β.2, (jM_red.app _ γ).2, sub_self]⟩
        have hα'_δ : ∀ i : Fin (m + 2), (CP.δ i α').1 = 0 := by
          intro i
          have hsub : (CP.δ i α').1 = (CP.δ i α).1 - (CP.δ i (jP_red.app _ γ)).1 :=
            Finsupp.mapDomain_sub
          have hnat : (CP.δ i (jP_red.app _ γ)).1 = (jP_red.app _ (S0.δ i γ)).1 := by
            change Finsupp.mapDomain _ (Finsupp.mapDomain (jP.app _) γ.1) =
              Finsupp.mapDomain (jP.app _) (Finsupp.mapDomain _ γ.1)
            rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
            congr 1
          rw [hsub, hnat, hγ_δ i]
          change (CP.δ i α).1 - Finsupp.mapDomain (jP.app _) (cface i).1 = 0
          rw [hcP i, sub_self]
        have hβ'_δ : ∀ i : Fin (m + 2), (CM.δ i β').1 = 0 := by
          intro i
          have hsub : (CM.δ i β').1 = (CM.δ i β).1 - (CM.δ i (jM_red.app _ γ)).1 :=
            Finsupp.mapDomain_sub
          have hnat : (CM.δ i (jM_red.app _ γ)).1 = (jM_red.app _ (S0.δ i γ)).1 := by
            change Finsupp.mapDomain _ (Finsupp.mapDomain (jM.app _) γ.1) =
              Finsupp.mapDomain (jM.app _) (Finsupp.mapDomain _ γ.1)
            rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
            congr 1
          rw [hsub, hnat, hγ_δ i]
          change (CM.δ i β).1 - Finsupp.mapDomain (jM.app _) (cface i).1 = 0
          rw [hcM i, sub_self]
        have hα'β' : Finsupp.mapDomain (iP.app _) α'.1 + Finsupp.mapDomain (iM.app _) β'.1 = φ.1 := by
          change Finsupp.mapDomain (iP.app _) (α.1 - Finsupp.mapDomain (jP.app _) γ.1) +
            Finsupp.mapDomain (iM.app _) (β.1 - Finsupp.mapDomain (jM.app _) γ.1) = φ.1
          rw [Finsupp.mapDomain_sub, Finsupp.mapDomain_sub,
              ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
          have hEqj : (iP.app (op ⦋m + 1⦌) : _ → _) ∘ (jP.app (op ⦋m + 1⦌) : _ → _) =
              (iM.app (op ⦋m + 1⦌) : _ → _) ∘ (jM.app (op ⦋m + 1⦌) : _ → _) :=
            funext fun _ ↦ rfl
          rw [hEqj]
          have h2 : ∀ u : (octaNerve.{u} (n + 1) Set.univ) _⦋m + 1⦌ →₀ ZMod 2,
              u + u = 0 := fun u ↦ by
            ext s; simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply]
            have : ∀ c : ZMod 2, c + c = 0 := by decide
            exact this _
          calc (Finsupp.mapDomain (iP.app _) α.1 - Finsupp.mapDomain _ γ.1) +
                (Finsupp.mapDomain (iM.app _) β.1 - Finsupp.mapDomain _ γ.1)
              = (Finsupp.mapDomain (iP.app _) α.1 + Finsupp.mapDomain (iM.app _) β.1) -
                (Finsupp.mapDomain _ γ.1 + Finsupp.mapDomain _ γ.1) := by abel
            _ = φ.1 := by rw [hαβ, h2, sub_zero]
        let A : CP _⦋m + 2⦌ := reducedF2Cone htopP.1 htopP.2 α'
        let B : CM _⦋m + 2⦌ := reducedF2Cone htopM.1 htopM.2 β'
        let z : S _⦋m + 2⦌ := ⟨z₀.1 + (mapP _ A).1 + (mapM _ B).1, by
          rw [map_add, map_add, z₀.2, (mapP _ A).2, (mapM _ B).2]; decide⟩
        refine ⟨SSet.yonedaEquiv.symm z, boundary_ext_of_δ z g fun t ↦ ?_⟩
        apply Subtype.ext
        have hδz : (S.δ t z).1 = (S.δ t z₀).1 + (S.δ t (mapP _ A)).1 + (S.δ t (mapM _ B)).1 := by
          change Finsupp.mapDomain _ (z₀.1 + (mapP _ A).1 + (mapM _ B).1) = _
          rw [Finsupp.mapDomain_add, Finsupp.mapDomain_add]
          rfl
        rw [hδz, hmapP_δ, hmapM_δ]
        refine Fin.lastCases ?_ (fun i ↦ ?_) t
        · rw [reducedF2Cone_δ_last htopP.1 htopP.2 α', reducedF2Cone_δ_last htopM.1 htopM.2 β',
              add_assoc]
          change (S.δ (Fin.last (m + 2)) z₀).1 +
            (Finsupp.mapDomain (iP.app _) α'.1 + Finsupp.mapDomain (iM.app _) β'.1) =
            (gface (Fin.last (m + 2))).1
          rw [hα'β']
          change (S.δ (Fin.last (m + 2)) z₀).1 +
            ((gface (Fin.last (m + 2))).1 - (S.δ (Fin.last (m + 2)) z₀).1) =
            (gface (Fin.last (m + 2))).1
          abel
        · rw [reducedF2Cone_δ_castSucc htopP.1 htopP.2 i α',
              reducedF2Cone_δ_castSucc htopM.1 htopM.2 i β']
          have hP0 : (mapP _ (reducedF2Cone htopP.1 htopP.2 (CP.δ i α'))).1 = 0 := by
            change Finsupp.mapDomain _ (Finsupp.mapDomain _ (CP.δ i α').1) = 0
            rw [hα'_δ i, Finsupp.mapDomain_zero, Finsupp.mapDomain_zero]
          have hM0 : (mapM _ (reducedF2Cone htopM.1 htopM.2 (CM.δ i β'))).1 = 0 := by
            change Finsupp.mapDomain _ (Finsupp.mapDomain _ (CM.δ i β').1) = 0
            rw [hβ'_δ i, Finsupp.mapDomain_zero, Finsupp.mapDomain_zero]
          rw [hP0, hM0, add_zero, add_zero]
          exact congrArg Subtype.val (hmatch i)

/-- **`n`-connectivity of `affineF2 (octaNerve n Set.univ)`**: for every `k ≤ n`, every boundary
map `∂Δ[k] ⟶ affineF2 (octaNerve n Set.univ)` extends to `Δ[k]`. -/
theorem exists_boundary_extension_affineF2_octaSphere (n : ℕ) (k : ℕ) (hk : k ≤ n)
    (g : (∂Δ[k] : SSet.{u}) ⟶ affineF2 (octaNerve.{u} n Set.univ)) :
    ∃ h : (Δ[k] : SSet.{u}) ⟶ affineF2 (octaNerve.{u} n Set.univ),
      (SSet.boundary k).ι ≫ h = g := by
  let x₀ : (octaNerve.{u} n Set.univ) _⦋0⦌ :=
    ULift.up ⟨OrderHom.const _ ⟨0, true⟩, fun _ ↦ trivial⟩
  exact (reducedF2_boundary_ext_iff_affineF2 x₀ k).mp
    (exists_boundary_extension_reducedF2_octaSphere n k hk) g

/-! ### Section 3: Bousfield–Kan Bar Sheaves on `StagePoset n` and `CoherentSpace` -/

theorem le_of_stageHom {n : ℕ} {p q : StagePoset n} (f : p ⟶ q) : p ≤ q :=
  fun i ↦ leOfHom (f i)

def stageHomOfLE {n : ℕ} {p q : StagePoset n} (h : p ≤ q) : p ⟶ q :=
  fun i ↦ homOfLE (h i)

@[expose] def stageDropOrderHom (n : ℕ) : StagePoset (n + 1) →o StagePoset n where
  toFun p := stageDrop n p
  monotone' _ _ h i := h i.castSucc

@[expose] def stageDropFunctor (n : ℕ) : (StagePoset (n + 1))ᵒᵖ ⥤ (StagePoset n)ᵒᵖ where
  obj p := op (stageDrop n p.unop)
  map f := (stageHomOfLE ((stageDropOrderHom n).monotone (le_of_stageHom f.unop))).op
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The Kan-complex-valued presheaf `G_n : (StagePoset n)ᵒᵖ ⥤ SSet.{u}` sending `p` to
`affineF2 (octaNerve n (octaSubset n p))`. -/
@[expose] def stagePresheaf (n : ℕ) : (StagePoset n)ᵒᵖ ⥤ SSet.{u} where
  obj p := affineF2 (octaNerve.{u} n (octaSubset n p.unop))
  map f := affineF2Map (octaNerveIncl (octaSubset_mono (le_of_stageHom f.unop)))
  map_id p := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro v
    apply Subtype.ext
    change Finsupp.mapDomain (fun x ↦ x) v.1 = v.1
    exact Finsupp.mapDomain_id
  map_comp f g := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro v
    apply Subtype.ext
    change Finsupp.mapDomain _ v.1 = Finsupp.mapDomain _ (Finsupp.mapDomain _ v.1)
    rw [← Finsupp.mapDomain_comp]
    rfl

private theorem kanComplex_stagePresheaf (n : ℕ) (p : (StagePoset n)ᵒᵖ) :
    ((stagePresheaf.{u} n).obj p).KanComplex :=
  kanComplex_affineF2 _

/-- The strict transition map `G_n(stageDrop n p) ⟶ G_{n + 1}(p)` induced by `octaCastSucc n`. -/
def stagePresheafStep (n : ℕ) :
    stageDropFunctor n ⋙ stagePresheaf.{u} n ⟶ stagePresheaf.{u} (n + 1) where
  app p := affineF2Map (octaNerveCastSucc (fun _ hv ↦ octaCastSucc_mem_octaSubset p.unop hv))
  naturality _ _ _ := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro v
    apply Subtype.ext
    change Finsupp.mapDomain _ (Finsupp.mapDomain _ v.1) =
      Finsupp.mapDomain _ (Finsupp.mapDomain _ v.1)
    rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    rfl

/-- A nonempty chain (totally ordered finite subset) in `StagePoset n`, corresponding to a
non-degenerate simplex of `N(StagePoset n)`. -/
abbrev StrictChain (n : ℕ) : Type :=
  {S : Finset (StagePoset n) // S.Nonempty ∧ IsChain (· ≤ ·) (S : Set (StagePoset n))}

/-- The unique strictly increasing chain `Finset` formed by the image of a monotone map
`f : Fin (d + 1) →o StagePoset n`. -/
def monotoneImageChain {n d : ℕ} (f : Fin (d + 1) →o StagePoset n) : StrictChain n :=
  ⟨Finset.univ.image f,
   ⟨f 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩,
   fun a ha b hb _ ↦ by
     rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
     rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
     rcases le_total i j with hij | hji
     · exact Or.inl (f.monotone hij)
     · exact Or.inr (f.monotone hji)⟩

theorem monotoneImageChain_comp_subset {n d₁ d₂ : ℕ}
    (f : Fin (d₁ + 1) →o StagePoset n) (φ : Fin (d₂ + 1) →o Fin (d₁ + 1)) :
    (monotoneImageChain (f.comp φ)).1 ⊆ (monotoneImageChain f).1 := by
  intro q hq
  rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩
  exact Finset.mem_image.mpr ⟨φ i, Finset.mem_univ _, rfl⟩

/-- A subset `C : Finset (StrictChain n)` is downward-closed if every nonempty subset of a chain in
`C` also belongs to `C`. -/
@[expose] def IsDownwardClosedChains {n : ℕ} (C : Finset (StrictChain n)) : Prop :=
  ∀ c ∈ C, ∀ c' : StrictChain n, c'.1 ⊆ c.1 → c' ∈ C

@[instance_reducible]
private def StrictChain.linearOrder {n : ℕ} (c : StrictChain n) : LinearOrder c.1 where
  le a b := (a : StagePoset n) ≤ b
  le_refl _ := le_refl _
  le_trans _ _ _ h1 h2 := le_trans h1 h2
  le_antisymm _ _ h1 h2 := Subtype.ext (le_antisymm h1 h2)
  le_total a b := by
    by_cases hab : (a : StagePoset n) = b
    · exact Or.inl (le_of_eq hab)
    · exact c.2.2 a.2 b.2 hab
  toDecidableLE _ _ := Classical.propDecidable _

private theorem StrictChain.univ_nonempty {n : ℕ} (c : StrictChain n) :
    (Finset.univ : Finset c.1).Nonempty := by
  obtain ⟨q, hq⟩ := c.2.1
  exact ⟨⟨q, hq⟩, Finset.mem_univ _⟩

/-- The minimum element of a `StrictChain n`. -/
private def StrictChain.minElem {n : ℕ} (c : StrictChain n) : StagePoset n :=
  letI := c.linearOrder
  (Finset.univ.min' c.univ_nonempty).1

private theorem StrictChain.minElem_mem {n : ℕ} (c : StrictChain n) :
    c.minElem ∈ c.1 := by
  let _ := c.linearOrder
  exact (Finset.univ.min' c.univ_nonempty).2

private theorem StrictChain.minElem_le {n : ℕ} (c : StrictChain n) {q : StagePoset n}
    (hq : q ∈ c.1) : c.minElem ≤ q := by
  let _ := c.linearOrder
  exact Finset.min'_le Finset.univ (⟨q, hq⟩ : c.1) (Finset.mem_univ _)

/-- The maximum element of a `StrictChain n`. -/
private def StrictChain.maxElem {n : ℕ} (c : StrictChain n) : StagePoset n :=
  letI := c.linearOrder
  (Finset.univ.max' c.univ_nonempty).1

private theorem StrictChain.maxElem_mem {n : ℕ} (c : StrictChain n) :
    c.maxElem ∈ c.1 := by
  let _ := c.linearOrder
  exact (Finset.univ.max' c.univ_nonempty).2

private theorem StrictChain.le_maxElem {n : ℕ} (c : StrictChain n) {q : StagePoset n}
    (hq : q ∈ c.1) : q ≤ c.maxElem := by
  let _ := c.linearOrder
  exact Finset.le_max' Finset.univ (⟨q, hq⟩ : c.1) (Finset.mem_univ _)

/-- The order isomorphism `Fin (c.1.card) ≃o c.1` enumerating the elements of `c : StrictChain n`
in strictly increasing order. -/
private def StrictChain.orderIso {n : ℕ} (c : StrictChain n) :
    Fin c.1.card ≃o {q : StagePoset n // q ∈ c.1} := by
  letI := c.linearOrder
  exact Fintype.orderIsoFinOfCardEq c.1 (Fintype.card_coe c.1)

private theorem StrictChain.card_pos {n : ℕ} (c : StrictChain n) : 0 < c.1.card :=
  Finset.Nonempty.card_pos c.2.1

/-- The canonical non-degenerate simplex `Fin (c.1.card) →o StagePoset n` of `c : StrictChain n`. -/
private def StrictChain.canonicalSimplex {n : ℕ} (c : StrictChain n) :
    Fin ((c.1.card - 1) + 1) →o StagePoset n where
  toFun i := (c.orderIso (i.cast (Nat.sub_add_cancel c.card_pos))).1
  monotone' i j hij := by
    let _ := c.linearOrder
    exact c.orderIso.monotone (show (i.cast (Nat.sub_add_cancel c.card_pos)).1 ≤
      (j.cast (Nat.sub_add_cancel c.card_pos)).1 from hij)

private theorem StrictChain.canonicalSimplex_zero {n : ℕ} (c : StrictChain n) :
    c.canonicalSimplex 0 = c.minElem := by
  let _ := c.linearOrder
  apply le_antisymm
  · obtain ⟨i, hi⟩ := c.orderIso.surjective ⟨c.minElem, c.minElem_mem⟩
    have hle : ((0 : Fin ((c.1.card - 1) + 1)).cast (Nat.sub_add_cancel c.card_pos)) ≤ i :=
      Nat.zero_le i.1
    have hm := c.orderIso.monotone hle
    rw [hi] at hm
    exact hm
  · exact c.minElem_le (c.orderIso _).2

private theorem StrictChain.canonicalSimplex_last {n : ℕ} (c : StrictChain n) :
    c.canonicalSimplex (Fin.last (c.1.card - 1)) = c.maxElem := by
  let _ := c.linearOrder
  apply le_antisymm
  · exact c.le_maxElem (c.orderIso _).2
  · obtain ⟨i, hi⟩ := c.orderIso.surjective ⟨c.maxElem, c.maxElem_mem⟩
    have hle : i ≤ (Fin.last (c.1.card - 1)).cast (Nat.sub_add_cancel c.card_pos) := by
      change i.1 ≤ c.1.card - 1
      omega
    have hm := c.orderIso.monotone hle
    rw [hi] at hm
    exact hm

private theorem StrictChain.monotoneImageChain_canonicalSimplex {n : ℕ} (c : StrictChain n) :
    monotoneImageChain c.canonicalSimplex = c := by
  apply Subtype.ext
  ext q
  simp only [monotoneImageChain, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact (c.orderIso _).2
  · intro hq
    obtain ⟨i, hi⟩ := c.orderIso.surjective ⟨q, hq⟩
    refine ⟨i.cast (Nat.sub_add_cancel c.card_pos).symm, ?_⟩
    have hEq : (i.cast (Nat.sub_add_cancel c.card_pos).symm).cast (Nat.sub_add_cancel c.card_pos) = i :=
      Fin.ext rfl
    change (c.orderIso _).1 = q
    rw [hEq, hi]

private theorem StrictChain.canonicalSimplex_injective {n : ℕ} (c : StrictChain n) :
    Function.Injective c.canonicalSimplex := by
  intro i j hij
  have h1 : c.orderIso (i.cast (Nat.sub_add_cancel c.card_pos)) =
      c.orderIso (j.cast (Nat.sub_add_cancel c.card_pos)) := Subtype.ext hij
  have h2 := c.orderIso.injective h1
  exact Fin.ext (show (i.cast (Nat.sub_add_cancel c.card_pos)).1 =
    (j.cast (Nat.sub_add_cancel c.card_pos)).1 from congrArg Fin.val h2)

/-- The filtered Bousfield–Kan bar presheaf `barSubPresheaf n W C : (StagePoset n)ᵒᵖ ⥤ SSet.{u}`
retaining only simplices whose image chain lies in `C`. -/
def barSubPresheaf (n : ℕ) (W : Opens (StagePoset n))
    (C : Finset (StrictChain n)) (hC : IsDownwardClosedChains C) :
    (StagePoset n)ᵒᵖ ⥤ SSet.{u} where
  obj p :=
    { obj := fun d ↦ ULift.{u}
        {f : Fin (d.unop.len + 1) →o StagePoset n //
          p.unop ≤ f 0 ∧ f (Fin.last d.unop.len) ∈ W ∧ monotoneImageChain f ∈ C}
      map := fun φ ↦ TypeCat.ofHom fun x ↦
        ULift.up ⟨x.down.1.comp φ.unop.toOrderHom,
          le_trans x.down.2.1 (x.down.1.monotone (Fin.zero_le _)),
          (isOpen_stagePoset_iff.mp W.isOpen) _ _
            (x.down.1.monotone (Fin.le_last _)) x.down.2.2.1,
          hC _ x.down.2.2.2 _ (monotoneImageChain_comp_subset _ _)⟩
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  map ψ :=
    { app := fun _ ↦ TypeCat.ofHom fun x ↦
        ULift.up ⟨x.down.1, le_trans (le_of_stageHom ψ.unop) x.down.2.1, x.down.2.2⟩
      naturality := fun _ _ _ ↦ rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The finite set of all nonempty chains in `StagePoset n`. -/
def allStrictChains (n : ℕ) : Finset (StrictChain n) :=
  letI : DecidablePred (fun S : Finset (StagePoset n) ↦
    S.Nonempty ∧ IsChain (· ≤ ·) (S : Set (StagePoset n))) := fun _ ↦ Classical.propDecidable _
  Finset.univ.subtype _

theorem mem_allStrictChains {n : ℕ} (c : StrictChain n) : c ∈ allStrictChains n := by
  simp [allStrictChains]

/-- The full Bousfield–Kan bar presheaf `barPresheaf n W` uses all chains. -/
def barPresheaf (n : ℕ) (W : Opens (StagePoset n)) : (StagePoset n)ᵒᵖ ⥤ SSet.{u} :=
  barSubPresheaf.{u} n W (allStrictChains n) (fun _ _ c' _ ↦ mem_allStrictChains c')

/-- Simplicial mapping space `sHom(A, B) : SSet.{u}` between two simplicial presheaves
`A, B : (StagePoset n)ᵒᵖ ⥤ SSet.{u}`: its `d`-simplices are natural transformations
`A × const Δ[d] ⟶ B`. -/
def presheafSHom {n : ℕ} (A B : (StagePoset n)ᵒᵖ ⥤ SSet.{u}) : SSet.{u} where
  obj d :=
    {α : ∀ (p : (StagePoset n)ᵒᵖ) (e : SimplexCategoryᵒᵖ),
        (A.obj p).obj e × (Δ[d.unop.len] : SSet.{u}).obj e → (B.obj p).obj e //
      (∀ (p : (StagePoset n)ᵒᵖ) {e₁ e₂ : SimplexCategoryᵒᵖ} (φ : e₁ ⟶ e₂) (a) (t),
        α p e₂ ((A.obj p).map φ a, (Δ[d.unop.len] : SSet.{u}).map φ t) =
          (B.obj p).map φ (α p e₁ (a, t))) ∧
      (∀ {p₁ p₂ : (StagePoset n)ᵒᵖ} (ψ : p₁ ⟶ p₂) (e : SimplexCategoryᵒᵖ) (a) (t),
        α p₂ e ((A.map ψ).app e a, t) = (B.map ψ).app e (α p₁ e (a, t)))}
  map θ := TypeCat.ofHom fun α ↦
    ⟨fun p e x ↦ α.1 p e (x.1, (stdSimplex.map θ.unop).app e x.2),
     fun p e₁ e₂ φ a t ↦ by
       have hnat : (stdSimplex.map θ.unop).app e₂ ((stdSimplex.obj _).map φ t) =
           (stdSimplex.obj _).map φ ((stdSimplex.map θ.unop).app e₁ t) :=
         ConcreteCategory.congr_hom ((stdSimplex.map θ.unop).naturality φ) t
       dsimp only
       rw [hnat]
       exact α.2.1 p φ a ((stdSimplex.map θ.unop).app e₁ t),
     fun ψ e a t ↦ α.2.2 ψ e a _⟩
  map_id d := ConcreteCategory.hom_ext _ _ fun α ↦ Subtype.ext <| by
    funext p e x; rcases x with ⟨a, t⟩
    have hid : (stdSimplex.map (𝟙 d.unop)).app e t = t := by
      rw [CategoryTheory.Functor.map_id]; rfl
    change α.1 p e (a, (stdSimplex.map (𝟙 d.unop)).app e t) = α.1 p e (a, t)
    rw [hid]
  map_comp θ₁ θ₂ := ConcreteCategory.hom_ext _ _ fun α ↦ Subtype.ext <| by
    funext p e x; rcases x with ⟨a, t⟩
    have hcomp : (stdSimplex.map (θ₂.unop ≫ θ₁.unop)).app e t =
        (stdSimplex.map θ₁.unop).app e ((stdSimplex.map θ₂.unop).app e t) := by
      rw [CategoryTheory.Functor.map_comp]; rfl
    change α.1 p e (a, (stdSimplex.map (θ₂.unop ≫ θ₁.unop)).app e t) =
      α.1 p e (a, (stdSimplex.map θ₁.unop).app e ((stdSimplex.map θ₂.unop).app e t))
    rw [hcomp]

/-- Functoriality of `presheafSHom` in the first (contravariant) variable. -/
def presheafSHomPre {n : ℕ} {A₁ A₂ B : (StagePoset n)ᵒᵖ ⥤ SSet.{u}} (u : A₁ ⟶ A₂) :
    presheafSHom A₂ B ⟶ presheafSHom A₁ B where
  app d := TypeCat.ofHom fun α ↦
    ⟨fun p e x ↦ α.1 p e ((u.app p).app e x.1, x.2),
     fun p e₁ e₂ φ a t ↦ by
       have hnat : (u.app p).app e₂ ((A₁.obj p).map φ a) =
           (A₂.obj p).map φ ((u.app p).app e₁ a) :=
         ConcreteCategory.congr_hom ((u.app p).naturality φ) a
       dsimp only
       rw [hnat]
       exact α.2.1 p φ ((u.app p).app e₁ a) t,
     fun {p₁ p₂} ψ e a t ↦ by
       have hnat : (u.app p₂).app e ((A₁.map ψ).app e a) =
           (A₂.map ψ).app e ((u.app p₁).app e a) :=
         ConcreteCategory.congr_hom (NatTrans.congr_app (u.naturality ψ) e) a
       dsimp only
       rw [hnat]
       exact α.2.2 ψ e ((u.app p₁).app e a) t⟩
  naturality _ _ _ := rfl

/-- The universe-lifted coherent product space `ULift.{u, 0} CoherentSpace : Type u`, so that
sheaves of `u`-small spaces `Shv(ULift.{u+1} CoherentSpaceU)` match the Book's universe convention. -/
abbrev CoherentSpaceU : Type u := ULift.{u, 0} CoherentSpace

/-- Continuous section `StagePoset n → CoherentSpaceU.{u}` padding remaining coordinates by `x`. -/
@[expose] def stageSectU (n : ℕ) : C(StagePoset n, CoherentSpaceU.{u}) :=
  (⟨Homeomorph.ulift.{u, 0}.symm, Homeomorph.ulift.{u, 0}.symm.continuous⟩ :
    C(CoherentSpace, CoherentSpaceU.{u})).comp (stageSect n)

/-- Projection `CoherentSpaceU.{u} → StagePoset n` onto the first `n + 1` coordinates. -/
@[expose] def stageProjU (n : ℕ) : C(CoherentSpaceU.{u}, StagePoset n) :=
  (stageProj n).comp (⟨Homeomorph.ulift.{u, 0}, Homeomorph.ulift.{u, 0}.continuous⟩ :
    C(CoherentSpaceU.{u}, CoherentSpace))

/-- The filtered bar presheaf of spaces on `CoherentSpaceU.{u}`:
`U ↦ sHom(barSubPresheaf n (stageSectU n ⁻¹' U) C, stagePresheaf n)`. -/
def stageFilteredPresheaf (n : ℕ) (C : Finset (StrictChain n))
    (hC : IsDownwardClosedChains C) : (Opens CoherentSpaceU.{u})ᵒᵖ ⥤ SSet.{u} where
  obj U := presheafSHom (barSubPresheaf.{u} n (Opens.comap (stageSectU.{u} n) U.unop) C hC)
    (stagePresheaf.{u} n)
  map f := presheafSHomPre
    { app := fun _ ↦
        { app := fun _ ↦ TypeCat.ofHom fun x ↦
            ULift.up ⟨x.down.1, x.down.2.1,
              (Opens.comap_mono (stageSectU.{u} n) (leOfHom f.unop)) x.down.2.2.1,
              x.down.2.2.2⟩
          naturality := fun _ _ _ ↦ rfl }
      naturality := fun _ _ _ ↦ rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The full stage simplicial presheaf `stageStrictPresheaf n : (Opens CoherentSpaceU.{u})ᵒᵖ ⥤ SSet.{u}`
representing the `n`-th sheaf `F_n` of HTT Counterexample 6.5.4.5. -/
abbrev stageStrictPresheaf (n : ℕ) : (Opens CoherentSpaceU.{u})ᵒᵖ ⥤ SSet.{u} :=
  stageFilteredPresheaf.{u} n (allStrictChains n) (fun _ _ c' _ ↦ mem_allStrictChains c')

private theorem isOpen_coherentSpaceU_lower {U : Opens CoherentSpaceU.{u}} {a b : CoherentSpace}
    (hab : a ≤ b) (hb : ULift.up b ∈ U) : ULift.up a ∈ U := by
  let V : Opens CoherentSpace := (Homeomorph.ulift.{u, 0} (X := CoherentSpace)).opensCongr U
  have hV := V.isOpen
  rw [isOpen_pi_iff] at hV
  obtain ⟨I, W, hW, hsub⟩ := hV b hb
  refine hsub fun i hi ↦ ?_
  exact (hW i hi).1 (a i) (b i) (hab i) (hW i hi).2

private theorem stageSect_stageDrop_le (n : ℕ) (q : StagePoset (n + 1)) :
    stageSect n (stageDrop n q) ≤ stageSect (n + 1) q := by
  intro i
  change (if h : i < n + 1 then (stageDrop n q) ⟨i, h⟩ else ThreePt.x) ≤
    (if h : i < n + 1 + 1 then q ⟨i, h⟩ else ThreePt.x)
  split_ifs with h1 h2
  · exact le_refl _
  · omega
  · exact Or.inl rfl
  · exact le_refl _

private def barDropSimplex {n : ℕ} {U : Opens CoherentSpaceU.{u}} {p : (StagePoset (n + 1))ᵒᵖ}
    {e : SimplexCategoryᵒᵖ}
    (a : ((barSubPresheaf.{u} (n + 1) (Opens.comap (stageSectU.{u} (n + 1)) U) (allStrictChains (n + 1))
      (fun _ _ c' _ ↦ mem_allStrictChains c')).obj p).obj e) :
    ((barSubPresheaf.{u} n (Opens.comap (stageSectU.{u} n) U) (allStrictChains n)
      (fun _ _ c' _ ↦ mem_allStrictChains c')).obj (op (stageDrop n p.unop))).obj e :=
  ULift.up ⟨(stageDropOrderHom n).comp a.down.1,
    (stageDropOrderHom n).monotone a.down.2.1,
    isOpen_coherentSpaceU_lower (stageSect_stageDrop_le n _) a.down.2.2.1,
    mem_allStrictChains _⟩

private theorem stagePresheafStep_naturality_simplicial (n : ℕ) (p : (StagePoset (n + 1))ᵒᵖ)
    {e₁ e₂ : SimplexCategoryᵒᵖ} (φ : e₁ ⟶ e₂)
    (v : ((stagePresheaf.{u} n).obj (op (stageDrop n p.unop))).obj e₁) :
    ((stagePresheafStep.{u} n).app p).app e₂
        (((stagePresheaf.{u} n).obj (op (stageDrop n p.unop))).map φ v) =
      ((stagePresheaf.{u} (n + 1)).obj p).map φ (((stagePresheafStep.{u} n).app p).app e₁ v) :=
  Subtype.ext <| by
    let f1 := ((octaNerve.{u} n (octaSubset n (stageDrop n p.unop))).map φ : _ → _)
    let f2 := ((octaNerveCastSucc.{u} (fun _ hv ↦ octaCastSucc_mem_octaSubset p.unop hv)).app e₂ : _ → _)
    let g1 := ((octaNerveCastSucc.{u} (fun _ hv ↦ octaCastSucc_mem_octaSubset p.unop hv)).app e₁ : _ → _)
    let g2 := ((octaNerve.{u} (n + 1) (octaSubset (n + 1) p.unop)).map φ : _ → _)
    change Finsupp.mapDomain f2 (Finsupp.mapDomain f1 v.1) =
      Finsupp.mapDomain g2 (Finsupp.mapDomain g1 v.1)
    rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    rfl

private theorem stagePresheafStep_naturality_poset (n : ℕ) {p₁ p₂ : (StagePoset (n + 1))ᵒᵖ}
    (ψ : p₁ ⟶ p₂) (e : SimplexCategoryᵒᵖ)
    (v : ((stagePresheaf.{u} n).obj (op (stageDrop n p₁.unop))).obj e) :
    ((stagePresheafStep.{u} n).app p₂).app e
        (((stagePresheaf.{u} n).map ((stageDropFunctor n).map ψ)).app e v) =
      ((stagePresheaf.{u} (n + 1)).map ψ).app e (((stagePresheafStep.{u} n).app p₁).app e v) :=
  Subtype.ext <| by
    let f1 := ((octaNerveIncl.{u}
      (octaSubset_mono (p := stageDrop n p₂.unop) (q := stageDrop n p₁.unop)
        (fun i ↦ le_of_stageHom ψ.unop i.castSucc))).app e : _ → _)
    let f2 := ((octaNerveCastSucc.{u} (fun _ hv ↦ octaCastSucc_mem_octaSubset p₂.unop hv)).app e : _ → _)
    let g1 := ((octaNerveCastSucc.{u} (fun _ hv ↦ octaCastSucc_mem_octaSubset p₁.unop hv)).app e : _ → _)
    let g2 := ((octaNerveIncl.{u} (octaSubset_mono (le_of_stageHom ψ.unop))).app e : _ → _)
    change Finsupp.mapDomain f2 (Finsupp.mapDomain f1 v.1) =
      Finsupp.mapDomain g2 (Finsupp.mapDomain g1 v.1)
    rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    rfl

/-- The strict transition map `stageStrictPresheaf n ⟶ stageStrictPresheaf (n + 1)`. -/
def stageStrictPresheafStep (n : ℕ) :
    stageStrictPresheaf.{u} n ⟶ stageStrictPresheaf.{u} (n + 1) where
  app U :=
    { app := fun d ↦ TypeCat.ofHom fun α ↦
        show ((presheafSHom (barSubPresheaf.{u} (n + 1) (Opens.comap (stageSectU.{u} (n + 1)) U.unop)
            (allStrictChains (n + 1)) (fun _ _ c' _ ↦ mem_allStrictChains c'))
            (stagePresheaf.{u} (n + 1))).obj d) from
        ⟨fun p e x ↦ ((stagePresheafStep.{u} n).app p).app e
            (α.1 (op (stageDrop n p.unop)) e (barDropSimplex x.1, x.2)),
         fun p _ _ φ a t ↦ by
           have hnat1 := α.2.1 (op (stageDrop n p.unop)) φ (barDropSimplex a) t
           have hnat2 := stagePresheafStep_naturality_simplicial n p φ
             (α.1 (op (stageDrop n p.unop)) _ (barDropSimplex a, t))
           dsimp only
           have hbd : barDropSimplex (((barSubPresheaf.{u} (n + 1) _ _ _).obj p).map φ a) =
               ((barSubPresheaf.{u} n _ _ _).obj (op (stageDrop n p.unop))).map φ
                 (barDropSimplex a) := rfl
           rw [hbd, hnat1]
           exact hnat2,
         fun {p₁ p₂} ψ e a t ↦ by
           have hnat1 := α.2.2 ((stageDropFunctor n).map ψ) e (barDropSimplex a) t
           dsimp only [stageDropFunctor] at hnat1
           have hnat2 := stagePresheafStep_naturality_poset n ψ e
             (α.1 (op (stageDrop n p₁.unop)) e (barDropSimplex a, t))
           dsimp only
           have hbd : barDropSimplex (((barSubPresheaf.{u} (n + 1) _ _ _).map ψ).app e a) =
               ((barSubPresheaf.{u} n _ _ _).map ((stageDropFunctor n).map ψ)).app e
                 (barDropSimplex a) := rfl
           rw [hbd]
           dsimp only [stageDropFunctor]
           rw [hnat1]
           exact hnat2⟩
      naturality := fun _ _ _ ↦ rfl }
  naturality _ _ _ := rfl

/-! #### Empty global sections of every stage `F_n` -/

/-- Pad `p : StagePoset m` with `ThreePt.y` in coordinates `m + 1, ..., n`. -/
private def padY {n m : ℕ} (_hm : m ≤ n) : StagePoset m →o StagePoset n where
  toFun p j := if h : j.1 ≤ m then p ⟨j.1, Nat.lt_succ_of_le h⟩ else ThreePt.y
  monotone' _ _ hpq j := by
    dsimp only
    split_ifs with h
    · exact hpq ⟨j.1, Nat.lt_succ_of_le h⟩
    · exact le_refl _

/-- The `(m + 1)`-simplex in `StagePoset m` associated to a permutation `σ : Equiv.Perm (Fin (m + 1))`
and sign vector `ε : Fin (m + 1) → Bool`, turning coordinates from `x` to `y/z` in order `σ(0), ..., σ(m)`. -/
private def cubeSimplex (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))) (ε : Fin (m + 1) → Bool) :
    Fin (m + 2) →o StagePoset m where
  toFun r j := if (σ.symm j).1 < r.1 then (if ε j then ThreePt.y else ThreePt.z) else ThreePt.x
  monotone' r₁ r₂ hr j := by
    dsimp only
    by_cases h1 : (σ.symm j).1 < r₁.1
    · simp [h1, lt_of_lt_of_le h1 hr]
    · simp [h1]; exact Or.inl rfl

/-- Indicator `m`-cochain `ω^(m) : (octaNerve n Set.univ) _⦋m⦌ → ZMod 2` picking out the single
`m`-simplex `i ↦ ⟨i, true⟩` (with `i : Fin (m + 1)` cast into `Fin (n + 1)`). -/
private def octaOmega {n m : ℕ} (hm : m ≤ n)
    (s : (octaNerve.{u} n Set.univ) _⦋m⦌) : ZMod 2 := by
  classical
  exact if ∀ i : Fin (m + 1), s.down.1 i = ⟨Fin.castLE (Nat.succ_le_succ hm) i, true⟩ then 1 else 0

private theorem octaOmega_eq_one {n m : ℕ} (hm : m ≤ n)
    (s : (octaNerve.{u} n Set.univ) _⦋m⦌)
    (h : ∀ i : Fin (m + 1), s.down.1 i = ⟨Fin.castLE (Nat.succ_le_succ hm) i, true⟩) :
    octaOmega hm s = 1 := by
  classical
  simp [octaOmega, h]

private theorem octaOmega_eq_zero {n m : ℕ} (hm : m ≤ n)
    (s : (octaNerve.{u} n Set.univ) _⦋m⦌)
    (h : ¬∀ i : Fin (m + 1), s.down.1 i = ⟨Fin.castLE (Nat.succ_le_succ hm) i, true⟩) :
    octaOmega hm s = 0 := by
  classical
  simp [octaOmega, h]

private def octaOmegaLin {n m : ℕ} (hm : m ≤ n) :
    ((octaNerve.{u} n Set.univ) _⦋m⦌ →₀ ZMod 2) →+ ZMod 2 where
  toFun v := v.sum fun s c ↦ c * octaOmega hm s
  map_zero' := by simp
  map_add' x y := Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

private theorem octaOmegaLin_single {n m : ℕ} (hm : m ≤ n)
    (s : (octaNerve.{u} n Set.univ) _⦋m⦌) (c : ZMod 2) :
    octaOmegaLin hm (Finsupp.single s c) = c * octaOmega hm s :=
  Finsupp.sum_single_index (h := fun s c ↦ c * octaOmega hm s) (zero_mul _)

private theorem octaOmegaLin_mapDomain_δ {n m : ℕ} (hm : m ≤ n) (t : Fin (m + 2))
    (v : (octaNerve.{u} n Set.univ) _⦋m + 1⦌ →₀ ZMod 2) :
    octaOmegaLin hm (Finsupp.mapDomain ((octaNerve.{u} n Set.univ).δ t) v) =
      v.sum fun s c ↦ c * octaOmega hm ((octaNerve.{u} n Set.univ).δ t s) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [Finsupp.mapDomain_add, map_add, hx, hy,
      Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
  | single s c =>
    rw [Finsupp.mapDomain_single, octaOmegaLin_single, Finsupp.sum_single_index (zero_mul _)]

/-- Cocycle condition in degree `m`: for any `(m + 1)`-simplex `g` of `octaNerve n Set.univ` whose
vertices all satisfy `(g i).coord.1 ≤ m`, `∑ t, octaOmega hm (δ t g) = 0`. -/
private theorem sum_octaOmega_δ_eq_zero_of_le {n m : ℕ} (hm : m ≤ n)
    (g : (octaNerve.{u} n Set.univ) _⦋m + 1⦌)
    (hle : ∀ i : Fin (m + 2), (g.down.1 i).coord.1 ≤ m) :
    ∑ t : Fin (m + 2), octaOmega hm ((octaNerve.{u} n Set.univ).δ t g) = 0 := by
  classical
  by_cases hex : ∃ t : Fin (m + 2),
      ∀ i : Fin (m + 1), g.down.1 (t.succAbove i) = ⟨Fin.castLE (Nat.succ_le_succ hm) i, true⟩
  · obtain ⟨t₀, ht₀⟩ := hex
    let j₀ : Fin (m + 1) := ⟨(g.down.1 t₀).coord.1, Nat.lt_succ_of_le (hle t₀)⟩
    let u : Fin (m + 2) := t₀.succAbove j₀
    have hu_ne : u ≠ t₀ := Fin.succAbove_ne t₀ j₀
    have hgu : g.down.1 u = ⟨Fin.castLE (Nat.succ_le_succ hm) j₀, true⟩ := ht₀ j₀
    have hgt0_eq : g.down.1 t₀ = g.down.1 u := by
      rcases le_total t₀ u with hle' | hle'
      · have hm' := g.down.1.monotone hle'
        rcases hm' with hlt | ⟨hc, hs⟩
        · rw [hgu] at hlt; exact (lt_irrefl j₀.1 hlt).elim
        · exact OctaPoset.ext hc hs
      · have hm' := g.down.1.monotone hle'
        rcases hm' with hlt | ⟨hc, hs⟩
        · rw [hgu] at hlt; exact (lt_irrefl j₀.1 hlt).elim
        · exact (OctaPoset.ext hc hs).symm
    have hadj : ∀ k : Fin (m + 2), k ≠ t₀ → k ≠ u → (k < t₀ ↔ k < u) := by
      intro k hkt hku
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hkt
      have hi_ne : i ≠ j₀ := fun h ↦ hku (congrArg t₀.succAbove h)
      constructor
      · intro hlt
        by_contra hge
        have hlt' : u < t₀.succAbove i := lt_of_le_of_ne (not_lt.mp hge) hku.symm
        have h1 : j₀ < i := Fin.succAbove_lt_succAbove_iff.mp hlt'
        have h2 := g.down.1.monotone (le_of_lt hlt)
        rw [ht₀ i, hgt0_eq, hgu] at h2
        rcases h2 with hlt'' | ⟨hc, _⟩
        · exact not_lt.mpr (le_of_lt h1) hlt''
        · exact hi_ne (Fin.ext (show i.1 = j₀.1 from congrArg (fun v : Fin (n + 1) ↦ v.1) hc))
      · intro hlt
        by_contra hge
        have hlt' : t₀ < t₀.succAbove i := lt_of_le_of_ne (not_lt.mp hge) hkt.symm
        have h1 : i < j₀ := Fin.succAbove_lt_succAbove_iff.mp hlt
        have h2 := g.down.1.monotone (le_of_lt hlt')
        rw [ht₀ i, hgt0_eq, hgu] at h2
        rcases h2 with hlt'' | ⟨hc, _⟩
        · exact not_lt.mpr (le_of_lt h1) hlt''
        · exact hi_ne (Fin.ext (show j₀.1 = i.1 from congrArg (fun v : Fin (n + 1) ↦ v.1) hc)).symm
    have hu_eq : ∀ i : Fin (m + 1),
        g.down.1 (u.succAbove i) = ⟨Fin.castLE (Nat.succ_le_succ hm) i, true⟩ := by
      intro i
      have hEq_val : g.down.1 (u.succAbove i) = g.down.1 (t₀.succAbove i) := by
        by_cases h1 : u.succAbove i = t₀
        · rw [h1, hgt0_eq]
          have h2 : i = j₀ := by
            rcases lt_or_gt_of_ne hu_ne with hlt | hgt
            · have hu_val : u.1 < t₀.1 := hlt
              have hno : ∀ k : Fin (m + 2), ¬(u < k ∧ k < t₀) := fun k ⟨h1', h2'⟩ ↦
                not_lt.mpr (le_of_lt h1') ((hadj k (ne_of_lt h2') (ne_of_gt h1')).mp h2')
              have ht0_succ : t₀.1 = u.1 + 1 := by
                by_contra hne
                have hlt2 : u.1 + 1 < t₀.1 := by omega
                exact hno ⟨u.1 + 1, by omega⟩ ⟨by change u.1 < u.1 + 1; omega, hlt2⟩
              have hi_val : i.1 = u.1 := by
                by_cases hiu : i.castSucc < u
                · rw [Fin.succAbove_of_castSucc_lt _ _ hiu] at h1
                  have : i.1 < u.1 := hiu
                  have : i.1 = t₀.1 := congrArg Fin.val h1
                  omega
                · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hiu)] at h1
                  have : i.1 + 1 = t₀.1 := congrArg Fin.val h1
                  omega
              have hj0_val : j₀.1 = u.1 := by
                have hju : j₀.castSucc < t₀ := by
                  by_contra hge
                  have hu_val' : (t₀.succAbove j₀).1 < t₀.1 := hu_val
                  rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hge)] at hu_val'
                  have : j₀.1 + 1 < t₀.1 := hu_val'
                  have : t₀.1 ≤ j₀.1 := not_lt.mp hge
                  omega
                have hu' : u = j₀.castSucc := Fin.succAbove_of_castSucc_lt _ _ hju
                exact (congrArg Fin.val hu').symm
              exact Fin.ext (hi_val.trans hj0_val.symm)
            · have ht_val : t₀.1 < u.1 := hgt
              have hno : ∀ k : Fin (m + 2), ¬(t₀ < k ∧ k < u) := fun k ⟨h1', h2'⟩ ↦
                not_lt.mpr (le_of_lt h1') ((hadj k (ne_of_gt h1') (ne_of_lt h2')).mpr h2')
              have hu_succ : u.1 = t₀.1 + 1 := by
                by_contra hne
                have hlt2 : t₀.1 + 1 < u.1 := by omega
                exact hno ⟨t₀.1 + 1, by omega⟩ ⟨by change t₀.1 < t₀.1 + 1; omega, hlt2⟩
              have hi_val : i.1 = t₀.1 := by
                by_cases hiu : i.castSucc < u
                · rw [Fin.succAbove_of_castSucc_lt _ _ hiu] at h1
                  exact congrArg Fin.val h1
                · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hiu)] at h1
                  have : i.1 + 1 = t₀.1 := congrArg Fin.val h1
                  have : u.1 ≤ i.1 := not_lt.mp hiu
                  omega
              have hj0_val : j₀.1 = t₀.1 := by
                by_cases hjt : j₀.castSucc < t₀
                · have hu' : u = j₀.castSucc := Fin.succAbove_of_castSucc_lt _ _ hjt
                  have : u.1 < t₀.1 := hu' ▸ hjt
                  omega
                · have hu' : u = j₀.succ := Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hjt)
                  have : u.1 = j₀.1 + 1 := congrArg Fin.val hu'
                  omega
              exact Fin.ext (hi_val.trans hj0_val.symm)
          rw [h2]
        · have hEq_idx : u.succAbove i = t₀.succAbove i := by
            by_cases hlt : u.succAbove i < t₀
            · have hlt' : u.succAbove i < u :=
                (hadj (u.succAbove i) h1 (Fin.succAbove_ne u i)).mp hlt
              have hiu : i.castSucc < u := by
                by_contra hge
                rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hge)] at hlt'
                have : u.1 ≤ i.1 := not_lt.mp hge
                have : i.1 + 1 < u.1 := hlt'
                omega
              have h1' : u.succAbove i = i.castSucc := Fin.succAbove_of_castSucc_lt _ _ hiu
              have hit : i.castSucc < t₀ := h1' ▸ hlt
              rw [h1', Fin.succAbove_of_castSucc_lt _ _ hit]
            · have hgt : t₀ < u.succAbove i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h1)
              have hgt' : u < u.succAbove i := by
                by_contra hle'
                have hlt' : u.succAbove i < u :=
                  lt_of_le_of_ne (not_lt.mp hle') (Fin.succAbove_ne u i)
                exact not_lt.mpr (le_of_lt hgt)
                  ((hadj (u.succAbove i) h1 (Fin.succAbove_ne u i)).mpr hlt')
              have hiu : u ≤ i.castSucc := by
                by_contra hlt'
                rw [Fin.succAbove_of_castSucc_lt _ _ (not_le.mp hlt')] at hgt'
                exact not_lt.mpr (le_of_lt hgt') (not_le.mp hlt')
              have h1' : u.succAbove i = i.succ := Fin.succAbove_of_le_castSucc _ _ hiu
              have hit : t₀ ≤ i.castSucc := by
                by_contra hlt'
                have hlt1 : i.castSucc < t₀ := not_le.mp hlt'
                by_cases hic : i.castSucc = u
                · have hlt_u : u < t₀ := hic ▸ hlt1
                  have hlt2 : t₀ < i.succ := h1' ▸ hgt
                  have h1_u : u.1 = i.1 := congrArg Fin.val hic.symm
                  have h2_u : u.1 < t₀.1 := hlt_u
                  have h3_u : t₀.1 < i.1 + 1 := hlt2
                  omega
                · exact not_lt.mpr hiu ((hadj i.castSucc (ne_of_lt hlt1) hic).mp hlt1)
              rw [h1', Fin.succAbove_of_le_castSucc _ _ hit]
          rw [hEq_idx]
      rw [hEq_val, ht₀ i]
    have hunique : ∀ t : Fin (m + 2),
        (∀ i : Fin (m + 1), g.down.1 (t.succAbove i) = ⟨Fin.castLE (Nat.succ_le_succ hm) i, true⟩) →
          t = t₀ ∨ t = u := by
      intro t ht
      by_contra hne
      push Not at hne
      obtain ⟨hnt0, hnu⟩ := hne
      obtain ⟨i₁, hi₁⟩ := Fin.exists_succAbove_eq hnt0.symm
      obtain ⟨i₂, hi₂⟩ := Fin.exists_succAbove_eq hnu.symm
      have hi_ne : i₁ ≠ i₂ := fun h ↦ hu_ne (hi₂.symm.trans (h ▸ hi₁))
      have h1 := ht i₁; rw [hi₁] at h1
      have h2 := ht i₂; rw [hi₂] at h2
      rw [hgt0_eq] at h1
      have hEq : (⟨Fin.castLE (Nat.succ_le_succ hm) i₁, true⟩ : OctaPoset n) =
          ⟨Fin.castLE (Nat.succ_le_succ hm) i₂, true⟩ := h1.symm.trans h2
      exact hi_ne (Fin.ext (congrArg (fun v : OctaPoset n ↦ v.coord.1) hEq))
    have hterm : ∀ t : Fin (m + 2),
        octaOmega hm ((octaNerve.{u} n Set.univ).δ t g) = if t = t₀ ∨ t = u then 1 else 0 := by
      intro t
      split_ifs with h2
      · rcases h2 with rfl | rfl
        · exact octaOmega_eq_one hm _ ht₀
        · exact octaOmega_eq_one hm _ hu_eq
      · exact octaOmega_eq_zero hm _ fun h1 ↦ h2 (hunique t h1)
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hfilt : (Finset.univ.filter (fun t : Fin (m + 2) ↦ t = t₀ ∨ t = u)) = {t₀, u} := by
      ext t; simp
    rw [hfilt, Finset.sum_pair hu_ne.symm]
    decide
  · apply Finset.sum_eq_zero
    intro t _
    exact octaOmega_eq_zero hm _ fun h ↦ hex ⟨t, h⟩

/-- Coboundary identity on the upper cone `octaSubset n (padY hm' ⊥)`:
for any `(m' + 1)`-simplex `g` supported in `octaSubset n (padY hm' (fun _ ↦ ThreePt.x))`,
`octaOmega hm g = ∑ t, octaOmega hm' (δ t g)`. -/
private theorem octaOmega_eq_sum_δ_on_cone {n m' : ℕ} (hm : m' + 1 ≤ n)
    (g : (octaNerve.{u} n Set.univ) _⦋m' + 1⦌)
    (hsupp : ∀ i : Fin (m' + 2),
      g.down.1 i ∈ octaSubset n (padY (Nat.le_of_succ_le hm) (fun _ ↦ ThreePt.x))) :
    octaOmega hm g =
      ∑ t : Fin (m' + 2), octaOmega (Nat.le_of_succ_le hm) ((octaNerve.{u} n Set.univ).δ t g) := by
  classical
  have hm' : m' ≤ n := Nat.le_of_succ_le hm
  let topV : OctaPoset n := ⟨⟨m' + 1, Nat.lt_succ_of_le hm⟩, true⟩
  have hmem_iff : ∀ v ∈ octaSubset n (padY hm' (fun _ ↦ ThreePt.x)),
      v.coord.1 ≤ m' ∨ v = topV := by
    intro v hv
    by_cases hle : v.coord.1 ≤ m'
    · exact Or.inl hle
    · right
      have hge : m' + 1 ≤ v.coord.1 := Nat.succ_le_of_lt (not_le.mp hle)
      have hEqc : v.coord.1 = m' + 1 := by
        by_contra hne
        have hgt : m' + 1 < v.coord.1 := lt_of_le_of_ne hge (Ne.symm hne)
        have hpx := hv.1 ⟨m' + 1, Nat.lt_succ_of_le hm⟩ hgt
        have hpy' : padY hm' (fun _ ↦ ThreePt.x) ⟨m' + 1, Nat.lt_succ_of_le hm⟩ = ThreePt.y := by
          change (if h : m' + 1 ≤ m' then _ else ThreePt.y) = ThreePt.y
          simp
        rw [hpy'] at hpx
        exact ThreePt.noConfusion hpx
      have hv2 := hv.2
      have hpy : padY hm' (fun _ ↦ ThreePt.x) v.coord = ThreePt.y := by
        change (if h : v.coord.1 ≤ m' then _ else ThreePt.y) = ThreePt.y
        simp [hEqc]
      rw [hpy] at hv2
      have hs : v.side = true := by
        rcases hv2 with h | ⟨hs, _⟩ | ⟨_, h⟩
        · exact ThreePt.noConfusion h
        · exact hs
        · exact ThreePt.noConfusion h
      exact OctaPoset.ext (Fin.ext hEqc) hs
  by_cases hlast : g.down.1 (Fin.last (m' + 1)) = topV
  · have hother : ∀ t : Fin (m' + 2), t ≠ Fin.last (m' + 1) →
        octaOmega hm' ((octaNerve.{u} n Set.univ).δ t g) = 0 := by
      intro t ht
      refine octaOmega_eq_zero hm' _ fun hall ↦ ?_
      have hspec : g.down.1 (t.succAbove (Fin.last m')) =
          ⟨Fin.castLE (Nat.succ_le_succ hm') (Fin.last m'), true⟩ := hall (Fin.last m')
      have hsucc : t.succAbove (Fin.last m') = Fin.last (m' + 1) := by
        obtain ⟨t', rfl⟩ := Fin.exists_castSucc_eq.mpr ht
        rw [Fin.succAbove_of_le_castSucc]
        · rfl
        · exact Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last t')
      rw [hsucc, hlast] at hspec
      have : m' + 1 = m' := congrArg (fun v : OctaPoset n ↦ v.coord.1) hspec
      omega
    rw [Finset.sum_eq_single (Fin.last (m' + 1)) (fun t _ ht ↦ hother t ht)
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    have hiff : (∀ i : Fin (m' + 2), g.down.1 i = ⟨Fin.castLE (Nat.succ_le_succ hm) i, true⟩) ↔
        (∀ i : Fin (m' + 1), g.down.1 ((Fin.last (m' + 1)).succAbove i) =
          ⟨Fin.castLE (Nat.succ_le_succ hm') i, true⟩) := by
      constructor
      · intro h i
        rw [Fin.succAbove_last, h i.castSucc]
        exact OctaPoset.ext (Fin.ext rfl) rfl
      · intro h i
        by_cases hi : i = Fin.last (m' + 1)
        · subst hi; exact hlast
        · obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hi
          have hi' := h i'
          rw [Fin.succAbove_last] at hi'
          rw [hi']
          exact OctaPoset.ext (Fin.ext rfl) rfl
    by_cases h1 : ∀ i : Fin (m' + 2), g.down.1 i = ⟨Fin.castLE (Nat.succ_le_succ hm) i, true⟩
    · rw [octaOmega_eq_one hm _ h1, octaOmega_eq_one hm' _ (hiff.mp h1)]
    · rw [octaOmega_eq_zero hm _ h1, octaOmega_eq_zero hm' _ (fun h2 ↦ h1 (hiff.mpr h2))]
  · have hle_all : ∀ i : Fin (m' + 2), (g.down.1 i).coord.1 ≤ m' := by
      intro i
      rcases hmem_iff _ (hsupp i) with hle | heq
      · exact hle
      · exfalso; apply hlast
        have hm1 := g.down.1.monotone (Fin.le_last i)
        rw [heq] at hm1
        rcases hmem_iff _ (hsupp (Fin.last (m' + 1))) with hle2 | heq2
        · rcases hm1 with hlt | ⟨hc, _⟩
          · change m' + 1 < _ at hlt; omega
          · have : m' + 1 = (g.down.1 (Fin.last (m' + 1))).coord.1 := congrArg Fin.val hc
            omega
        · exact heq2
    rw [sum_octaOmega_δ_eq_zero_of_le hm' g hle_all]
    exact octaOmega_eq_zero hm _ fun hall ↦ hlast (hall (Fin.last (m' + 1)))

/-- Helper: a `ZMod 2` sum over `α` invariant under a fixed-point-free involution `ι : α → α`
vanishes. -/
private theorem sum_eq_zero_of_involution {α : Type*} [Fintype α] [DecidableEq α]
    (ι : α → α) (hinv : ∀ a, ι (ι a) = a) (hfix : ∀ a, ι a ≠ a)
    (f : α → ZMod 2) (hf : ∀ a, f (ι a) = f a) :
    ∑ a : α, f a = 0 := by
  classical
  have hgen : ∀ (S : Finset α), (∀ a ∈ S, ι a ∈ S) → ∑ a ∈ S, f a = 0 := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
      intro hS
      by_cases hne : S.Nonempty
      · obtain ⟨a, ha⟩ := hne
        let S' := (S.erase a).erase (ι a)
        have hsub : S' ⊂ S :=
          lt_of_le_of_lt (Finset.erase_subset _ _) (Finset.erase_ssubset ha)
        have hS' : ∀ b ∈ S', ι b ∈ S' := by
          intro b hb
          simp only [S', Finset.mem_erase] at hb ⊢
          refine ⟨fun h ↦ hb.2.1 (by rw [← hinv b, h, hinv a]),
                  fun h ↦ hb.1 (by rw [← hinv b, h]),
                  hS b hb.2.2⟩
        have hsum_eq : ∑ b ∈ S, f b = f a + f (ι a) + ∑ b ∈ S', f b := by
          have h1 : ∑ b ∈ S, f b = f a + ∑ b ∈ S.erase a, f b := (Finset.add_sum_erase S f ha).symm
          have hia : ι a ∈ S.erase a := Finset.mem_erase.mpr ⟨hfix a, hS a ha⟩
          have h2 : ∑ b ∈ S.erase a, f b = f (ι a) + ∑ b ∈ S', f b :=
            (Finset.add_sum_erase (S.erase a) f hia).symm
          rw [h1, h2, add_assoc]
        rw [hsum_eq, ih S' hsub hS', add_zero, hf a]
        have : ∀ c : ZMod 2, c + c = 0 := by decide
        exact this _
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
  exact hgen Finset.univ (fun _ _ ↦ Finset.mem_univ _)

/-- **Empty global sections of every stage `F_n`**: for every `n : ℕ`, the global sections
`(stageStrictPresheaf n).obj (op ⊤)` have NO vertices (`IsEmpty`). -/
theorem isEmpty_stageStrictPresheaf_top (n : ℕ) :
    IsEmpty (((stageStrictPresheaf.{u} n).obj (op ⊤)) _⦋0⦌) := by
  classical
  refine ⟨fun α ↦ ?_⟩
  let botP : StagePoset n := fun _ ↦ ThreePt.x
  let t0 : ∀ (k : ℕ), (Δ[0] : SSet.{u}) _⦋k⦌ := fun k ↦
    stdSimplex.objMk (OrderHom.const (Fin (k + 1)) (0 : Fin 1))
  let mkBar (k : ℕ) (p : StagePoset n) (f : Fin (k + 1) →o StagePoset n) (hp : p ≤ f 0) :
      ((barSubPresheaf.{u} n (Opens.comap (stageSectU.{u} n) ⊤) (allStrictChains n)
        (fun _ _ c' _ ↦ mem_allStrictChains c')).obj (op p)) _⦋k⦌ :=
    ULift.up ⟨f, hp, trivial, mem_allStrictChains _⟩
  let Φ (k : ℕ) (f : Fin (k + 1) →o StagePoset n) :
      (affineF2 (octaNerve.{u} n Set.univ)) _⦋k⦌ :=
    (affineF2Map (octaNerveIncl (Set.subset_univ _))).app (op ⦋k⦌)
      (α.1 (op botP) (op ⦋k⦌) (mkBar k botP f (fun _ ↦ Or.inl rfl), t0 k))
  have hΦ_δ : ∀ {k : ℕ} (t : Fin (k + 2)) (f : Fin (k + 2) →o StagePoset n),
      (affineF2 (octaNerve.{u} n Set.univ)).δ t (Φ (k + 1) f) =
        Φ k (f.comp (SimplexCategory.δ t).toOrderHom) := by
    intro k t f
    apply Subtype.ext
    have hnat1 := α.2.1 (op botP) (SimplexCategory.δ t).op
      (mkBar (k + 1) botP f (fun _ ↦ Or.inl rfl)) (t0 (k + 1))
    have ht0 : (Δ[0] : SSet.{u}).map (SimplexCategory.δ t).op (t0 (k + 1)) = t0 k := by
      apply stdSimplex.objEquiv.injective; ext i
      exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
    rw [ht0] at hnat1
    change Finsupp.mapDomain _ (Finsupp.mapDomain _ _) = Finsupp.mapDomain _ _
    rw [← Finsupp.mapDomain_comp]
    have h1 : (α.1 (op botP) (op ⦋k⦌)
        (mkBar k botP (f.comp (SimplexCategory.δ t).toOrderHom) (fun _ ↦ Or.inl rfl), t0 k)) =
      ((stagePresheaf.{u} n).obj (op botP)).map (SimplexCategory.δ t).op
        (α.1 (op botP) (op ⦋k + 1⦌)
          (mkBar (k + 1) botP f (fun _ ↦ Or.inl rfl), t0 (k + 1))) := hnat1
    rw [h1]
    change Finsupp.mapDomain _ _ = Finsupp.mapDomain _ (Finsupp.mapDomain _ _)
    rw [← Finsupp.mapDomain_comp]
    rfl
  have hΦ_supp : ∀ {k : ℕ} (f : Fin (k + 1) →o StagePoset n)
      (s : (octaNerve.{u} n Set.univ) _⦋k⦌), s ∈ (Φ k f).1.support →
      ∀ (i : Fin (k + 1)), s.down.1 i ∈ octaSubset n (f 0) := by
    intro k f s hs i
    have hnat := α.2.2 (stageHomOfLE (fun _ ↦ Or.inl rfl : botP ≤ f 0)).op (op ⦋k⦌)
      (mkBar k (f 0) f (le_refl _)) (t0 k)
    have hEq : (Φ k f).1 =
        Finsupp.mapDomain ((octaNerveIncl (Set.subset_univ _)).app (op ⦋k⦌))
          (α.1 (op (f 0)) (op ⦋k⦌) (mkBar k (f 0) f (le_refl _), t0 k)).1 := by
      change Finsupp.mapDomain _ (α.1 (op botP) (op ⦋k⦌) _).1 = _
      have hbar : ((barSubPresheaf.{u} n (Opens.comap (stageSectU.{u} n) ⊤) (allStrictChains n)
            (fun _ _ c' _ ↦ mem_allStrictChains c')).map
          (stageHomOfLE (fun _ ↦ Or.inl rfl : botP ≤ f 0)).op).app (op ⦋k⦌)
          (mkBar k (f 0) f (le_refl _)) = mkBar k botP f (fun _ ↦ Or.inl rfl) := rfl
      rw [← hbar, hnat]
      change Finsupp.mapDomain _ (Finsupp.mapDomain _ _) = _
      rw [← Finsupp.mapDomain_comp]
      rfl
    rw [hEq] at hs
    obtain ⟨s', _, hs'⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hs)
    have : s.down.1 i = s'.down.1 i := congrArg (fun u ↦ u.down.1 i) hs'.symm
    rw [this]
    exact s'.down.2 i
  let S (m : ℕ) (hm : m ≤ n) : ZMod 2 :=
    ∑ σ : Equiv.Perm (Fin (m + 1)), ∑ ε : Fin (m + 1) → Bool,
      octaOmegaLin hm (Φ m ((padY hm).comp ((cubeSimplex m σ ε).comp (SimplexCategory.δ 0).toOrderHom))).1
  have hcancel : ∀ (m : ℕ) (hm : m ≤ n),
      ∑ σ : Equiv.Perm (Fin (m + 1)), ∑ ε : Fin (m + 1) → Bool,
        ∑ t : Fin (m + 2),
          octaOmegaLin hm (Φ m ((padY hm).comp ((cubeSimplex m σ ε).comp (SimplexCategory.δ t).toOrderHom))).1 =
        S m hm := by
    intro m hm
    trans (∑ t : Fin (m + 2),
      ∑ σ : Equiv.Perm (Fin (m + 1)), ∑ ε : Fin (m + 1) → Bool,
        octaOmegaLin hm (Φ m ((padY hm).comp ((cubeSimplex m σ ε).comp (SimplexCategory.δ t).toOrderHom))).1)
    · trans (∑ σ : Equiv.Perm (Fin (m + 1)), ∑ t : Fin (m + 2), ∑ ε : Fin (m + 1) → Bool,
          octaOmegaLin hm (Φ m ((padY hm).comp ((cubeSimplex m σ ε).comp (SimplexCategory.δ t).toOrderHom))).1)
      · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      · exact Finset.sum_comm
    · rw [Finset.sum_eq_single (0 : Fin (m + 2))]
      · intro t _ ht0
        by_cases hlast : t = Fin.last (m + 1)
        · subst hlast
          refine Finset.sum_eq_zero fun σ _ ↦ ?_
          let ι : (Fin (m + 1) → Bool) → (Fin (m + 1) → Bool) :=
            fun ε ↦ Function.update ε (σ (Fin.last m)) (!(ε (σ (Fin.last m))))
          refine sum_eq_zero_of_involution ι (fun ε ↦ ?_) (fun ε h ↦ ?_) _ (fun ε ↦ ?_)
          · ext j
            by_cases hj : j = σ (Fin.last m)
            · subst hj; simp [ι]
            · simp [ι, hj]
          · have := congrFun h (σ (Fin.last m))
            simp [ι] at this
          · congr 4
            apply OrderHom.ext; funext s; ext j
            change (if (σ.symm j).1 < ((Fin.last (m + 1)).succAbove s).1 then
              (if ι ε j then ThreePt.y else ThreePt.z) else ThreePt.x) =
              (if (σ.symm j).1 < ((Fin.last (m + 1)).succAbove s).1 then
              (if ε j then ThreePt.y else ThreePt.z) else ThreePt.x)
            rw [Fin.succAbove_last]
            by_cases hj : j = σ (Fin.last m)
            · subst hj
              have hlt : ¬((σ.symm (σ (Fin.last m))).1 < s.castSucc.1) := by
                rw [Equiv.symm_apply_apply]
                change ¬(m < s.1)
                omega
              rw [ite_eq_right_iff.mpr (fun h ↦ (hlt h).elim),
                  ite_eq_right_iff.mpr (fun h ↦ (hlt h).elim)]
            · simp [ι, hj]
        · have ht_pos : 0 < t.1 := Nat.pos_of_ne_zero (fun h ↦ ht0 (Fin.ext h))
          have ht_lt : t.1 < m + 1 := lt_of_le_of_ne (Nat.le_of_lt_succ t.2) (fun h ↦ hlast (Fin.ext h))
          let a : Fin (m + 1) := ⟨t.1 - 1, by omega⟩
          let b : Fin (m + 1) := ⟨t.1, ht_lt⟩
          have hab : a ≠ b := fun h ↦ by
            have := congrArg Fin.val h; change t.1 - 1 = t.1 at this; omega
          let τ : Equiv.Perm (Fin (m + 1)) := Equiv.swap a b
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun ε _ ↦ ?_
          refine sum_eq_zero_of_involution (fun σ ↦ σ * τ)
            (fun σ ↦ by simp [mul_assoc, τ])
            (fun σ h ↦ by
              have : τ = 1 := mul_left_cancel (h.trans (mul_one σ).symm)
              have := Equiv.congr_fun this a
              simp [τ] at this
              exact hab this.symm)
            _ (fun σ ↦ ?_)
          congr 4
          apply OrderHom.ext; funext s; ext j
          change (if ((σ * τ).symm j).1 < (t.succAbove s).1 then
              (if ε j then ThreePt.y else ThreePt.z) else ThreePt.x) =
            (if (σ.symm j).1 < (t.succAbove s).1 then
              (if ε j then ThreePt.y else ThreePt.z) else ThreePt.x)
          have hsymm : (σ * τ).symm j = τ (σ.symm j) := by
            simp [Equiv.Perm.mul_def, τ]
          rw [hsymm]
          have hne_t : (t.succAbove s).1 ≠ t.1 := fun h ↦ Fin.succAbove_ne t s (Fin.ext h)
          have hiff : (τ (σ.symm j)).1 < (t.succAbove s).1 ↔ (σ.symm j).1 < (t.succAbove s).1 := by
            by_cases h1 : σ.symm j = a
            · rw [h1, Equiv.swap_apply_left]; change t.1 < _ ↔ t.1 - 1 < _; omega
            · by_cases h2 : σ.symm j = b
              · rw [h2, Equiv.swap_apply_right]; change t.1 - 1 < _ ↔ t.1 < _; omega
              · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
          simp only [hiff]
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hSn : S n (le_refl n) = 0 := by
    rw [← hcancel n (le_refl n)]
    refine Finset.sum_eq_zero fun σ _ ↦ Finset.sum_eq_zero fun ε _ ↦ ?_
    let f := (padY (le_refl n)).comp (cubeSimplex n σ ε)
    have hstep : ∀ t : Fin (n + 2),
        octaOmegaLin (le_refl n) (Φ n (f.comp (SimplexCategory.δ t).toOrderHom)).1 =
          (Φ (n + 1) f).1.sum fun s c ↦
            c * octaOmega (le_refl n) ((octaNerve.{u} n Set.univ).δ t s) := fun t ↦ by
      rw [← hΦ_δ t f]
      exact octaOmegaLin_mapDomain_δ (le_refl n) t (Φ (n + 1) f).1
    trans (∑ t : Fin (n + 2),
        ∑ s ∈ (Φ (n + 1) f).1.support,
          (Φ (n + 1) f).1 s * octaOmega (le_refl n) ((octaNerve.{u} n Set.univ).δ t s))
    · exact Finset.sum_congr rfl fun t _ ↦ hstep t
    · rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      rw [← Finset.mul_sum,
        sum_octaOmega_δ_eq_zero_of_le (le_refl n) s (fun i ↦ Nat.le_of_lt_succ (s.down.1 i).coord.2),
        mul_zero]
  have hSstep : ∀ (m' : ℕ) (hm : m' + 1 ≤ n), S (m' + 1) hm = S m' (Nat.le_of_succ_le hm) := by
    intro m' hm
    have hm' : m' ≤ n := Nat.le_of_succ_le hm
    have hzero_other : ∀ (σ : Equiv.Perm (Fin (m' + 2))) (ε : Fin (m' + 2) → Bool),
        ¬(σ 0 = Fin.last (m' + 1) ∧ ε (Fin.last (m' + 1)) = true) →
        octaOmegaLin hm (Φ (m' + 1) ((padY hm).comp ((cubeSimplex (m' + 1) σ ε).comp
          (SimplexCategory.δ 0).toOrderHom))).1 = 0 := by
      intro σ ε hnot
      let f := (padY hm).comp ((cubeSimplex (m' + 1) σ ε).comp (SimplexCategory.δ 0).toOrderHom)
      change (Φ (m' + 1) f).1.sum (fun s c ↦ c * octaOmega hm s) = 0
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      dsimp only
      suffices h0 : octaOmega hm s = 0 by rw [h0, mul_zero]
      refine octaOmega_eq_zero hm s fun hall ↦ ?_
      have hlast_mem := hΦ_supp f s hs (Fin.last (m' + 1))
      rw [hall (Fin.last (m' + 1))] at hlast_mem
      by_cases hσ0 : σ 0 = Fin.last (m' + 1)
      · have hε : ε (Fin.last (m' + 1)) = false := by
          cases h : ε (Fin.last (m' + 1))
          · rfl
          · exact (hnot ⟨hσ0, h⟩).elim
        have hsym0 : σ.symm (Fin.last (m' + 1)) = 0 := by
          rw [← hσ0, Equiv.symm_apply_apply]
        have hf0 : f 0 ⟨m' + 1, Nat.lt_succ_of_le hm⟩ = ThreePt.z := by
          change (if h : m' + 1 ≤ m' + 1 then
            (if (σ.symm (Fin.last (m' + 1))).1 < ((0 : Fin (m' + 3)).succAbove 0).1 then
              (if ε (Fin.last (m' + 1)) then ThreePt.y else ThreePt.z) else ThreePt.x)
            else ThreePt.y) = ThreePt.z
          simp [hsym0, hε]
        have h2 := hlast_mem.2
        change f 0 ⟨m' + 1, Nat.lt_succ_of_le hm⟩ = ThreePt.x ∨
          (true = true ∧ f 0 ⟨m' + 1, Nat.lt_succ_of_le hm⟩ = ThreePt.y) ∨
          (true = false ∧ f 0 ⟨m' + 1, Nat.lt_succ_of_le hm⟩ = ThreePt.z) at h2
        rw [hf0] at h2
        rcases h2 with h | ⟨_, h⟩ | ⟨h, _⟩
        · exact ThreePt.noConfusion h
        · exact ThreePt.noConfusion h
        · exact Bool.noConfusion h
      · have hlt : (σ 0).1 < m' + 1 := lt_of_le_of_ne (Nat.le_of_lt_succ (σ 0).2)
          (fun h ↦ hσ0 (Fin.ext h))
        have hlt01 : (σ.symm (σ 0)).1 < ((0 : Fin (m' + 3)).succAbove 0).1 := by
          rw [Equiv.symm_apply_apply]; exact Nat.zero_lt_one
        have hpx := hlast_mem.1 ⟨(σ 0).1, by omega⟩ (by change (σ 0).1 < m' + 1; exact hlt)
        change (if h : (σ 0).1 ≤ m' + 1 then
          (if (σ.symm (σ 0)).1 < ((0 : Fin (m' + 3)).succAbove 0).1 then
            (if ε (σ 0) then ThreePt.y else ThreePt.z) else ThreePt.x)
          else ThreePt.y) = ThreePt.x at hpx
        simp only [le_of_lt hlt, dite_true, hlt01, ite_true] at hpx
        cases hε : ε (σ 0) <;> simp [hε] at hpx
    let liftPerm (σ' : Equiv.Perm (Fin (m' + 1))) : Equiv.Perm (Fin (m' + 2)) :=
      { toFun := Fin.cases (Fin.last (m' + 1)) (fun i ↦ (σ' i).castSucc)
        invFun := Fin.lastCases 0 (fun j ↦ (σ'.symm j).succ)
        left_inv := fun i ↦ by refine Fin.cases ?_ (fun i' ↦ ?_) i <;> simp
        right_inv := fun j ↦ by refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> simp }
    let liftSign (ε' : Fin (m' + 1) → Bool) : Fin (m' + 2) → Bool :=
      Fin.lastCases true ε'
    have hreindex : S (m' + 1) hm =
        ∑ σ' : Equiv.Perm (Fin (m' + 1)), ∑ ε' : Fin (m' + 1) → Bool,
          octaOmegaLin hm (Φ (m' + 1) ((padY hm').comp (cubeSimplex m' σ' ε'))).1 := by
      have hpair : ∀ (σ' : Equiv.Perm (Fin (m' + 1))) (ε' : Fin (m' + 1) → Bool),
          (padY hm).comp ((cubeSimplex (m' + 1) (liftPerm σ') (liftSign ε')).comp
            (SimplexCategory.δ 0).toOrderHom) =
          (padY hm').comp (cubeSimplex m' σ' ε') := by
        intro σ' ε'
        apply OrderHom.ext; funext s; ext j
        change (if h1 : j.1 ≤ m' + 1 then
            (if ((liftPerm σ').symm ⟨j.1, Nat.lt_succ_of_le h1⟩).1 < s.succ.1 then
              (if liftSign ε' ⟨j.1, Nat.lt_succ_of_le h1⟩ then ThreePt.y else ThreePt.z)
              else ThreePt.x)
            else ThreePt.y) =
          (if h2 : j.1 ≤ m' then
            (if (σ'.symm ⟨j.1, Nat.lt_succ_of_le h2⟩).1 < s.1 then
              (if ε' ⟨j.1, Nat.lt_succ_of_le h2⟩ then ThreePt.y else ThreePt.z)
              else ThreePt.x)
            else ThreePt.y)
        by_cases hj : j.1 ≤ m'
        · have hj1 : j.1 ≤ m' + 1 := Nat.le_succ_of_le hj
          simp only [hj1, hj, dite_true]
          have hcast : (⟨j.1, Nat.lt_succ_of_le hj1⟩ : Fin (m' + 2)) =
              (⟨j.1, Nat.lt_succ_of_le hj⟩ : Fin (m' + 1)).castSucc := rfl
          have hsym : (liftPerm σ').symm (⟨j.1, Nat.lt_succ_of_le hj1⟩ : Fin (m' + 2)) =
              (σ'.symm ⟨j.1, Nat.lt_succ_of_le hj⟩).succ := by
            rw [hcast, Equiv.symm_apply_eq]; dsimp [liftPerm]; simp
          have hsig : liftSign ε' (⟨j.1, Nat.lt_succ_of_le hj1⟩ : Fin (m' + 2)) =
              ε' ⟨j.1, Nat.lt_succ_of_le hj⟩ := by
            rw [hcast]; exact Fin.lastCases_castSucc ..
          rw [hsym, hsig]
          simp [Fin.val_succ]
        · by_cases hj1 : j.1 ≤ m' + 1
          · simp only [hj1, hj, dite_true, dite_false]
            have hEq : (⟨j.1, Nat.lt_succ_of_le hj1⟩ : Fin (m' + 2)) = Fin.last (m' + 1) :=
              Fin.ext (show j.1 = m' + 1 by omega)
            have hsym : (liftPerm σ').symm (⟨j.1, Nat.lt_succ_of_le hj1⟩ : Fin (m' + 2)) = 0 := by
              rw [hEq, Equiv.symm_apply_eq]; dsimp [liftPerm]
            have hsig : liftSign ε' (⟨j.1, Nat.lt_succ_of_le hj1⟩ : Fin (m' + 2)) = true := by
              rw [hEq]; exact Fin.lastCases_last ..
            rw [hsym, hsig]
            simp
          · simp only [hj1, hj, dite_false]
      let P (p : Equiv.Perm (Fin (m' + 2)) × (Fin (m' + 2) → Bool)) : Prop :=
        p.1 0 = Fin.last (m' + 1) ∧ p.2 (Fin.last (m' + 1)) = true
      have hS_prod : S (m' + 1) hm =
          ∑ p ∈ Finset.univ.filter P,
            octaOmegaLin hm (Φ (m' + 1) ((padY hm).comp
              ((cubeSimplex (m' + 1) p.1 p.2).comp (SimplexCategory.δ 0).toOrderHom))).1 := by
        dsimp only [S]
        rw [← Fintype.sum_prod_type', ← Finset.sum_filter_add_sum_filter_not Finset.univ P]
        have hrest : ∑ p ∈ Finset.univ.filter (fun p ↦ ¬P p),
            octaOmegaLin hm (Φ (m' + 1) ((padY hm).comp
              ((cubeSimplex (m' + 1) p.1 p.2).comp (SimplexCategory.δ 0).toOrderHom))).1 = 0 :=
          Finset.sum_eq_zero fun p hp ↦ hzero_other p.1 p.2 (Finset.mem_filter.mp hp).2
        rw [hrest, add_zero]
      rw [hS_prod, ← Fintype.sum_prod_type']
      symm
      refine Finset.sum_bij (fun q _ ↦ (liftPerm q.1, liftSign q.2)) ?_ ?_ ?_ ?_
      · intro q _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · dsimp [liftPerm]
        · dsimp [liftSign]; exact Fin.lastCases_last ..
      · intro q₁ _ q₂ _ h
        have h1 : liftPerm q₁.1 = liftPerm q₂.1 := congrArg Prod.fst h
        have h2 : liftSign q₁.2 = liftSign q₂.2 := congrArg Prod.snd h
        ext i
        · have hi := Equiv.congr_fun h1 i.succ
          dsimp [liftPerm] at hi
          exact congrArg Fin.val (Fin.castSucc_inj.mp hi)
        · have hi := congrFun h2 i.castSucc
          dsimp [liftSign] at hi; rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc] at hi
          exact hi
      · intro p hp
        obtain ⟨hp1, hp2⟩ := (Finset.mem_filter.mp hp).2
        let σ' : Equiv.Perm (Fin (m' + 1)) :=
          { toFun := fun i ↦ (p.1 i.succ).castPred (fun h ↦
              Fin.succ_ne_zero i (p.1.injective (h.trans hp1.symm)))
            invFun := fun j ↦ (p.1.symm j.castSucc).pred (fun h ↦ by
              have := congrArg p.1 h; rw [Equiv.apply_symm_apply, hp1] at this
              exact Fin.castSucc_ne_last j this)
            left_inv := fun i ↦ by
              apply Fin.succ_injective
              rw [Fin.succ_pred, Fin.castSucc_castPred, Equiv.symm_apply_apply]
            right_inv := fun j ↦ by
              apply Fin.castSucc_injective
              rw [Fin.castSucc_castPred, Fin.succ_pred, Equiv.apply_symm_apply] }
        let ε' : Fin (m' + 1) → Bool := fun j ↦ p.2 j.castSucc
        refine ⟨(σ', ε'), Finset.mem_univ _, Prod.ext ?_ ?_⟩
        · ext i
          refine Fin.cases ?_ (fun i' ↦ ?_) i
          · dsimp [liftPerm]; exact congrArg Fin.val hp1.symm
          · dsimp [liftPerm, σ']
        · ext j
          refine Fin.lastCases ?_ (fun j' ↦ ?_) j
          · dsimp only [liftSign]; rw [Fin.lastCases_last]; exact hp2.symm
          · dsimp only [liftSign, ε']; exact Fin.lastCases_castSucc ..
      · intro q _
        rw [hpair q.1 q.2]
    rw [hreindex, ← hcancel m' hm']
    refine Finset.sum_congr rfl fun σ' _ ↦ Finset.sum_congr rfl fun ε' _ ↦ ?_
    let f := (padY hm').comp (cubeSimplex m' σ' ε')
    have hstep : ∀ t : Fin (m' + 2),
        octaOmegaLin hm' (Φ m' (f.comp (SimplexCategory.δ t).toOrderHom)).1 =
          ∑ s ∈ (Φ (m' + 1) f).1.support,
            (Φ (m' + 1) f).1 s * octaOmega hm' ((octaNerve.{u} n Set.univ).δ t s) := fun t ↦ by
      rw [← hΦ_δ t f]
      exact octaOmegaLin_mapDomain_δ hm' t (Φ (m' + 1) f).1
    symm
    trans (∑ t : Fin (m' + 2),
        ∑ s ∈ (Φ (m' + 1) f).1.support,
          (Φ (m' + 1) f).1 s * octaOmega hm' ((octaNerve.{u} n Set.univ).δ t s))
    · exact Finset.sum_congr rfl fun t _ ↦ hstep t
    · rw [Finset.sum_comm]
      change ∑ s ∈ (Φ (m' + 1) f).1.support, _ =
        ∑ s ∈ (Φ (m' + 1) f).1.support, (Φ (m' + 1) f).1 s * octaOmega hm s
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [← Finset.mul_sum]
      congr 1
      exact (octaOmega_eq_sum_δ_on_cone hm s (fun i ↦ by
        have hf0 : f 0 = padY hm' (fun _ ↦ ThreePt.x) := by
          ext j
          change (if h : j.1 ≤ m' then
              (if (σ'.symm ⟨j.1, Nat.lt_succ_of_le h⟩).1 < 0 then
                (if ε' ⟨j.1, Nat.lt_succ_of_le h⟩ then ThreePt.y else ThreePt.z) else ThreePt.x)
            else ThreePt.y) = (if h : j.1 ≤ m' then ThreePt.x else ThreePt.y)
          simp
        rw [← hf0]
        exact hΦ_supp f s hs i)).symm
  have hS0 : S 0 (Nat.zero_le n) = 1 := by
    dsimp only [S]
    have h1 : ∀ σ : Equiv.Perm (Fin 1), σ = 1 := fun σ ↦ by
      ext i; exact congrArg Fin.val (Subsingleton.elim (σ i) ((1 : Equiv.Perm (Fin 1)) i))
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 1)) (fun σ _ h ↦ (h (h1 σ)).elim)
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    let eT : Fin 1 → Bool := fun _ ↦ true
    let eF : Fin 1 → Bool := fun _ ↦ false
    have he_ne : eT ≠ eF := fun h ↦ Bool.noConfusion (congrFun h 0)
    have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {eT, eF} := by
      ext ε
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases h : ε 0
      · right; ext i; rw [Fin.eq_zero i]; exact h
      · left; ext i; rw [Fin.eq_zero i]; exact h
    rw [huniv, Finset.sum_pair he_ne]
    have hT : octaOmegaLin (Nat.zero_le n)
        (Φ 0 ((padY (Nat.zero_le n)).comp ((cubeSimplex 0 1 eT).comp (SimplexCategory.δ 0).toOrderHom))).1 = 1 := by
      let fT := (padY (Nat.zero_le n)).comp ((cubeSimplex 0 1 eT).comp (SimplexCategory.δ 0).toOrderHom)
      let vT : (octaNerve.{u} n Set.univ) _⦋0⦌ :=
        ULift.up ⟨OrderHom.const _ ⟨0, true⟩, fun _ ↦ trivial⟩
      have hsuppT : ∀ s ∈ (Φ 0 fT).1.support, s = vT := by
        intro s hs
        apply ULift.ext; apply Subtype.ext; apply OrderHom.ext; funext i
        rw [Fin.eq_zero i]
        have hm0 := hΦ_supp fT s hs 0
        have hfT0 : fT 0 0 = ThreePt.y := rfl
        have hc0 : (s.down.1 0).coord = 0 := by
          by_contra hne
          have hpos : (0 : Fin (n + 1)) < (s.down.1 0).coord :=
            Nat.pos_of_ne_zero (fun h ↦ hne (Fin.ext h))
          have hpx := hm0.1 0 hpos
          rw [hfT0] at hpx
          exact ThreePt.noConfusion hpx
        have hs0 : (s.down.1 0).side = true := by
          have h2 := hm0.2
          rw [hc0, hfT0] at h2
          rcases h2 with h | ⟨hs', _⟩ | ⟨_, h⟩
          · exact ThreePt.noConfusion h
          · exact hs'
          · exact ThreePt.noConfusion h
        exact OctaPoset.ext hc0 hs0
      have haug := (Φ 0 fT).2
      have hval : (Φ 0 fT).1 = Finsupp.single vT 1 := by
        have hEq : (Φ 0 fT).1 = Finsupp.single vT ((Φ 0 fT).1 vT) := by
          ext s
          by_cases hs : s = vT
          · subst hs; simp
          · rw [Finsupp.single_eq_of_ne hs]
            exact Finsupp.notMem_support_iff.mp (fun h ↦ hs (hsuppT s h))
        rw [hEq, finsuppAug_single] at haug
        rw [hEq, haug]
      rw [hval, octaOmegaLin_single, one_mul]
      exact octaOmega_eq_one (Nat.zero_le n) vT fun i ↦ by
        rw [Fin.eq_zero i]; exact OctaPoset.ext (Fin.ext rfl) rfl
    have hF : octaOmegaLin (Nat.zero_le n)
        (Φ 0 ((padY (Nat.zero_le n)).comp ((cubeSimplex 0 1 eF).comp (SimplexCategory.δ 0).toOrderHom))).1 = 0 := by
      let fF := (padY (Nat.zero_le n)).comp ((cubeSimplex 0 1 eF).comp (SimplexCategory.δ 0).toOrderHom)
      change (Φ 0 fF).1.sum (fun s c ↦ c * octaOmega (Nat.zero_le n) s) = 0
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      dsimp only
      suffices h0 : octaOmega (Nat.zero_le n) s = 0 by rw [h0, mul_zero]
      refine octaOmega_eq_zero (Nat.zero_le n) s fun hall ↦ ?_
      have hm0 := hΦ_supp fF s hs 0
      have h00 := hall 0
      have hfF0 : fF 0 0 = ThreePt.z := rfl
      have h2 := hm0.2
      rw [h00] at h2
      change fF 0 0 = ThreePt.x ∨ (true = true ∧ fF 0 0 = ThreePt.y) ∨ (true = false ∧ fF 0 0 = ThreePt.z) at h2
      rw [hfF0] at h2
      rcases h2 with h | ⟨_, h⟩ | ⟨h, _⟩
      · exact ThreePt.noConfusion h
      · exact ThreePt.noConfusion h
      · exact Bool.noConfusion h
    rw [hT, hF, add_zero]
  have hconst : ∀ (m : ℕ) (hm : m ≤ n), S m hm = S 0 (Nat.zero_le n) := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m' ih => intro hm; rw [hSstep m' hm, ih (Nat.le_of_succ_le hm)]
  have h01 : (0 : ZMod 2) = 1 := by rw [← hSn, hconst n (le_refl n), hS0]
  exact zero_ne_one h01

/-! #### Skyscraper presheaves of Kan complexes and cell-attachment pullbacks -/

section CellPullbacks

open HomotopicalAlgebra MonoidalCategory MonoidalClosed
open scoped SSet.modelCategoryQuillen

/-- Transporting `KanComplex` along an isomorphism of simplicial sets. -/
private theorem kanComplex_of_iso {A B : SSet.{u}} (e : A ≅ B) [A.KanComplex] : B.KanComplex :=
  isFibrant_of_fibration e.inv

/-- `Δ[0]` is isomorphic to the discrete Kan complex on `PUnit.{u + 1}`. -/
private def stdSimplexZeroIsoDiscretePUnit :
    (Δ[0] : SSet.{u}) ≅ (discreteKan PUnit.{u + 1}).obj where
  hom := { app := fun _ ↦ TypeCat.ofHom fun _ ↦ PUnit.unit, naturality := fun _ _ _ ↦ rfl }
  inv := { app := fun _ ↦ TypeCat.ofHom fun _ ↦ stdSimplex.objMk (OrderHom.const _ (0 : Fin 1))
           naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
             stdSimplex.objEquiv.injective (by ext i; exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)) }
  hom_inv_id := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    stdSimplex.objEquiv.injective (by ext i; exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)))
  inv_hom_id := rfl

private local instance kanComplex_stdSimplex_zero : (Δ[0] : SSet.{u}).KanComplex :=
  kanComplex_of_iso stdSimplexZeroIsoDiscretePUnit.symm

private theorem kanFibration_of_pullback {P A B S : SSet.{u}}
    {a : P ⟶ A} {b : P ⟶ B} {p : A ⟶ S} {q : B ⟶ S}
    (h : IsPullback a b p q) [Fibration p] : Fibration b :=
  (SSet.modelCategoryQuillen.fibration_iff _).2
    (SSet.modelCategoryQuillen.J.{u}.rlp.of_isPullback h
      ((SSet.modelCategoryQuillen.fibration_iff _).1 inferInstance))

private theorem fibration_comp' {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C)
    [Fibration f] [Fibration g] : Fibration (f ≫ g) :=
  (SSet.modelCategoryQuillen.fibration_iff _).2
    (SSet.modelCategoryQuillen.J.{u}.rlp.comp_mem f g
      ((SSet.modelCategoryQuillen.fibration_iff _).1 inferInstance)
      ((SSet.modelCategoryQuillen.fibration_iff _).1 inferInstance))

/-- The simplicial set `PLift (p) → A` (isomorphic to `A` when `p` holds and to `Δ[0]` otherwise). -/
private def propSSetPower (p : Prop) (A : SSet.{u}) : SSet.{u} where
  obj d := PLift p → A.obj d
  map φ := TypeCat.ofHom fun f h ↦ A.map φ (f h)
  map_id d := ConcreteCategory.hom_ext _ _ fun f ↦ funext fun h ↦ by
    change A.map (𝟙 d) (f h) = f h
    rw [CategoryTheory.Functor.map_id]; rfl
  map_comp φ ψ := ConcreteCategory.hom_ext _ _ fun f ↦ funext fun h ↦ by
    change A.map (φ ≫ ψ) (f h) = A.map ψ (A.map φ (f h))
    rw [CategoryTheory.Functor.map_comp]; rfl

/-- When `p` holds, `propSSetPower p A ≅ A`. -/
private def propSSetPowerIsoOfTrue {p : Prop} (hp : p) (A : SSet.{u}) :
    propSSetPower p A ≅ A where
  hom := { app := fun _ ↦ TypeCat.ofHom fun f ↦ f ⟨hp⟩, naturality := fun _ _ _ ↦ rfl }
  inv := { app := fun _ ↦ TypeCat.ofHom fun a _ ↦ a, naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ funext fun _ ↦ rfl)
  inv_hom_id := rfl

/-- When `¬p`, `propSSetPower p A ≅ Δ[0]`. -/
private def propSSetPowerIsoOfFalse {p : Prop} (hp : ¬p) (A : SSet.{u}) :
    propSSetPower p A ≅ (Δ[0] : SSet.{u}) where
  hom := { app := fun _ ↦ TypeCat.ofHom fun _ ↦ stdSimplex.objMk (OrderHom.const _ (0 : Fin 1))
           naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
             stdSimplex.objEquiv.injective (by ext i; exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)) }
  inv := { app := fun _ ↦ TypeCat.ofHom fun _ h ↦ (hp h.down).elim
           naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ funext fun h ↦ (hp h.down).elim }
  hom_inv_id := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    funext fun h ↦ (hp h.down).elim)
  inv_hom_id := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    stdSimplex.objEquiv.injective (by ext i; exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)))

/-- Skyscraper simplicial presheaf `skyKanPresheaf x A` at `x : CoherentSpaceU.{u}` with fiber `A`. -/
private def skyKanPresheaf (x : CoherentSpaceU.{u}) (A : SSet.{u}) :
    (Opens CoherentSpaceU.{u})ᵒᵖ ⥤ SSet.{u} where
  obj U := propSSetPower (x ∈ U.unop) A
  map f := { app := fun _ ↦ TypeCat.ofHom fun s h ↦ s ⟨leOfHom f.unop h.down⟩, naturality := fun _ _ _ ↦ rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Morphism of skyscraper presheaves induced by `f : A ⟶ B`. -/
private def skyKanPresheafMap (x : CoherentSpaceU.{u}) {A B : SSet.{u}} (f : A ⟶ B) :
    skyKanPresheaf x A ⟶ skyKanPresheaf x B where
  app _ :=
    { app := fun d ↦ TypeCat.ofHom fun s h ↦ f.app d (s h)
      naturality := fun _ _ φ ↦ ConcreteCategory.hom_ext _ _ fun s ↦ funext fun h ↦
        ConcreteCategory.congr_hom (f.naturality φ) (s h) }
  naturality _ _ _ := rfl

private theorem kanComplex_propSSetPower (p : Prop) {A : SSet.{u}} [A.KanComplex] :
    (propSSetPower p A).KanComplex := by
  by_cases hp : p
  · exact kanComplex_of_iso (propSSetPowerIsoOfTrue hp A).symm
  · exact kanComplex_of_iso (propSSetPowerIsoOfFalse hp A).symm

private theorem kanComplex_skyKanPresheaf (x : CoherentSpaceU.{u}) {A : SSet.{u}} [A.KanComplex]
    (U : (Opens CoherentSpaceU.{u})ᵒᵖ) : ((skyKanPresheaf x A).obj U).KanComplex :=
  kanComplex_propSSetPower (x ∈ U.unop)

private theorem fibration_skyKanPresheafMap (x : CoherentSpaceU.{u}) {A B : SSet.{u}}
    (f : A ⟶ B) [Fibration f] (U : (Opens CoherentSpaceU.{u})ᵒᵖ) :
    Fibration ((skyKanPresheafMap x f).app U) := by
  by_cases hx : x ∈ U.unop
  · have hEq : (skyKanPresheafMap x f).app U =
        (propSSetPowerIsoOfTrue hx A).hom ≫ f ≫ (propSSetPowerIsoOfTrue hx B).inv := rfl
    rw [hEq]
    have : Fibration (f ≫ (propSSetPowerIsoOfTrue hx B).inv) :=
      fibration_comp' f (propSSetPowerIsoOfTrue hx B).inv
    exact fibration_comp' (propSSetPowerIsoOfTrue hx A).hom
      (f ≫ (propSSetPowerIsoOfTrue hx B).inv)
  · have : IsIso ((skyKanPresheafMap x f).app U) :=
      ⟨{ app := fun _ ↦ TypeCat.ofHom fun _ h ↦ (hx h.down).elim
         naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ funext fun h ↦ (hx h.down).elim },
       NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ funext fun h ↦ (hx h.down).elim),
       NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ funext fun h ↦ (hx h.down).elim)⟩
    infer_instance

private theorem isFinal_ofKan_of_iso_stdSimplexZero {A : SSet.{u}} (hA : A.KanComplex)
    (e : A ≅ (Δ[0] : SSet.{u})) :
    LeanFormalizations.Quasicategories.IsFinal spaces.{u}
      (spaces.ofKan (ObjectProperty.FullSubcategory.mk A hA)) := by
  have : A.KanComplex := hA
  have hterm : IsTerminal A := IsTerminal.ofUniqueHom
    (fun Y ↦
      { app := fun _ ↦ TypeCat.ofHom fun _ ↦ e.inv.app _ (stdSimplex.objMk (OrderHom.const _ (0 : Fin 1)))
        naturality := fun _ _ φ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ by
          have hnat := ConcreteCategory.congr_hom (e.inv.naturality φ)
            (stdSimplex.objMk (OrderHom.const _ (0 : Fin 1)))
          refine Eq.trans ?_ hnat
          exact congrArg (e.inv.app _) (stdSimplex.objEquiv.injective (by
            ext i; exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm))) })
    (fun Y g ↦ NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun y ↦ by
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id d) (g.app d y)
      refine h1.symm.trans ?_
      change e.inv.app d (e.hom.app d (g.app d y)) = _
      exact congrArg (e.inv.app d) (stdSimplex.objEquiv.injective (by
        ext i; exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)))))
  exact (isTruncatedObject_neg_two_iff_isFinal _).1
    ((isTruncatedObject_spaces_iff (-2) A).2 (isHomotopyTruncated_of_isTerminal hterm _))

private theorem isLimitDiagram_posetCone_of_isFinal' {P : Type (u + 1)} [PartialOrder P]
    {C : SSet.{u + 1}} [C.Quasicategory] (F : nerve Pᵒᵖ ⟶ C) (Q : P → Prop) {u₀ : P}
    (h : ∀ a ≤ u₀, LeanFormalizations.Quasicategories.IsFinal C
      (F.app (op ⦋0⦌) (posetOpVertex a))) :
    IsLimitDiagram (posetCone Q u₀ ≫ F) := by
  refine isLimitDiagram_of_forall_isFinal _ fun z ↦ ?_
  rcases simplicialJoin_vertex_mem_range _ _ z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · have hx := ConcreteCategory.congr_hom (NatTrans.congr_app (posetCone_inl Q u₀) (op ⦋0⦌)) x
    have hc : (SSet.const (posetOpVertex u₀) : (Δ[0] : SSet.{u + 1}) ⟶ _).app (op ⦋0⦌) x =
        posetOpVertex u₀ := by simp
    exact (congrArg (F.app (op ⦋0⦌)) (hx.trans hc)).symm ▸ h u₀ le_rfl
  · have hy := ConcreteCategory.congr_hom (NatTrans.congr_app (posetCone_inr Q u₀) (op ⦋0⦌)) y
    let a := (nerveEquiv y).unop
    have ha : (nerveMap (posetSubBelowIncl Q u₀)).app (op ⦋0⦌) y = posetOpVertex a.1 :=
      ComposableArrows.ext₀ rfl
    exact (congrArg (F.app (op ⦋0⦌)) (hy.trans ha)).symm ▸ h a.1 a.2.1

/-- Every skyscraper presheaf `skyKanPresheaf x A` of a Kan complex `A` is a strict sheaf on
`CoherentSpaceU.{u}`. -/
private theorem isSimplicialPresheafSheaf_skyKanPresheaf (x : CoherentSpaceU.{u})
    {A : SSet.{u}} [A.KanComplex] :
    IsSimplicialPresheafSheaf
      (fun (U : Opens CoherentSpaceU.{u}) (S : Set (Opens CoherentSpaceU.{u})) ↦
        (U : Set CoherentSpaceU.{u}) ⊆ ⋃ V ∈ S, (V : Set CoherentSpaceU.{u}))
      (skyKanPresheaf x A) := by
  rw [isSimplicialPresheafSheaf_iff_isSheaf (Homeomorph.ulift.{u + 1, u} (X := CoherentSpaceU.{u}))
    (skyKanPresheaf x A) (kanComplex_skyKanPresheaf x)]
  intro U S hS
  let φ := (Homeomorph.ulift.{u + 1, u} (X := CoherentSpaceU.{u})).opensCongr
  let x' : ULift.{u + 1} CoherentSpaceU.{u} := ULift.up x
  let memX' : Opens (ULift.{u + 1} CoherentSpaceU.{u}) →o ULift.{u + 1} Prop :=
    { toFun := fun V ↦ ⟨x' ∈ V⟩
      monotone' := fun _ _ h hx ↦ h hx }
  let φProp : ULift.{u + 1} Prop ≃o ULift.{u} Prop :=
    { toFun := fun p ↦ ⟨p.down⟩
      invFun := fun p ↦ ⟨p.down⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  let propF : (ULift.{u} Prop)ᵒᵖ ⥤ SSet.{u} :=
    { obj := fun p ↦ propSSetPower p.unop.down A
      map := fun f ↦ { app := fun _ ↦ TypeCat.ofHom fun s h ↦ s ⟨leOfHom f.unop h.down⟩
                       naturality := fun _ _ _ ↦ rfl }
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  have hpropF : ∀ p, (propF.obj p).KanComplex := fun p ↦ kanComplex_propSSetPower p.unop.down
  let D : nerve (ULift.{u + 1} Prop)ᵒᵖ ⟶ spaces.{u} :=
    strictPresheafDiagram φProp propF hpropF
  have hfac : strictPresheafDiagram φ (skyKanPresheaf x A) (kanComplex_skyKanPresheaf x) =
      nerveMap memX'.monotone.functor.op ≫ D := by
    let memX : Opens CoherentSpaceU.{u} →o ULift.{u} Prop :=
      { toFun := fun V ↦ ⟨x ∈ V⟩
        monotone' := fun _ _ h hx ↦ h hx }
    have hcomm : (nerveOpLiftIso φ).hom ≫
        SSet.uliftFunctor.{u + 1, u}.map (nerveMap memX.monotone.functor.op) =
        nerveMap memX'.monotone.functor.op ≫ (nerveOpLiftIso φProp).hom := by
      apply uliftNerve_hom_ext
      intro V
      exact congrArg ULift.up (ComposableArrows.ext₀ rfl)
    change (nerveOpLiftIso φ).hom ≫ strictKanDiagramNerve (memX.monotone.functor.op ⋙ propF) _ =
      nerveMap memX'.monotone.functor.op ≫ (nerveOpLiftIso φProp).hom ≫
        strictKanDiagramNerve propF hpropF
    rw [← strictKanDiagramNerve_restrict memX.monotone.functor.op propF hpropF,
      ← Category.assoc, hcomm, Category.assoc]
  rw [hfac]
  by_cases hx : x' ∈ U
  · refine isLimitDiagram_posetCone_of_monotone memX' D ?_ ?_
    · intro _ _
      obtain ⟨V, hV, hxV⟩ := Set.mem_iUnion₂.1 (hS.2.2 hx)
      exact ⟨V, hS.2.1 V hV, hV, fun _ ↦ hxV⟩
    · intro _ _ V₁ _ V₂ _ h₁ _ hb₁ hb₂
      exact ⟨V₁ ⊓ V₂, inf_le_left, inf_le_right, hS.1 inf_le_left h₁, fun h ↦ ⟨hb₁ h, hb₂ h⟩⟩
  · refine isLimitDiagram_posetCone_of_isFinal' _ _ fun V hV ↦ ?_
    have hnot : x ∉ (φ V : Opens CoherentSpaceU.{u}) := fun h ↦ hx (hV h)
    rw [← hfac, strictPresheafDiagram_vertex]
    exact isFinal_ofKan_of_iso_stdSimplexZero
      (kanComplex_skyKanPresheaf x (op (φ V))) (propSSetPowerIsoOfFalse hnot A)

private theorem yonedaEquiv_symm_map_apply {X : SSet.{u}} {d₁ d₂ : SimplexCategoryᵒᵖ}
    (θ : d₁ ⟶ d₂) (g : Δ[d₁.unop.len] ⟶ X) :
    SSet.yonedaEquiv.symm (X.map θ (SSet.yonedaEquiv g)) = stdSimplex.map θ.unop ≫ g := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  have hnat := ConcreteCategory.congr_hom (g.naturality θ) (stdSimplex.objMk OrderHom.id)
  exact hnat.symm

private theorem cellDownwardClosed {n : ℕ}
    {C : Finset (StrictChain n)} (hC : IsDownwardClosedChains C)
    {c : StrictChain n} (hproper : ∀ c' : StrictChain n, c'.1 ⊂ c.1 → c' ∈ C) :
    IsDownwardClosedChains (insert c C) := fun d hd d' hsub ↦ by
  rcases Finset.mem_insert.mp hd with rfl | hdC
  · by_cases heq : d'.1 = d.1
    · exact Finset.mem_insert_self _ _ |> fun h ↦ Subtype.ext heq ▸ h
    · exact Finset.mem_insert_of_mem (hproper d' (lt_of_le_of_ne hsub heq))
  · exact Finset.mem_insert_of_mem (hC d hdC d' hsub)

private def cellLift {n : ℕ} {C : Finset (StrictChain n)} (hC : IsDownwardClosedChains C)
    {c : StrictChain n} (hproper : ∀ c' : StrictChain n, c'.1 ⊂ c.1 → c' ∈ C)
    (U : Opens CoherentSpaceU.{u}) (hU : stageSectU.{u} n c.maxElem ∈ U)
    (e : SimplexCategoryᵒᵖ) (s : (Δ[c.1.card - 1] : SSet.{u}).obj e) :
    ((barSubPresheaf.{u} n (Opens.comap (stageSectU.{u} n) U) (insert c C)
      (cellDownwardClosed hC hproper)).obj (op c.minElem)).obj e :=
  let f : Fin (e.unop.len + 1) →o StagePoset n :=
    c.canonicalSimplex.comp (stdSimplex.objEquiv s).toOrderHom
  ULift.up ⟨f,
    by
      have h0 : c.minElem = c.canonicalSimplex 0 := c.canonicalSimplex_zero.symm
      rw [h0]
      exact c.canonicalSimplex.monotone (Fin.zero_le _),
    (isOpen_stagePoset_iff.mp (Opens.comap (stageSectU.{u} n) U).isOpen) _ c.maxElem
      (c.le_maxElem (c.orderIso _).2) hU,
    cellDownwardClosed hC hproper c (Finset.mem_insert_self c C) (monotoneImageChain f) (by
      have hsub : (monotoneImageChain f).1 ⊆ (monotoneImageChain c.canonicalSimplex).1 :=
        monotoneImageChain_comp_subset _ _
      rwa [congrArg Subtype.val c.monotoneImageChain_canonicalSimplex] at hsub)⟩

private theorem cellLift_bdry {n : ℕ} {C : Finset (StrictChain n)}
    {c : StrictChain n} (hproper : ∀ c' : StrictChain n, c'.1 ⊂ c.1 → c' ∈ C)
    (e : SimplexCategoryᵒᵖ) (s : (SSet.boundary.{u} (c.1.card - 1)).toSSet.obj e) :
    monotoneImageChain (c.canonicalSimplex.comp (stdSimplex.objEquiv s.1).toOrderHom) ∈ C := by
  rcases e with ⟨⟨e⟩⟩
  obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range s.1).mp s.2
  refine hproper _ (lt_of_le_of_ne ?_ ?_)
  · have hsub := monotoneImageChain_comp_subset c.canonicalSimplex (stdSimplex.objEquiv s.1).toOrderHom
    rwa [congrArg Subtype.val c.monotoneImageChain_canonicalSimplex] at hsub
  · intro heq
    have hmem : c.canonicalSimplex j ∈
        (monotoneImageChain (c.canonicalSimplex.comp (stdSimplex.objEquiv s.1).toOrderHom)).1 := by
      rw [heq]; exact (c.orderIso _).2
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    exact hj ⟨i, c.canonicalSimplex_injective hi⟩

private def cellLiftBdry {n : ℕ} {C : Finset (StrictChain n)} (hC : IsDownwardClosedChains C)
    {c : StrictChain n} (hproper : ∀ c' : StrictChain n, c'.1 ⊂ c.1 → c' ∈ C)
    (U : Opens CoherentSpaceU.{u}) (hU : stageSectU.{u} n c.maxElem ∈ U)
    (e : SimplexCategoryᵒᵖ) (s : (SSet.boundary.{u} (c.1.card - 1)).toSSet.obj e) :
    ((barSubPresheaf.{u} n (Opens.comap (stageSectU.{u} n) U) C hC).obj (op c.minElem)).obj e :=
  ULift.up ⟨(cellLift hC hproper U hU e s.1).down.1,
    (cellLift hC hproper U hU e s.1).down.2.1,
    (cellLift hC hproper U hU e s.1).down.2.2.1,
    cellLift_bdry hproper e s⟩

private def cellMapB {n : ℕ} {C : Finset (StrictChain n)} (hC : IsDownwardClosedChains C)
    {c : StrictChain n} (hproper : ∀ c' : StrictChain n, c'.1 ⊂ c.1 → c' ∈ C) :
    stageFilteredPresheaf.{u} n (insert c C) (cellDownwardClosed hC hproper) ⟶
      stageFilteredPresheaf.{u} n C hC where
  app _ := presheafSHomPre
    { app := fun _ ↦
        { app := fun _ ↦ TypeCat.ofHom fun x ↦
            ULift.up ⟨x.down.1, x.down.2.1, x.down.2.2.1, Finset.mem_insert_of_mem x.down.2.2.2⟩
          naturality := fun _ _ _ ↦ rfl }
      naturality := fun _ _ _ ↦ rfl }
  naturality _ _ _ := rfl

private def cellMapA {n : ℕ} {C : Finset (StrictChain n)} (hC : IsDownwardClosedChains C)
    {c : StrictChain n} (hproper : ∀ c' : StrictChain n, c'.1 ⊂ c.1 → c' ∈ C) :
    stageFilteredPresheaf.{u} n (insert c C) (cellDownwardClosed hC hproper) ⟶
      skyKanPresheaf (stageSectU.{u} n c.maxElem)
        ((ihom (Δ[c.1.card - 1] : SSet.{u})).obj ((stagePresheaf.{u} n).obj (op c.minElem))) where
  app U :=
    { app := fun d ↦ TypeCat.ofHom fun α hU ↦
        SSet.yonedaEquiv (curry (
          { app := fun e ↦ TypeCat.ofHom fun x ↦
              α.1 (op c.minElem) e (cellLift hC hproper U.unop hU.down e x.1, x.2)
            naturality := fun e₁ e₂ φ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
              α.2.1 (op c.minElem) φ (cellLift hC hproper U.unop hU.down e₁ x.1) x.2 } :
          (Δ[c.1.card - 1] : SSet.{u}) ⊗ Δ[d.unop.len] ⟶ (stagePresheaf.{u} n).obj (op c.minElem)))
      naturality := fun d₁ d₂ θ ↦ ConcreteCategory.hom_ext _ _ fun α ↦ funext fun hU ↦ by
        apply SSet.yonedaEquiv.symm.injective
        change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry _)) =
          SSet.yonedaEquiv.symm (((ihom (Δ[c.1.card - 1] : SSet.{u})).obj
            ((stagePresheaf.{u} n).obj (op c.minElem))).map θ (SSet.yonedaEquiv (curry _)))
        rw [Equiv.symm_apply_apply, yonedaEquiv_symm_map_apply]
        refine (curry_uncurry _).symm.trans ((congrArg curry ?_).trans (curry_uncurry _))
        rw [uncurry_curry, uncurry_natural_left, uncurry_curry]
        apply NatTrans.ext; funext e; apply ConcreteCategory.hom_ext; intro x
        rfl }
  naturality _ _ _ := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    funext fun _ ↦ rfl)

private def cellMapQ {n : ℕ} {C : Finset (StrictChain n)} (hC : IsDownwardClosedChains C)
    {c : StrictChain n} (hproper : ∀ c' : StrictChain n, c'.1 ⊂ c.1 → c' ∈ C) :
    stageFilteredPresheaf.{u} n C hC ⟶
      skyKanPresheaf (stageSectU.{u} n c.maxElem)
        ((ihom (∂Δ[c.1.card - 1] : SSet.{u})).obj ((stagePresheaf.{u} n).obj (op c.minElem))) where
  app U :=
    { app := fun d ↦ TypeCat.ofHom fun α hU ↦
        SSet.yonedaEquiv (curry (
          { app := fun e ↦ TypeCat.ofHom fun x ↦
              α.1 (op c.minElem) e (cellLiftBdry hC hproper U.unop hU.down e x.1, x.2)
            naturality := fun e₁ e₂ φ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
              α.2.1 (op c.minElem) φ (cellLiftBdry hC hproper U.unop hU.down e₁ x.1) x.2 } :
          (∂Δ[c.1.card - 1] : SSet.{u}) ⊗ Δ[d.unop.len] ⟶ (stagePresheaf.{u} n).obj (op c.minElem)))
      naturality := fun d₁ d₂ θ ↦ ConcreteCategory.hom_ext _ _ fun α ↦ funext fun hU ↦ by
        apply SSet.yonedaEquiv.symm.injective
        change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry _)) =
          SSet.yonedaEquiv.symm (((ihom (∂Δ[c.1.card - 1] : SSet.{u})).obj
            ((stagePresheaf.{u} n).obj (op c.minElem))).map θ (SSet.yonedaEquiv (curry _)))
        rw [Equiv.symm_apply_apply, yonedaEquiv_symm_map_apply]
        refine (curry_uncurry _).symm.trans ((congrArg curry ?_).trans (curry_uncurry _))
        rw [uncurry_curry, uncurry_natural_left, uncurry_curry]
        apply NatTrans.ext; funext e; apply ConcreteCategory.hom_ext; intro x
        rfl }
  naturality _ _ _ := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    funext fun _ ↦ rfl)

private theorem cellMap_comm {n : ℕ} {C : Finset (StrictChain n)} (hC : IsDownwardClosedChains C)
    {c : StrictChain n} (hproper : ∀ c' : StrictChain n, c'.1 ⊂ c.1 → c' ∈ C) :
    cellMapA.{u} hC hproper ≫
        skyKanPresheafMap (stageSectU.{u} n c.maxElem)
          ((pre (SSet.boundary (c.1.card - 1)).ι).app ((stagePresheaf.{u} n).obj (op c.minElem))) =
      cellMapB.{u} hC hproper ≫ cellMapQ.{u} hC hproper := by
  apply NatTrans.ext; funext U; apply NatTrans.ext; funext d
  apply ConcreteCategory.hom_ext; intro α; funext hU
  apply SSet.yonedaEquiv.symm.injective
  change SSet.yonedaEquiv.symm (((pre (SSet.boundary (c.1.card - 1)).ι).app
      ((stagePresheaf.{u} n).obj (op c.minElem))).app d (SSet.yonedaEquiv (curry _))) =
    SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry _))
  rw [← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  refine (curry_uncurry _).symm.trans ((congrArg curry ?_).trans (curry_uncurry _))
  rw [uncurry_curry, uncurry_pre_app, uncurry_curry]
  apply NatTrans.ext; funext e; apply ConcreteCategory.hom_ext; intro x
  rfl

private def cellFactorSimp {n : ℕ} (c : StrictChain n) {e : SimplexCategoryᵒᵖ}
    (f : Fin (e.unop.len + 1) →o StagePoset n) (hf : monotoneImageChain f = c) :
    (Δ[c.1.card - 1] : SSet.{u}).obj e :=
  stdSimplex.objMk
    { toFun := fun i ↦
        (c.orderIso.symm ⟨f i, (Finset.ext_iff.mp (congrArg Subtype.val hf) (f i)).mp
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)⟩).cast (Nat.sub_add_cancel c.card_pos).symm
      monotone' := fun i₁ i₂ hi ↦ by
        let _ := c.linearOrder
        exact c.orderIso.symm.monotone (show (⟨f i₁, _⟩ : c.1) ≤ ⟨f i₂, _⟩ from f.monotone hi) }

private theorem cellFactorSimp_comp {n : ℕ} (c : StrictChain n) {e : SimplexCategoryᵒᵖ}
    (f : Fin (e.unop.len + 1) →o StagePoset n) (hf : monotoneImageChain f = c) :
    c.canonicalSimplex.comp (stdSimplex.objEquiv (cellFactorSimp.{u} c f hf)).toOrderHom = f := by
  apply OrderHom.ext; funext i
  change (c.orderIso (((c.orderIso.symm ⟨f i, _⟩).cast (Nat.sub_add_cancel c.card_pos).symm).cast
    (Nat.sub_add_cancel c.card_pos))).1 = f i
  have hcast : ((c.orderIso.symm ⟨f i, (Finset.ext_iff.mp (congrArg Subtype.val hf) (f i)).mp
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)⟩).cast (Nat.sub_add_cancel c.card_pos).symm).cast
      (Nat.sub_add_cancel c.card_pos) =
      c.orderIso.symm ⟨f i, (Finset.ext_iff.mp (congrArg Subtype.val hf) (f i)).mp
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)⟩ := Fin.ext rfl
  rw [hcast, c.orderIso.apply_symm_apply]

private theorem cellFactorSimp_zero {n : ℕ} {c : StrictChain n} {e : SimplexCategoryᵒᵖ}
    {f : Fin (e.unop.len + 1) →o StagePoset n} (hf : monotoneImageChain f = c) :
    f 0 = c.minElem := by
  apply le_antisymm
  · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp
      ((Finset.ext_iff.mp (congrArg Subtype.val hf) c.minElem).mpr c.minElem_mem)
    rw [← hi]; exact f.monotone (Fin.zero_le i)
  · exact c.minElem_le ((Finset.ext_iff.mp (congrArg Subtype.val hf) (f 0)).mp
      (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩))

private theorem cellFactorSimp_last {n : ℕ} {c : StrictChain n} {e : SimplexCategoryᵒᵖ}
    {f : Fin (e.unop.len + 1) →o StagePoset n} (hf : monotoneImageChain f = c) :
    f (Fin.last e.unop.len) = c.maxElem := by
  apply le_antisymm
  · exact c.le_maxElem ((Finset.ext_iff.mp (congrArg Subtype.val hf) _).mp
      (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
  · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp
      ((Finset.ext_iff.mp (congrArg Subtype.val hf) c.maxElem).mpr c.maxElem_mem)
    rw [← hi]; exact f.monotone (Fin.le_last i)

private theorem cellFactorSimp_lift {n : ℕ} {C : Finset (StrictChain n)}
    (hC : IsDownwardClosedChains C) {c : StrictChain n}
    (hproper : ∀ c' : StrictChain n, c'.1 ⊂ c.1 → c' ∈ C)
    (U : Opens CoherentSpaceU.{u}) (hU : stageSectU.{u} n c.maxElem ∈ U)
    (e : SimplexCategoryᵒᵖ) (s : (Δ[c.1.card - 1] : SSet.{u}).obj e)
    (hEqc : monotoneImageChain (cellLift hC hproper U hU e s).down.1 = c) :
    cellFactorSimp.{u} c (cellLift hC hproper U hU e s).down.1 hEqc = s := by
  apply stdSimplex.objEquiv.injective; ext i
  change ((c.orderIso.symm (c.orderIso ((stdSimplex.objEquiv s i).cast (Nat.sub_add_cancel c.card_pos)))).cast
    (Nat.sub_add_cancel c.card_pos).symm).1 = (stdSimplex.objEquiv s i).1
  rw [c.orderIso.symm_apply_apply]; rfl

private theorem cellLift_mem_boundary_of_mem {n : ℕ} {C : Finset (StrictChain n)}
    {c : StrictChain n} (hc : c ∉ C)
    {e : SimplexCategoryᵒᵖ} (s : (Δ[c.1.card - 1] : SSet.{u}).obj e)
    (hmem : monotoneImageChain (c.canonicalSimplex.comp (stdSimplex.objEquiv s).toOrderHom) ∈ C) :
    s ∈ (SSet.boundary.{u} (c.1.card - 1)).obj e := by
  rcases e with ⟨⟨e⟩⟩
  rw [SSet.mem_boundary_iff_notMem_range]
  by_contra hall
  push Not at hall
  apply hc
  have hEq : monotoneImageChain (c.canonicalSimplex.comp (stdSimplex.objEquiv s).toOrderHom) = c := by
    apply Subtype.ext; ext v
    simp only [monotoneImageChain, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact (c.orderIso _).2
    · intro hv
      obtain ⟨j, hj⟩ := c.orderIso.surjective ⟨v, hv⟩
      obtain ⟨i, hi⟩ := hall (j.cast (Nat.sub_add_cancel c.card_pos).symm)
      refine ⟨i, ?_⟩
      change (c.orderIso ((s i).cast (Nat.sub_add_cancel c.card_pos))).1 = v
      rw [hi]
      have hcast : (j.cast (Nat.sub_add_cancel c.card_pos).symm).cast (Nat.sub_add_cancel c.card_pos) = j :=
        Fin.ext rfl
      rw [hcast, hj]
  exact hEq ▸ hmem

private def cellBuild {n : ℕ} {C : Finset (StrictChain n)} (hC : IsDownwardClosedChains C)
    {c : StrictChain n} (hc : c ∉ C)
    (hproper : ∀ c' : StrictChain n, c'.1 ⊂ c.1 → c' ∈ C)
    (U : (Opens CoherentSpaceU.{u})ᵒᵖ) (d : SimplexCategoryᵒᵖ)
    (αC : ((stageFilteredPresheaf.{u} n C hC).obj U).obj d)
    (βh : ((skyKanPresheaf (stageSectU.{u} n c.maxElem)
      ((ihom (Δ[c.1.card - 1] : SSet.{u})).obj ((stagePresheaf.{u} n).obj (op c.minElem)))).obj U).obj d)
    (hcond : ∀ hU : PLift (stageSectU.{u} n c.maxElem ∈ U.unop),
      ((pre (SSet.boundary (c.1.card - 1)).ι).app ((stagePresheaf.{u} n).obj (op c.minElem))).app d (βh hU) =
        (((cellMapQ.{u} hC hproper).app U).app d αC) hU) :
    ((stageFilteredPresheaf.{u} n (insert c C) (cellDownwardClosed hC hproper)).obj U).obj d := by
  classical
  let k := c.1.card - 1
  let K := (stagePresheaf.{u} n).obj (op c.minElem)
  let evalBeta (hU : stageSectU.{u} n c.maxElem ∈ U.unop) :
      (Δ[k] : SSet.{u}) ⊗ Δ[d.unop.len] ⟶ K :=
    uncurry (SSet.yonedaEquiv.symm (βh ⟨hU⟩))
  have hagree : ∀ (hU : stageSectU.{u} n c.maxElem ∈ U.unop) (e : SimplexCategoryᵒᵖ)
      (x : (SSet.boundary.{u} k).toSSet.obj e) (t : (Δ[d.unop.len] : SSet.{u}).obj e),
      (evalBeta hU).app e (x.1, t) =
        αC.1 (op c.minElem) e (cellLiftBdry hC hproper U.unop hU e x, t) := by
    intro hU e x t
    have h1 := congrArg (fun u ↦ (uncurry (SSet.yonedaEquiv.symm u)).app e (x, t)) (hcond ⟨hU⟩)
    have hL : (uncurry (SSet.yonedaEquiv.symm
        (((pre (SSet.boundary k).ι).app K).app d (βh ⟨hU⟩)))).app e (x, t) =
        (evalBeta hU).app e (x.1, t) := by
      have hcomp : SSet.yonedaEquiv.symm (((pre (SSet.boundary k).ι).app K).app d (βh ⟨hU⟩)) =
          SSet.yonedaEquiv.symm (βh ⟨hU⟩) ≫ (pre (SSet.boundary k).ι).app K := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rw [hcomp, uncurry_pre_app]; rfl
    have hR : (uncurry (SSet.yonedaEquiv.symm ((((cellMapQ.{u} hC hproper).app U).app d αC) ⟨hU⟩))).app e (x, t) =
        αC.1 (op c.minElem) e (cellLiftBdry hC hproper U.unop hU e x, t) := by
      change (uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry _)))).app e (x, t) = _
      rw [Equiv.symm_apply_apply, uncurry_curry]; rfl
    exact hL.symm.trans (h1.trans hR)
  exact ⟨fun pv e pair ↦
      if hmemC : monotoneImageChain pair.1.down.1 ∈ C then
        αC.1 pv e (ULift.up ⟨pair.1.down.1, pair.1.down.2.1, pair.1.down.2.2.1, hmemC⟩, pair.2)
      else
        have hEqc : monotoneImageChain pair.1.down.1 = c :=
          (Finset.mem_insert.mp pair.1.down.2.2.2).resolve_right hmemC
        have hp_le : pv.unop ≤ c.minElem := cellFactorSimp_zero hEqc ▸ pair.1.down.2.1
        have hU : stageSectU.{u} n c.maxElem ∈ U.unop := cellFactorSimp_last hEqc ▸ pair.1.down.2.2.1
        ((stagePresheaf.{u} n).map (stageHomOfLE hp_le).op).app e
          ((evalBeta hU).app e (cellFactorSimp c pair.1.down.1 hEqc, pair.2)),
     fun pv e₁ e₂ φ a t ↦ by
       change (if hmemC : monotoneImageChain (a.down.1.comp φ.unop.toOrderHom) ∈ C then _ else _) =
         ((stagePresheaf.{u} n).obj pv).map φ
           (if hmemC : monotoneImageChain a.down.1 ∈ C then _ else _)
       by_cases h1 : monotoneImageChain a.down.1 ∈ C
       · have h2 : monotoneImageChain (a.down.1.comp φ.unop.toOrderHom) ∈ C :=
           hC _ h1 _ (monotoneImageChain_comp_subset _ _)
         simp only [h1, h2, dite_true]
         exact αC.2.1 pv φ (ULift.up ⟨a.down.1, a.down.2.1, a.down.2.2.1, h1⟩) t
       · have hEqc : monotoneImageChain a.down.1 = c :=
           (Finset.mem_insert.mp a.down.2.2.2).resolve_right h1
         simp only [h1, dite_false]
         by_cases h2 : monotoneImageChain (a.down.1.comp φ.unop.toOrderHom) ∈ C
         · simp only [h2, dite_true]
           have hp_le : pv.unop ≤ c.minElem := cellFactorSimp_zero hEqc ▸ a.down.2.1
           have hU : stageSectU.{u} n c.maxElem ∈ U.unop := cellFactorSimp_last hEqc ▸ a.down.2.2.1
           let s2 : (Δ[k] : SSet.{u}).obj e₂ := (Δ[k] : SSet.{u}).map φ (cellFactorSimp c a.down.1 hEqc)
           have hv_eq : a.down.1.comp φ.unop.toOrderHom =
               c.canonicalSimplex.comp (stdSimplex.objEquiv s2).toOrderHom := by
             rw [← cellFactorSimp_comp.{u} c a.down.1 hEqc]; rfl
           have hs2_bdry : s2 ∈ (SSet.boundary.{u} k).obj e₂ :=
             cellLift_mem_boundary_of_mem hc s2 (hv_eq ▸ h2)
           have hnat1 := ConcreteCategory.congr_hom
             (((stagePresheaf.{u} n).map (stageHomOfLE hp_le).op).naturality φ)
             ((evalBeta hU).app e₁ (cellFactorSimp c a.down.1 hEqc, t))
           have hnat2 := ConcreteCategory.congr_hom ((evalBeta hU).naturality φ)
             (show ((Δ[k] : SSet.{u}) ⊗ Δ[d.unop.len]).obj e₁ from (cellFactorSimp c a.down.1 hEqc, t))
           have hnatB : ((stagePresheaf.{u} n).obj pv).map φ
               (((stagePresheaf.{u} n).map (stageHomOfLE hp_le).op).app e₁
                 ((evalBeta hU).app e₁ (cellFactorSimp c a.down.1 hEqc, t))) =
               ((stagePresheaf.{u} n).map (stageHomOfLE hp_le).op).app e₂
                 ((evalBeta hU).app e₂ (s2, (Δ[d.unop.len] : SSet.{u}).map φ t)) := by
             refine hnat1.symm.trans ?_
             exact congrArg (((stagePresheaf.{u} n).map (stageHomOfLE hp_le).op).app e₂) hnat2.symm
           rw [hnatB, hagree hU e₂ ⟨s2, hs2_bdry⟩ _]
           have hnatα := αC.2.2 (stageHomOfLE hp_le).op e₂
             (cellLiftBdry hC hproper U.unop hU e₂ ⟨s2, hs2_bdry⟩)
             ((Δ[d.unop.len] : SSet.{u}).map φ t)
           rw [← hnatα]
           rcases pv with ⟨pv⟩
           dsimp only [unop_op]
           refine congrArg (αC.1 (op pv) e₂) (Prod.ext ?_ rfl)
           apply ULift.ext; apply Subtype.ext; exact hv_eq
         · simp only [h2, dite_false]
           have hEqc2 : monotoneImageChain (a.down.1.comp φ.unop.toOrderHom) = c :=
             (Finset.mem_insert.mp (cellDownwardClosed hC hproper _ a.down.2.2.2 _
               (monotoneImageChain_comp_subset _ _))).resolve_right h2
           have hp_le : pv.unop ≤ c.minElem := cellFactorSimp_zero hEqc ▸ a.down.2.1
           have hU : stageSectU.{u} n c.maxElem ∈ U.unop := cellFactorSimp_last hEqc ▸ a.down.2.2.1
           have hfac_eq : cellFactorSimp c (a.down.1.comp φ.unop.toOrderHom) hEqc2 =
               (Δ[k] : SSet.{u}).map φ (cellFactorSimp c a.down.1 hEqc) := by
             apply stdSimplex.objEquiv.injective; ext i; rfl
           change ((stagePresheaf.{u} n).map (stageHomOfLE hp_le).op).app e₂
               ((evalBeta hU).app e₂
                 (cellFactorSimp c (a.down.1.comp φ.unop.toOrderHom) hEqc2, (Δ[d.unop.len] : SSet.{u}).map φ t)) = _
           rw [hfac_eq]
           have hnat1 := ConcreteCategory.congr_hom
             (((stagePresheaf.{u} n).map (stageHomOfLE hp_le).op).naturality φ)
             ((evalBeta hU).app e₁ (cellFactorSimp c a.down.1 hEqc, t))
           have hnat2 := ConcreteCategory.congr_hom ((evalBeta hU).naturality φ)
             (show ((Δ[k] : SSet.{u}) ⊗ Δ[d.unop.len]).obj e₁ from (cellFactorSimp c a.down.1 hEqc, t))
           exact (congrArg (((stagePresheaf.{u} n).map (stageHomOfLE hp_le).op).app e₂) hnat2).trans hnat1,
     fun {p₁ p₂} ψ e a t ↦ by
       change (if hmemC : monotoneImageChain a.down.1 ∈ C then _ else _) =
         ((stagePresheaf.{u} n).map ψ).app e
           (if hmemC : monotoneImageChain a.down.1 ∈ C then _ else _)
       by_cases h1 : monotoneImageChain a.down.1 ∈ C
       · simp only [h1, dite_true]
         exact αC.2.2 ψ e (ULift.up ⟨a.down.1, a.down.2.1, a.down.2.2.1, h1⟩) t
       · simp only [h1, dite_false]
         have hEqc : monotoneImageChain a.down.1 = c :=
           (Finset.mem_insert.mp a.down.2.2.2).resolve_right h1
         have hp1 : p₁.unop ≤ c.minElem := cellFactorSimp_zero hEqc ▸ a.down.2.1
         have hp2 : p₂.unop ≤ c.minElem := le_trans (le_of_stageHom ψ.unop) hp1
         have hU : stageSectU.{u} n c.maxElem ∈ U.unop := cellFactorSimp_last hEqc ▸ a.down.2.2.1
         have hcomp : ((stagePresheaf.{u} n).map (stageHomOfLE hp2).op).app e =
             ((stagePresheaf.{u} n).map (stageHomOfLE hp1).op).app e ≫
               ((stagePresheaf.{u} n).map ψ).app e := by
           have : (stageHomOfLE hp2).op = (stageHomOfLE hp1).op ≫ ψ := rfl
           rw [this, (stagePresheaf.{u} n).map_comp]; rfl
         exact ConcreteCategory.congr_hom hcomp
           ((evalBeta hU).app e (cellFactorSimp c a.down.1 hEqc, t))⟩

private theorem cellBuild_fst {n : ℕ} {C : Finset (StrictChain n)} (hC : IsDownwardClosedChains C)
    {c : StrictChain n} (hc : c ∉ C)
    (hproper : ∀ c' : StrictChain n, c'.1 ⊂ c.1 → c' ∈ C)
    (U : (Opens CoherentSpaceU.{u})ᵒᵖ) (d : SimplexCategoryᵒᵖ)
    (αC : ((stageFilteredPresheaf.{u} n C hC).obj U).obj d)
    (βh : ((skyKanPresheaf (stageSectU.{u} n c.maxElem)
      ((ihom (Δ[c.1.card - 1] : SSet.{u})).obj ((stagePresheaf.{u} n).obj (op c.minElem)))).obj U).obj d)
    (hcond : ∀ hU : PLift (stageSectU.{u} n c.maxElem ∈ U.unop),
      ((pre (SSet.boundary (c.1.card - 1)).ι).app ((stagePresheaf.{u} n).obj (op c.minElem))).app d (βh hU) =
        (((cellMapQ.{u} hC hproper).app U).app d αC) hU) :
    ((cellMapA.{u} hC hproper).app U).app d (cellBuild hC hc hproper U d αC βh hcond) = βh := by
  funext hU
  apply SSet.yonedaEquiv.symm.injective
  refine (curry_uncurry _).symm.trans ((congrArg curry ?_).trans (curry_uncurry _))
  change uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry _))) = _
  rw [Equiv.symm_apply_apply, uncurry_curry]
  apply NatTrans.ext; funext e; apply ConcreteCategory.hom_ext; intro x
  change (if hmemC : monotoneImageChain (cellLift hC hproper U.unop hU.down e x.1).down.1 ∈ C then _ else _) = _
  by_cases h1 : monotoneImageChain (cellLift hC hproper U.unop hU.down e x.1).down.1 ∈ C
  · simp only [h1, dite_true]
    have hx_bdry : x.1 ∈ (SSet.boundary.{u} (c.1.card - 1)).obj e :=
      cellLift_mem_boundary_of_mem hc x.1 h1
    let xb : (SSet.boundary.{u} (c.1.card - 1)).toSSet.obj e := ⟨x.1, hx_bdry⟩
    have h1' := congrArg (fun u ↦ (uncurry (SSet.yonedaEquiv.symm u)).app e (xb, x.2)) (hcond hU)
    have hL : (uncurry (SSet.yonedaEquiv.symm
        (((pre (SSet.boundary (c.1.card - 1)).ι).app
          ((stagePresheaf.{u} n).obj (op c.minElem))).app d (βh hU)))).app e (xb, x.2) =
        (uncurry (SSet.yonedaEquiv.symm (βh hU))).app e (x.1, x.2) := by
      have hcomp : SSet.yonedaEquiv.symm
          (((pre (SSet.boundary (c.1.card - 1)).ι).app
            ((stagePresheaf.{u} n).obj (op c.minElem))).app d (βh hU)) =
          SSet.yonedaEquiv.symm (βh hU) ≫
            (pre (SSet.boundary (c.1.card - 1)).ι).app ((stagePresheaf.{u} n).obj (op c.minElem)) := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rw [hcomp, uncurry_pre_app]; rfl
    have hR : (uncurry (SSet.yonedaEquiv.symm
        ((((cellMapQ.{u} hC hproper).app U).app d αC) hU))).app e (xb, x.2) =
        αC.1 (op c.minElem) e (cellLiftBdry hC hproper U.unop hU.down e xb, x.2) := by
      change (uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry _)))).app e _ = _
      rw [Equiv.symm_apply_apply, uncurry_curry]; rfl
    exact hR.symm.trans (h1'.symm.trans hL)
  · simp only [h1, dite_false]
    have hEqc : monotoneImageChain (cellLift hC hproper U.unop hU.down e x.1).down.1 = c :=
      (Finset.mem_insert.mp (cellLift hC hproper U.unop hU.down e x.1).down.2.2.2).resolve_right h1
    have hid : ((stagePresheaf.{u} n).map (stageHomOfLE (le_refl c.minElem)).op).app e = 𝟙 _ := by
      have : (stageHomOfLE (le_refl c.minElem)).op = 𝟙 (op c.minElem) := rfl
      rw [this, (stagePresheaf.{u} n).map_id]; rfl
    change ((stagePresheaf.{u} n).map (stageHomOfLE (le_refl c.minElem)).op).app e
      ((uncurry (SSet.yonedaEquiv.symm (βh hU))).app e
        (cellFactorSimp c (cellLift hC hproper U.unop hU.down e x.1).down.1 hEqc, x.2)) = _
    rw [hid, cellFactorSimp_lift hC hproper U.unop hU.down e x.1 hEqc]; rfl

private theorem cellBuild_snd {n : ℕ} {C : Finset (StrictChain n)} (hC : IsDownwardClosedChains C)
    {c : StrictChain n} (hc : c ∉ C)
    (hproper : ∀ c' : StrictChain n, c'.1 ⊂ c.1 → c' ∈ C)
    (U : (Opens CoherentSpaceU.{u})ᵒᵖ) (d : SimplexCategoryᵒᵖ)
    (αC : ((stageFilteredPresheaf.{u} n C hC).obj U).obj d)
    (βh : ((skyKanPresheaf (stageSectU.{u} n c.maxElem)
      ((ihom (Δ[c.1.card - 1] : SSet.{u})).obj ((stagePresheaf.{u} n).obj (op c.minElem)))).obj U).obj d)
    (hcond : ∀ hU : PLift (stageSectU.{u} n c.maxElem ∈ U.unop),
      ((pre (SSet.boundary (c.1.card - 1)).ι).app ((stagePresheaf.{u} n).obj (op c.minElem))).app d (βh hU) =
        (((cellMapQ.{u} hC hproper).app U).app d αC) hU) :
    ((cellMapB.{u} hC hproper).app U).app d (cellBuild hC hc hproper U d αC βh hcond) = αC := by
  apply Subtype.ext; funext pv e pair
  change (if hmemC : monotoneImageChain pair.1.down.1 ∈ C then _ else _) = _
  simp only [pair.1.down.2.2.2, dite_true]
  rfl

private theorem cellBuild_uniq {n : ℕ} {C : Finset (StrictChain n)} (hC : IsDownwardClosedChains C)
    {c : StrictChain n} (hc : c ∉ C)
    (hproper : ∀ c' : StrictChain n, c'.1 ⊂ c.1 → c' ∈ C)
    (U : (Opens CoherentSpaceU.{u})ᵒᵖ) (d : SimplexCategoryᵒᵖ)
    (αC : ((stageFilteredPresheaf.{u} n C hC).obj U).obj d)
    (βh : ((skyKanPresheaf (stageSectU.{u} n c.maxElem)
      ((ihom (Δ[c.1.card - 1] : SSet.{u})).obj ((stagePresheaf.{u} n).obj (op c.minElem)))).obj U).obj d)
    (hcond : ∀ hU : PLift (stageSectU.{u} n c.maxElem ∈ U.unop),
      ((pre (SSet.boundary (c.1.card - 1)).ι).app ((stagePresheaf.{u} n).obj (op c.minElem))).app d (βh hU) =
        (((cellMapQ.{u} hC hproper).app U).app d αC) hU)
    (y : ((stageFilteredPresheaf.{u} n (insert c C) (cellDownwardClosed hC hproper)).obj U).obj d)
    (hy1 : ((cellMapA.{u} hC hproper).app U).app d y = βh)
    (hy2 : ((cellMapB.{u} hC hproper).app U).app d y = αC) :
    y = cellBuild hC hc hproper U d αC βh hcond := by
  apply Subtype.ext; funext pv e pair
  change y.1 pv e pair = (if hmemC : monotoneImageChain pair.1.down.1 ∈ C then _ else _)
  by_cases h1 : monotoneImageChain pair.1.down.1 ∈ C
  · simp only [h1, dite_true]
    exact congrFun (congrFun (congrFun (congrArg Subtype.val hy2) pv) e)
      (ULift.up ⟨pair.1.down.1, pair.1.down.2.1, pair.1.down.2.2.1, h1⟩, pair.2)
  · simp only [h1, dite_false]
    have hEqc : monotoneImageChain pair.1.down.1 = c :=
      (Finset.mem_insert.mp pair.1.down.2.2.2).resolve_right h1
    have hp_le : pv.unop ≤ c.minElem := cellFactorSimp_zero hEqc ▸ pair.1.down.2.1
    have hU : stageSectU.{u} n c.maxElem ∈ U.unop := cellFactorSimp_last hEqc ▸ pair.1.down.2.2.1
    let fs := cellFactorSimp.{u} c pair.1.down.1 hEqc
    have hfs_eq : (cellLift hC hproper U.unop hU e fs).down.1 = pair.1.down.1 :=
      cellFactorSimp_comp.{u} c pair.1.down.1 hEqc
    have hev := congrArg (fun u ↦ (uncurry (SSet.yonedaEquiv.symm u)).app e (fs, pair.2))
      (congrFun hy1 ⟨hU⟩)
    change y.1 pv e pair = ((stagePresheaf.{u} n).map (stageHomOfLE hp_le).op).app e
      ((uncurry (SSet.yonedaEquiv.symm (βh ⟨hU⟩))).app e (fs, pair.2))
    rw [← hev]
    have hL : (uncurry (SSet.yonedaEquiv.symm ((((cellMapA.{u} hC hproper).app U).app d y) ⟨hU⟩))).app e (fs, pair.2) =
        y.1 (op c.minElem) e (cellLift hC hproper U.unop hU e fs, pair.2) := by
      change (uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry _)))).app e _ = _
      rw [Equiv.symm_apply_apply, uncurry_curry]; rfl
    rw [hL, ← y.2.2 (stageHomOfLE hp_le).op e (cellLift hC hproper U.unop hU e fs) pair.2]
    rcases pv with ⟨pv⟩
    dsimp only [unop_op]
    refine congrArg (y.1 (op pv) e) (Prod.ext ?_ rfl)
    apply ULift.ext; apply Subtype.ext; exact hfs_eq.symm

private theorem isPullback_of_app_app {J : Type u} [SmallCategory J]
    {P A B S : J ⥤ SSet.{u}} {a : P ⟶ A} {b : P ⟶ B} {p : A ⟶ S} {q : B ⟶ S}
    (w : a ≫ p = b ≫ q)
    (h : ∀ U d,
      ∃ build : ∀ (β : (A.obj U).obj d) (α : (B.obj U).obj d),
          (p.app U).app d β = (q.app U).app d α → (P.obj U).obj d,
        (∀ β α hEq, (a.app U).app d (build β α hEq) = β) ∧
        (∀ β α hEq, (b.app U).app d (build β α hEq) = α) ∧
        (∀ β α hEq (y : (P.obj U).obj d),
          (a.app U).app d y = β → (b.app U).app d y = α → y = build β α hEq)) :
    IsPullback a b p q := by
  refine IsPullback.of_isLimit (c := PullbackCone.mk a b w) ?_
  apply evaluationJointlyReflectsLimits; intro U
  apply evaluationJointlyReflectsLimits; intro d
  let build := Classical.choose (h U d)
  have hspec := Classical.choose_spec (h U d)
  obtain ⟨hfst, hsnd, huniq⟩ := hspec
  have hwUd : (a.app U).app d ≫ (p.app U).app d = (b.app U).app d ≫ (q.app U).app d :=
    NatTrans.congr_app (NatTrans.congr_app w U) d
  refine (IsLimit.postcomposeHomEquiv
    (diagramIsoCospan ((cospan p q ⋙ (evaluation _ _).obj U) ⋙
      (evaluation _ _).obj d)) _) ?_
  refine IsLimit.ofIsoLimit
    (r := PullbackCone.mk ((a.app U).app d) ((b.app U).app d) hwUd)
    ?_ (PullbackCone.ext (Iso.refl _)
      (by dsimp [PullbackCone.fst, diagramIsoCospan]; exact (Category.comp_id _).symm)
      (by dsimp [PullbackCone.snd, diagramIsoCospan]; exact (Category.comp_id _).symm))
  refine PullbackCone.isLimitAux' _ fun s ↦ ?_
  refine ⟨TypeCat.ofHom fun z ↦
      build (s.fst z) (s.snd z) (ConcreteCategory.congr_hom s.condition z),
    ConcreteCategory.hom_ext _ _ fun z ↦ hfst (s.fst z) (s.snd z) _,
    ConcreteCategory.hom_ext _ _ fun z ↦ hsnd (s.fst z) (s.snd z) _,
    fun {m} hm1 hm2 ↦ ConcreteCategory.hom_ext _ _ fun z ↦
      huniq (s.fst z) (s.snd z) _ (m z)
        (ConcreteCategory.congr_hom hm1 z) (ConcreteCategory.congr_hom hm2 z)⟩

/-- **Cell-attachment pullback square** for `stageFilteredPresheaf`: adding one minimal missing
chain `c` (of cardinality `k + 1`) to a downward-closed set `C` of chains yields a strict pullback
square of simplicial presheaves whose right vertical map is a pointwise Kan fibration between
skyscraper presheaves at `stageSectU n c.maxElem`. -/
private theorem stageFilteredPresheaf_cell_isPullback {n : ℕ}
    (C : Finset (StrictChain n)) (hC : IsDownwardClosedChains C)
    (c : StrictChain n) (hc : c ∉ C)
    (hproper : ∀ c' : StrictChain n, c'.1 ⊂ c.1 → c' ∈ C) :
    let hC' : IsDownwardClosedChains (insert c C) := cellDownwardClosed hC hproper
    let k := c.1.card - 1
    let K := (stagePresheaf.{u} n).obj (op c.minElem)
    let p : skyKanPresheaf (stageSectU.{u} n c.maxElem) ((ihom (Δ[k] : SSet.{u})).obj K) ⟶
        skyKanPresheaf (stageSectU.{u} n c.maxElem) ((ihom (∂Δ[k] : SSet.{u})).obj K) :=
      skyKanPresheafMap (stageSectU.{u} n c.maxElem) ((pre (SSet.boundary k).ι).app K)
    ∃ (a : stageFilteredPresheaf.{u} n (insert c C) hC' ⟶
            skyKanPresheaf (stageSectU.{u} n c.maxElem) ((ihom (Δ[k] : SSet.{u})).obj K))
      (b : stageFilteredPresheaf.{u} n (insert c C) hC' ⟶ stageFilteredPresheaf.{u} n C hC)
      (q : stageFilteredPresheaf.{u} n C hC ⟶
            skyKanPresheaf (stageSectU.{u} n c.maxElem) ((ihom (∂Δ[k] : SSet.{u})).obj K)),
      IsPullback a b p q := by
  intro hC' k K p
  refine ⟨cellMapA hC hproper, cellMapB hC hproper, cellMapQ hC hproper,
    isPullback_of_app_app (cellMap_comm hC hproper) fun U d ↦
      ⟨fun β α hEq ↦ cellBuild hC hc hproper U d α β (fun hU ↦ congrFun hEq hU),
       fun β α hEq ↦ cellBuild_fst hC hc hproper U d α β (fun hU ↦ congrFun hEq hU),
       fun β α hEq ↦ cellBuild_snd hC hc hproper U d α β (fun hU ↦ congrFun hEq hU),
       fun β α hEq y hy1 hy2 ↦
         cellBuild_uniq hC hc hproper U d α β (fun hU ↦ congrFun hEq hU) y hy1 hy2⟩⟩

/-- Finite induction principle on downward-closed subsets `C : Finset (StrictChain n)`:
any property holding for `∅` and preserved under attaching a single minimal chain `c` holds for
every downward-closed `C`. -/
private theorem downwardClosedChains_induction {n : ℕ}
    (P : ∀ (C : Finset (StrictChain n)), IsDownwardClosedChains C → Prop)
    (h0 : P ∅ (fun _ hc ↦ (Finset.notMem_empty _ hc).elim))
    (hstep : ∀ (C : Finset (StrictChain n)) (hC : IsDownwardClosedChains C)
      (c : StrictChain n), c ∉ C →
      (∀ c' : StrictChain n, c'.1 ⊂ c.1 → c' ∈ C) →
      ∀ (hC' : IsDownwardClosedChains (insert c C)),
      P C hC → P (insert c C) hC') :
    ∀ (C : Finset (StrictChain n)) (hC : IsDownwardClosedChains C), P C hC := by
  intro C
  induction C using Finset.strongInduction with
  | H C ih =>
    intro hC
    by_cases hne : C.Nonempty
    · obtain ⟨c, hcC, hcmax⟩ := Finset.exists_max_image C (fun c : StrictChain n ↦ c.1.card) hne
      let C₀ := C.erase c
      have hsub : C₀ ⊂ C := Finset.erase_ssubset hcC
      have hC₀ : IsDownwardClosedChains C₀ := fun d hd d' hle ↦ by
        obtain ⟨hdne, hdC⟩ := Finset.mem_erase.mp hd
        refine Finset.mem_erase.mpr ⟨fun heq ↦ hdne ?_, hC d hdC d' hle⟩
        subst heq
        exact Subtype.ext (Finset.eq_of_subset_of_card_le hle (hcmax d hdC)).symm
      have hproper : ∀ c' : StrictChain n, c'.1 ⊂ c.1 → c' ∈ C₀ := fun c' hlt ↦
        Finset.mem_erase.mpr ⟨fun heq ↦ ne_of_lt hlt (congrArg Subtype.val heq),
          hC c hcC c' (le_of_lt hlt)⟩
      have hEq : insert c C₀ = C := Finset.insert_erase hcC
      have hC' : IsDownwardClosedChains (insert c C₀) := hEq.symm ▸ hC
      have hP' := hstep C₀ hC₀ c (Finset.notMem_erase c C) hproper hC' (ih C₀ hsub hC₀)
      have htrans : ∀ (D : Finset (StrictChain n)) (hD : IsDownwardClosedChains D),
          D = insert c C₀ → P D hD := by
        rintro _ _ rfl; exact hP'
      exact htrans C hC hEq.symm
    · have hEmpty : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst hEmpty
      exact h0

/-- Base case `C = ∅`: `stageFilteredPresheaf n ∅` is pointwise isomorphic to `Δ[0]`. -/
private def stageFilteredPresheafEmptyIso (n : ℕ) (U : (Opens CoherentSpaceU.{u})ᵒᵖ) :
    (stageFilteredPresheaf.{u} n ∅ (fun _ hc ↦ (Finset.notMem_empty _ hc).elim)).obj U ≅
      (Δ[0] : SSet.{u}) where
  hom := { app := fun _ ↦ TypeCat.ofHom fun _ ↦ stdSimplex.objMk (OrderHom.const _ (0 : Fin 1))
           naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
             stdSimplex.objEquiv.injective (by ext i; exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)) }
  inv := { app := fun _ ↦ TypeCat.ofHom fun _ ↦
             ⟨fun _ _ x ↦ (Finset.notMem_empty _ x.1.down.2.2.2).elim,
              fun _ _ _ _ a _ ↦ (Finset.notMem_empty _ a.down.2.2.2).elim,
              fun _ _ a _ ↦ (Finset.notMem_empty _ a.down.2.2.2).elim⟩
           naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext <|
             funext fun _ ↦ funext fun _ ↦ funext fun x ↦ (Finset.notMem_empty _ x.1.down.2.2.2).elim }
  hom_inv_id := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext <|
    funext fun _ ↦ funext fun _ ↦ funext fun x ↦ (Finset.notMem_empty _ x.1.down.2.2.2).elim)
  inv_hom_id := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    stdSimplex.objEquiv.injective (by ext i; exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)))

/-- Every filtered stage presheaf is pointwise a Kan complex. -/
private theorem kanComplex_stageFilteredPresheaf (n : ℕ) (C : Finset (StrictChain n))
    (hC : IsDownwardClosedChains C) (U : (Opens CoherentSpaceU.{u})ᵒᵖ) :
    ((stageFilteredPresheaf.{u} n C hC).obj U).KanComplex := by
  refine downwardClosedChains_induction
    (fun C hC ↦ ∀ U, ((stageFilteredPresheaf.{u} n C hC).obj U).KanComplex)
    (fun U ↦ kanComplex_of_iso (stageFilteredPresheafEmptyIso n U).symm)
    (fun C hC c hc hproper _ ih U ↦ ?_) C hC U
  obtain ⟨a, b, q, hpb⟩ := stageFilteredPresheaf_cell_isPullback C hC c hc hproper
  let : ((stagePresheaf.{u} n).obj (op c.minElem)).KanComplex := kanComplex_stagePresheaf n _
  let : ((stageFilteredPresheaf.{u} n C hC).obj U).KanComplex := ih U
  let : Fibration ((pre (SSet.boundary (c.1.card - 1)).ι).app
      ((stagePresheaf.{u} n).obj (op c.minElem))) := inferInstance
  let : Fibration ((skyKanPresheafMap (stageSectU.{u} n c.maxElem)
      ((pre (SSet.boundary (c.1.card - 1)).ι).app
        ((stagePresheaf.{u} n).obj (op c.minElem)))).app U) :=
    fibration_skyKanPresheafMap _ _ U
  have hpbU : IsPullback (a.app U) (b.app U)
      ((skyKanPresheafMap (stageSectU.{u} n c.maxElem)
        ((pre (SSet.boundary (c.1.card - 1)).ι).app
          ((stagePresheaf.{u} n).obj (op c.minElem)))).app U)
      (q.app U) := hpb.map ((CategoryTheory.evaluation _ _).obj U)
  let : Fibration (b.app U) := kanFibration_of_pullback hpbU
  exact isFibrant_of_fibration (b.app U)

/-- Every stage presheaf `stageStrictPresheaf n` is pointwise a Kan complex. -/
theorem kanComplex_stageStrictPresheaf (n : ℕ) (U : (Opens CoherentSpaceU.{u})ᵒᵖ) :
    ((stageStrictPresheaf.{u} n).obj U).KanComplex :=
  kanComplex_stageFilteredPresheaf n (allStrictChains n) (fun _ _ c' _ ↦ mem_allStrictChains c') U

/-- Every filtered stage presheaf is a strict simplicial sheaf on `CoherentSpaceU.{u}`. -/
private theorem isSimplicialPresheafSheaf_stageFilteredPresheaf (n : ℕ)
    (C : Finset (StrictChain n)) (hC : IsDownwardClosedChains C) :
    IsSimplicialPresheafSheaf
      (fun (U : Opens CoherentSpaceU.{u}) (S : Set (Opens CoherentSpaceU.{u})) ↦
        (U : Set CoherentSpaceU.{u}) ⊆ ⋃ V ∈ S, (V : Set CoherentSpaceU.{u}))
      (stageFilteredPresheaf.{u} n C hC) := by
  refine downwardClosedChains_induction
    (fun C hC ↦ IsSimplicialPresheafSheaf
      (fun (U : Opens CoherentSpaceU.{u}) (S : Set (Opens CoherentSpaceU.{u})) ↦
        (U : Set CoherentSpaceU.{u}) ⊆ ⋃ V ∈ S, (V : Set CoherentSpaceU.{u}))
      (stageFilteredPresheaf.{u} n C hC))
    ?_ (fun C hC c hc hproper hC' ih ↦ ?_) C hC
  · refine (isSimplicialPresheafSheaf_iff_isSheaf
      (Homeomorph.ulift.{u + 1, u} (X := CoherentSpaceU.{u}))
      (stageFilteredPresheaf.{u} n ∅ (fun _ hc ↦ (Finset.notMem_empty _ hc).elim))
      (kanComplex_stageFilteredPresheaf n ∅ _)).2 ?_
    intro U S _
    refine isLimitDiagram_posetCone_of_isFinal' _ _ fun V _ ↦ ?_
    rw [strictPresheafDiagram_vertex]
    exact isFinal_ofKan_of_iso_stdSimplexZero
      (kanComplex_stageFilteredPresheaf n ∅ _ (op ((Homeomorph.ulift.{u + 1, u}).opensCongr V)))
      (stageFilteredPresheafEmptyIso n (op ((Homeomorph.ulift.{u + 1, u}).opensCongr V)))
  · obtain ⟨a, b, q, hpb⟩ := stageFilteredPresheaf_cell_isPullback C hC c hc hproper
    let : ((stagePresheaf.{u} n).obj (op c.minElem)).KanComplex := kanComplex_stagePresheaf n _
    let : Fibration ((pre (SSet.boundary (c.1.card - 1)).ι).app
        ((stagePresheaf.{u} n).obj (op c.minElem))) := inferInstance
    exact isSimplicialPresheafSheaf_of_isPullback hpb
      (fun U ↦ fibration_skyKanPresheafMap _ _ U)
      (kanComplex_stageFilteredPresheaf n (insert c C) hC')
      (kanComplex_skyKanPresheaf (stageSectU.{u} n c.maxElem))
      (kanComplex_skyKanPresheaf (stageSectU.{u} n c.maxElem))
      (kanComplex_stageFilteredPresheaf n C hC)
      (isSimplicialPresheafSheaf_skyKanPresheaf _)
      (isSimplicialPresheafSheaf_skyKanPresheaf _)
      ih

/-- Every stage presheaf `stageStrictPresheaf n` defines a sheaf of spaces on
`ULift.{u + 1} CoherentSpaceU.{u}`. -/
theorem isSheaf_stageStrictPresheaf (n : ℕ) :
    IsSheaf (strictPresheafDiagramOfSpace (stageStrictPresheaf.{u} n)
      (kanComplex_stageStrictPresheaf n)) :=
  (isSimplicialPresheafSheaf_iff_isSheaf _ (stageStrictPresheaf.{u} n)
    (kanComplex_stageStrictPresheaf n)).1
    (isSimplicialPresheafSheaf_stageFilteredPresheaf n (allStrictChains n)
      (fun _ _ c' _ ↦ mem_allStrictChains c'))

/-- The `n`-th sheaf `F_n` as an object of `sheavesOfSpace (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u}`. -/
def stageSheaf (n : ℕ) :
    (sheavesOfSpace (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
  sheafOfDiagram _ (isSheaf_stageStrictPresheaf n)

/-! #### Basic-open homotopy equivalence and local boundary fillers -/

/-- The basic open `stageProjU n ⁻¹' principalOpen p` of `CoherentSpaceU.{u}` determined by
`p : StagePoset n`. -/
@[expose] def basicOpenU (n : ℕ) (p : StagePoset n) : Opens CoherentSpaceU.{u} :=
  Opens.comap (stageProjU.{u} n) (principalOpen p)

private theorem mem_comap_stageSectU_basicOpenU_iff {n : ℕ} {p q : StagePoset n} :
    q ∈ Opens.comap (stageSectU.{u} n) (basicOpenU.{u} n p) ↔ q ≤ p := by
  change stageProj n (stageSect n q) ≤ p ↔ q ≤ p
  rw [stageProj_comp_stageSect]

/-- Evaluation at `p` from sections of `stageStrictPresheaf n` over `basicOpenU n p` to
`(stagePresheaf n).obj (op p)`. -/
private def stageBasicEval (n : ℕ) (p : StagePoset n) :
    (stageStrictPresheaf.{u} n).obj (op (basicOpenU.{u} n p)) ⟶
      (stagePresheaf.{u} n).obj (op p) where
  app d := TypeCat.ofHom fun α ↦
    let cp : ((barSubPresheaf.{u} n (Opens.comap (stageSectU.{u} n) (basicOpenU.{u} n p))
        (allStrictChains n) (fun _ _ c' _ ↦ mem_allStrictChains c')).obj (op p)).obj d :=
      ULift.up ⟨OrderHom.const _ p, le_refl p,
        mem_comap_stageSectU_basicOpenU_iff.mpr (le_refl p), mem_allStrictChains _⟩
    α.1 (op p) d (cp, stdSimplex.objMk OrderHom.id)
  naturality d₁ d₂ φ := ConcreteCategory.hom_ext _ _ fun α ↦ by
    let cp₁ : ((barSubPresheaf.{u} n (Opens.comap (stageSectU.{u} n) (basicOpenU.{u} n p))
        (allStrictChains n) (fun _ _ c' _ ↦ mem_allStrictChains c')).obj (op p)).obj d₁ :=
      ULift.up ⟨OrderHom.const _ p, le_refl p,
        mem_comap_stageSectU_basicOpenU_iff.mpr (le_refl p), mem_allStrictChains _⟩
    have hnat := α.2.1 (op p) φ cp₁ (stdSimplex.objMk OrderHom.id)
    have hid : ((barSubPresheaf.{u} n (Opens.comap (stageSectU.{u} n) (basicOpenU.{u} n p))
        (allStrictChains n) (fun _ _ c' _ ↦ mem_allStrictChains c')).obj (op p)).map φ cp₁ =
        ULift.up ⟨OrderHom.const _ p, le_refl p,
          mem_comap_stageSectU_basicOpenU_iff.mpr (le_refl p), mem_allStrictChains _⟩ :=
      ULift.ext (Subtype.ext (by ext _; rfl))
    have ht : (Δ[d₁.unop.len] : SSet.{u}).map φ (stdSimplex.objMk OrderHom.id) =
        stdSimplex.objMk φ.unop.toOrderHom := by
      apply stdSimplex.objEquiv.injective; ext i; rfl
    have ht2 : (stdSimplex.map φ.unop).app d₂ (stdSimplex.objMk OrderHom.id) =
        stdSimplex.objMk φ.unop.toOrderHom := by
      apply stdSimplex.objEquiv.injective; ext i; rfl
    rw [hid, ht] at hnat
    change α.1 (op p) d₂ (_, (stdSimplex.map φ.unop).app d₂ (stdSimplex.objMk OrderHom.id)) = _
    rw [ht2]
    exact hnat

/-- Constant-section inclusion from `(stagePresheaf n).obj (op p)` into sections of
`stageStrictPresheaf n` over `basicOpenU n p`. -/
private def stageBasicSect (n : ℕ) (p : StagePoset n) :
    (stagePresheaf.{u} n).obj (op p) ⟶
      (stageStrictPresheaf.{u} n).obj (op (basicOpenU.{u} n p)) where
  app d := TypeCat.ofHom fun b ↦
    ⟨fun q e pair ↦
      have hqp : q.unop ≤ p := le_trans pair.1.down.2.1
        (le_trans (pair.1.down.1.monotone (Fin.zero_le _))
          (mem_comap_stageSectU_basicOpenU_iff.mp pair.1.down.2.2.1))
      ((stagePresheaf.{u} n).map (stageHomOfLE hqp).op).app e
        (((stagePresheaf.{u} n).obj (op p)).map (stdSimplex.objEquiv pair.2).op b),
     fun q e₁ e₂ φ a t ↦ by
       have hqp : q.unop ≤ p := le_trans a.down.2.1
         (le_trans (a.down.1.monotone (Fin.zero_le _))
           (mem_comap_stageSectU_basicOpenU_iff.mp a.down.2.2.1))
       have hnat := ConcreteCategory.congr_hom
         (((stagePresheaf.{u} n).map (stageHomOfLE hqp).op).naturality φ)
         (((stagePresheaf.{u} n).obj (op p)).map (stdSimplex.objEquiv t).op b)
       have hcomp : ((stagePresheaf.{u} n).obj (op p)).map
           (stdSimplex.objEquiv ((Δ[d.unop.len] : SSet.{u}).map φ t)).op b =
           ((stagePresheaf.{u} n).obj (op p)).map φ
             (((stagePresheaf.{u} n).obj (op p)).map (stdSimplex.objEquiv t).op b) := by
         have hφ : (stdSimplex.objEquiv ((Δ[d.unop.len] : SSet.{u}).map φ t)).op =
             (stdSimplex.objEquiv t).op ≫ φ := rfl
         rw [hφ, ((stagePresheaf.{u} n).obj (op p)).map_comp]; rfl
       change ((stagePresheaf.{u} n).map (stageHomOfLE hqp).op).app e₂ _ = _
       rw [hcomp]
       exact hnat,
     fun {q₁ q₂} ψ e a t ↦ by
       have hqp1 : q₁.unop ≤ p := le_trans a.down.2.1
         (le_trans (a.down.1.monotone (Fin.zero_le _))
           (mem_comap_stageSectU_basicOpenU_iff.mp a.down.2.2.1))
       have hqp2 : q₂.unop ≤ p := le_trans (le_of_stageHom ψ.unop) hqp1
       have hcomp : ((stagePresheaf.{u} n).map (stageHomOfLE hqp2).op).app e =
           ((stagePresheaf.{u} n).map (stageHomOfLE hqp1).op).app e ≫
             ((stagePresheaf.{u} n).map ψ).app e := by
         have : (stageHomOfLE hqp2).op = (stageHomOfLE hqp1).op ≫ ψ := rfl
         rw [this, (stagePresheaf.{u} n).map_comp]; rfl
       exact ConcreteCategory.congr_hom hcomp _⟩
  naturality d₁ d₂ φ := ConcreteCategory.hom_ext _ _ fun b ↦ Subtype.ext <|
    funext fun q ↦ funext fun e ↦ funext fun pair ↦ by
      have hqp : q.unop ≤ p := le_trans pair.1.down.2.1
        (le_trans (pair.1.down.1.monotone (Fin.zero_le _))
          (mem_comap_stageSectU_basicOpenU_iff.mp pair.1.down.2.2.1))
      change ((stagePresheaf.{u} n).map (stageHomOfLE hqp).op).app e
          (((stagePresheaf.{u} n).obj (op p)).map (stdSimplex.objEquiv pair.2).op
            (((stagePresheaf.{u} n).obj (op p)).map φ b)) =
        ((stagePresheaf.{u} n).map (stageHomOfLE hqp).op).app e
          (((stagePresheaf.{u} n).obj (op p)).map
            (stdSimplex.objEquiv (stdSimplex.map φ.unop |>.app e pair.2)).op b)
      congr 1
      have hcomp : (stdSimplex.objEquiv ((stdSimplex.map φ.unop).app e pair.2)).op =
          φ ≫ (stdSimplex.objEquiv pair.2).op := rfl
      rw [hcomp, ((stagePresheaf.{u} n).obj (op p)).map_comp]; rfl

/-- Helper deformation of a bar simplex `a` toward `p` controlled by a simplex `u` of `Δ[1]`. -/
private def stageBasicDeformSimplex {n : ℕ} {p : StagePoset n} {q : (StagePoset n)ᵒᵖ}
    {d e : SimplexCategoryᵒᵖ}
    (u : (Δ[1] : SSet.{u}).obj d) (t : (Δ[d.unop.len] : SSet.{u}).obj e)
    (a : ((barSubPresheaf.{u} n (Opens.comap (stageSectU.{u} n) (basicOpenU.{u} n p))
      (allStrictChains n) (fun _ _ c' _ ↦ mem_allStrictChains c')).obj q).obj e) :
    ((barSubPresheaf.{u} n (Opens.comap (stageSectU.{u} n) (basicOpenU.{u} n p))
      (allStrictChains n) (fun _ _ c' _ ↦ mem_allStrictChains c')).obj q).obj e :=
  have hap : ∀ i, a.down.1 i ≤ p := fun i ↦
    le_trans (a.down.1.monotone (Fin.le_last i))
      (mem_comap_stageSectU_basicOpenU_iff.{u}.mp a.down.2.2.1)
  ULift.up ⟨
    { toFun := fun i ↦ if (stdSimplex.objEquiv u) ((stdSimplex.objEquiv t) i) = 0 then a.down.1 i else p
      monotone' := fun i j hij ↦ by
        dsimp only
        have hmono : (stdSimplex.objEquiv u) ((stdSimplex.objEquiv t) i) ≤
            (stdSimplex.objEquiv u) ((stdSimplex.objEquiv t) j) :=
          (stdSimplex.objEquiv u).toOrderHom.monotone ((stdSimplex.objEquiv t).toOrderHom.monotone hij)
        split_ifs with h1 h2 h2
        · exact a.down.1.monotone hij
        · exact hap i
        · exfalso
          rw [h2] at hmono
          exact h1 (le_antisymm hmono (Fin.zero_le _))
        · exact le_refl p },
    by
      change q.unop ≤ if _ = 0 then a.down.1 0 else p
      split_ifs
      · exact a.down.2.1
      · exact le_trans a.down.2.1 (hap 0),
    mem_comap_stageSectU_basicOpenU_iff.mpr (by
      change (if _ = 0 then a.down.1 (Fin.last e.unop.len) else p) ≤ p
      split_ifs
      · exact hap _
      · exact le_refl p),
    mem_allStrictChains _⟩

/-- Explicit simplicial deformation retraction `H : A ⊗ Δ[1] ⟶ A` from `𝟙 A` (at vertex `0`)
to `stageBasicEval n p ≫ stageBasicSect n p` (at vertex `1`), where
`A = (stageStrictPresheaf n).obj (op (basicOpenU n p))`. -/
private def stageBasicHomotopy (n : ℕ) (p : StagePoset n) :
    (stageStrictPresheaf.{u} n).obj (op (basicOpenU.{u} n p)) ⊗ (Δ[1] : SSet.{u}) ⟶
      (stageStrictPresheaf.{u} n).obj (op (basicOpenU.{u} n p)) where
  app d := TypeCat.ofHom fun pair ↦
    ⟨fun q e x ↦ pair.1.1 q e (stageBasicDeformSimplex pair.2 x.2 x.1, x.2),
     fun q e₁ e₂ φ a t ↦ by
       have hdef : stageBasicDeformSimplex pair.2 ((Δ[d.unop.len] : SSet.{u}).map φ t)
           (((barSubPresheaf.{u} n _ _ _).obj q).map φ a) =
           ((barSubPresheaf.{u} n _ _ _).obj q).map φ (stageBasicDeformSimplex pair.2 t a) :=
         ULift.ext (Subtype.ext (by ext _; rfl))
       dsimp only
       rw [hdef]
       exact pair.1.2.1 q φ (stageBasicDeformSimplex pair.2 t a) t,
     fun {q₁ q₂} ψ e a t ↦ by
       have hdef : stageBasicDeformSimplex pair.2 t
           (((barSubPresheaf.{u} n _ _ _).map ψ).app e a) =
           ((barSubPresheaf.{u} n _ _ _).map ψ).app e (stageBasicDeformSimplex pair.2 t a) :=
         ULift.ext (Subtype.ext (by ext _; rfl))
       dsimp only
       rw [hdef]
       exact pair.1.2.2 ψ e (stageBasicDeformSimplex pair.2 t a) t⟩
  naturality d₁ d₂ φ := ConcreteCategory.hom_ext _ _ fun pair ↦ Subtype.ext <|
    funext fun q ↦ funext fun e ↦ funext fun x ↦ by
      have hdef : stageBasicDeformSimplex ((Δ[1] : SSet.{u}).map φ pair.2) x.2 x.1 =
          stageBasicDeformSimplex pair.2 ((stdSimplex.map φ.unop).app e x.2) x.1 :=
        ULift.ext (Subtype.ext (by ext _; rfl))
      change pair.1.1 q e (stageBasicDeformSimplex ((Δ[1] : SSet.{u}).map φ pair.2) x.2 x.1,
          (stdSimplex.map φ.unop).app e x.2) =
        pair.1.1 q e (stageBasicDeformSimplex pair.2 ((stdSimplex.map φ.unop).app e x.2) x.1,
          (stdSimplex.map φ.unop).app e x.2)
      rw [hdef]

private theorem stageBasicHomotopy_δ1 (n : ℕ) (p : StagePoset n) :
    ((stageStrictPresheaf.{u} n).obj (op (basicOpenU.{u} n p)) ◁ stdSimplex.δ (1 : Fin 2)) ≫
        stageBasicHomotopy.{u} n p =
      CartesianMonoidalCategory.fst _ _ := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro pair
  apply Subtype.ext; funext q e x
  have hdef : stageBasicDeformSimplex ((stdSimplex.δ (1 : Fin 2)).app d pair.2) x.2 x.1 = x.1 := by
    apply ULift.ext; apply Subtype.ext; apply OrderHom.ext; funext i
    have h0 : (stdSimplex.objEquiv ((stdSimplex.δ (1 : Fin 2)).app d pair.2))
        ((stdSimplex.objEquiv x.2) i) = 0 := by
      change (1 : Fin 2).succAbove ((stdSimplex.objEquiv pair.2) ((stdSimplex.objEquiv x.2) i)) = 0
      rw [Fin.eq_zero ((stdSimplex.objEquiv pair.2) ((stdSimplex.objEquiv x.2) i))]; rfl
    change (if (stdSimplex.objEquiv ((stdSimplex.δ (1 : Fin 2)).app d pair.2))
        ((stdSimplex.objEquiv x.2) i) = 0 then x.1.down.1 i else p) = x.1.down.1 i
    simp only [h0, ↓reduceIte]
  change pair.1.1 q e (stageBasicDeformSimplex ((stdSimplex.δ (1 : Fin 2)).app d pair.2) x.2 x.1, x.2) =
    pair.1.1 q e (x.1, x.2)
  rw [hdef]

private theorem stageBasicHomotopy_δ0 (n : ℕ) (p : StagePoset n) :
    ((stageStrictPresheaf.{u} n).obj (op (basicOpenU.{u} n p)) ◁ stdSimplex.δ (0 : Fin 2)) ≫
        stageBasicHomotopy.{u} n p =
      CartesianMonoidalCategory.fst _ _ ≫ stageBasicEval.{u} n p ≫ stageBasicSect.{u} n p := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro pair
  apply Subtype.ext; funext q e x
  let cp_e : ((barSubPresheaf.{u} n (Opens.comap (stageSectU.{u} n) (basicOpenU.{u} n p))
      (allStrictChains n) (fun _ _ c' _ ↦ mem_allStrictChains c')).obj (op p)).obj e :=
    ULift.up ⟨OrderHom.const _ p, le_refl p,
      mem_comap_stageSectU_basicOpenU_iff.mpr (le_refl p), mem_allStrictChains _⟩
  let cp_d : ((barSubPresheaf.{u} n (Opens.comap (stageSectU.{u} n) (basicOpenU.{u} n p))
      (allStrictChains n) (fun _ _ c' _ ↦ mem_allStrictChains c')).obj (op p)).obj d :=
    ULift.up ⟨OrderHom.const _ p, le_refl p,
      mem_comap_stageSectU_basicOpenU_iff.mpr (le_refl p), mem_allStrictChains _⟩
  have hqp : q.unop ≤ p := le_trans x.1.down.2.1
    (le_trans (x.1.down.1.monotone (Fin.zero_le _))
      (mem_comap_stageSectU_basicOpenU_iff.mp x.1.down.2.2.1))
  have hdef : stageBasicDeformSimplex ((stdSimplex.δ (0 : Fin 2)).app d pair.2) x.2 x.1 =
      ((barSubPresheaf.{u} n (Opens.comap (stageSectU.{u} n) (basicOpenU.{u} n p))
        (allStrictChains n) (fun _ _ c' _ ↦ mem_allStrictChains c')).map (stageHomOfLE hqp).op).app e cp_e := by
    apply ULift.ext; apply Subtype.ext; apply OrderHom.ext; funext i
    have h1 : (stdSimplex.objEquiv ((stdSimplex.δ (0 : Fin 2)).app d pair.2))
        ((stdSimplex.objEquiv x.2) i) ≠ 0 := by
      change (0 : Fin 2).succAbove ((stdSimplex.objEquiv pair.2) ((stdSimplex.objEquiv x.2) i)) ≠ 0
      rw [Fin.eq_zero ((stdSimplex.objEquiv pair.2) ((stdSimplex.objEquiv x.2) i))]
      decide
    change (if (stdSimplex.objEquiv ((stdSimplex.δ (0 : Fin 2)).app d pair.2))
        ((stdSimplex.objEquiv x.2) i) = 0 then x.1.down.1 i else p) = p
    simp only [h1, ↓reduceIte]
  have hnat1 := pair.1.2.2 (stageHomOfLE hqp).op e cp_e x.2
  have hnat2 := pair.1.2.1 (op p) (stdSimplex.objEquiv x.2).op cp_d (stdSimplex.objMk OrderHom.id)
  have hcp : ((barSubPresheaf.{u} n (Opens.comap (stageSectU.{u} n) (basicOpenU.{u} n p))
      (allStrictChains n) (fun _ _ c' _ ↦ mem_allStrictChains c')).obj (op p)).map
      (stdSimplex.objEquiv x.2).op cp_d = cp_e :=
    ULift.ext (Subtype.ext (by ext _; rfl))
  have ht : (Δ[d.unop.len] : SSet.{u}).map (stdSimplex.objEquiv x.2).op
      (stdSimplex.objMk OrderHom.id) = x.2 := by
    apply stdSimplex.objEquiv.injective; ext i; rfl
  rw [hcp, ht] at hnat2
  change pair.1.1 q e (stageBasicDeformSimplex ((stdSimplex.δ (0 : Fin 2)).app d pair.2) x.2 x.1, x.2) =
    ((stagePresheaf.{u} n).map (stageHomOfLE hqp).op).app e
      (((stagePresheaf.{u} n).obj (op p)).map (stdSimplex.objEquiv x.2).op
        (pair.1.1 (op p) d (cp_d, stdSimplex.objMk OrderHom.id)))
  rw [hdef]
  rcases q with ⟨q⟩
  dsimp only [unop_op] at hnat1 ⊢
  rw [hnat1, hnat2]

/-- **Basic-open boundary fillers for `stageStrictPresheaf n`**: on the basic open `basicOpenU n p`,
every map `∂Δ[k] ⟶ (stageStrictPresheaf n).obj (op (basicOpenU n p))` extends to `Δ[k]` whenever
either `p ≠ (x, ..., x)` (in ALL degrees `k : ℕ`) or `k ≤ n` (for `p = (x, ..., x)`). -/
theorem exists_boundary_extension_stageStrictPresheaf_basic (n : ℕ) (p : StagePoset n) (k : ℕ)
    (hk : p ≠ (fun _ ↦ ThreePt.x) ∨ k ≤ n)
    (g : (∂Δ[k] : SSet.{u}) ⟶ (stageStrictPresheaf.{u} n).obj (op (basicOpenU.{u} n p))) :
    ∃ h : (Δ[k] : SSet.{u}) ⟶ (stageStrictPresheaf.{u} n).obj (op (basicOpenU.{u} n p)),
      (SSet.boundary k).ι ≫ h = g := by
  let A := (stageStrictPresheaf.{u} n).obj (op (basicOpenU.{u} n p))
  let : A.KanComplex := kanComplex_stageStrictPresheaf n (op (basicOpenU.{u} n p))
  -- Step 1: extend `g ≫ stageBasicEval n p` in `(stagePresheaf n).obj (op p)`
  have hB : ∃ fB : (Δ[k] : SSet.{u}) ⟶ (stagePresheaf.{u} n).obj (op p),
      (SSet.boundary k).ι ≫ fB = g ≫ stageBasicEval.{u} n p := by
    rcases hk with hp | hkn
    · obtain ⟨top, htop, hmax⟩ := exists_greatest_octaSubset hp
      exact exists_boundary_extension_affineF2_of_greatest htop hmax k (g ≫ stageBasicEval.{u} n p)
    · by_cases hp : p = (fun _ ↦ ThreePt.x)
      · subst hp
        let eIso : (stagePresheaf.{u} n).obj (op (fun _ ↦ ThreePt.x)) ≅
            affineF2 (octaNerve.{u} n Set.univ) :=
          eqToIso (by change affineF2 (octaNerve.{u} n (octaSubset n (fun _ ↦ ThreePt.x))) = _
                      rw [octaSubset_allX n])
        obtain ⟨f', hf'⟩ := exists_boundary_extension_affineF2_octaSphere n k hkn
          (g ≫ stageBasicEval.{u} n (fun _ ↦ ThreePt.x) ≫ eIso.hom)
        refine ⟨f' ≫ eIso.inv, ?_⟩
        rw [← Category.assoc, hf', Category.assoc, Category.assoc, eIso.hom_inv_id, Category.comp_id]
      · obtain ⟨top, htop, hmax⟩ := exists_greatest_octaSubset hp
        exact exists_boundary_extension_affineF2_of_greatest htop hmax k (g ≫ stageBasicEval.{u} n p)
  obtain ⟨fB, hfB⟩ := hB
  let f₀ : (Δ[k] : SSet.{u}) ⟶ A := fB ≫ stageBasicSect.{u} n p
  have hf₀ : (SSet.boundary k).ι ≫ f₀ = g ≫ stageBasicEval.{u} n p ≫ stageBasicSect.{u} n p := by
    rw [← Category.assoc, hfB, Category.assoc]
  -- Step 2: lift the homotopy along the Kan fibration `(Δ[k] ⟹ A) ⟶ (∂Δ[k] ⟹ A)`
  let pk : ((ihom (Δ[k] : SSet.{u})).obj A) ⟶ ((ihom (∂Δ[k] : SSet.{u})).obj A) :=
    (pre (SSet.boundary k).ι).app A
  have hfib : Fibration pk := inferInstance
  have hlift : HasLiftingProperty (SSet.horn.{u} 1 1).ι pk :=
    ((SSet.modelCategoryQuillen.fibration_iff pk).1 hfib) _
      (by simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff]; exact ⟨0, ⟨1⟩⟩)
  let t0 : (Λ[1, 1] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) :=
    { app := fun _ ↦ TypeCat.ofHom fun _ ↦ stdSimplex.objMk (OrderHom.const _ (0 : Fin 1))
      naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
        stdSimplex.objEquiv.injective (by
          ext i; exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)) }
  have ht0_δ0 : t0 ≫ stdSimplex.δ (0 : Fin 2) = (SSet.horn.{u} 1 1).ι := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro s
    rcases d with ⟨⟨d⟩⟩
    apply stdSimplex.objEquiv.injective; ext i
    have hs := s.2
    rw [SSet.mem_horn_iff] at hs
    have hnot : (0 : Fin 2) ∉ Set.range (stdSimplex.objEquiv s.1) := by
      intro hmem
      apply hs
      ext j; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      fin_cases j
      · exact Or.inl hmem
      · exact Or.inr rfl
    have hsi : (stdSimplex.objEquiv s.1) i = 1 := by
      have hne : (stdSimplex.objEquiv s.1) i ≠ 0 := fun h ↦ hnot ⟨i, h⟩
      generalize (stdSimplex.objEquiv s.1) i = v at hne ⊢
      fin_cases v
      · exact (hne rfl).elim
      · rfl
    exact congrArg Fin.val hsi.symm
  let topMap : (Λ[1, 1] : SSet.{u}) ⟶ ((ihom (Δ[k] : SSet.{u})).obj A) :=
    t0 ≫ curry (CartesianMonoidalCategory.fst _ _ ≫ f₀)
  let botMap : (Δ[1] : SSet.{u}) ⟶ ((ihom (∂Δ[k] : SSet.{u})).obj A) :=
    curry ((g ▷ (Δ[1] : SSet.{u})) ≫ stageBasicHomotopy.{u} n p)
  have hsq : CommSq topMap (SSet.horn.{u} 1 1).ι pk botMap := ⟨by
    rw [← ht0_δ0, Category.assoc, Category.assoc]
    congr 1
    refine (curry_uncurry _).symm.trans ((congrArg curry ?_).trans (curry_uncurry _))
    rw [uncurry_pre_app, uncurry_curry, uncurry_natural_left, uncurry_curry]
    have h1 : ((∂Δ[k] : SSet.{u}) ◁ stdSimplex.δ (0 : Fin 2)) ≫ (g ▷ (Δ[1] : SSet.{u})) =
        (g ▷ (Δ[0] : SSet.{u})) ≫ (A ◁ stdSimplex.δ (0 : Fin 2)) := by
      apply NatTrans.ext; funext _; apply ConcreteCategory.hom_ext; intro _; rfl
    rw [← Category.assoc ((∂Δ[k] : SSet.{u}) ◁ stdSimplex.δ (0 : Fin 2)), h1,
      Category.assoc, stageBasicHomotopy_δ0 n p, ← Category.assoc (g ▷ _)]
    have h2 : (g ▷ (Δ[0] : SSet.{u})) ≫ CartesianMonoidalCategory.fst A (Δ[0] : SSet.{u}) =
        CartesianMonoidalCategory.fst (∂Δ[k] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ g := by
      apply NatTrans.ext; funext _; apply ConcreteCategory.hom_ext; intro _; rfl
    have h3 : ((SSet.boundary k).ι ▷ (Δ[0] : SSet.{u})) ≫ CartesianMonoidalCategory.fst (Δ[k] : SSet.{u}) (Δ[0] : SSet.{u}) =
        CartesianMonoidalCategory.fst (∂Δ[k] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ (SSet.boundary k).ι := by
      apply NatTrans.ext; funext _; apply ConcreteCategory.hom_ext; intro _; rfl
    rw [h2, ← Category.assoc ((SSet.boundary k).ι ▷ _), h3, Category.assoc, Category.assoc, hf₀]⟩
  obtain ⟨⟨ℓ, _, hℓ⟩⟩ := hlift.sq_hasLift hsq
  -- Step 3: restrict the lift `ℓ` to vertex `0` (`stdSimplex.δ 1`) to recover the filler for `g`
  let rInv : (Δ[k] : SSet.{u}) ⟶ (Δ[k] : SSet.{u}) ⊗ (Δ[0] : SSet.{u}) :=
    { app := fun _ ↦ TypeCat.ofHom fun x ↦ (x, stdSimplex.objMk (OrderHom.const _ (0 : Fin 1)))
      naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ by
        change (_, _) = (_, _)
        exact Prod.ext rfl (stdSimplex.objEquiv.injective (by
          ext i; exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm))) }
  refine ⟨rInv ≫ uncurry (stdSimplex.δ (1 : Fin 2) ≫ ℓ), ?_⟩
  let rInvBdry : (∂Δ[k] : SSet.{u}) ⟶ (∂Δ[k] : SSet.{u}) ⊗ (Δ[0] : SSet.{u}) :=
    { app := fun _ ↦ TypeCat.ofHom fun x ↦ (x, stdSimplex.objMk (OrderHom.const _ (0 : Fin 1)))
      naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ by
        change (_, _) = (_, _)
        exact Prod.ext rfl (stdSimplex.objEquiv.injective (by
          ext i; exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm))) }
  have hrNat : (SSet.boundary k).ι ≫ rInv = rInvBdry ≫ ((SSet.boundary k).ι ▷ (Δ[0] : SSet.{u})) := rfl
  rw [← Category.assoc, hrNat, Category.assoc, ← uncurry_pre_app, Category.assoc, hℓ,
    uncurry_natural_left, uncurry_curry]
  have h1 : ((∂Δ[k] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 2)) ≫ (g ▷ (Δ[1] : SSet.{u})) =
      (g ▷ (Δ[0] : SSet.{u})) ≫ (A ◁ stdSimplex.δ (1 : Fin 2)) := by
    apply NatTrans.ext; funext _; apply ConcreteCategory.hom_ext; intro _; rfl
  rw [← Category.assoc ((∂Δ[k] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 2)),
    h1, Category.assoc, stageBasicHomotopy_δ1 n p]
  apply NatTrans.ext; funext _; apply ConcreteCategory.hom_ext; intro _; rfl

end CellPullbacks

/-! ### Section 4: Hypercompleteness of every stage sheaf `F_n` -/

section Hypercompleteness

open MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open LeanFormalizations.Quasicategories
open HigherToposTheory.LocalEquivalences
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod

/-! #### Closure of `IsLocal` under limits, final objects, and pullback squares -/

private theorem uncurry_functionSpaceVertex' {A B : SSet.{u}} (f : A ⟶ B) :
    uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A B f)) =
      CartesianMonoidalCategory.fst A (Δ[0] : SSet.{u}) ≫ f := by
  have h : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  simpa only [h, Category.id_comp] using
    LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint f Δ[0]

private theorem exists_homotopic_extension' {A B C : SSet.{u}} [C.Quasicategory]
    (i : A ⟶ B) [Mono i] (q : B ⟶ C) {b : A ⟶ C} (h : AreHomotopic (i ≫ q) b) :
    ∃ q' : B ⟶ C, i ≫ q' = b ∧ AreHomotopic q q' := by
  let j := SSet.coherentIso.{u}
  let : j.KanComplex := coherentIso_kanComplex
  obtain ⟨H, h₀, h₁⟩ :=
    (areHomotopic_iff_exists_contractibleKanCylinder_hom
      coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).1 h
  obtain ⟨L, hL, hr⟩ := LeanFormalizations.Quasicategories.exists_coherentCylinder_extension_of_mono
    i q H h₀
  let q' := lift (𝟙 B) (SSet.const coherentIso.x₁) ≫ L
  refine ⟨q', ?_, (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).2 ⟨L, hL, rfl⟩⟩
  have hi : i ≫ lift (𝟙 B) (SSet.const coherentIso.x₁) =
      lift (𝟙 A) (SSet.const coherentIso.x₁) ≫ (i ▷ j) := by
    rw [CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.lift_whiskerRight,
      Category.comp_id, Category.id_comp, SSet.comp_const]
  rw [← Category.assoc, hi, Category.assoc, hr, h₁]

private theorem limit_apices_iso' {K X : SSet.{u}} [X.Quasicategory]
    {a b : simplicialLeftCone K ⟶ X}
    (he : simplicialLeftConeDiagram.app K ≫ a = simplicialLeftConeDiagram.app K ≫ b)
    (ha : IsLimitDiagram a) (hb : IsLimitDiagram b) :
    Nonempty (SSet.HomotopyCategory.mk (SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ a)) ≅
      SSet.HomotopyCategory.mk (SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ b))) := by
  let p := simplicialLeftConeDiagram.app K ≫ a
  let va := (simplicialOvercategoryVertexEquiv p).symm ⟨a, rfl⟩
  let vb := (simplicialOvercategoryVertexEquiv p).symm ⟨b, he.symm⟩
  have ha' : SimplicialMap.IsHFinal va := (isInfinityLimit_iff_isHFinal _ _).1 ha
  have hb' : SimplicialMap.IsHFinal vb := (isInfinityLimit_iff_isHFinal _ _).1
    ((isInfinityLimit_iff_isLimitDiagram _ _).2 (by
      change IsLimitDiagram (simplicialOvercategoryVertexEquiv p
        ((simplicialOvercategoryVertexEquiv p).symm ⟨b, he.symm⟩)).val
      rw [Equiv.apply_symm_apply]
      exact hb))
  obtain ⟨ia⟩ := ha'.isTerminal_homotopyCategory
  obtain ⟨ib⟩ := hb'.isTerminal_homotopyCategory
  let F := SSet.mapHomotopyCategory (simplicialOvercategoryProjection p)
  have eq (d : simplicialLeftCone K ⟶ X) (hd : simplicialLeftConeDiagram.app K ≫ d = p) :
      F.obj (SSet.HomotopyCategory.mk ((simplicialOvercategoryVertexEquiv p).symm ⟨d, hd⟩)) =
        SSet.HomotopyCategory.mk (SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ d)) := by
    change SSet.HomotopyCategory.mk ((simplicialOvercategoryProjection p).app _
      ((simplicialOvercategoryVertexEquiv p).symm ⟨d, hd⟩)) = _
    congr 1
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply, ← SSet.yonedaEquiv_symm_comp,
      simplicialOvercategoryProjection_homEquiv, ← simplicialOvercategoryVertexEquiv_apply_val,
      Equiv.apply_symm_apply]
    rfl
  exact ⟨(eqToIso (eq a rfl)).symm ≪≫ F.mapIso (ia.uniqueUpToIso ib) ≪≫ eqToIso (eq b he.symm)⟩

private theorem edge_const_eq_id {C : SSet.{u}} (v : C _⦋0⦌) :
    (Edge.mk' (SSet.yonedaEquiv (SSet.const v : (Δ[1] : SSet.{u}) ⟶ C))).edge =
      (Edge.id v).edge := by
  have h : (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 : ⦋1⦌ ⟶ ⦋0⦌) = SimplexCategory.σ 0 := by
    ext i; exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
  exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ ↦ C.map φ.op v) h

/-- Componentwise minimum map `Δ[1] ⊗ Δ[1] ⟶ Δ[1]`, giving a homotopy from `ι₀` to `𝟙` on any
cylinder `K ⊗ Δ[1]`. -/
private def intervalMinMap : (Δ[1] : SSet.{u + 1}) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) where
  app d := TypeCat.ofHom fun p ↦
    stdSimplex.objMk
      { toFun := fun i ↦ min ((stdSimplex.objEquiv p.1) i) ((stdSimplex.objEquiv p.2) i)
        monotone' := fun i j hij ↦
          min_le_min ((stdSimplex.objEquiv p.1).toOrderHom.monotone hij)
            ((stdSimplex.objEquiv p.2).toOrderHom.monotone hij) }
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦
    stdSimplex.objEquiv.injective (by ext i; rfl)

/-- If a cylinder `B : K ⊗ Δ[1] ⟶ spaces` is an equivalence at every vertex `k : K _⦋0⦌`, then
`B` is homotopic to the constant cylinder `fst K Δ[1] ≫ (ι₀ ≫ B)`. -/
private theorem areHomotopic_const_of_forall_isEquivalenceEdge {K : SSet.{u + 1}}
    (B : K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u})
    (hK : ∀ k : K _⦋0⦌, IsEquivalenceEdge (transformationEdge B k)) :
    AreHomotopic (fst K (Δ[1] : SSet.{u + 1}) ≫ (ι₀ ≫ B)) B := by
  let B' : K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} := fst K (Δ[1] : SSet.{u + 1}) ≫ (ι₀ ≫ B)
  let M : (K ⊗ (Δ[1] : SSet.{u + 1})) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
    (α_ K (Δ[1] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom ≫
      (K ◁ intervalMinMap.{u}) ≫ B
  let eM : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (K ⊗ (Δ[1] : SSet.{u + 1}))).obj spaces.{u} :=
    curry M
  have hsrc : stdSimplex.δ (1 : Fin 2) ≫ eM =
      SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv _ _ B') := by
    refine (curry_uncurry _).symm.trans ((congrArg curry ?_).trans (curry_uncurry _))
    rw [uncurry_natural_left, uncurry_curry]
    refine Eq.trans ?_ (uncurry_functionSpaceVertex' _).symm
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
    have hmin0 : intervalMinMap.{u}.app d (x.1.2, (stdSimplex.δ (1 : Fin 2)).app d x.2) =
        stdSimplex.objMk (OrderHom.const _ (0 : Fin 2)) := by
      apply stdSimplex.objEquiv.injective; ext i
      change (min ((stdSimplex.objEquiv x.1.2) i)
        ((1 : Fin 2).succAbove ((stdSimplex.objEquiv x.2) i))).1 = 0
      rw [Fin.eq_zero ((stdSimplex.objEquiv x.2) i)]
      have h10 : (1 : Fin 2).succAbove 0 = 0 := rfl
      rw [h10, min_eq_right (Fin.zero_le _)]; rfl
    change B.app d (x.1.1, intervalMinMap.{u}.app d (x.1.2, (stdSimplex.δ (1 : Fin 2)).app d x.2)) =
      B.app d (x.1.1, stdSimplex.objMk (OrderHom.const _ (0 : Fin 2)))
    rw [hmin0]
  have htgt : stdSimplex.δ (0 : Fin 2) ≫ eM =
      SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv _ _ B) := by
    refine (curry_uncurry _).symm.trans ((congrArg curry ?_).trans (curry_uncurry _))
    rw [uncurry_natural_left, uncurry_curry]
    refine Eq.trans ?_ (uncurry_functionSpaceVertex' _).symm
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
    have hmin1 : intervalMinMap.{u}.app d (x.1.2, (stdSimplex.δ (0 : Fin 2)).app d x.2) = x.1.2 := by
      apply stdSimplex.objEquiv.injective; ext i
      change (min ((stdSimplex.objEquiv x.1.2) i)
        ((0 : Fin 2).succAbove ((stdSimplex.objEquiv x.2) i))).1 = ((stdSimplex.objEquiv x.1.2) i).1
      rw [Fin.eq_zero ((stdSimplex.objEquiv x.2) i)]
      have h01 : (0 : Fin 2).succAbove 0 = (1 : Fin 2) := rfl
      have hle : (stdSimplex.objEquiv x.1.2) i ≤ (1 : Fin 2) := Fin.le_last _
      rw [h01, min_eq_left hle]
    change B.app d (x.1.1, intervalMinMap.{u}.app d (x.1.2, (stdSimplex.δ (0 : Fin 2)).app d x.2)) =
      B.app d (x.1.1, x.1.2)
    rw [hmin1]
  have hpt : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv eM))) := by
    refine (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff _).2 fun p ↦ ?_
    obtain ⟨k, j⟩ := p
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective j
    let pt : (K ⊗ (Δ[1] : SSet.{u + 1})) _⦋0⦌ := (k, stdSimplex.obj₀Equiv.symm j)
    have heval : eM ≫ evalAtVertex pt spaces.{u} = lift (SSet.const pt) (𝟙 _) ≫ M := by
      rw [comp_evalAtVertex, uncurry_curry]
    refine isIso_homMk_of_edge_eq
      (Edge.mk' (SSet.yonedaEquiv (eM ≫ evalAtVertex pt spaces.{u}))) _
      (SSet.yonedaEquiv_comp eM _) ?_
    rw [heval]
    fin_cases j
    · let v := B.app (op ⦋0⦌) (k, stdSimplex.obj₀Equiv.symm 0)
      have hconst : lift (SSet.const pt) (𝟙 _) ≫ M = SSet.const v := by
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro t
        have hmin0 : intervalMinMap.{u}.app d
            (stdSimplex.objMk (OrderHom.const _ (0 : Fin 2)), t) =
            stdSimplex.objMk (OrderHom.const _ (0 : Fin 2)) := by
          apply stdSimplex.objEquiv.injective; ext i
          change (min (0 : Fin 2) ((stdSimplex.objEquiv t) i)).1 = 0
          rw [min_eq_left (Fin.zero_le _)]; rfl
        change B.app d (K.map (SimplexCategory.const d.unop ⦋0⦌ 0).op k,
          intervalMinMap.{u}.app d (stdSimplex.objMk (OrderHom.const _ (0 : Fin 2)), t)) =
          spaces.{u}.map (SimplexCategory.const d.unop ⦋0⦌ 0).op
            (B.app (op ⦋0⦌) (k, stdSimplex.obj₀Equiv.symm 0))
        rw [hmin0]
        have hnat := ConcreteCategory.congr_hom
          (B.naturality (SimplexCategory.const d.unop ⦋0⦌ 0).op)
          (show (K ⊗ (Δ[1] : SSet.{u + 1})).obj (op ⦋0⦌) from (k, stdSimplex.obj₀Equiv.symm 0))
        have h0map : ((Δ[1] : SSet.{u + 1}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op)
            (stdSimplex.obj₀Equiv.symm 0) = stdSimplex.objMk (OrderHom.const _ (0 : Fin 2)) := by
          apply stdSimplex.objEquiv.injective; ext i; rfl
        have hnat' : B.app d (K.map (SimplexCategory.const d.unop ⦋0⦌ 0).op k,
            ((Δ[1] : SSet.{u + 1}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op)
              (stdSimplex.obj₀Equiv.symm 0)) =
            spaces.{u}.map (SimplexCategory.const d.unop ⦋0⦌ 0).op
              (B.app (op ⦋0⦌) (k, stdSimplex.obj₀Equiv.symm 0)) := hnat
        rwa [h0map] at hnat'
      rw [hconst]
      exact isIso_homMk_of_edge_eq (Edge.id v) _ (edge_const_eq_id v).symm (by
        rw [HomotopyCategory.homMk_id]; infer_instance)
    · have heq1 : lift (SSet.const pt) (𝟙 _) ≫ M = transformationEdge B k := by
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro t
        have hmin1 : intervalMinMap.{u}.app d
            (stdSimplex.objMk (OrderHom.const _ (1 : Fin 2)), t) = t := by
          apply stdSimplex.objEquiv.injective; ext i
          change (min (1 : Fin 2) ((stdSimplex.objEquiv t) i)).1 = ((stdSimplex.objEquiv t) i).1
          have hle : (stdSimplex.objEquiv t) i ≤ (1 : Fin 2) := Fin.le_last _
          rw [min_eq_right hle]
        change B.app d (K.map _ k, intervalMinMap.{u}.app d
          (stdSimplex.objMk (OrderHom.const _ (1 : Fin 2)), t)) =
          B.app d (K.map _ k, t)
        rw [hmin1]
      rw [heq1]
      exact hK k
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  have hsrc0 : ((ihom (K ⊗ (Δ[1] : SSet.{u + 1}))).obj spaces.{u}).δ (1 : Fin 2)
      (SSet.yonedaEquiv eM) = SSet.functionSpaceVertexEquiv _ _ B' := by
    have h1 := congrArg SSet.yonedaEquiv hsrc
    rw [Equiv.apply_symm_apply, yonedaEquiv_δ_comp] at h1
    exact h1
  have htgt0 : ((ihom (K ⊗ (Δ[1] : SSet.{u + 1}))).obj spaces.{u}).δ (0 : Fin 2)
      (SSet.yonedaEquiv eM) = SSet.functionSpaceVertexEquiv _ _ B := by
    have h1 := congrArg SSet.yonedaEquiv htgt
    rw [Equiv.apply_symm_apply, yonedaEquiv_δ_comp] at h1
    exact h1
  let eEq : Edge (SSet.functionSpaceVertexEquiv _ _ B') (SSet.functionSpaceVertexEquiv _ _ B) :=
    Edge.mk (SSet.yonedaEquiv eM) hsrc0 htgt0
  have hIso : IsIso (homMk eEq) :=
    isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv eM)) eEq rfl hpt
  exact ⟨@asIso _ _ _ _ (homMk eEq) hIso⟩

private theorem isLimitDiagram_arrowCone {K : SSet.{u + 1}}
    (S : simplicialLeftCone K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u})
    (hS₀ : IsLimitDiagram (ι₀ ≫ S)) (hS₁ : IsLimitDiagram (ι₁ ≫ S)) :
    IsLimitDiagram (curry ((β_ (Δ[1] : SSet.{u + 1}) (simplicialLeftCone K)).hom ≫ S)) := by
  refine isLimitDiagram_functor_of_pointwise _ fun i ↦ ?_
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
  have h : curry ((β_ (Δ[1] : SSet.{u + 1}) (simplicialLeftCone K)).hom ≫ S) ≫
      evalAtVertex (stdSimplex.obj₀Equiv.symm i) spaces.{u} =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ S := by
    refine (comp_evalAtVertex _ _).trans ?_
    rw [uncurry_curry, ← Category.assoc, lift_braiding_hom]
  fin_cases i
  · exact h ▸ hS₀
  · exact h ▸ hS₁

private theorem yonedaEquiv_leftConePoint_arrowCone {K : SSet.{u + 1}}
    (S : simplicialLeftCone K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}) :
    SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫
      curry ((β_ (Δ[1] : SSet.{u + 1}) (simplicialLeftCone K)).hom ≫ S)) =
      SSet.functionSpaceVertexEquiv _ _ (transformationEdge S (simplicialLeftConeVertex K)) := by
  apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  apply uncurry_injective
  refine Eq.trans ?_ (uncurry_functionSpaceVertex' _).symm
  rw [uncurry_natural_left, uncurry_curry, transformationEdge, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ S) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · rw [Category.assoc, braiding_hom_fst, whiskerLeft_snd, Category.assoc, lift_fst, SSet.comp_const]
    have h : simplicialLeftConePoint.app K = SSet.const (simplicialLeftConeVertex K) :=
      SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm
    exact (congrArg (snd _ _ ≫ ·) h).trans (SSet.comp_const _ _)
  · rw [Category.assoc, braiding_hom_snd, whiskerLeft_fst, Category.assoc, lift_snd, Category.comp_id]

/-- **Maps of limits are determined up to equivalence**: dual of
`isEquivalenceEdge_transformationEdge_iff_of_isColimitDiagram`. -/
private theorem isEquivalenceEdge_transformationEdge_iff_of_isLimitDiagram {K : SSet.{u + 1}}
    {Q Q' : simplicialLeftCone K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}}
    (h : AreHomotopic (simplicialLeftConeDiagram.app K ▷ (Δ[1] : SSet.{u + 1}) ≫ Q)
      (simplicialLeftConeDiagram.app K ▷ (Δ[1] : SSet.{u + 1}) ≫ Q'))
    (h₀ : IsLimitDiagram (ι₀ ≫ Q)) (h₁ : IsLimitDiagram (ι₁ ≫ Q))
    (h₀' : IsLimitDiagram (ι₀ ≫ Q')) (h₁' : IsLimitDiagram (ι₁ ≫ Q')) :
    IsEquivalenceEdge (transformationEdge Q (simplicialLeftConeVertex K)) ↔
      IsEquivalenceEdge (transformationEdge Q' (simplicialLeftConeVertex K)) := by
  have : Mono (simplicialLeftConeDiagram.app K ▷ (Δ[1] : SSet.{u + 1})) :=
    have : Mono (simplicialLeftConeDiagram.app K) :=
      LeanFormalizations.Quasicategories.mono_inr (Δ[0] : SSet.{u + 1}) K
    (tensorRight (Δ[1] : SSet.{u + 1})).map_mono (simplicialLeftConeDiagram.app K)
  obtain ⟨R, hR, hQR⟩ := exists_homotopic_extension'
    (simplicialLeftConeDiagram.app K ▷ (Δ[1] : SSet.{u + 1})) Q h
  refine (isEquivalenceEdge_iff_of_areHomotopic (hQR.comp_left _)).trans ?_
  replace h₀ := (isLimitDiagram_iff_of_areHomotopic (hQR.comp_left _)).1 h₀
  replace h₁ := (isLimitDiagram_iff_of_areHomotopic (hQR.comp_left _)).1 h₁
  let T (S : simplicialLeftCone K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}) :
      simplicialLeftCone K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u} :=
    curry ((β_ (Δ[1] : SSet.{u + 1}) (simplicialLeftCone K)).hom ≫ S)
  have hbase : simplicialLeftConeDiagram.app K ≫ T R = simplicialLeftConeDiagram.app K ≫ T Q' := by
    refine (curry_natural_left _ _).symm.trans
      (Eq.trans (congrArg curry ?_) (curry_natural_left _ _))
    rw [BraidedCategory.braiding_naturality_right_assoc,
      BraidedCategory.braiding_naturality_right_assoc]
    exact congrArg (_ ≫ ·) hR
  have : ((ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  obtain ⟨i⟩ := limit_apices_iso' hbase
    (isLimitDiagram_arrowCone R h₀ h₁) (isLimitDiagram_arrowCone Q' h₀' h₁')
  rw [yonedaEquiv_leftConePoint_arrowCone R, yonedaEquiv_leftConePoint_arrowCone Q'] at i
  refine isEquivalenceEdge_iff_of_areHomotopic ?_
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  exact ⟨i⟩

private theorem whiskerRight_fst_ι₀ {A B : SSet.{u}} (i : A ⟶ B) :
    (i ▷ (Δ[1] : SSet.{u})) ≫ fst B (Δ[1] : SSet.{u}) ≫ ι₀ =
      fst A (Δ[1] : SSet.{u}) ≫ ι₀ ≫ (i ▷ (Δ[1] : SSet.{u})) := by
  rw [← Category.assoc, whiskerRight_fst, Category.assoc, ← SSet.ι₀_comp, ← Category.assoc]

/-- **Limit-cone invariance of equivalences in `spaces`**: if a transformation
`Q : K◃ ⊗ Δ[1] ⟶ spaces` between two limit cones is an equivalence on every vertex of the base
`K`, then its edge at the cone vertex is an equivalence. -/
private theorem isEquivalenceEdge_transformationEdge_of_isLimitDiagram {K : SSet.{u + 1}}
    {Q : simplicialLeftCone K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}}
    (h₀ : IsLimitDiagram (ι₀ ≫ Q)) (h₁ : IsLimitDiagram (ι₁ ≫ Q))
    (hK : ∀ k : K _⦋0⦌,
      IsEquivalenceEdge (transformationEdge Q ((simplicialLeftConeDiagram.app K).app (op ⦋0⦌) k))) :
    IsEquivalenceEdge (transformationEdge Q (simplicialLeftConeVertex K)) := by
  let Q' : simplicialLeftCone K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
    fst (simplicialLeftCone K) (Δ[1] : SSet.{u + 1}) ≫ (ι₀ ≫ Q)
  have h₀' : IsLimitDiagram (ι₀ ≫ Q') := by
    have hEq : ι₀ ≫ Q' = ι₀ ≫ Q := by
      change (ι₀ : simplicialLeftCone K ⟶ _) ≫ fst _ _ ≫ (ι₀ ≫ Q) = ι₀ ≫ Q
      rw [← Category.assoc, show (ι₀ : simplicialLeftCone K ⟶ _) ≫ fst _ _ = 𝟙 _ from lift_fst _ _,
        Category.id_comp]
    exact Eq.mp (congrArg IsLimitDiagram hEq.symm) h₀
  have h₁' : IsLimitDiagram (ι₁ ≫ Q') := by
    have hEq : ι₁ ≫ Q' = ι₀ ≫ Q := by
      change (ι₁ : simplicialLeftCone K ⟶ _) ≫ fst _ _ ≫ (ι₀ ≫ Q) = ι₀ ≫ Q
      rw [← Category.assoc, show (ι₁ : simplicialLeftCone K ⟶ _) ≫ fst _ _ = 𝟙 _ from lift_fst _ _,
        Category.id_comp]
    exact Eq.mp (congrArg IsLimitDiagram hEq.symm) h₀
  have hQ'_apex : IsEquivalenceEdge (transformationEdge Q' (simplicialLeftConeVertex K)) := by
    let v := (ι₀ ≫ Q).app (op ⦋0⦌) (simplicialLeftConeVertex K)
    have hconst : transformationEdge Q' (simplicialLeftConeVertex K) = SSet.const v := by
      dsimp only [transformationEdge, Q']
      rw [← Category.assoc, lift_fst, SSet.const_comp]
    rw [hconst]
    exact isIso_homMk_of_edge_eq (Edge.id v) _ (edge_const_eq_id v).symm (by
      rw [HomotopyCategory.homMk_id]; infer_instance)
  have hbase_hom : AreHomotopic
      (simplicialLeftConeDiagram.app K ▷ (Δ[1] : SSet.{u + 1}) ≫ Q')
      (simplicialLeftConeDiagram.app K ▷ (Δ[1] : SSet.{u + 1}) ≫ Q) := by
    let B : K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
      simplicialLeftConeDiagram.app K ▷ (Δ[1] : SSet.{u + 1}) ≫ Q
    have hEq' : simplicialLeftConeDiagram.app K ▷ (Δ[1] : SSet.{u + 1}) ≫ Q' =
        fst K (Δ[1] : SSet.{u + 1}) ≫ (ι₀ ≫ B) := by
      change ((simplicialLeftConeDiagram.app K ▷ (Δ[1] : SSet.{u + 1})) ≫
        fst (simplicialLeftCone K) (Δ[1] : SSet.{u + 1}) ≫ ι₀) ≫ Q =
        (fst K (Δ[1] : SSet.{u + 1}) ≫ ι₀ ≫
          (simplicialLeftConeDiagram.app K ▷ (Δ[1] : SSet.{u + 1}))) ≫ Q
      exact congrArg (· ≫ Q) (whiskerRight_fst_ι₀ (simplicialLeftConeDiagram.app K))
    rw [hEq']
    refine areHomotopic_const_of_forall_isEquivalenceEdge B fun k ↦ ?_
    have htr : transformationEdge B k =
        transformationEdge Q ((simplicialLeftConeDiagram.app K).app (op ⦋0⦌) k) := by
      dsimp only [transformationEdge, B]
      rw [← Category.assoc, lift_whiskerRight, SSet.const_comp]
    rw [htr]
    exact hK k
  exact (isEquivalenceEdge_transformationEdge_iff_of_isLimitDiagram
    hbase_hom h₀' h₁' h₀ h₁).1 hQ'_apex

/-- The represented edge on `printedYonedaPresheaf z` tests the same geometric weak equivalence as
the represented edge `representedEdge z f` used in `IsLocal`. -/
private theorem isEquivalenceEdge_representedEdge_iff_printedYonedaPresheaf
    {C : SSet.{u}} [C.Quasicategory] (z : C _⦋0⦌) (f : (Δ[1] : SSet.{u}) ⟶ C) :
    IsEquivalenceEdge (representedEdge z f) ↔
      IsEquivalenceEdge
        (((uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ SSet.uliftFunctor.{u + 1, u}.map (edgeOp f)) ≫
          printedYonedaPresheaf z) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let g : (Δ[1] : SSet.{u + 1}) ⟶ L.obj C.op :=
    (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ L.map (edgeOp f)
  let : C.op.Quasicategory := quasicategory_op
  let : (L.obj C.op).Quasicategory := (quasicategory_ulift_iff C.op).2 inferInstance
  have h1 : IsEquivalenceEdge (representedEdge z f) ↔
      simplicialGeometricWeakEquivalences
        (sectionSpaceRestriction (stdSimplex.δ (0 : Fin 2))
          (simplicialUndercategoryProjection
            (SSet.const (printedYonedaEvaluationVertex z) : Δ[0] ⟶ L.obj C.op)) g) :=
    (geometric_evaluation_sections (opObjEquiv.symm z) g).symm
  let B := realizationSingularCategory C
  let a := printedYonedaObject z
  let h : ∀ b : B, (b ⟶[SSet.{u}] a).KanComplex := fun b ↦
    singularEnrichmentHom_kanComplex (topologicalCoherentRealization.obj C) b a
  let j := printedYonedaPresheafPresentation C
  let D := (simplicialNerveFunctor.obj (coherentYonedaLift B)).op
  have hD : ∀ b c : coherentYonedaLift B, (b ⟶[SSet.{u + 1}] c).KanComplex := fun b c ↦
    (kanComplex_ulift_iff _).2
      (singularEnrichmentHom_kanComplex (topologicalCoherentRealization.obj C) b.down c.down)
  let : (simplicialNerveFunctor.obj (coherentYonedaLift B)).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u + 1} (coherentYonedaLift B)) _ _ hD
  let : D.Quasicategory := quasicategory_op
  have hjCat : SimplicialMap.IsCategoricalEquivalence j :=
    SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences j
      (SSet.categoricalEquivalences.comp_mem _ _
        (categoricalEquivalences_uliftFunctor_map
          ((categoricalEquivalences_op_iff (topologicalCoherentRealizationAdjunction.unit.app C)).2
            (topologicalCoherentRealizationUnit_isCategoricalEquivalence C).categoricalEquivalences))
        (MorphismProperty.of_isIso _ _))
  let d := stdSimplex.δ.{u + 1} (0 : Fin 2)
  let b := coherentCovariantYonedaDiagram (g ≫ j) a h
  let p := simplicialUndercategoryProjection
    (SSet.const (coherentCovariantYonedaVertex a) : Δ[0] ⟶ D)
  let P := Over.mk (pullback.snd p (g ≫ j))
  let Q := Over.mk (pullback.snd pointedSpacesProjection b)
  have hp : leftFibrations p := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryProjection _)
  have hP : leftFibrations P.hom :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback p (g ≫ j)) hp
  have hQ : leftFibrations Q.hom :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback pointedSpacesProjection b)
      leftFibrations_pointedSpacesProjection
  have e : P ≅ Q := coherentCovariantYonedaDiagramIso (g ≫ j) a h
  have h₀ := geometric_underSections_iff_presentation j hjCat (printedYonedaEvaluationVertex z) g d
  rw [printedYonedaPresheafPresentation_vertex] at h₀
  have hb : g ≫ printedYonedaPresheaf z = b :=
    (congrArg (g ≫ ·) (printedYonedaPresheaf_eq z)).trans (covariantYoneda_precomp g j a h)
  refine h1.trans (h₀.trans ?_)
  rw [hb, isEquivalenceEdge_iff_pointedSections,
    geometric_restrict_iff_of_left leftFibrations_pointedSpacesProjection]
  change simplicialGeometricWeakEquivalences (sectionSpaceRestriction d p (g ≫ j)) ↔
    simplicialGeometricWeakEquivalences (sectionSpaceRestriction d pointedSpacesProjection b)
  exact (geometric_restrict_of_pullback p (g ≫ j) d).symm.trans
    ((geometric_restrict_of_leftZigzag hP hQ (LeftFibrationCovariantZigzag.of_iso e hQ) (𝟙 _) d).trans
      (geometric_restrict_of_pullback pointedSpacesProjection b d))

/-- **Limits of local objects are local**: in any quasicategory `C`, if `q : K◃ ⟶ C` is a limit
diagram whose base vertices are all `IsLocal S`, then the limit vertex is `IsLocal S`. -/
private theorem isLocal_of_isLimitDiagram {C K : SSet.{u}} [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} (q : simplicialLeftCone K ⟶ C) (hq : IsLimitDiagram q)
    (hK : ∀ k : K _⦋0⦌, IsLocal S ((simplicialLeftConeDiagram.app K ≫ q).app (op ⦋0⦌) k)) :
    IsLocal S (q.app (op ⦋0⦌) (simplicialLeftConeVertex K)) := by
  intro f hf
  let L := SSet.uliftFunctor.{u + 1, u}
  let K' := L.obj K
  let emb : L.obj C ⟶ (ihom (L.obj C.op)).obj spaces.{u} := printedYonedaEmbedding C
  let q' : simplicialLeftCone K' ⟶ (ihom (L.obj C.op)).obj spaces.{u} :=
    (printedYonedaLiftedConeIso K).inv ≫ L.map q ≫ emb
  have hqL : IsLimitDiagram ((printedYonedaLiftedConeIso K).inv ≫ L.map q) :=
    isLimitDiagram_printedYonedaLiftedCone q hq
  let ef : (Δ[1] : SSet.{u + 1}) ⟶ L.obj C.op :=
    (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ L.map (edgeOp f)
  let Q : simplicialLeftCone K' ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
    (β_ (simplicialLeftCone K') (Δ[1] : SSet.{u + 1})).hom ≫
      (ef ▷ simplicialLeftCone K') ≫ uncurry q'
  have hEval (i : Fin 2) :
      lift (𝟙 (simplicialLeftCone K')) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ Q =
        q' ≫ evalAtVertex (ef.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) spaces.{u} := by
    rw [comp_evalAtVertex]
    dsimp only [Q]
    rw [← Category.assoc, lift_braiding_hom, ← Category.assoc, lift_whiskerRight, SSet.const_comp]
  have h₀ : IsLimitDiagram (ι₀ ≫ Q) := by
    have h0 : ι₀ ≫ Q =
        q' ≫ evalAtVertex (ef.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) spaces.{u} := hEval 0
    exact Eq.mp (congrArg IsLimitDiagram h0.symm)
      (isLimitDiagram_printedYoneda_evaluation _ hqL _)
  have h₁ : IsLimitDiagram (ι₁ ≫ Q) := by
    have h1 : ι₁ ≫ Q =
        q' ≫ evalAtVertex (ef.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) spaces.{u} := hEval 1
    exact Eq.mp (congrArg IsLimitDiagram h1.symm)
      (isLimitDiagram_printedYoneda_evaluation _ hqL _)
  have hedge (x : (simplicialLeftCone K') _⦋0⦌) :
      transformationEdge Q x =
        ef ≫ (functionSpaceVertexEquiv (L.obj C.op) spaces.{u}).symm (q'.app (op ⦋0⦌) x) := by
    dsimp only [transformationEdge, Q]
    rw [← Category.assoc, lift_braiding_hom, ← Category.assoc, lift_whiskerRight, Category.id_comp]
    let g := (functionSpaceVertexEquiv (L.obj C.op) spaces.{u}).symm (q'.app (op ⦋0⦌) x)
    have h2 : ef ≫ g = lift ef (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
        uncurry (SSet.yonedaEquiv.symm (q'.app (op ⦋0⦌) x)) := by
      have hg : q'.app (op ⦋0⦌) x = functionSpaceVertexEquiv (L.obj C.op) spaces.{u} g :=
        (Equiv.apply_symm_apply _ _).symm
      rw [hg, uncurry_functionSpaceVertex', lift_fst_assoc]
    have hpair : lift ef (SSet.const x) =
        lift ef (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
          (L.obj C.op ◁ SSet.yonedaEquiv.symm x) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst, Category.assoc, whiskerLeft_fst, lift_fst]
      · rw [lift_snd, Category.assoc, whiskerLeft_snd, lift_snd_assoc, SSet.yonedaEquiv_symm_zero,
          SSet.comp_const]
    rw [hpair, Category.assoc, ← uncurry_natural_left, SSet.yonedaEquiv_symm_comp, ← h2]
  have hv_apex : ((printedYonedaLiftedConeIso K).inv ≫ L.map q).app (op ⦋0⦌)
      (simplicialLeftConeVertex K') = ULift.up (q.app (op ⦋0⦌) (simplicialLeftConeVertex K)) := by
    have hinl : simplicialLeftConePoint.app (L.obj K) ≫ (printedYonedaLiftedConeIso K).inv =
        (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫ L.map (simplicialLeftConePoint.app K) := by
      apply (Iso.comp_inv_eq _).2
      rw [Category.assoc]
      exact (Iso.eq_inv_comp _).2 (uliftStdJoinIso_inl.{u, u + 1} ⦋0⦌ K).symm
    change SSet.yonedaEquiv (simplicialLeftConePoint.app (L.obj K) ≫
      (printedYonedaLiftedConeIso K).inv ≫ L.map q) =
      ULift.up (SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q))
    rw [← Category.assoc, hinl, Category.assoc, ← Functor.map_comp]
    rfl
  have hv_base (k : K _⦋0⦌) : ((printedYonedaLiftedConeIso K).inv ≫ L.map q).app (op ⦋0⦌)
      ((simplicialLeftConeDiagram.app K').app (op ⦋0⦌) (ULift.up k)) =
      ULift.up ((simplicialLeftConeDiagram.app K ≫ q).app (op ⦋0⦌) k) := by
    have hcomp : simplicialLeftConeDiagram.app (L.obj K) ≫
        (printedYonedaLiftedConeIso K).inv ≫ L.map q =
        L.map (simplicialLeftConeDiagram.app K ≫ q) := by
      rw [← Category.assoc, printedYonedaLiftedConeIso_diagram K, Functor.map_comp]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hcomp (op ⦋0⦌))
      (show ((𝟭 SSet.{u + 1}).obj (L.obj K)) _⦋0⦌ from ULift.up k)
  have hmain := isEquivalenceEdge_transformationEdge_of_isLimitDiagram h₀ h₁ (fun k' ↦ by
    obtain ⟨k⟩ := k'
    rw [hedge]
    change IsEquivalenceEdge (ef ≫ (functionSpaceVertexEquiv _ _).symm
      (emb.app (op ⦋0⦌) (((printedYonedaLiftedConeIso K).inv ≫ L.map q).app (op ⦋0⦌)
        ((simplicialLeftConeDiagram.app K').app (op ⦋0⦌) (ULift.up k : K' _⦋0⦌)))))
    rw [hv_base k]
    exact (isEquivalenceEdge_representedEdge_iff_printedYonedaPresheaf _ f).1 (hK k f hf))
  rw [hedge] at hmain
  change IsEquivalenceEdge (ef ≫ (functionSpaceVertexEquiv _ _).symm
    (emb.app (op ⦋0⦌) (((printedYonedaLiftedConeIso K).inv ≫ L.map q).app (op ⦋0⦌)
      (simplicialLeftConeVertex K')))) at hmain
  rw [hv_apex] at hmain
  exact (isEquivalenceEdge_representedEdge_iff_printedYonedaPresheaf _ f).2 hmain

/-- Every final object of a quasicategory `C` is `IsLocal S` for any class `S`. -/
private theorem isLocal_of_isFinal {C : SSet.{u}} [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} {z : C _⦋0⦌} (hz : IsFinal C z) : IsLocal S z := by
  rw [isLocal_iff_nativePrecomposition]
  intro f _
  let p := leftJoinExtensionsProjection (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)
  have htriv : trivialKanFibrations p := by
    have h0 : trivialKanFibrations (simplicialOvercategoryProjection (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)) :=
      (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection z).1 hz
    have heq : (simplicialOvercategoryIsoShared (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)).inv ≫
        simplicialOvercategoryProjection (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C) = p := by
      rw [← simplicialOvercategoryIsoShared_projection (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C),
        Iso.inv_hom_id_assoc]
    rw [← heq]
    exact (trivialKanFibrations.cancel_left_of_respectsIso _ _).2 h0
  rw [nativePrecomposition, isIso_reverseEdgeTransport_iff_geometric p
    (rightFibrations_leftJoinExtensionsProjection _) f]
  have hpb1 : trivialKanFibrations (pullback.snd p f) :=
    trivialKanFibrations.of_isPullback (IsPullback.of_hasPullback p f) htriv
  have hpb0 : trivialKanFibrations (pullback.snd p (stdSimplex.δ (0 : Fin 2) ≫ f)) :=
    trivialKanFibrations.of_isPullback (IsPullback.of_hasPullback p (stdSimplex.δ (0 : Fin 2) ≫ f)) htriv
  have hw1 : simplicialGeometricWeakEquivalences (pullback.snd p f) :=
    simplicialGeometricWeakEquivalences_of_trivialKanFibrations hpb1
  have hw0 : simplicialGeometricWeakEquivalences (pullback.snd p (stdSimplex.δ (0 : Fin 2) ≫ f)) :=
    simplicialGeometricWeakEquivalences_of_trivialKanFibrations hpb0
  have hδ0 : simplicialGeometricWeakEquivalences (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
    simplicialGeometricWeakEquivalences_of_anodyneExtensions
      (rightAnodyneExtensions_le_anodyneExtensions _ rightAnodyneExtensions_terminalEndpoint)
  have h23 : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]; infer_instance
  refine h23.of_postcomp _ (pullback.snd p f) hw1 ?_
  rw [edgeVertexFiberInclusion_snd p f 0]
  exact h23.comp_mem _ _ hw0 hδ0

set_option backward.isDefEq.respectTransparency false in
/-- **Pullback closure of `IsLocal S`**: if `s : Δ[1] ⊗ Δ[1] ⟶ C` is an `IsPullbackSquare` whose
three cospan corners `(0,1)`, `(1,0)`, `(1,1)` are `IsLocal S`, then its pullback corner `(0,0)` is
also `IsLocal S`. -/
private theorem isLocal_of_isPullbackSquare {C : SSet.{u}} [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} {s : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ C}
    (hs : IsPullbackSquare s)
    (h01 : IsLocal S (s.app (op ⦋0⦌) (squareShapeVertex 0 1)))
    (h10 : IsLocal S (s.app (op ⦋0⦌) (squareShapeVertex 1 0)))
    (h11 : IsLocal S (s.app (op ⦋0⦌) (squareShapeVertex 1 1))) :
    IsLocal S (s.app (op ⦋0⦌) (squareShapeVertex 0 0)) := by
  let q : simplicialLeftCone (nerve SimplicialObjectRestriction.FaceCospan.{u}) ⟶ C :=
    faceSquareShapeIso.hom ≫ s
  have hq : IsLimitDiagram q := (isLimitDiagram_faceSquareShapeIso_iff s).2 hs
  have hv_inl : faceSquareShapeIso.{u}.hom.app (op ⦋0⦌)
      (simplicialLeftConeVertex (nerve SimplicialObjectRestriction.FaceCospan.{u})) =
      squareShapeVertex 0 0 := by
    apply (ConcreteCategory.bijective_of_isIso (squareIsoNerve.{u}.hom.app (op ⦋0⦌))).1
    have h1 : simplicialJoinInl (Δ[0] : SSet.{u}) (nerve SimplicialObjectRestriction.FaceCospan.{u}) ≫
        faceSquareShapeIso.hom ≫ squareIsoNerve.hom =
        stdZeroIsoNerveDiscretePUnit.hom ≫
          nerveMap (Join.inclLeft (Discrete PUnit.{u + 1}) CospanPoset.{u}) ≫
          joinCospanNerveIsoSquare.hom := by
      dsimp only [faceSquareShapeIso, Iso.trans_hom, Functor.mapIso_hom]
      rw [Iso.prod_hom, Iso.refl_hom, Category.assoc, ← Category.assoc (simplicialJoinInl _ _),
        simplicialJoinInl_naturality, Category.id_comp]
      exact simplicialJoinInl_horn22LeftConeIsoSquare
    have h2 : squareIsoNerve.{u}.hom.app (op ⦋0⦌)
        (faceSquareShapeIso.{u}.hom.app (op ⦋0⦌)
          (simplicialLeftConeVertex (nerve SimplicialObjectRestriction.FaceCospan.{u}))) =
        (simplicialJoinInl (Δ[0] : SSet.{u}) (nerve SimplicialObjectRestriction.FaceCospan.{u}) ≫
          faceSquareShapeIso.hom ≫ squareIsoNerve.hom).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0) := by
      have hpt : simplicialLeftConeVertex (nerve SimplicialObjectRestriction.FaceCospan.{u}) =
          (simplicialJoinInl (Δ[0] : SSet.{u}) (nerve SimplicialObjectRestriction.FaceCospan.{u})).app
            (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
        unfold simplicialLeftConeVertex
        exact congrArg ((simplicialJoinInl (Δ[0] : SSet.{u})
          (nerve SimplicialObjectRestriction.FaceCospan.{u})).app (op ⦋0⦌))
          (stdSimplex.objEquiv.injective (by
            ext i; exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)))
      rw [hpt]; rfl
    rw [h2, h1]
    exact ComposableArrows.ext₀ rfl
  have hv_inr (a : WalkingCospan) :
      faceSquareShapeIso.{u}.hom.app (op ⦋0⦌)
        ((simplicialLeftConeDiagram.app (nerve SimplicialObjectRestriction.FaceCospan.{u})).app (op ⦋0⦌)
          (nerveVertex (AsSmall.up.obj a))) =
        match a with
        | some WalkingPair.left => squareShapeVertex 1 0
        | some WalkingPair.right => squareShapeVertex 0 1
        | none => squareShapeVertex 1 1 := by
    apply (ConcreteCategory.bijective_of_isIso (squareIsoNerve.{u}.hom.app (op ⦋0⦌))).1
    have h1 : simplicialJoinInr (Δ[0] : SSet.{u}) (nerve SimplicialObjectRestriction.FaceCospan.{u}) ≫
        faceSquareShapeIso.hom ≫ squareIsoNerve.hom =
        SquareShapeComparison.nerveFaceCospanIsoCospanPoset.hom ≫
          nerveMap (Join.inclRight (Discrete PUnit.{u + 1}) CospanPoset.{u}) ≫
          joinCospanNerveIsoSquare.hom := by
      dsimp only [faceSquareShapeIso, Iso.trans_hom, Functor.mapIso_hom]
      rw [Iso.prod_hom, Iso.refl_hom, Category.assoc, ← Category.assoc (simplicialJoinInr _ _),
        simplicialJoinInr_naturality, Category.assoc, simplicialJoinInr_horn22LeftConeIsoSquare]
      dsimp only [nerveFaceCospanIsoHorn, Iso.trans_hom, Iso.symm_hom]
      rw [Category.assoc, Iso.inv_hom_id_assoc]
    have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋0⦌))
      (nerveVertex (AsSmall.up.obj a))
    refine h2.trans ?_
    rcases a with _ | ⟨_ | _⟩ <;> exact ComposableArrows.ext₀ rfl
  have hloc := isLocal_of_isLimitDiagram (S := S) q hq (fun k ↦ by
    obtain ⟨x, rfl⟩ : ∃ x : SimplicialObjectRestriction.FaceCospan.{u}, nerveVertex x = k :=
      ⟨nerveEquiv k, ComposableArrows.ext₀ rfl⟩
    let a : WalkingCospan := AsSmall.down.obj x
    have hEq : (simplicialLeftConeDiagram.app (nerve SimplicialObjectRestriction.FaceCospan.{u}) ≫ q).app
        (op ⦋0⦌) (nerveVertex x) =
        s.app (op ⦋0⦌) (match a with
          | some WalkingPair.left => squareShapeVertex 1 0
          | some WalkingPair.right => squareShapeVertex 0 1
          | none => squareShapeVertex 1 1) :=
      congrArg (s.app (op ⦋0⦌)) (hv_inr a)
    rw [hEq]
    rcases a with _ | ⟨_ | _⟩
    · exact h11
    · exact h10
    · exact h01)
  change IsLocal S (s.app (op ⦋0⦌) (faceSquareShapeIso.hom.app (op ⦋0⦌) _)) at hloc
  rwa [hv_inl] at hloc

/-! #### Infinite-connective morphisms of sheaves induce equivalences on all stalks -/

section StalkEquivalences

open scoped SSet.modelCategoryQuillen

/-- Order isomorphism identifying open neighborhoods of `x` inside `U` across `ULift`. -/
private def nhdsSubOrderIso {X : Type u} [TopologicalSpace X] (x : ULift.{u + 1} X)
    (U : Opens (ULift.{u + 1} X)) :
    {V : Opens (ULift.{u + 1} X) // x ∈ V ∧ V ≤ U} ≃o
      {V : Opens X // x.down ∈ V ∧ V ≤ (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr U} where
  toFun V := ⟨(Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr V.1, V.2.1,
    (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr.monotone V.2.2⟩
  invFun V := ⟨(Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr.symm V.1, V.2.1,
    (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr.symm_apply_le.2 V.2.2⟩
  left_inv V := Subtype.ext ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr.symm_apply_apply V.1)
  right_inv V := Subtype.ext ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr.apply_symm_apply V.1)
  map_rel_iff' := (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr.le_iff_le

private def nhdsOrderIso' {X : Type u} [TopologicalSpace X] (x : ULift.{u + 1} X) :
    {V : Opens (ULift.{u + 1} X) // x ∈ V} ≃o {V : Opens X // x.down ∈ V} where
  toFun V := ⟨(Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr V.1, V.2⟩
  invFun V := ⟨(Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr.symm V.1, V.2⟩
  left_inv V := Subtype.ext ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr.symm_apply_apply V.1)
  right_inv V := Subtype.ext ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr.apply_symm_apply V.1)
  map_rel_iff' := (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr.le_iff_le

private theorem small_nhds' {X : Type u} [TopologicalSpace X] (x : ULift.{u + 1} X) :
    FunctorToTypes.Small.{u} (nerve {V : Opens (ULift.{u + 1} X) // x ∈ V}ᵒᵖ) := fun n ↦
  have : Small.{u}
      ((SSet.uliftFunctor.{u + 1, u}.obj (nerve {V : Opens X // x.down ∈ V}ᵒᵖ)).obj n) :=
    inferInstanceAs (Small.{u} (ULift.{u + 1} _))
  small_of_injective (((nerveOpLiftIso (nhdsOrderIso' x)).app n).toEquiv.injective)

private theorem small_nhdsSub {X : Type u} [TopologicalSpace X] (x : ULift.{u + 1} X)
    (U : Opens (ULift.{u + 1} X)) :
    FunctorToTypes.Small.{u} (nerve {V : Opens (ULift.{u + 1} X) // x ∈ V ∧ V ≤ U}ᵒᵖ) := fun n ↦
  have : Small.{u} ((SSet.uliftFunctor.{u + 1, u}.obj
      (nerve {V : Opens X // x.down ∈ V ∧ V ≤
        (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr U}ᵒᵖ)).obj n) :=
    inferInstanceAs (Small.{u} (ULift.{u + 1} _))
  small_of_injective (((nerveOpLiftIso (nhdsSubOrderIso x U)).app n).toEquiv.injective)

private theorem isKappaFiltered_nhdsSub {X : Type u} [TopologicalSpace X] (x : ULift.{u + 1} X)
    {U : Opens (ULift.{u + 1} X)} (hxU : x ∈ U) :
    IsKappaFiltered (nerve {V : Opens (ULift.{u + 1} X) // x ∈ V ∧ V ≤ U}ᵒᵖ)
      Cardinal.aleph0.{u} := by
  have : Nonempty {V : Opens (ULift.{u + 1} X) // x ∈ V ∧ V ≤ U} := ⟨⟨U, hxU, le_rfl⟩⟩
  have : IsCodirectedOrder {V : Opens (ULift.{u + 1} X) // x ∈ V ∧ V ≤ U} :=
    ⟨fun V₁ V₂ ↦ ⟨⟨V₁.1 ⊓ V₂.1, ⟨V₁.2.1, V₂.2.1⟩, inf_le_left.trans V₁.2.2⟩,
      show V₁.1 ⊓ V₂.1 ≤ V₁.1 from inf_le_left,
      show V₁.1 ⊓ V₂.1 ≤ V₂.1 from inf_le_right⟩⟩
  have : CategoryTheory.IsCofiltered {V : Opens (ULift.{u + 1} X) // x ∈ V ∧ V ≤ U} :=
    inferInstance
  have : CategoryTheory.IsFiltered {V : Opens (ULift.{u + 1} X) // x ∈ V ∧ V ≤ U}ᵒᵖ :=
    inferInstance
  have hF : IsKappaFiltered (nerve {V : Opens (ULift.{u + 1} X) // x ∈ V ∧ V ≤ U}ᵒᵖ)
      Cardinal.aleph0.{u + 1} :=
    (isFiltered_nerve_iff_ordinary (C := {V : Opens (ULift.{u + 1} X) // x ∈ V ∧ V ≤ U}ᵒᵖ)).2 inferInstance
  have h := (isKappaFiltered_lift_iff.{u + 1, u + 1, u} _ Cardinal.aleph0).2 hF
  rw [Cardinal.lift_aleph0, ← Cardinal.lift_aleph0.{u + 1, u}] at h
  exact (isKappaFiltered_lift_iff.{u + 1, u, u + 1} _ Cardinal.aleph0).1 h

private def nhdsSubToNhds {X : Type u} [TopologicalSpace X] (x : ULift.{u + 1} X)
    (U : Opens (ULift.{u + 1} X)) :
    {V : Opens (ULift.{u + 1} X) // x ∈ V ∧ V ≤ U} → {V : Opens (ULift.{u + 1} X) // x ∈ V} :=
  fun V ↦ ⟨V.1, V.2.1⟩

private theorem monotone_nhdsSubToNhds {X : Type u} [TopologicalSpace X] (x : ULift.{u + 1} X)
    (U : Opens (ULift.{u + 1} X)) : Monotone (nhdsSubToNhds x U) :=
  fun _ _ h ↦ h

private def nhdsSubToNhdsNerve {X : Type u} [TopologicalSpace X] (x : ULift.{u + 1} X)
    (U : Opens (ULift.{u + 1} X)) :
    nerve {V : Opens (ULift.{u + 1} X) // x ∈ V ∧ V ≤ U}ᵒᵖ ⟶
      nerve {V : Opens (ULift.{u + 1} X) // x ∈ V}ᵒᵖ :=
  nerveMap (monotone_nhdsSubToNhds x U).functor.op

private theorem isCofinal_nhdsSubToNhdsNerve {X : Type u} [TopologicalSpace X] (x : ULift.{u + 1} X)
    {U : Opens (ULift.{u + 1} X)} (hxU : x ∈ U) :
    IsCofinal (nhdsSubToNhdsNerve x U) := by
  refine isCofinal_nerveMap_op_of_directedOn (monotone_nhdsSubToNhds x U) fun V ↦ ?_
  refine ⟨⟨⟨V.1 ⊓ U, ⟨V.2, hxU⟩, inf_le_right⟩, show V.1 ⊓ U ≤ V.1 from inf_le_left⟩, .inr fun V₁ h₁ V₂ h₂ ↦ ?_⟩
  refine ⟨⟨V₁.1 ⊓ V₂.1, ⟨V₁.2.1, V₂.2.1⟩, inf_le_left.trans V₁.2.2⟩,
    show V₁.1 ⊓ V₂.1 ≤ V.1 from inf_le_left.trans h₁,
    show V₁.1 ⊓ V₂.1 ≤ V₁.1 from inf_le_left,
    show V₁.1 ⊓ V₂.1 ≤ V₂.1 from inf_le_right⟩

private theorem colimit_apices_iso' {K X : SSet.{u}} [X.Quasicategory]
    {a b : simplicialRightCone K ⟶ X}
    (he : simplicialRightConeDiagram.app K ≫ a = simplicialRightConeDiagram.app K ≫ b)
    (ha : IsColimitDiagram a) (hb : IsColimitDiagram b) :
    Nonempty (SSet.HomotopyCategory.mk (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ a)) ≅
      SSet.HomotopyCategory.mk (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ b))) := by
  let p := simplicialRightConeDiagram.app K ≫ a
  let va := (simplicialUndercategoryVertexEquiv p).symm ⟨a, rfl⟩
  let vb := (simplicialUndercategoryVertexEquiv p).symm ⟨b, he.symm⟩
  have ha' : SimplicialMap.IsHInitial va := (isInfinityColimit_iff_isHInitial _ _).1 ha
  have hb' : SimplicialMap.IsHInitial vb := (isInfinityColimit_iff_isHInitial _ _).1
    ((isInfinityColimit_iff_isColimitDiagram _ _).2 (by
      change IsColimitDiagram (simplicialUndercategoryVertexEquiv p
        ((simplicialUndercategoryVertexEquiv p).symm ⟨b, he.symm⟩)).val
      rw [Equiv.apply_symm_apply]
      exact hb))
  obtain ⟨ia⟩ := ha'.isInitial_homotopyCategory
  obtain ⟨ib⟩ := hb'.isInitial_homotopyCategory
  let F := SSet.mapHomotopyCategory (simplicialUndercategoryProjection p)
  have eq (d : simplicialRightCone K ⟶ X) (hd : simplicialRightConeDiagram.app K ≫ d = p) :
      F.obj (SSet.HomotopyCategory.mk ((simplicialUndercategoryVertexEquiv p).symm ⟨d, hd⟩)) =
        SSet.HomotopyCategory.mk (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ d)) := by
    change SSet.HomotopyCategory.mk ((simplicialUndercategoryProjection p).app _
      ((simplicialUndercategoryVertexEquiv p).symm ⟨d, hd⟩)) = _
    congr 1
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply, ← SSet.yonedaEquiv_symm_comp,
      simplicialUndercategoryProjection_homEquiv, ← simplicialUndercategoryVertexEquiv_apply_val,
      Equiv.apply_symm_apply]
    rfl
  exact ⟨(eqToIso (eq a rfl)).symm ≪≫ F.mapIso (ia.uniqueUpToIso ib) ≪≫ eqToIso (eq b he.symm)⟩

private theorem exists_extension_of_edge' {K L : SSet.{u}} (i : K ⟶ L) {x : spaces.{u} _⦋0⦌}
    {A : KanCat.{u}} (hx : x = spaces.ofKan A) (g : K ⟶ A.obj) :
    ∃ g' : K ⟶ (spaces.vertexEquiv x).obj, ∀ {y : spaces.{u} _⦋0⦌} {B : KanCat.{u}}
      (_ : y = spaces.ofKan B) (e : Edge x y) (f : A ⟶ B) (_ : e.edge = (spacesEdgeOfHom f).edge),
        (∃ h, i ≫ h = g' ≫ (spacesHom e).hom) → ∃ h, i ≫ h = g ≫ f.hom := by
  subst hx
  refine ⟨g, ?_⟩
  rintro y B rfl e f he ⟨h, hh⟩
  obtain rfl := Edge.ext he
  rw [spacesHom_spacesEdgeOfHom] at hh
  exact ⟨h, hh⟩

private theorem sheafRestriction_strict_edge' {X : Type u} [TopologicalSpace X]
    {F : (Opens X)ᵒᵖ ⥤ SSet.{u}} {hF : ∀ V, (F.obj V).KanComplex}
    {hs : IsSheaf (strictPresheafDiagramOfSpace F hF)} {V U : Opens (ULift.{u + 1} X)} (h : V ≤ U) :
    (sheafRestriction (sheafOfDiagram _ hs) h).edge = (spacesEdgeOfHom ((strictKanDiagram F hF).map
      (homOfLE ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr.monotone h)).op)).edge := by
  change (sheafDiagram (sheafOfDiagram _ hs)).app (op ⦋1⦌) _ = _
  rw [sheafDiagram_sheafOfDiagram]
  refine (strictPresheafDiagram_edge _ F hF h).trans ?_
  exact congrArg ((ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl rfl)

private theorem liftedOrdinaryRightConeIso_inv_apex (C : Type u) [SmallCategory C] :
    (liftedOrdinaryRightConeIso C).inv.app (op ⦋0⦌)
      (simplicialRightConeVertex (SSet.uliftFunctor.{u + 1, u}.obj (nerve C))) =
      ULift.up (nerveEquiv.symm (OrdinaryRightCone.apex C)) := by
  let eR := liftedOrdinaryRightConeIso C
  suffices h : simplicialRightConeVertex _ =
      eR.hom.app (op ⦋0⦌) (ULift.up (nerveEquiv.symm (OrdinaryRightCone.apex C))) by
    rw [h]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app eR.hom_inv_id (op ⦋0⦌)) _
  rcases simplicialJoin_vertex_mem_range _ _
    (eR.hom.app (op ⦋0⦌) (ULift.up (nerveEquiv.symm (OrdinaryRightCone.apex C)))) with
    ⟨a, ha⟩ | ⟨b, hb⟩
  · exfalso
    have hbaseR := liftedOrdinaryRightConeIso_base C
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hbaseR (op ⦋0⦌)) a
    have h2 := congrArg (eR.inv.app (op ⦋0⦌)) (h1.trans ha)
    have h3 := (ConcreteCategory.congr_hom (NatTrans.congr_app eR.hom_inv_id (op ⦋0⦌)) _).symm.trans
      (h2.trans (ConcreteCategory.congr_hom (NatTrans.congr_app eR.hom_inv_id (op ⦋0⦌)) _))
    have h4 := congrArg (fun z : ULift.{u + 1} (ComposableArrows (OrdinaryRightCone C) 0) ↦
      z.down.obj 0) h3
    cases h4
  · rw [← hb]
    change (simplicialJoinInr _ _).app (op ⦋0⦌) _ = (simplicialJoinInr _ _).app (op ⦋0⦌) b
    refine congrArg ((simplicialJoinInr _ _).app (op ⦋0⦌)) ?_
    exact stdSimplex.obj₀Equiv.injective ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)

set_option backward.isDefEq.respectTransparency false in
/-- If a sheaf `E` has local boundary fillers in all degrees below `U`, then the stalk colimit of
`E` over `{V // x ∈ V ∧ V ≤ U}ᵒᵖ` is a final object of `spaces`. -/
private theorem isFinal_colimit_of_local_boundary_fillers {X : Type u} [TopologicalSpace X]
    (E : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    {x : ULift.{u + 1} X} {U : Opens (ULift.{u + 1} X)} (hxU : x ∈ U)
    (hE : ∀ (k : ℕ), ∀ V ≤ U, ∀ (g : (∂Δ[k] : SSet.{u}) ⟶ sheafSections E V), ∀ z ∈ V,
      ∃ (W : Opens (ULift.{u + 1} X)) (hWV : W ≤ V), z ∈ W ∧
        ∃ φ : (Δ[k] : SSet.{u}) ⟶ sheafSections E W,
          (SSet.boundary k).ι ≫ φ = g ≫ sheafSectionsRestriction E hWV)
    {c : simplicialRightCone (nerve {V : Opens (ULift.{u + 1} X) // x ∈ V ∧ V ≤ U}ᵒᵖ) ⟶
      spaces.{u}}
    (hbase : simplicialRightConeDiagram.app _ ≫ c =
      nhdsSubToNhdsNerve x U ≫ openNhdsNerve x ≫ sheafDiagram E)
    (hc : IsColimitDiagram c) :
    IsFinal spaces.{u} (colimitConeApex c) := by
  let φ := (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr
  obtain ⟨G, hG, hs, e, e', he', he⟩ := exists_strictSheaf_edges E
  have hloc : HasLocalBoundaryFillers G (φ U) := by
    intro V hVU k g z hz
    obtain ⟨V, rfl⟩ := φ.surjective V
    obtain ⟨g', hg'⟩ := exists_extension_of_edge' (SSet.boundary k).ι
      (x := sheafValue (sheafOfDiagram _ hs) V) (A := (strictKanDiagram G hG).obj (op (φ V)))
      (by rw [sheafValue, sheafDiagram_sheafOfDiagram]; exact strictPresheafDiagram_vertex _ G hG V)
      g
    obtain ⟨W, hWV, hzW, hfill⟩ :=
      exists_local_boundary_filler_of_homMk_comp_eq_id he (hE k V (φ.le_iff_le.1 hVU)) g' hz
    exact ⟨φ W, φ.monotone hWV, hzW, hg'
      (by rw [sheafValue, sheafDiagram_sheafOfDiagram]; exact strictPresheafDiagram_vertex _ G hG W)
      _ _ (sheafRestriction_strict_edge' hWV) hfill⟩
  let N := {V : Opens X // x.down ∈ V ∧ V ≤ φ U}
  let : Nonempty N := ⟨⟨φ U, hxU, le_rfl⟩⟩
  have : IsCodirectedOrder N := ⟨fun V W ↦ ⟨⟨V.1 ⊓ W.1, ⟨V.2.1, W.2.1⟩, inf_le_left.trans V.2.2⟩,
    (inf_le_left : V.1 ⊓ W.1 ≤ V.1), (inf_le_right : V.1 ⊓ W.1 ≤ W.1)⟩⟩
  have : IsCofiltered N := inferInstance
  let D : Nᵒᵖ ⥤ SSet.{u} :=
    (Subtype.mono_coe (fun V : Opens X ↦ x.down ∈ V ∧ V ≤ φ U)).functor.op ⋙ G
  have hD : ∀ V, (D.obj V).KanComplex := fun V ↦ hG _
  let hKanColim : (colimit D).KanComplex := kanComplex_colimit_of_filtered D hD
  have hrlp : (MorphismProperty.monomorphisms SSet.{u}).rlp (terminal.from (colimit D)) := by
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨k⟩
    refine ⟨fun {a b} sq ↦ ?_⟩
    obtain ⟨V, a', ha'⟩ := IsFinitelyPresentable.exists_hom_of_isColimit (colimit.isColimit D) a
    obtain ⟨W, hWV, hxW, h, hh⟩ := hloc V.unop.1 V.unop.2.2 k a' x.down V.unop.2.1
    let W' : Nᵒᵖ := op ⟨W, hxW, hWV.trans V.unop.2.2⟩
    let f : V ⟶ W' := (homOfLE hWV).op
    refine ⟨⟨h ≫ colimit.ι D W', ?_, terminal.hom_ext _ _⟩⟩
    rw [reassoc_of% hh, ← ha']
    change a' ≫ (D.map f ≫ colimit.ι D W') = a' ≫ colimit.ι D V
    rw [colimit.w]
  have hFinD : IsFinal spaces.{u} (spaces.ofKan (KanCat.of (colimit D))) :=
    isFinal_ofKan_of_rlp_monomorphisms (KanCat.of (colimit D)) hrlp
  let eN := nerveOpLiftIso (nhdsSubOrderIso x U)
  let cG : simplicialRightCone (nerve {V : Opens (ULift.{u + 1} X) // x ∈ V ∧ V ≤ U}ᵒᵖ) ⟶
      spaces.{u} :=
    simplicialRightConeFunctor.map eN.hom ≫
      strictKanCoconeNerve (colimit.cocone D) hD hKanColim
  have hcG : IsColimitDiagram cG := by
    refine ((isCofinal_of_isIso eN.hom).isColimitDiagram_reindex_iff _).2 ?_
    refine isColimitDiagram_strictKanCoconeNerve_of_geometric _ _ _ ?_
    have hid : colimit.desc D (colimit.cocone D) = 𝟙 _ := colimit.hom_ext fun j ↦ by simp
    rw [hid]
    exact simplicialGeometricWeakEquivalences.id_mem _
  have hcG_base : simplicialRightConeDiagram.app _ ≫ cG =
      nhdsSubToNhdsNerve x U ≫ openNhdsNerve x ≫ strictPresheafDiagramOfSpace G hG := by
    dsimp only [cG]
    rw [← simplicialRightConeDiagram.naturality_assoc, strictKanCoconeNerve_base]
    have hD_eq : strictKanDiagramNerve D hD =
        SSet.uliftFunctor.{u + 1, u}.map (nerveMap
          (Subtype.mono_coe (fun V : Opens X ↦ x.down ∈ V ∧ V ≤ φ U)).functor.op) ≫
          strictKanDiagramNerve G hG :=
      (strictKanDiagramNerve_restrict _ G hG).symm
    rw [hD_eq, ← Category.assoc]
    change (eN.hom ≫ SSet.uliftFunctor.{u + 1, u}.map (nerveMap _)) ≫ strictKanDiagramNerve G hG =
      (nhdsSubToNhdsNerve x U ≫ openNhdsNerve x ≫ (nerveOpLiftIso φ).hom) ≫ strictKanDiagramNerve G hG
    congr 1
  have hhom_base : AreHomotopic (nhdsSubToNhdsNerve x U ≫ openNhdsNerve x ≫ sheafDiagram E)
      (nhdsSubToNhdsNerve x U ≫ openNhdsNerve x ≫ strictPresheafDiagramOfSpace G hG) := by
    have hE' : AreHomotopic (sheafDiagram E) (strictPresheafDiagramOfSpace G hG) := by
      have : IsIso (homMk e) := ⟨_, he', he⟩
      let i := asIso (homMk e)
      rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
        functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
      refine ⟨(eqToIso ?_).symm ≪≫
        (SSet.mapHomotopyCategory (sheavesOfSpace (ULift.{u + 1} X) spaces.{u}).ι).mapIso i ≪≫
          eqToIso ?_⟩
      · exact congrArg HomotopyCategory.mk
          (Equiv.apply_symm_apply (functionSpaceVertexEquiv (nerve (Opens (ULift.{u + 1} X))ᵒᵖ) spaces.{u}) E.val).symm
      · exact congrArg HomotopyCategory.mk
          (show (sheafOfDiagram (strictPresheafDiagramOfSpace G hG) hs).val =
            functionSpaceVertexEquiv _ _ (strictPresheafDiagramOfSpace G hG) from rfl)
    exact (hE'.comp_left (openNhdsNerve x)).comp_left (nhdsSubToNhdsNerve x U)
  have : Mono (simplicialRightConeDiagram.app
      (nerve {V : Opens (ULift.{u + 1} X) // x ∈ V ∧ V ≤ U}ᵒᵖ)) :=
    LeanFormalizations.Quasicategories.mono_inl _ (Δ[0] : SSet.{u + 1})
  obtain ⟨c', hc'_base, hc'_hom⟩ := exists_homotopic_extension'
    (simplicialRightConeDiagram.app _) c (hbase.symm ▸ hhom_base)
  have hc'_colim : IsColimitDiagram c' := (isColimitDiagram_iff_of_areHomotopic hc'_hom).1 hc
  obtain ⟨iso⟩ := colimit_apices_iso' (hc'_base.trans hcG_base.symm) hc'_colim hcG
  have hApexHom : Nonempty (HomotopyCategory.mk (colimitConeApex c) ≅
      HomotopyCategory.mk (colimitConeApex c')) := by
    have hpt := hc'_hom.comp_left (simplicialRightConePoint.app _)
    rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at hpt
    have hev (d : simplicialRightCone (nerve {V : Opens (ULift.{u + 1} X) // x ∈ V ∧ V ≤ U}ᵒᵖ) ⟶ spaces.{u}) :
        (evalAtVertex (stdSimplex.obj₀Equiv.symm 0) spaces.{u}).app (op ⦋0⦌)
          (functionSpaceVertexEquiv (Δ[0] : SSet.{u + 1}) spaces.{u} (simplicialRightConePoint.app _ ≫ d)) =
          colimitConeApex d := by
      apply SSet.yonedaEquiv.symm.injective
      rw [← SSet.yonedaEquiv_symm_comp, comp_evalAtVertex, uncurry_functionSpaceVertex',
        ← Category.assoc, lift_fst]
      have hconst : SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) = 𝟙 (Δ[0] : SSet.{u + 1}) :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hconst, Category.id_comp]
      exact (SSet.yonedaEquiv.symm_apply_apply _).symm
    exact hpt.elim fun j ↦ ⟨(eqToIso (congrArg HomotopyCategory.mk (hev c))).symm ≪≫
      (SSet.mapHomotopyCategory (evalAtVertex (stdSimplex.obj₀Equiv.symm 0) spaces.{u})).mapIso j ≪≫
        eqToIso (congrArg HomotopyCategory.mk (hev c'))⟩
  have hApexG : colimitConeApex cG = spaces.ofKan (KanCat.of (colimit D)) := by
    change SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫
      simplicialRightConeFunctor.map eN.hom ≫
      strictKanCoconeNerve (colimit.cocone D) hD hKanColim) = _
    rw [← Category.assoc, ← simplicialRightConePoint.naturality]
    change SSet.yonedaEquiv ((𝟙 (Δ[0] : SSet.{u + 1}) ≫ simplicialRightConePoint.app _) ≫
      strictKanCoconeNerve (colimit.cocone D) hD hKanColim) = _
    rw [Category.id_comp]
    change (strictKanDiagramNerve (coconeExtendToRightCone (colimit.cocone D)) _).app (op ⦋0⦌)
      ((liftedOrdinaryRightConeIso Nᵒᵖ).inv.app (op ⦋0⦌)
        (simplicialRightConeVertex _)) = _
    rw [liftedOrdinaryRightConeIso_inv_apex Nᵒᵖ, strictKanDiagramNerve_vertex]
    rfl
  obtain ⟨iso0⟩ := hApexHom
  rw [← SimplicialMap.isHFinal_iff_isFinal,
    SimplicialMap.isHFinal_iff_of_homotopyCategoryIso (iso0 ≪≫ iso ≪≫ eqToIso (congrArg HomotopyCategory.mk hApexG)),
    SimplicialMap.isHFinal_iff_isFinal]
  exact hFinD

/-- If `t` is a final sheaf, its stalk colimit over `{V // x ∈ V ∧ V ≤ U}ᵒᵖ` is final in `spaces`. -/
private theorem isFinal_colimit_of_isFinal_sheaf {X : Type u} [TopologicalSpace X]
    {t : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (ht : IsFinal _ t) {x : ULift.{u + 1} X} {U : Opens (ULift.{u + 1} X)} (hxU : x ∈ U)
    {c : simplicialRightCone (nerve {V : Opens (ULift.{u + 1} X) // x ∈ V ∧ V ≤ U}ᵒᵖ) ⟶
      spaces.{u}}
    (hbase : simplicialRightConeDiagram.app _ ≫ c =
      nhdsSubToNhdsNerve x U ≫ openNhdsNerve x ≫ sheafDiagram t)
    (hc : IsColimitDiagram c) :
    IsFinal spaces.{u} (colimitConeApex c) := by
  refine isFinal_colimit_of_local_boundary_fillers t hxU ?_ hbase hc
  intro k V _ g z hz
  refine ⟨V, le_rfl, hz, ?_⟩
  have hfinV : IsFinal spaces.{u} (sheafValue t V) := by
    have h := (isFinal_sheavesOfSpace_iff ⟨_, isFinal_onePointSpace⟩ t).1 ht V
    rwa [sheafEvaluation_app_vertex] at h
  have : (sheafSections t V).KanComplex := (spaces.vertexEquiv (sheafValue t V)).property
  have hwc : IsWeaklyContractible (sheafSections t V) := by
    have ht' := (isTruncatedObject_neg_two_iff_isFinal _).2 hfinV
    have h0 := (isTruncatedObject_spaces_iff (-2) (sheafSections t V)).1
      (by rwa [spaces.ofKan_vertexEquiv])
    simpa only [IsHomotopyTruncated, le_refl, ite_eq_left] using h0
  have hweq : simplicialGeometricWeakEquivalences (terminal.from (sheafSections t V)) := by
    let eT : (⊤_ SSet.{u}) ≅ Δ[0] := terminalIsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀
    refine (simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso
      (terminal.from (sheafSections t V)) eT.hom).1 ?_
    rwa [stdSimplex.isTerminalObj₀.hom_ext (terminal.from (sheafSections t V) ≫ eT.hom)
      (stdSimplex.isTerminalObj₀.from _)]
  have : HomotopicalAlgebra.Fibration (terminal.from (sheafSections t V)) := inferInstance
  have hrlp := (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).2 hweq
  have hsq : CommSq (g ≫ sheafSectionsRestriction t (le_refl V)) (SSet.boundary k).ι
      (terminal.from (sheafSections t V)) (terminal.from Δ[k]) := ⟨terminal.hom_ext _ _⟩
  obtain ⟨l⟩ := ((hrlp _ (MorphismProperty.monomorphisms.infer_property (SSet.boundary k).ι)).sq_hasLift hsq).exists_lift
  exact ⟨l.l, l.fac_left⟩

private theorem stdSimplex_one_to_two_ext' {f g : (Δ[1] : SSet.{u}) ⟶ Δ[2]}
    (h0 : SSet.stdSimplex.δ (1 : Fin 2) ≫ f = SSet.stdSimplex.δ (1 : Fin 2) ≫ g)
    (h1 : SSet.stdSimplex.δ (0 : Fin 2) ≫ f = SSet.stdSimplex.δ (0 : Fin 2) ≫ g) : f = g := by
  apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro j
  fin_cases j
  · have h := congrArg (fun m ↦ SSet.stdSimplex.obj₀Equiv (SSet.yonedaEquiv m)) h0
    rw [yonedaEquiv_δ_comp, yonedaEquiv_δ_comp] at h
    exact h
  · have h := congrArg (fun m ↦ SSet.stdSimplex.obj₀Equiv (SSet.yonedaEquiv m)) h1
    rw [yonedaEquiv_δ_comp, yonedaEquiv_δ_comp] at h
    exact h

/-- Face identities for `simplicialJoinStdIso 0 1 : Δ[0] ⋆ Δ[1] ≅ Δ[2]`. -/
private theorem δ2_comp_simplicialJoinStdIso_zero_one_inv' :
    SSet.stdSimplex.δ (2 : Fin 3) ≫
      (simplicialJoinStdIso.{u} 0 1).inv =
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map
          (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.stdSimplex.δ (1 : Fin 2)) := by
  rw [Iso.comp_inv_eq]
  apply stdSimplex_one_to_two_ext'
  · have h0 : SSet.stdSimplex.δ (1 : Fin 2) ≫
        (simplicialJoinStdIso.{u} 0 0).inv =
        simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
      rw [← simplicialJoinStdIso_zero_zero_inl, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← Category.assoc, ← Category.assoc, h0,
      simplicialJoinInl_naturality, Category.id_comp,
      simplicialJoinStdIso_inl]
    apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i; rfl
  · have h1 : SSet.stdSimplex.δ (0 : Fin 2) ≫
        (simplicialJoinStdIso.{u} 0 0).inv =
        simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
      rw [← simplicialJoinStdIso_zero_zero_inr, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← Category.assoc, ← Category.assoc, h1,
      simplicialJoinInr_naturality, Category.assoc,
      simplicialJoinStdIso_inr]
    apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i; rfl

private theorem δ1_comp_simplicialJoinStdIso_zero_one_inv' :
    SSet.stdSimplex.δ (1 : Fin 3) ≫
      (simplicialJoinStdIso.{u} 0 1).inv =
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map
          (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.stdSimplex.δ (0 : Fin 2)) := by
  rw [Iso.comp_inv_eq]
  apply stdSimplex_one_to_two_ext'
  · have h0 : SSet.stdSimplex.δ (1 : Fin 2) ≫
        (simplicialJoinStdIso.{u} 0 0).inv =
        simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
      rw [← simplicialJoinStdIso_zero_zero_inl, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← Category.assoc, ← Category.assoc, h0,
      simplicialJoinInl_naturality, Category.id_comp,
      simplicialJoinStdIso_inl]
    apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i; rfl
  · have h1 : SSet.stdSimplex.δ (0 : Fin 2) ≫
        (simplicialJoinStdIso.{u} 0 0).inv =
        simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
      rw [← simplicialJoinStdIso_zero_zero_inr, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← Category.assoc, ← Category.assoc, h1,
      simplicialJoinInr_naturality, Category.assoc,
      simplicialJoinStdIso_inr]
    apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i; rfl

private theorem δ0_comp_simplicialJoinStdIso_zero_one_inv' :
    SSet.stdSimplex.δ (0 : Fin 3) ≫
      (simplicialJoinStdIso.{u} 0 1).inv =
      simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1] := by
  rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
  apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- The cone edge from vertex `v : K _⦋0⦌` to the cone apex in `c : K▹ ⟶ C`. -/
private def rightConeEdge {K C : SSet.{u}} (c : simplicialRightCone K ⟶ C) (v : K _⦋0⦌) :
    Edge ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) v) (colimitConeApex c) :=
  let g : (Δ[1] : SSet.{u}) ⟶ C :=
    (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (SSet.const v ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ c
  Edge.mk (SSet.yonedaEquiv g) (by
    rw [← yonedaEquiv_δ_comp]
    have h1 : SSet.stdSimplex.δ (1 : Fin 2) ≫
        (simplicialJoinStdIso.{u} 0 0).inv =
        simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
      rw [← simplicialJoinStdIso_zero_zero_inl, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    dsimp only [g]
    rw [← Category.assoc, ← Category.assoc, h1, simplicialJoinInl_naturality, Category.assoc]
    exact (SSet.yonedaEquiv_comp (SSet.const v) (simplicialRightConeDiagram.app K ≫ c)).trans
      (by rw [SSet.yonedaEquiv_const]; rfl))
  (by
    rw [← yonedaEquiv_δ_comp]
    have h0 : SSet.stdSimplex.δ (0 : Fin 2) ≫
        (simplicialJoinStdIso.{u} 0 0).inv =
        simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
      rw [← simplicialJoinStdIso_zero_zero_inr, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    dsimp only [g]
    rw [← Category.assoc, ← Category.assoc, h0, simplicialJoinInr_naturality, Category.id_comp]
    rfl)

/-- Step 1 of `exists_arrowColimitIsoSquare`: extract the isomorphism prism `Φ : K ⋆ Δ[1] ⟶ Fun(Δ[1], C)`
between two colimit cones over the same base `b : K ⟶ Fun(Δ[1], C)`. -/
private theorem exists_arrowColimitIsoPrism {K C : SSet.{u + 1}} [C.Quasicategory]
    {c₁ c₂ : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj C}
    (hbase : simplicialRightConeDiagram.app K ≫ c₁ = simplicialRightConeDiagram.app K ≫ c₂)
    (hc₁ : IsColimitDiagram c₁) (hc₂ : IsColimitDiagram c₂) :
    ∃ Φ : simplicialJoin K (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj C,
      simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ Φ = c₁ ∧
      simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ Φ = c₂ ∧
      IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (simplicialJoinInr K Δ[1] ≫ Φ)))) := by
  let A := (ihom (Δ[1] : SSet.{u + 1})).obj C
  let : A.Quasicategory := functorSimplicialSet_quasicategory _ _
  let p := simplicialRightConeDiagram.app K ≫ c₁
  let : (simplicialUndercategory p).Quasicategory := quasicategory_simplicialUndercategory p
  let v₁ := (simplicialUndercategoryVertexEquiv p).symm ⟨c₁, rfl⟩
  let v₂ := (simplicialUndercategoryVertexEquiv p).symm ⟨c₂, hbase.symm⟩
  have hv₁ : SimplicialMap.IsHInitial v₁ := (isInfinityColimit_iff_isHInitial _ _).1 hc₁
  have hv₂ : SimplicialMap.IsHInitial v₂ := (isInfinityColimit_iff_isHInitial _ _).1
    ((isInfinityColimit_iff_isColimitDiagram _ _).2 (by
      change IsColimitDiagram (simplicialUndercategoryVertexEquiv p
        ((simplicialUndercategoryVertexEquiv p).symm ⟨c₂, hbase.symm⟩)).val
      rw [Equiv.apply_symm_apply]
      exact hc₂))
  obtain ⟨i₁⟩ := hv₁.isInitial_homotopyCategory
  obtain ⟨i₂⟩ := hv₂.isInitial_homotopyCategory
  let isoU := i₁.uniqueUpToIso i₂
  obtain ⟨α, hα⟩ := exists_edge_of_homotopyCategory_hom isoU.hom
  have hαIso : IsIso (homMk α) := hα ▸ inferInstanceAs (IsIso isoU.hom)
  let Φ : simplicialJoin K (Δ[1] : SSet.{u + 1}) ⟶ A :=
    (simplicialUndercategoryHomEquiv p Δ[1] (SSet.yonedaEquiv.symm α.edge)).val
  have hΦ_δ1 : simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ Φ = c₁ := by
    have h1 := simplicialUndercategoryHomEquiv_naturality p (stdSimplex.δ (1 : Fin 2))
      (SSet.yonedaEquiv.symm α.edge)
    rw [α.δ_one_yonedaEquiv_symm] at h1
    have hv1 : (simplicialUndercategoryHomEquiv p Δ[0] (SSet.yonedaEquiv.symm v₁)).val = c₁ := by
      rw [← simplicialUndercategoryVertexEquiv_apply_val p v₁]
      exact congrArg Subtype.val (Equiv.apply_symm_apply (simplicialUndercategoryVertexEquiv p) ⟨c₁, rfl⟩)
    exact h1.symm.trans hv1
  have hΦ_δ0 : simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ Φ = c₂ := by
    have h0 := simplicialUndercategoryHomEquiv_naturality p (stdSimplex.δ (0 : Fin 2))
      (SSet.yonedaEquiv.symm α.edge)
    rw [α.δ_zero_yonedaEquiv_symm] at h0
    have hv2 : (simplicialUndercategoryHomEquiv p Δ[0] (SSet.yonedaEquiv.symm v₂)).val = c₂ := by
      rw [← simplicialUndercategoryVertexEquiv_apply_val p v₂]
      exact congrArg Subtype.val (Equiv.apply_symm_apply (simplicialUndercategoryVertexEquiv p) ⟨c₂, hbase.symm⟩)
    exact h0.symm.trans hv2
  let β : (Δ[1] : SSet.{u + 1}) ⟶ A := simplicialJoinInr K Δ[1] ≫ Φ
  have hβ_eq : β = SSet.yonedaEquiv.symm α.edge ≫ simplicialUndercategoryProjection p :=
    (simplicialUndercategoryProjection_homEquiv p _).symm
  have hβIso : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv β))) := by
    have hmap : (α.map (simplicialUndercategoryProjection p)).edge = SSet.yonedaEquiv β := by
      rw [hβ_eq, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    refine isIso_homMk_of_edge_eq (α.map (simplicialUndercategoryProjection p)) _ hmap ?_
    rw [← SSet.mapHomotopyCategory_map_homMk]
    exact (SSet.mapHomotopyCategory (simplicialUndercategoryProjection p)).map_isIso (homMk α)
  exact ⟨Φ, hΦ_δ1, hΦ_δ0, hβIso⟩

private theorem isIso_homMk_of_edge_eq' {C : SSet.{u}} [C.Quasicategory]
    {x y x' y' : C _⦋0⦌} (e₁ : Edge x y) (e₂ : Edge x' y') (h : e₁.edge = e₂.edge)
    (h₁ : IsIso (homMk e₁)) : IsIso (homMk e₂) := by
  have hx : x = x' := e₁.src_eq.symm.trans ((congrArg (C.δ 1) h).trans e₂.src_eq)
  have hy : y = y' := e₁.tgt_eq.symm.trans ((congrArg (C.δ 0) h).trans e₂.tgt_eq)
  subst hx; subst hy
  exact isIso_homMk_of_edge_eq e₁ e₂ h h₁

/-- Step 2 of `exists_arrowColimitIsoSquare`: extract the square `uncurry β` and its horizontal
isomorphism edges `bb`, `cc` from an equivalence edge `β : Δ[1] ⟶ Fun(Δ[1], C)` whose endpoints
are `v₁`, `v₂`. -/
private theorem exists_square_of_arrowEdge {C : SSet.{u + 1}} [C.Quasicategory]
    {v₁ v₂ : ((ihom (Δ[1] : SSet.{u + 1})).obj C) _⦋0⦌}
    (β : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj C)
    (hβ1 : stdSimplex.δ (1 : Fin 2) ≫ β = SSet.yonedaEquiv.symm v₁)
    (hβ0 : stdSimplex.δ (0 : Fin 2) ≫ β = SSet.yonedaEquiv.symm v₂)
    (hβIso : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv β))))
    {s₁ t₁ s₂' t₂ : C _⦋0⦌} (e₁ : Edge s₁ t₁) (e₂ : Edge s₂' t₂)
    (he₁ : SSet.yonedaEquiv.symm e₁.edge = (functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) C).symm v₁)
    (he₂ : SSet.yonedaEquiv.symm e₂.edge = (functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) C).symm v₂) :
    ∃ (bb : Edge s₁ s₂') (cc : Edge t₁ t₂),
      IsSquareWithSides (uncurry β) e₁ bb cc e₂ ∧
        IsIso (homMk bb) ∧ IsIso (homMk cc) ∧
        cc.edge = SSet.yonedaEquiv (β ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) C) := by
  let s₂ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ C := uncurry β
  have hleft : lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ s₂ =
      SSet.yonedaEquiv.symm e₁.edge := by
    have hcomp : lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ s₂ =
        lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
          ((Δ[1] : SSet.{u + 1}) ◁ stdSimplex.δ (1 : Fin 2)) ≫ uncurry β := by
      rw [← Category.assoc, lift_whiskerLeft, stdSimplex.δ_one_eq_const, SSet.comp_const]
    have hunc := uncurry_functionSpaceVertex' ((functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) C).symm v₁)
    rw [Equiv.apply_symm_apply] at hunc
    rw [hcomp, ← uncurry_natural_left, hβ1, hunc, lift_fst_assoc, Category.id_comp, he₁]
  have hright : lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ s₂ =
      SSet.yonedaEquiv.symm e₂.edge := by
    have hcomp : lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ s₂ =
        lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
          ((Δ[1] : SSet.{u + 1}) ◁ stdSimplex.δ (0 : Fin 2)) ≫ uncurry β := by
      rw [← Category.assoc, lift_whiskerLeft, stdSimplex.δ_zero_eq_const, SSet.comp_const]
    have hunc := uncurry_functionSpaceVertex' ((functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) C).symm v₂)
    rw [Equiv.apply_symm_apply] at hunc
    rw [hcomp, ← uncurry_natural_left, hβ0, hunc, lift_fst_assoc, Category.id_comp, he₂]
  have heval (i : Fin 2) :
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ s₂ =
        β ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm i) C :=
    (comp_evalAtVertex (stdSimplex.obj₀Equiv.symm i) β).symm
  let bbMap : (Δ[1] : SSet.{u + 1}) ⟶ C := β ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C
  let ccMap : (Δ[1] : SSet.{u + 1}) ⟶ C := β ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) C
  have hcorner (i j : Fin 2) :
      stdSimplex.δ j ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 (Δ[1] : SSet.{u + 1})) =
        stdSimplex.δ (1 - i) ≫ lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm (1 - j))) := by
    fin_cases i <;> fin_cases j <;>
      · apply CartesianMonoidalCategory.hom_ext
        · simp [stdSimplex.δ_zero_eq_const, stdSimplex.δ_one_eq_const]
        · simp [stdSimplex.δ_zero_eq_const, stdSimplex.δ_one_eq_const]
  have hbb_src : C.δ (1 : Fin 2) (SSet.yonedaEquiv bbMap) = s₁ := by
    have hc : stdSimplex.δ (1 : Fin 2) ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u + 1})) =
        stdSimplex.δ (1 : Fin 2) ≫ lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) :=
      hcorner 0 1
    rw [← yonedaEquiv_δ_comp, show bbMap = _ from (heval 0).symm, ← Category.assoc,
      hc, Category.assoc, hleft, yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact e₁.src_eq
  have hbb_tgt : C.δ (0 : Fin 2) (SSet.yonedaEquiv bbMap) = s₂' := by
    have hc : stdSimplex.δ (0 : Fin 2) ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u + 1})) =
        stdSimplex.δ (1 : Fin 2) ≫ lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) :=
      hcorner 0 0
    rw [← yonedaEquiv_δ_comp, show bbMap = _ from (heval 0).symm, ← Category.assoc,
      hc, Category.assoc, hright, yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact e₂.src_eq
  have hcc_src : C.δ (1 : Fin 2) (SSet.yonedaEquiv ccMap) = t₁ := by
    have hc : stdSimplex.δ (1 : Fin 2) ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u + 1})) =
        stdSimplex.δ (0 : Fin 2) ≫ lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) :=
      hcorner 1 1
    rw [← yonedaEquiv_δ_comp, show ccMap = _ from (heval 1).symm, ← Category.assoc,
      hc, Category.assoc, hleft, yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact e₁.tgt_eq
  have hcc_tgt : C.δ (0 : Fin 2) (SSet.yonedaEquiv ccMap) = t₂ := by
    have hc : stdSimplex.δ (0 : Fin 2) ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u + 1})) =
        stdSimplex.δ (0 : Fin 2) ≫ lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) :=
      hcorner 1 0
    rw [← yonedaEquiv_δ_comp, show ccMap = _ from (heval 1).symm, ← Category.assoc,
      hc, Category.assoc, hright, yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact e₂.tgt_eq
  let bb : Edge s₁ s₂' := Edge.mk (SSet.yonedaEquiv bbMap) hbb_src hbb_tgt
  let cc : Edge t₁ t₂ := Edge.mk (SSet.yonedaEquiv ccMap) hcc_src hcc_tgt
  let : ((ihom (Δ[1] : SSet.{u + 1})).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hbbIso : IsIso (homMk bb) := by
    let ev0 := evalAtVertex (K := (Δ[1] : SSet.{u + 1})) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) C
    have heq : ((Edge.mk' (SSet.yonedaEquiv β)).map ev0).edge = bb.edge :=
      (SSet.yonedaEquiv_comp β ev0).symm
    have hiso0 : IsIso (homMk ((Edge.mk' (SSet.yonedaEquiv β)).map ev0)) := by
      rw [← SSet.mapHomotopyCategory_map_homMk]
      exact (SSet.mapHomotopyCategory ev0).map_isIso (homMk (Edge.mk' (SSet.yonedaEquiv β)))
    exact isIso_homMk_of_edge_eq' ((Edge.mk' (SSet.yonedaEquiv β)).map ev0) bb heq hiso0
  have hccIso : IsIso (homMk cc) := by
    let ev1 := evalAtVertex (K := (Δ[1] : SSet.{u + 1})) (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) C
    have heq : ((Edge.mk' (SSet.yonedaEquiv β)).map ev1).edge = cc.edge :=
      (SSet.yonedaEquiv_comp β ev1).symm
    have hiso1 : IsIso (homMk ((Edge.mk' (SSet.yonedaEquiv β)).map ev1)) := by
      rw [← SSet.mapHomotopyCategory_map_homMk]
      exact (SSet.mapHomotopyCategory ev1).map_isIso (homMk (Edge.mk' (SSet.yonedaEquiv β)))
    exact isIso_homMk_of_edge_eq' ((Edge.mk' (SSet.yonedaEquiv β)).map ev1) cc heq hiso1
  exact ⟨bb, cc, ⟨hleft.symm, (Equiv.symm_apply_apply _ _).trans (heval 0).symm,
    (Equiv.symm_apply_apply _ _).trans (heval 1).symm, hright.symm⟩, hbbIso, hccIso, rfl⟩

/-- Comparison square between the apices of two colimit cones in `Fun(Δ[1], C)` over the same
base `b : K ⟶ Fun(Δ[1], C)`, together with compatibility with the cone edge from a vertex
`v : K _⦋0⦌` at the target `1 ∈ Δ[1]`. -/
private theorem exists_arrowColimitIsoSquare {K C : SSet.{u + 1}} [C.Quasicategory]
    {c₁ c₂ : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj C}
    (hbase : simplicialRightConeDiagram.app K ≫ c₁ = simplicialRightConeDiagram.app K ≫ c₂)
    (hc₁ : IsColimitDiagram c₁) (hc₂ : IsColimitDiagram c₂) (v : K _⦋0⦌) :
    let e₁ := Edge.mk' (SSet.yonedaEquiv
      ((functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) C).symm (colimitConeApex c₁)))
    let e₂ := Edge.mk' (SSet.yonedaEquiv
      ((functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) C).symm (colimitConeApex c₂)))
    let s₁ := C.δ (1 : Fin 2) e₁.edge
    let t₁ := C.δ (0 : Fin 2) e₁.edge
    let s₂' := C.δ (1 : Fin 2) e₂.edge
    let t₂ := C.δ (0 : Fin 2) e₂.edge
    ∃ (s₂ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ C)
      (bb : Edge s₁ s₂') (cc : Edge t₁ t₂),
      IsSquareWithSides s₂ e₁ bb cc e₂ ∧ IsIso (homMk bb) ∧ IsIso (homMk cc) ∧
        ∀ (w : C _⦋0⦌)
          (hw₁ : ((simplicialRightConeDiagram.app K ≫ c₁ ≫
            evalAtVertex (stdSimplex.obj₀Equiv.symm 1) C).app (op ⦋0⦌) v) = w)
          (hw₂ : ((simplicialRightConeDiagram.app K ≫ c₂ ≫
            evalAtVertex (stdSimplex.obj₀Equiv.symm 1) C).app (op ⦋0⦌) v) = w)
          (ht₁ : colimitConeApex (c₁ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) C) = t₁)
          (ht₂ : colimitConeApex (c₂ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) C) = t₂),
          homMk ((rightConeEdge (c₁ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) C) v).ofEq hw₁ ht₁) ≫
            homMk cc =
            homMk ((rightConeEdge (c₂ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) C) v).ofEq hw₂ ht₂) := by
  intro e₁ e₂ s₁ t₁ s₂' t₂
  obtain ⟨Φ, hΦ_δ1, hΦ_δ0, hβIso⟩ := exists_arrowColimitIsoPrism hbase hc₁ hc₂
  let β : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj C := simplicialJoinInr K Δ[1] ≫ Φ
  have hβ1 : stdSimplex.δ (1 : Fin 2) ≫ β = SSet.yonedaEquiv.symm (colimitConeApex c₁) := by
    dsimp only [β]
    rw [← Category.assoc, ← simplicialJoinInr_naturality (𝟙 K) (stdSimplex.δ (1 : Fin 2)),
      Category.assoc, hΦ_δ1]
    exact (SSet.yonedaEquiv.symm_apply_apply _).symm
  have hβ0 : stdSimplex.δ (0 : Fin 2) ≫ β = SSet.yonedaEquiv.symm (colimitConeApex c₂) := by
    dsimp only [β]
    rw [← Category.assoc, ← simplicialJoinInr_naturality (𝟙 K) (stdSimplex.δ (0 : Fin 2)),
      Category.assoc, hΦ_δ0]
    exact (SSet.yonedaEquiv.symm_apply_apply _).symm
  obtain ⟨bb, cc, hsq, hbbIso, hccIso, hcc_edge⟩ :=
    exists_square_of_arrowEdge β hβ1 hβ0 hβIso e₁ e₂
      (Equiv.symm_apply_apply SSet.yonedaEquiv _) (Equiv.symm_apply_apply SSet.yonedaEquiv _)
  refine ⟨uncurry β, bb, cc, hsq, hbbIso, hccIso, ?_⟩
  intro w hw₁ hw₂ ht₁ ht₂
  let σ : (Δ[2] : SSet.{u + 1}) ⟶ C :=
    (simplicialJoinStdIso 0 1).inv ≫
      simplicialJoinBifunctor.map (SSet.const v ×ₘ 𝟙 (Δ[1] : SSet.{u + 1})) ≫
      Φ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) C
  have hδ2 : C.δ (2 : Fin 3) (SSet.yonedaEquiv σ) =
      ((rightConeEdge (c₁ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) C) v).ofEq hw₁ ht₁).edge := by
    rw [← yonedaEquiv_δ_comp]
    dsimp only [σ, rightConeEdge, Edge.ofEq]
    refine congrArg SSet.yonedaEquiv ?_
    rw [← Category.assoc, δ2_comp_simplicialJoinStdIso_zero_one_inv'.{u + 1},
      Category.assoc, ← Functor.map_comp_assoc]
    have hm : (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
        (SSet.const v ×ₘ 𝟙 (Δ[1] : SSet.{u + 1})) =
        (SSet.const v ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
        (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) := by
      ext <;> simp
    rw [hm, Functor.map_comp_assoc, ← Category.assoc _ Φ, hΦ_δ1]; rfl
  have hδ1 : C.δ (1 : Fin 3) (SSet.yonedaEquiv σ) =
      ((rightConeEdge (c₂ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) C) v).ofEq hw₂ ht₂).edge := by
    rw [← yonedaEquiv_δ_comp]
    dsimp only [σ, rightConeEdge, Edge.ofEq]
    refine congrArg SSet.yonedaEquiv ?_
    rw [← Category.assoc, δ1_comp_simplicialJoinStdIso_zero_one_inv'.{u + 1},
      Category.assoc, ← Functor.map_comp_assoc]
    have hm : (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
        (SSet.const v ×ₘ 𝟙 (Δ[1] : SSet.{u + 1})) =
        (SSet.const v ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
        (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) := by
      ext <;> simp
    rw [hm, Functor.map_comp_assoc, ← Category.assoc _ Φ, hΦ_δ0]; rfl
  have hδ0 : C.δ (0 : Fin 3) (SSet.yonedaEquiv σ) = cc.edge := by
    rw [← yonedaEquiv_δ_comp, hcc_edge]
    dsimp only [σ, β]
    refine congrArg SSet.yonedaEquiv ?_
    rw [← Category.assoc, δ0_comp_simplicialJoinStdIso_zero_one_inv'.{u + 1},
      ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp, Category.assoc]
  exact SSet.HomotopyCategory.homMk_comp_homMk
    { simplex := SSet.yonedaEquiv σ, d₂ := hδ2, d₀ := hδ0, d₁ := hδ1 }

private theorem coherentIso_vertex_eq (j : SSet.coherentIso.{u + 1} _⦋0⦌) :
    j = coherentIso.x₀ ∨ j = coherentIso.x₁ := by
  have hne := coherentIso_x₀_ne_x₁.{u + 1}
  generalize hb0 :
      (coherentIso.homEquivVertices (Δ[0] : SSet.{u + 1}) (SSet.const coherentIso.x₀) (stdSimplex.obj₀Equiv.symm 0)).as.down = b0
  generalize hb1 :
      (coherentIso.homEquivVertices (Δ[0] : SSet.{u + 1}) (SSet.const coherentIso.x₁) (stdSimplex.obj₀Equiv.symm 0)).as.down = b1
  generalize hbj :
      (coherentIso.homEquivVertices (Δ[0] : SSet.{u + 1}) (SSet.const j) (stdSimplex.obj₀Equiv.symm 0)).as.down = bj
  have hExt : ∀ u v : SSet.coherentIso.{u + 1} _⦋0⦌,
      (coherentIso.homEquivVertices (Δ[0] : SSet.{u + 1}) (SSet.const u) (stdSimplex.obj₀Equiv.symm 0)).as.down =
        (coherentIso.homEquivVertices (Δ[0] : SSet.{u + 1}) (SSet.const v) (stdSimplex.obj₀Equiv.symm 0)).as.down →
      u = v := by
    intro u v heq
    apply SSet.yonedaEquiv.symm.injective
    rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero]
    apply (coherentIso.homEquivVertices (Δ[0] : SSet.{u + 1})).injective
    funext a
    have ha : a = stdSimplex.obj₀Equiv.symm 0 :=
      stdSimplex.obj₀Equiv.injective ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
    rw [ha]
    exact Codiscrete.ext (ULift.ext heq)
  have hbn : b0 ≠ b1 := fun h ↦ hne (hExt _ _ (hb0.trans (h.trans hb1.symm)))
  have hcases : bj = b0 ∨ bj = b1 := by
    cases b0 <;> cases b1 <;> cases bj <;> simp_all
  rcases hcases with h | h
  · exact Or.inl (hExt _ _ (hbj.trans (h.trans hb0.symm)))
  · exact Or.inr (hExt _ _ (hbj.trans (h.trans hb1.symm)))

/-- Build a sheaf edge from any arrow diagram `tr : N(Opens X)ᵒᵖ ⊗ Δ[1] ⟶ spaces` whose
source and target are sheaves. -/
private theorem sheafEdge_of_arrowDiagram {X : Type (u + 1)} [TopologicalSpace X]
    {tr : nerve (Opens X)ᵒᵖ ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}}
    {d₀ d₁ : nerve (Opens X)ᵒᵖ ⟶ spaces.{u}}
    (hι₀ : ι₀ ≫ tr = d₀) (hι₁ : ι₁ ≫ tr = d₁)
    (hs₀ : IsSheaf d₀) (hs₁ : IsSheaf d₁) :
    ∃ f' : Edge (sheafOfDiagram d₀ hs₀) (sheafOfDiagram d₁ hs₁),
      sheafTransformation f' = tr := by
  have hrange : Subcomplex.range (curry tr) ≤ sheavesOfSpace X spaces.{u} := by
    refine range_le_fullSubcategory_of_vertices _ _ fun i ↦ ?_
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
    have hdi : (functionSpaceVertexEquiv _ _).symm ((curry tr).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm i)) =
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ tr := by
      have h1 : (curry tr).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) =
          SSet.yonedaEquiv (SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ curry tr) := by
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
      apply (functionSpaceVertexEquiv _ _).injective
      rw [Equiv.apply_symm_apply, h1]
      apply SSet.yonedaEquiv.symm.injective
      rw [Equiv.symm_apply_apply]
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, uncurry_functionSpaceVertex', ← Category.assoc]
      refine congrArg (· ≫ tr) ?_
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, whiskerLeft_fst, lift_fst, Category.comp_id]
      · rw [Category.assoc, whiskerLeft_snd, SSet.comp_const, lift_snd, SSet.comp_const]
    change IsSheaf ((functionSpaceVertexEquiv _ _).symm ((curry tr).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)))
    rw [hdi]
    fin_cases i
    · exact hι₀.symm ▸ hs₀
    · exact hι₁.symm ▸ hs₁
  let f'Map : (Δ[1] : SSet.{u + 1}) ⟶ (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) :=
    Subcomplex.lift (curry tr) hrange
  have hf'Map_ι : f'Map ≫ (sheavesOfSpace X spaces.{u}).ι = curry tr := Subcomplex.lift_ι _ _
  have hf'_src : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}).δ (1 : Fin 2)
      (SSet.yonedaEquiv f'Map) = sheafOfDiagram d₀ hs₀ := by
    apply Subtype.ext
    have h1 : (((sheavesOfSpace X spaces.{u} : SSet.{u + 1}).δ (1 : Fin 2)
        (SSet.yonedaEquiv f'Map)).val) =
        SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f'Map ≫ (sheavesOfSpace X spaces.{u}).ι) := by
      rw [← yonedaEquiv_δ_comp]
      exact (SSet.yonedaEquiv_comp (stdSimplex.δ (1 : Fin 2) ≫ f'Map) (sheavesOfSpace _ _).ι).symm.trans
        (by rw [Category.assoc])
    rw [h1, hf'Map_ι]
    apply (functionSpaceVertexEquiv _ _).symm.injective
    rw [show (functionSpaceVertexEquiv _ _).symm (sheafOfDiagram d₀ hs₀).val = d₀ from
      Equiv.symm_apply_apply _ _]
    apply (functionSpaceVertexEquiv _ _).injective
    rw [Equiv.apply_symm_apply]
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_functionSpaceVertex', ← hι₀, ← Category.assoc]
    refine congrArg (· ≫ tr) ?_
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, whiskerLeft_fst, SSet.ι₀_fst, Category.comp_id]
    · rw [Category.assoc, whiskerLeft_snd, stdSimplex.δ_one_eq_const, SSet.comp_const, SSet.ι₀_snd, SSet.comp_const]
  have hf'_tgt : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}).δ (0 : Fin 2)
      (SSet.yonedaEquiv f'Map) = sheafOfDiagram d₁ hs₁ := by
    apply Subtype.ext
    have h1 : (((sheavesOfSpace X spaces.{u} : SSet.{u + 1}).δ (0 : Fin 2)
        (SSet.yonedaEquiv f'Map)).val) =
        SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ f'Map ≫ (sheavesOfSpace X spaces.{u}).ι) := by
      rw [← yonedaEquiv_δ_comp]
      exact (SSet.yonedaEquiv_comp (stdSimplex.δ (0 : Fin 2) ≫ f'Map) (sheavesOfSpace _ _).ι).symm.trans
        (by rw [Category.assoc])
    rw [h1, hf'Map_ι]
    apply (functionSpaceVertexEquiv _ _).symm.injective
    rw [show (functionSpaceVertexEquiv _ _).symm (sheafOfDiagram d₁ hs₁).val = d₁ from
      Equiv.symm_apply_apply _ _]
    apply (functionSpaceVertexEquiv _ _).injective
    rw [Equiv.apply_symm_apply]
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_functionSpaceVertex', ← hι₁, ← Category.assoc]
    refine congrArg (· ≫ tr) ?_
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, whiskerLeft_fst, SSet.ι₁_fst, Category.comp_id]
    · rw [Category.assoc, whiskerLeft_snd, stdSimplex.δ_zero_eq_const, SSet.comp_const, SSet.ι₁_snd, SSet.comp_const]
  refine ⟨Edge.mk (SSet.yonedaEquiv f'Map) hf'_src hf'_tgt, ?_⟩
  change uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv f'Map) ≫ (sheavesOfSpace X spaces.{u}).ι) = tr
  rw [Equiv.symm_apply_apply, hf'Map_ι, uncurry_curry]

/-- If two sheaf edges have homotopic `sheafTransformation`s, they are homotopic in `Shv(X)`. -/
private theorem areHomotopic_sheafEdges_of_sheafTransformation {X : Type (u + 1)} [TopologicalSpace X]
    {F G F' G' : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (f : Edge F G) (f' : Edge F' G')
    (h : AreHomotopic (sheafTransformation f) (sheafTransformation f')) :
    AreHomotopic (SSet.yonedaEquiv.symm f.edge) (SSet.yonedaEquiv.symm f'.edge) := by
  have hP : AreHomotopic (SSet.yonedaEquiv.symm f.edge ≫ (sheavesOfSpace X spaces.{u}).ι)
      (SSet.yonedaEquiv.symm f'.edge ≫ (sheavesOfSpace X spaces.{u}).ι) := by
    let J := SSet.coherentIso.{u + 1}
    let : J.KanComplex := coherentIso_kanComplex
    obtain ⟨H, h0, h1⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
      coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).1 h
    refine (areHomotopic_iff_exists_contractibleKanCylinder_hom
      coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).2
      ⟨curry ((α_ (nerve (Opens X)ᵒᵖ) Δ[1] J).inv ≫ H), ?_, ?_⟩
    · apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, ← Category.assoc]
      change (_ ≫ _) ≫ H = sheafTransformation f
      rw [← h0]
      refine congrArg (· ≫ H) ?_
      apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩; rfl
    · apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, ← Category.assoc]
      change (_ ≫ _) ≫ H = sheafTransformation f'
      rw [← h1]
      refine congrArg (· ≫ H) ?_
      apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩; rfl
  let : ((ihom (nerve (Opens X)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let J := SSet.coherentIso.{u + 1}
  let : J.KanComplex := coherentIso_kanComplex
  obtain ⟨H, h0, h1⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).1 hP
  have hHr : Subcomplex.range H ≤ sheavesOfSpace X spaces.{u} := by
    refine range_le_fullSubcategory_of_vertices _ _ fun p ↦ ?_
    obtain ⟨i, j⟩ := p
    rcases coherentIso_vertex_eq j with rfl | rfl
    · have heq := ConcreteCategory.congr_hom (NatTrans.congr_app h0 (op ⦋0⦌)) i
      have hpt : H.app (op ⦋0⦌) (i, coherentIso.x₀) =
          (SSet.yonedaEquiv.symm f.edge ≫ (sheavesOfSpace _ _).ι).app (op ⦋0⦌) i := by
        refine Eq.trans ?_ heq
        change H.app (op ⦋0⦌) (i, coherentIso.x₀) =
          H.app (op ⦋0⦌) (i, J.map (⦋0⦌.const ⦋0⦌ 0).op coherentIso.x₀)
        rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]; rfl
      rw [hpt]
      exact (mem_fullSubcategory_obj_zero _ _).1 ((SSet.yonedaEquiv.symm f.edge).app (op ⦋0⦌) i).property
    · have heq := ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋0⦌)) i
      have hpt : H.app (op ⦋0⦌) (i, coherentIso.x₁) =
          (SSet.yonedaEquiv.symm f'.edge ≫ (sheavesOfSpace _ _).ι).app (op ⦋0⦌) i := by
        refine Eq.trans ?_ heq
        change H.app (op ⦋0⦌) (i, coherentIso.x₁) =
          H.app (op ⦋0⦌) (i, J.map (⦋0⦌.const ⦋0⦌ 0).op coherentIso.x₁)
        rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]; rfl
      rw [hpt]
      exact (mem_fullSubcategory_obj_zero _ _).1 ((SSet.yonedaEquiv.symm f'.edge).app (op ⦋0⦌) i).property
  refine (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).2
    ⟨Subcomplex.lift H hHr, ?_, ?_⟩
  · apply (cancel_mono (sheavesOfSpace X spaces.{u}).ι).1
    rw [Category.assoc, Subcomplex.lift_ι]; exact h0
  · apply (cancel_mono (sheavesOfSpace X spaces.{u}).ι).1
    rw [Category.assoc, Subcomplex.lift_ι]; exact h1

/-- Any morphism `f : F ⟶ G` of sheaves on `ULift X` is homotopic in `Shv(ULift X)` to a morphism
coming from a strict Kan arrow diagram `K : (Opens X)ᵒᵖ × ULift (Fin 2) ⥤ SSet`. -/
private theorem exists_strictSheafEdge_areHomotopic {X : Type u} [TopologicalSpace X]
    {F G : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (f : Edge F G) :
    ∃ (K : (Opens X)ᵒᵖ × ULift.{u} (Fin 2) ⥤ SSet.{u})
      (hK : ∀ p, (K.obj p).KanComplex)
      (hsF₀ : IsSheaf (strictPresheafDiagramOfSpace (prodIntervalIncl _ 0 ⋙ K) fun _ ↦ hK _))
      (hsG₀ : IsSheaf (strictPresheafDiagramOfSpace (prodIntervalIncl _ 1 ⋙ K) fun _ ↦ hK _))
      (f' : Edge (sheafOfDiagram _ hsF₀) (sheafOfDiagram _ hsG₀)),
      sheafTransformation f' =
        (nerveOpLiftIso (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr).hom ▷ Δ[1] ≫
          strictKanArrowDiagram K hK ∧
      AreHomotopic (sheafTransformation f)
        ((nerveOpLiftIso (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr).hom ▷ Δ[1] ≫
          strictKanArrowDiagram K hK) ∧
      AreHomotopic (SSet.yonedaEquiv.symm f.edge) (SSet.yonedaEquiv.symm f'.edge) := by
  let φ := (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr
  let eO := nerveOpLiftIso φ
  obtain ⟨K, hK, hKhom⟩ := exists_strictKanArrowDiagram_areHomotopic (eO.inv ▷ _ ≫ sheafTransformation f)
  let tr : nerve (Opens (ULift.{u + 1} X))ᵒᵖ ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
    eO.hom ▷ Δ[1] ≫ strictKanArrowDiagram K hK
  have htr_hom : AreHomotopic (sheafTransformation f) tr := by
    have h' := hKhom.comp_left (eO.hom ▷ (Δ[1] : SSet.{u + 1}))
    rwa [← Category.assoc, ← comp_whiskerRight, eO.hom_inv_id, id_whiskerRight, Category.id_comp] at h'
  let F₀ : (Opens X)ᵒᵖ ⥤ SSet.{u} := prodIntervalIncl _ 0 ⋙ K
  let G₀ : (Opens X)ᵒᵖ ⥤ SSet.{u} := prodIntervalIncl _ 1 ⋙ K
  have hF₀ : ∀ V, (F₀.obj V).KanComplex := fun _ ↦ hK _
  have hG₀ : ∀ V, (G₀.obj V).KanComplex := fun _ ↦ hK _
  have hι₀ : ι₀ ≫ tr = strictPresheafDiagramOfSpace F₀ hF₀ := by
    dsimp only [tr]; rw [SSet.ι₀_comp_assoc, ι₀_strictKanArrowDiagram]; rfl
  have hι₁ : ι₁ ≫ tr = strictPresheafDiagramOfSpace G₀ hG₀ := by
    dsimp only [tr]; rw [SSet.ι₁_comp_assoc, ι₁_strictKanArrowDiagram]; rfl
  have hsF₀ : IsSheaf (strictPresheafDiagramOfSpace F₀ hF₀) :=
    (isSheaf_iff_of_areHomotopic (by rw [← ι₀_sheafTransformation f, ← hι₀]; exact htr_hom.comp_left ι₀)).1
      (isSheaf_sheafDiagram F)
  have hsG₀ : IsSheaf (strictPresheafDiagramOfSpace G₀ hG₀) :=
    (isSheaf_iff_of_areHomotopic (by rw [← ι₁_sheafTransformation f, ← hι₁]; exact htr_hom.comp_left ι₁)).1
      (isSheaf_sheafDiagram G)
  obtain ⟨f', hf'_tr⟩ := sheafEdge_of_arrowDiagram hι₀ hι₁ hsF₀ hsG₀
  have hf'_hom : AreHomotopic (SSet.yonedaEquiv.symm f.edge) (SSet.yonedaEquiv.symm f'.edge) :=
    areHomotopic_sheafEdges_of_sheafTransformation f f' (hf'_tr.symm ▸ htr_hom)
  exact ⟨K, hK, hsF₀, hsG₀, f', hf'_tr, htr_hom, hf'_hom⟩

set_option backward.isDefEq.respectTransparency false in
private theorem liftedOrdinaryRightConeIso_inv_edge (C₀ : Type u) [SmallCategory C₀] (a₀ : C₀) :
    (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map
        ((SSet.const (ULift.up (nerveVertex a₀)) :
            (Δ[0] : SSet.{u + 1}) ⟶ SSet.uliftFunctor.{u + 1, u}.obj (nerve C₀)) ×ₘ
          𝟙 (Δ[0] : SSet.{u + 1})) ≫
      (liftedOrdinaryRightConeIso C₀).inv =
      (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫
        SSet.uliftFunctor.{u + 1, u}.map (SSet.yonedaEquiv.symm
          (ComposableArrows.mk₁ (show (OrdinaryRightCone.incl C₀).obj a₀ ⟶ OrdinaryRightCone.apex C₀ from PUnit.unit))) := by
  let L0 := SSet.uliftFunctor.{u + 1, u}.obj (nerve C₀)
  let v₀ : L0 _⦋0⦌ := ULift.up (nerveVertex a₀)
  apply SSet.yonedaEquiv.injective
  apply ULift.ext
  have h₀ : ((SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (SSet.const v₀ ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
      (liftedOrdinaryRightConeIso C₀).inv)).down).obj 0 = (OrdinaryRightCone.incl C₀).obj a₀ := by
    have hsrc : stdSimplex.δ (1 : Fin 2) ≫
        (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (SSet.const v₀ ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) =
        SSet.const v₀ ≫ simplicialRightConeDiagram.app L0 := by
      have h1 : stdSimplex.δ (1 : Fin 2) ≫
          (simplicialJoinStdIso.{u + 1} 0 0).inv =
          simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] := by
        rw [← simplicialJoinStdIso_zero_zero_inl, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [← Category.assoc, h1, simplicialJoinInl_naturality]; rfl
    have hL0 : stdSimplex.δ (1 : Fin 2) ≫
        (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (SSet.const v₀ ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
        (liftedOrdinaryRightConeIso C₀).inv =
        (SSet.const (ULift.up (nerveVertex ((OrdinaryRightCone.incl C₀).obj a₀))) :
          (Δ[0] : SSet.{u + 1}) ⟶ SSet.uliftFunctor.{u + 1, u}.obj (nerve (OrdinaryRightCone C₀))) := by
      rw [← Category.assoc _ _ (liftedOrdinaryRightConeIso C₀).inv, ← Category.assoc, hsrc, Category.assoc]
      have hbaseR : simplicialRightConeDiagram.app L0 ≫
          (liftedOrdinaryRightConeIso C₀).inv =
          SSet.uliftFunctor.{u + 1, u}.map (nerveMap (OrdinaryRightCone.incl C₀)) := by
        apply (Iso.comp_inv_eq _).2
        exact (liftedOrdinaryRightConeIso_base C₀).symm
      rw [hbaseR, SSet.const_comp]; rfl
    have h0' := congrArg (fun m : (Δ[0] : SSet.{u + 1}) ⟶
        SSet.uliftFunctor.{u + 1, u}.obj (nerve (OrdinaryRightCone C₀)) ↦
        (SSet.yonedaEquiv m).down.obj 0) hL0
    rw [yonedaEquiv_δ_comp] at h0'
    exact h0'
  have h₁ : ((SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (SSet.const v₀ ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
      (liftedOrdinaryRightConeIso C₀).inv)).down).obj 1 = OrdinaryRightCone.apex C₀ := by
    have h0 : stdSimplex.δ (0 : Fin 2) ≫
        (simplicialJoinStdIso.{u + 1} 0 0).inv =
        simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] := by
      rw [← simplicialJoinStdIso_zero_zero_inr, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hL1 : stdSimplex.δ (0 : Fin 2) ≫
        (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (SSet.const v₀ ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
        (liftedOrdinaryRightConeIso C₀).inv =
        simplicialRightConePoint.app L0 ≫ (liftedOrdinaryRightConeIso C₀).inv := by
      rw [← Category.assoc, ← Category.assoc, h0, simplicialJoinInr_naturality, Category.id_comp]
      rfl
    have h1' := congrArg (fun m : (Δ[0] : SSet.{u + 1}) ⟶
        SSet.uliftFunctor.{u + 1, u}.obj (nerve (OrdinaryRightCone C₀)) ↦
        (SSet.yonedaEquiv m).down.obj 0) hL1
    rw [yonedaEquiv_δ_comp] at h1'
    refine h1'.trans ?_
    change ((liftedOrdinaryRightConeIso C₀).inv.app (op ⦋0⦌) (simplicialRightConeVertex L0)).down.obj 0 = _
    rw [liftedOrdinaryRightConeIso_inv_apex C₀]; rfl
  refine ComposableArrows.ext₁ h₀ h₁ ?_
  have hSub : ∀ (u v : OrdinaryRightCone C₀), v = OrdinaryRightCone.apex C₀ → ∀ (f g : u ⟶ v), f = g := by
    rintro u _ rfl f g
    cases u with
    | left _ => exact Subsingleton.elim f g
    | right a =>
      rcases a with ⟨⟨⟩⟩
      rcases f with ⟨⟨⟨_⟩⟩⟩
      rcases g with ⟨⟨⟨_⟩⟩⟩
      rfl
  exact hSub _ _ h₁ _ _

private theorem mapπ₀_sheafSectionsRestriction_refl' {X : Type (u + 1)} [TopologicalSpace X]
    (G : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) (U : Opens X)
    (c : π₀ (sheafSections G U)) : mapπ₀ (sheafSectionsRestriction G (le_refl U)) c = c := by
  have h : sheafRestriction G (le_refl U) = Edge.id _ := by
    apply Edge.ext
    change (sheafDiagram G).app _ (nerve.edgeMk (homOfLE (le_refl U)).op).edge =
      spaces.{u}.σ 0 ((sheafDiagram G).app _ (posetOpVertex U))
    rw [← SSet.σ_naturality_apply]
    congr 1
    exact (nerve.edgeMk_edge _).trans ((congrArg ComposableArrows.mk₁ (Subsingleton.elim _ _)).trans
      (nerve.σ₀_mk₀_eq (op U)).symm)
  change mapπ₀ (spacesHom (sheafRestriction G (le_refl U))).hom c = c
  rw [h, spacesHom_id]
  obtain ⟨z, rfl⟩ := π₀.mk_surjective c
  rfl

/-- Helper for `isStalkEquivalence_of_isNConnective_top`: finish the `π₀` check on a stalk fibre
once the homotopy-category square commutativity and explicit `colimit.ι` identification are known. -/
private theorem stalk_pi0_finish {X : Type u} [TopologicalSpace X]
    {G₀ : (Opens X)ᵒᵖ ⥤ SSet.{u}} {hG₀ : ∀ V, (G₀.obj V).KanComplex}
    {hsG₀ : IsSheaf (strictPresheafDiagramOfSpace G₀ hG₀)}
    {x : ULift.{u + 1} X} {U : Opens (ULift.{u + 1} X)} (hxU : x ∈ U)
    {U₀_op : {V : Opens X // x.down ∈ V}ᵒᵖ}
    (hφU : (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr U = U₀_op.unop.1)
    {GInfKan : KanCat.{u}}
    (hGInf : GInfKan.obj = colimit (openNhdsInclusion x.down ⋙ G₀))
    {y : (colimit (openNhdsInclusion x.down ⋙ G₀)) _⦋0⦌}
    {s₀ : (G₀.obj (op U₀_op.unop.1)) _⦋0⦌}
    (hs₀ : (colimit.ι (openNhdsInclusion x.down ⋙ G₀) U₀_op).app (op ⦋0⦌) s₀ = y)
    {t : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (ht : IsFinal _ t)
    {t_x : spaces.{u} _⦋0⦌} (ht_x_fin : IsFinal spaces.{u} t_x)
    {h : Edge t ((infSheaves U spaces.{u}).app (op ⦋0⦌) (sheafOfDiagram _ hsG₀))}
    {hG'U : sheafValue (sheafOfDiagram _ hsG₀) U =
      spaces.ofKan ((strictKanDiagram G₀ hG₀).obj (op ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr U)))}
    (hh : ∀ V m, mapπ₀ (spacesHom (sheafValueMap h V)).hom m =
      mapπ₀ (sheafSectionsRestriction (sheafOfDiagram _ hsG₀) (inf_le_right : V ⊓ U ≤ U))
        (π₀.mk ((eqToIso (congrArg (fun v ↦ (spaces.vertexEquiv v).obj) hG'U)).inv.app (op ⦋0⦌)
          ((G₀.map (eqToHom (congrArg op hφU.symm))).app (op ⦋0⦌) s₀))))
    {ac' : Edge t_x (spaces.ofKan GInfKan)}
    {eTopBot : Edge (sheafValue t U) t_x}
    {eColimU : Edge (sheafValue ((infSheaves U spaces.{u}).app (op ⦋0⦌) (sheafOfDiagram _ hsG₀)) U)
      (spaces.ofKan GInfKan)}
    (hEqHo : homMk eTopBot ≫ homMk ac' = homMk (sheafValueMap h U) ≫ homMk eColimU)
    (heColimU_edge : eColimU.edge =
      (spacesEdgeOfHom (X := (strictKanDiagram G₀ hG₀).obj
          (op ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr U))) (Y := GInfKan)
        (ObjectProperty.homMk (colimit.ι (openNhdsInclusion x.down ⋙ G₀)
          (op ⟨(Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr U, hxU⟩) ≫
          eqToHom hGInf.symm))).edge)
    (m : π₀ (spaces.vertexEquiv t_x).obj) :
    mapπ₀ (spacesHom ac').hom m =
      π₀.mk ((eqToHom hGInf.symm).app (op ⦋0⦌) y) := by
  let φ := (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr
  let G' := sheafOfDiagram _ hsG₀
  let s : (sheafSections G' U) _⦋0⦌ :=
    (eqToIso (congrArg (fun v ↦ (spaces.vertexEquiv v).obj) hG'U)).inv.app (op ⦋0⦌)
      ((G₀.map (eqToHom (congrArg op hφU.symm))).app (op ⦋0⦌) s₀)
  have hG'U_inf : sheafValue ((infSheaves U spaces.{u}).app (op ⦋0⦌) G') U =
      spaces.ofKan ((strictKanDiagram G₀ hG₀).obj (op (φ U))) := by
    rw [sheafValue_infSheaves, inf_idem]
    exact hG'U
  have htU_fin : IsFinal spaces.{u} (sheafValue t U) := by
    have h0 := (isFinal_sheavesOfSpace_iff ⟨_, isFinal_onePointSpace⟩ t).1 ht U
    rwa [sheafEvaluation_app_vertex] at h0
  have hSub_tx : Subsingleton (π₀ (spaces.vertexEquiv t_x).obj) :=
    subsingleton_π₀_of_isFinal_spaces ht_x_fin
  obtain ⟨m₀⟩ : Nonempty (π₀ (spaces.vertexEquiv (sheafValue t U)).obj) := by
    obtain ⟨e, he1, he0⟩ := htU_fin.exists_hom (spaces.ofKan onePointSpace)
    let e' : Edge (spaces.ofKan onePointSpace) (sheafValue t U) := Edge.mk e he1 he0
    exact ⟨π₀.mk ((spacesHom e').hom.app (op ⦋0⦌) PUnit.unit)⟩
  have hm_eq : m = mapπ₀ (spacesHom eTopBot).hom m₀ := Subsingleton.elim _ _
  rw [hm_eq]
  have hcomp_π₀ : mapπ₀ (spacesHom ac').hom (mapπ₀ (spacesHom eTopBot).hom m₀) =
      mapπ₀ (spacesHom eColimU).hom (mapπ₀ (spacesHom (sheafValueMap h U)).hom m₀) := by
    have key {a b c : spaces.{u} _⦋0⦌} (e₁ : Edge a b) (e₂ : Edge b c) (z : (spaces.vertexEquiv a).obj.π₀) :
        spacesπ₀.map (homMk e₁ ≫ homMk e₂) z =
          mapπ₀ (spacesHom e₂).hom (mapπ₀ (spacesHom e₁).hom z) :=
      (ConcreteCategory.congr_hom (spacesπ₀.map_comp (homMk e₁) (homMk e₂)) z).trans
        ((spacesπ₀_map_homMk e₂ _).trans (congrArg _ (spacesπ₀_map_homMk e₁ z)))
    exact (key eTopBot ac' m₀).symm.trans
      ((ConcreteCategory.congr_hom (congrArg spacesπ₀.map hEqHo) m₀).trans
        (key (sheafValueMap h U) eColimU m₀))
  rw [hcomp_π₀]
  have hhU := hh U m₀
  have hInfUU : U ⊓ U = U := inf_idem U
  have hs_rest : mapπ₀ (sheafSectionsRestriction G' (inf_le_right : U ⊓ U ≤ U)) (π₀.mk s) =
      (congrArg (fun W ↦ π₀ (sheafSections G' W)) hInfUU.symm).mp (π₀.mk s) := by
    have hle : (inf_le_right : U ⊓ U ≤ U) = le_of_eq hInfUU := Subsingleton.elim _ _
    have hgen : ∀ (W : Opens (ULift.{u + 1} X)) (hW : W = U),
        mapπ₀ (sheafSectionsRestriction G' (le_of_eq hW)) (π₀.mk s) =
          (congrArg (fun W' ↦ π₀ (sheafSections G' W')) hW.symm).mp (π₀.mk s) := by
      rintro W rfl
      exact mapπ₀_sheafSectionsRestriction_refl' G' W (π₀.mk s)
    rw [hle]
    exact hgen (U ⊓ U) hInfUU
  rw [hhU, hs_rest]
  have heColim_eval : ∀ (v : spaces.{u} _⦋0⦌) (hv : v = spaces.ofKan ((strictKanDiagram G₀ hG₀).obj (op (φ U))))
      (e : Edge v (spaces.ofKan GInfKan))
      (he : e.edge = (spacesEdgeOfHom (X := (strictKanDiagram G₀ hG₀).obj (op (φ U))) (Y := GInfKan)
        (ObjectProperty.homMk (colimit.ι (openNhdsInclusion x.down ⋙ G₀) (op ⟨φ U, hxU⟩) ≫
          eqToHom hGInf.symm))).edge)
      (z : (spaces.vertexEquiv v).obj _⦋0⦌),
      mapπ₀ (spacesHom e).hom (π₀.mk z) =
        π₀.mk ((colimit.ι (openNhdsInclusion x.down ⋙ G₀) (op ⟨φ U, hxU⟩) ≫ eqToHom hGInf.symm).app (op ⦋0⦌)
          ((eqToIso (congrArg (fun w ↦ (spaces.vertexEquiv w).obj) hv)).hom.app (op ⦋0⦌) z)) := by
    rintro _ rfl e he z
    obtain rfl := Edge.ext he
    rw [spacesHom_spacesEdgeOfHom]
    rfl
  have hcast_mk : ∀ (W : Opens (ULift.{u + 1} X)) (hW : W = U),
      (congrArg (fun W' ↦ π₀ (sheafSections G' W')) hW.symm).mp (π₀.mk s) =
        π₀.mk ((eqToIso (congrArg (fun W' ↦ sheafSections G' W') hW.symm)).hom.app (op ⦋0⦌) s) := by
    rintro W rfl; rfl
  rw [hcast_mk (U ⊓ U) hInfUU]
  have hstep := heColim_eval (sheafValue ((infSheaves U spaces.{u}).app (op ⦋0⦌) G') U) hG'U_inf
    eColimU heColimU_edge
    ((eqToIso (congrArg (fun W' ↦ sheafSections G' W') hInfUU.symm)).hom.app (op ⦋0⦌) s)
  refine hstep.trans (congrArg π₀.mk ?_)
  have hEqIso : (eqToIso (congrArg (fun W' ↦ sheafSections G' W') hInfUU.symm)).hom ≫
      (eqToIso (congrArg (fun w ↦ (spaces.vertexEquiv w).obj) hG'U_inf)).hom =
      (eqToIso (congrArg (fun w ↦ (spaces.vertexEquiv w).obj) hG'U)).hom :=
    eqToHom_trans (congrArg (fun W' ↦ sheafSections G' W') hInfUU.symm)
      (congrArg (fun w ↦ (spaces.vertexEquiv w).obj) hG'U_inf)
  have hcomp_s : ((eqToIso (congrArg (fun w ↦ (spaces.vertexEquiv w).obj) hG'U_inf)).hom.app (op ⦋0⦌)
      ((eqToIso (congrArg (fun W' ↦ sheafSections G' W') hInfUU.symm)).hom.app (op ⦋0⦌) s)) =
      (G₀.map (eqToHom (congrArg op hφU.symm))).app (op ⦋0⦌) s₀ := by
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hEqIso (op ⦋0⦌)) s
    change ((eqToIso (congrArg (fun W' ↦ sheafSections G' W') hInfUU.symm)).hom ≫
      (eqToIso (congrArg (fun w ↦ (spaces.vertexEquiv w).obj) hG'U_inf)).hom).app (op ⦋0⦌) s = _
    rw [h1]
    dsimp only [s]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (Iso.inv_hom_id (eqToIso (congrArg (fun v ↦ (spaces.vertexEquiv v).obj) hG'U))) (op ⦋0⦌)) _
  rw [hcomp_s]
  have hU0eq : (op (⟨φ U, hxU⟩ : {V : Opens X // x.down ∈ V})) = U₀_op :=
    Opposite.unop_injective (Subtype.ext hφU)
  have hnat_colim : ∀ (V₁ V₂ : {V : Opens X // x.down ∈ V}ᵒᵖ) (hV : V₁ = V₂) (a : (G₀.obj (op V₁.unop.1)) _⦋0⦌),
      (colimit.ι (openNhdsInclusion x.down ⋙ G₀) V₂).app (op ⦋0⦌)
        ((G₀.map (eqToHom (C := (Opens X)ᵒᵖ) (congrArg (fun W : {V : Opens X // x.down ∈ V}ᵒᵖ ↦ (op W.unop.1 : (Opens X)ᵒᵖ)) hV))).app (op ⦋0⦌) a) =
        (colimit.ι (openNhdsInclusion x.down ⋙ G₀) V₁).app (op ⦋0⦌) a := by
    rintro V₁ _ rfl a; simp
  change ((eqToHom hGInf.symm : colimit (openNhdsInclusion x.down ⋙ G₀) ⟶ GInfKan.obj)).app (op ⦋0⦌)
    ((colimit.ι (openNhdsInclusion x.down ⋙ G₀) (op ⟨φ U, hxU⟩)).app (op ⦋0⦌) _) = _
  rw [hnat_colim U₀_op (op ⟨φ U, hxU⟩) hU0eq.symm s₀, hs₀]

private theorem uncurry_curry_pre_pre {A B C E : SSet.{u}}
    (f : A ⟶ B) (g : B ⟶ (ihom C).obj E) :
    uncurry (curry ((β_ ((ihom C).obj E) C).hom ≫ (ihom.ev C).app E) ≫
        (MonoidalClosed.pre g).app E ≫ (MonoidalClosed.pre f).app E) =
      ((f ≫ g) ▷ C) ≫ (β_ ((ihom C).obj E) C).hom ≫ (ihom.ev C).app E := by
  rw [← Category.assoc, uncurry_pre_app, uncurry_pre_app, uncurry_curry, ← Category.assoc,
    ← comp_whiskerRight]

private theorem isColimitDiagram_arrowCone_reindex {K L : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K] {i : K ⟶ L} (hi : IsCofinal i)
    (Q : simplicialRightCone L ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u})
    (h0 : IsColimitDiagram (ι₀ ≫ Q)) (h1 : IsColimitDiagram (ι₁ ≫ Q)) :
    IsColimitDiagram (curry ((β_ (Δ[1] : SSet.{u + 1}) (simplicialRightCone K)).hom ≫
      (simplicialRightConeFunctor.map i ▷ (Δ[1] : SSet.{u + 1})) ≫ Q)) := by
  refine (isColimitDiagram_functorSpaces_iff _).2 fun v ↦ ?_
  obtain ⟨v, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  fin_cases v
  · have hev : curry ((β_ (Δ[1] : SSet.{u + 1}) (simplicialRightCone K)).hom ≫
        (simplicialRightConeFunctor.map i ▷ (Δ[1] : SSet.{u + 1})) ≫ Q) ≫
        evalAtVertex (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) spaces.{u} =
        simplicialRightConeFunctor.map i ≫ (ι₀ ≫ Q) := by
      rw [comp_evalAtVertex, uncurry_curry, ← Category.assoc, lift_braiding_hom]
      exact SSet.ι₀_comp_assoc (simplicialRightConeFunctor.map i) Q
    exact (congrArg IsColimitDiagram hev).mpr ((hi.isColimitDiagram_reindex_iff (ι₀ ≫ Q)).2 h0)
  · have hev : curry ((β_ (Δ[1] : SSet.{u + 1}) (simplicialRightCone K)).hom ≫
        (simplicialRightConeFunctor.map i ▷ (Δ[1] : SSet.{u + 1})) ≫ Q) ≫
        evalAtVertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) spaces.{u} =
        simplicialRightConeFunctor.map i ≫ (ι₁ ≫ Q) := by
      rw [comp_evalAtVertex, uncurry_curry, ← Category.assoc, lift_braiding_hom]
      exact SSet.ι₁_comp_assoc (simplicialRightConeFunctor.map i) Q
    exact (congrArg IsColimitDiagram hev).mpr ((hi.isColimitDiagram_reindex_iff (ι₁ ≫ Q)).2 h1)

section StalkHelpers

set_option backward.isDefEq.respectTransparency false

private theorem colimitConeApex_pre {K A B : SSet.{u + 1}}
    (q : simplicialRightCone K ⟶ (ihom B).obj spaces.{u}) (m : A ⟶ B) :
    (functionSpaceVertexEquiv A spaces.{u}).symm
        (colimitConeApex (q ≫ (MonoidalClosed.pre m).app spaces.{u})) =
      m ≫ (functionSpaceVertexEquiv B spaces.{u}).symm (colimitConeApex q) := by
  apply (functionSpaceVertexEquiv _ _).injective
  rw [Equiv.apply_symm_apply]
  apply SSet.yonedaEquiv.symm.injective
  apply uncurry_injective
  rw [uncurry_functionSpaceVertex', colimitConeApex, Equiv.symm_apply_apply,
    ← Category.assoc, uncurry_pre_app]
  have hqpt := uncurry_functionSpaceVertex' ((functionSpaceVertexEquiv B spaces.{u}).symm (colimitConeApex q))
  rw [Equiv.apply_symm_apply, colimitConeApex, Equiv.symm_apply_apply] at hqpt
  rw [hqpt, whiskerRight_fst_assoc]

private theorem colimitConeApex_arrowCone_reindex {K L : SSet.{u + 1}} (i : K ⟶ L)
    (Q : simplicialRightCone L ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}) :
    (functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) spaces.{u}).symm
        (colimitConeApex (curry ((β_ (Δ[1] : SSet.{u + 1}) (simplicialRightCone K)).hom ≫
          (simplicialRightConeFunctor.map i ▷ (Δ[1] : SSet.{u + 1})) ≫ Q))) =
      transformationEdge Q (simplicialRightConeVertex L) := by
  apply (functionSpaceVertexEquiv _ _).injective
  rw [Equiv.apply_symm_apply]
  apply SSet.yonedaEquiv.symm.injective
  apply uncurry_injective
  rw [uncurry_functionSpaceVertex', colimitConeApex, Equiv.symm_apply_apply,
    uncurry_natural_left, uncurry_curry, ← Category.assoc, ← Category.assoc]
  have hpt : (Δ[1] ◁ simplicialRightConePoint.app K) ≫
      (β_ (Δ[1] : SSet.{u + 1}) (simplicialRightCone K)).hom ≫
      (simplicialRightConeFunctor.map i ▷ Δ[1]) =
      fst (Δ[1] : SSet.{u + 1}) Δ[0] ≫
        lift (SSet.const (simplicialRightConeVertex L)) (𝟙 (Δ[1] : SSet.{u + 1})) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, whiskerRight_fst, braiding_hom_fst_assoc, whiskerLeft_snd_assoc,
        Category.assoc, lift_fst]
      have h1 : simplicialRightConePoint.app K ≫ simplicialRightConeFunctor.map i =
          SSet.const (simplicialRightConeVertex L) := by
        rw [← simplicialRightConePoint.naturality]
        change 𝟙 (Δ[0] : SSet.{u + 1}) ≫ simplicialRightConePoint.app L = _
        rw [Category.id_comp]
        exact SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm
      rw [h1, SSet.comp_const, SSet.comp_const]
    · rw [Category.assoc, Category.assoc, whiskerRight_snd, braiding_hom_snd, whiskerLeft_fst,
        Category.assoc, lift_snd, Category.comp_id]
      rfl
  rw [Category.assoc (Δ[1] ◁ _)]
  exact (congrArg (· ≫ Q) hpt).trans (Category.assoc _ _ Q)

private theorem pre_comp_evalAtVertex {A B : SSet.{u + 1}} (m : A ⟶ B) (a : A _⦋0⦌) :
    (MonoidalClosed.pre m).app spaces.{u} ≫ evalAtVertex a spaces.{u} =
      evalAtVertex (m.app (op ⦋0⦌) a) spaces.{u} := by
  rw [comp_evalAtVertex a ((MonoidalClosed.pre m).app spaces.{u}),
    ← Category.id_comp ((MonoidalClosed.pre m).app spaces.{u}), uncurry_pre_app,
    uncurry_id_eq_ev, ← Category.assoc, lift_whiskerRight, SSet.const_comp,
    ← uncurry_id_eq_ev, ← comp_evalAtVertex (m.app (op ⦋0⦌) a) (𝟙 _), Category.id_comp]

private theorem stalk_right_cone_base_eq {X : Type u} [TopologicalSpace X]
    (x : ULift.{u + 1} X) (U : Opens (ULift.{u + 1} X))
    {F' G' : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (f' : Edge F' G')
    (sq_shv : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}))
    (tr : nerve (Opens (ULift.{u + 1} X))ᵒᵖ ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u})
    (hf'_tr : sheafTransformation f' = tr)
    (Q₀ : simplicialRightCone (nerve {V : Opens (ULift.{u + 1} X) // x ∈ V}ᵒᵖ) ⊗
      (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u})
    (hQ₀_base : simplicialRightConeDiagram.app _ ▷ Δ[1] ≫ Q₀ = openNhdsNerve x ▷ Δ[1] ≫ tr)
    (hR : lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ sq_shv =
      SSet.yonedaEquiv.symm (f'.map (infSheaves U spaces.{u})).edge) :
    let K_U := nerve {V : Opens (ULift.{u + 1} X) // x ∈ V ∧ V ≤ U}ᵒᵖ
    haveI : FunctorToTypes.Small.{u} K_U := small_nhdsSub x U
    let inclU : K_U ⟶ nerve (Opens (ULift.{u + 1} X))ᵒᵖ := nhdsSubToNhdsNerve x U ≫ openNhdsNerve x
    let dSq : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (ihom K_U).obj spaces.{u} :=
      sq_shv ≫ (sheavesOfSpace (ULift.{u + 1} X) spaces.{u}).ι ≫ (MonoidalClosed.pre inclU).app spaces.{u}
    let iRight : (Δ[1] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] :=
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1))
    let c₁ : simplicialRightCone K_U ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u} :=
      spaceColimitCone K_U ≫ (MonoidalClosed.pre dSq).app spaces.{u} ≫
        (MonoidalClosed.pre iRight).app spaces.{u}
    let c₂ : simplicialRightCone K_U ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u} :=
      curry ((β_ (Δ[1] : SSet.{u + 1}) (simplicialRightCone K_U)).hom ≫
        (simplicialRightConeFunctor.map (nhdsSubToNhdsNerve x U) ▷ Δ[1]) ≫ Q₀)
    simplicialRightConeDiagram.app K_U ≫ c₁ = simplicialRightConeDiagram.app K_U ≫ c₂ := by
  intro K_U inclU dSq iRight c₁ c₂
  apply uncurry_injective
  have hL : uncurry (simplicialRightConeDiagram.app K_U ≫ c₁) =
      (β_ (Δ[1] : SSet.{u + 1}) K_U).hom ≫ (inclU ▷ (Δ[1] : SSet.{u + 1})) ≫ tr := by
    have hc1_base : simplicialRightConeDiagram.app K_U ≫ c₁ =
        curry ((β_ ((ihom K_U).obj spaces.{u}) K_U).hom ≫ (ihom.ev K_U).app spaces.{u}) ≫
          (MonoidalClosed.pre dSq).app spaces.{u} ≫ (MonoidalClosed.pre iRight).app spaces.{u} := by
      dsimp only [c₁]
      rw [← Category.assoc, spaceColimitCone_base]
    rw [hc1_base, uncurry_curry_pre_pre iRight dSq]
    have hInf : infSheaves U spaces.{u} ≫ (sheavesOfSpace (ULift.{u + 1} X) spaces.{u}).ι ≫
        (MonoidalClosed.pre inclU).app spaces.{u} =
        (sheavesOfSpace (ULift.{u + 1} X) spaces.{u}).ι ≫
          (MonoidalClosed.pre inclU).app spaces.{u} := by
      have hnerve : inclU ≫ nerveMap (infOrderHom U).monotone.functor.op = inclU := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
        apply ComposableArrows.ext (fun i ↦ ?_) (fun i hi ↦ Subsingleton.elim _ _)
        have hle : (s.obj i).unop.1 ≤ U := (s.obj i).unop.2.2
        exact congrArg op (inf_eq_left.2 hle)
      have hinf : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u}).ι ≫
          (MonoidalClosed.pre (nerveMap (infOrderHom U).monotone.functor.op)).app spaces.{u} =
          infSheaves U spaces.{u} ≫ (sheavesOfSpace (ULift.{u + 1} X) spaces.{u}).ι :=
        (infSheaves_ι U spaces.{u}).symm
      have hpreComp : (MonoidalClosed.pre (nerveMap (infOrderHom U).monotone.functor.op)).app spaces.{u} ≫
          (MonoidalClosed.pre inclU).app spaces.{u} =
          (MonoidalClosed.pre (inclU ≫ nerveMap (infOrderHom U).monotone.functor.op)).app spaces.{u} := by
        apply uncurry_injective
        rw [uncurry_pre_app, ← Category.id_comp ((MonoidalClosed.pre _).app spaces.{u}),
          uncurry_pre_app, ← Category.id_comp ((MonoidalClosed.pre _).app spaces.{u}),
          uncurry_pre_app, ← Category.assoc, ← comp_whiskerRight]
      rw [← Category.assoc, ← hinf, Category.assoc, hpreComp, hnerve]
    have hiRdSq : iRight ≫ dSq =
        SSet.yonedaEquiv.symm f'.edge ≫ (sheavesOfSpace _ _).ι ≫
          (MonoidalClosed.pre inclU).app spaces.{u} := by
      dsimp only [dSq]
      rw [← Category.assoc, hR]
      change SSet.yonedaEquiv.symm ((infSheaves U spaces.{u}).app (op ⦋1⦌) f'.edge) ≫ _ = _
      rw [← SSet.yonedaEquiv_symm_comp, Category.assoc, hInf]
    rw [hiRdSq]
    have h2 : ((SSet.yonedaEquiv.symm f'.edge ≫ (sheavesOfSpace _ _).ι ≫
          (MonoidalClosed.pre inclU).app spaces.{u}) ▷ K_U) ≫
        (β_ ((ihom K_U).obj spaces.{u}) K_U).hom ≫ (ihom.ev K_U).app spaces.{u} =
        (β_ (Δ[1] : SSet.{u + 1}) K_U).hom ≫ (inclU ▷ Δ[1]) ≫ sheafTransformation f' := by
      rw [← Category.assoc, BraidedCategory.braiding_naturality_left,
        Category.assoc, ← uncurry_id_eq_ev, ← uncurry_natural_left, Category.comp_id,
        ← Category.assoc]
      refine congrArg ((β_ (Δ[1] : SSet.{u + 1}) K_U).hom ≫ ·) ?_
      exact uncurry_pre_app inclU (SSet.yonedaEquiv.symm f'.edge ≫ (sheavesOfSpace _ _).ι)
    rw [h2, hf'_tr]
  have hR' : uncurry (simplicialRightConeDiagram.app K_U ≫ c₂) =
      (β_ (Δ[1] : SSet.{u + 1}) K_U).hom ≫ (inclU ▷ Δ[1]) ≫ tr := by
    dsimp only [c₂, inclU]
    rw [uncurry_natural_left, uncurry_curry,
      BraidedCategory.braiding_naturality_right_assoc,
      ← comp_whiskerRight_assoc, ← simplicialRightConeDiagram.naturality,
      comp_whiskerRight_assoc, hQ₀_base, ← comp_whiskerRight_assoc]
    rfl
  exact hL.trans hR'.symm

private theorem ι₁_strictKanArrowCone {C : Type u} [SmallCategory C] [CategoryTheory.IsFiltered C]
    (K : (C × ULift.{u} (Fin 2)) ⥤ SSet.{u}) (hK : ∀ p, (K.obj p).KanComplex) :
    ι₁ ≫ strictKanArrowCone K hK =
      strictKanCoconeNerve (colimit.cocone (prodIntervalIncl C 1 ⋙ K)) (fun _ ↦ hK _)
        (kanComplex_colimit_of_filtered _ fun _ ↦ hK _) := by
  rw [strictKanArrowCone, SSet.ι₁_comp_assoc, ι₁_strictKanArrowDiagram]
  exact congrArg ((liftedOrdinaryRightConeIso C).inv ≫ ·)
    (strictKanDiagramNerve_congr (prodIntervalIncl_colimitArrowDiagram K 1) _ _)

private theorem evalAtVertex_arrowCone_reindex₁ {K L : SSet.{u + 1}} (i : K ⟶ L)
    (Q : simplicialRightCone L ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}) :
    curry ((β_ (Δ[1] : SSet.{u + 1}) (simplicialRightCone K)).hom ≫
      (simplicialRightConeFunctor.map i ▷ (Δ[1] : SSet.{u + 1})) ≫ Q) ≫
      evalAtVertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) spaces.{u} =
      simplicialRightConeFunctor.map i ≫ (ι₁ ≫ Q) := by
  rw [comp_evalAtVertex, uncurry_curry, ← Category.assoc, lift_braiding_hom]
  exact SSet.ι₁_comp_assoc (simplicialRightConeFunctor.map i) Q

private theorem stalk_eColimU_edge {X : Type u} [TopologicalSpace X]
    (K : ((Opens X)ᵒᵖ × ULift.{u} (Fin 2)) ⥤ SSet.{u})
    (hK : ∀ p, (K.obj p).KanComplex)
    (x : ULift.{u + 1} X) (U : Opens (ULift.{u + 1} X)) (hxU : x ∈ U) :
    let φ := (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr
    let eNhds := nerveOpLiftIso (nhdsOrderIso' x)
    let G₀ : (Opens X)ᵒᵖ ⥤ SSet.{u} := prodIntervalIncl _ 1 ⋙ K
    have hG₀ : ∀ V, (G₀.obj V).KanComplex := fun _ ↦ hK _
    let GInfKan : KanCat.{u} :=
      ⟨colimit (openNhdsInclusion x.down ⋙ G₀), kanComplex_colimit_of_filtered _ fun _ ↦ hK _⟩
    let K_U := nerve {V : Opens (ULift.{u + 1} X) // x ∈ V ∧ V ≤ U}ᵒᵖ
    let v_U : K_U _⦋0⦌ := posetOpVertex (⟨U, hxU, le_rfl⟩ : {V : Opens (ULift.{u + 1} X) // x ∈ V ∧ V ≤ U})
    let c₂ : simplicialRightCone K_U ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u} :=
      curry ((β_ (Δ[1] : SSet.{u + 1}) _).hom ≫
        (simplicialRightConeFunctor.map (nhdsSubToNhdsNerve x U) ▷ Δ[1]) ≫
          simplicialRightConeFunctor.map eNhds.hom ▷ Δ[1] ≫
            strictKanArrowCone ((openNhdsInclusion x.down).prod (𝟭 (ULift.{u} (Fin 2))) ⋙ K) fun _ ↦ hK _)
    (rightConeEdge (c₂ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) spaces.{u}) v_U).edge =
      (spacesEdgeOfHom (X := (strictKanDiagram G₀ hG₀).obj (op (φ U))) (Y := GInfKan)
        (ObjectProperty.homMk (colimit.ι (openNhdsInclusion x.down ⋙ G₀) (op ⟨φ U, hxU⟩)))).edge := by
  intro φ eNhds G₀ hG₀ GInfKan K_U v_U c₂
  have hc₂_eval1 : c₂ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) spaces.{u} =
      simplicialRightConeFunctor.map (nhdsSubToNhdsNerve x U) ≫
        simplicialRightConeFunctor.map eNhds.hom ≫
          strictKanCoconeNerve (colimit.cocone (openNhdsInclusion x.down ⋙ G₀))
            (fun _ ↦ hK _) GInfKan.property := by
    refine (evalAtVertex_arrowCone_reindex₁ (nhdsSubToNhdsNerve x U) _).trans ?_
    rw [SSet.ι₁_comp_assoc, ι₁_strictKanArrowCone]
    rfl
  refine (congrArg (fun g : simplicialRightCone K_U ⟶ spaces.{u} ↦
    SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (SSet.const v_U ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫ g)) hc₂_eval1).trans ?_
  have hmap : simplicialJoinBifunctor.map
        ((SSet.const v_U : (Δ[0] : SSet.{u + 1}) ⟶ K_U) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
      simplicialRightConeFunctor.map (nhdsSubToNhdsNerve x U) ≫
      simplicialRightConeFunctor.map eNhds.hom =
      simplicialJoinBifunctor.map
        ((SSet.const (ULift.up (nerveVertex (op (⟨φ U, hxU⟩ : {V : Opens X // x.down ∈ V})))) :
            (Δ[0] : SSet.{u + 1}) ⟶ _) ×ₘ
          𝟙 (Δ[0] : SSet.{u + 1})) := by
    change simplicialJoinBifunctor.map ((SSet.const v_U : (Δ[0] : SSet.{u + 1}) ⟶ K_U) ×ₘ 𝟙 _) ≫
      simplicialJoinBifunctor.map (nhdsSubToNhdsNerve x U ×ₘ 𝟙 _) ≫
      simplicialJoinBifunctor.map (eNhds.hom ×ₘ 𝟙 _) = _
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
  rw [← Category.assoc _ (simplicialRightConeFunctor.map (nhdsSubToNhdsNerve x U)),
    ← Category.assoc _ (simplicialRightConeFunctor.map eNhds.hom),
    Category.assoc (simplicialJoinBifunctor.map _), hmap]
  dsimp only [strictKanCoconeNerve]
  rw [← Category.assoc _ _ (strictKanDiagramNerve _ _),
    ← Category.assoc _ _ (strictKanDiagramNerve _ _)]
  refine (congrArg (fun g : (Δ[1] : SSet.{u + 1}) ⟶ _ ↦ SSet.yonedaEquiv (g ≫ _))
    (liftedOrdinaryRightConeIso_inv_edge {V : Opens X // x.down ∈ V}ᵒᵖ (op ⟨φ U, hxU⟩))).trans ?_
  exact congrArg ((ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

private theorem stalk_sqBot_comm {X : Type u} [TopologicalSpace X]
    (x : ULift.{u + 1} X) (U : Opens (ULift.{u + 1} X)) (hxU : x ∈ U)
    {t G'' : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (h : Edge t G'')
    (sq_shv : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}))
    (hsq_bot : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ sq_shv =
      SSet.yonedaEquiv.symm h.edge)
    (q : simplicialRightCone (nerve {V : Opens (ULift.{u + 1} X) // x ∈ V ∧ V ≤ U}ᵒᵖ) ⟶
      (ihom ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])).obj spaces.{u})
    (hq_base : ∀ k, (functionSpaceVertexEquiv _ _).symm
      ((simplicialRightConeDiagram.app _ ≫ q).app (op ⦋0⦌) k) =
      sq_shv ≫ sheafEvaluation spaces.{u} (nerveEquiv k).unop.1)
    (SInf : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ spaces.{u})
    (hSInf_def : SInf = (functionSpaceVertexEquiv _ _).symm (colimitConeApex q))
    (hSInf_eval : ∀ a, SInf.app (op ⦋0⦌) a = colimitConeApex (q ≫ evalAtVertex a spaces.{u}))
    (ac : Edge (SInf.app (op ⦋0⦌) (squareShapeVertex 1 0)) (SInf.app (op ⦋0⦌) (squareShapeVertex 1 1)))
    (hac_edge : ac.edge = SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ SInf)) :
    let K_U := nerve {V : Opens (ULift.{u + 1} X) // x ∈ V ∧ V ≤ U}ᵒᵖ
    let v_U : K_U _⦋0⦌ := posetOpVertex (⟨U, hxU, le_rfl⟩ : {V : Opens (ULift.{u + 1} X) // x ∈ V ∧ V ≤ U})
    let iRight : (Δ[1] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] :=
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1))
    let c₁ : simplicialRightCone K_U ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u} :=
      q ≫ (MonoidalClosed.pre iRight).app spaces.{u}
    ∃ (hBot1_src : ((simplicialRightConeDiagram.app K_U ≫ c₁ ≫
        evalAtVertex (stdSimplex.obj₀Equiv.symm 1) spaces.{u}).app (op ⦋0⦌) v_U) = sheafValue G'' U)
      (hBot1_tgt : colimitConeApex (c₁ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) spaces.{u}) =
        SInf.app (op ⦋0⦌) (squareShapeVertex 1 1))
      (eTopBot : Edge (sheafValue t U) (SInf.app (op ⦋0⦌) (squareShapeVertex 1 0))),
      homMk (sheafValueMap h U) ≫
          homMk ((rightConeEdge (c₁ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) spaces.{u}) v_U).ofEq
            hBot1_src hBot1_tgt) =
        homMk eTopBot ≫ homMk ac := by
  subst hSInf_def
  intro K_U v_U iRight c₁
  let iBot : (Δ[1] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] :=
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _)
  let cBot : simplicialRightCone K_U ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u} :=
    q ≫ (MonoidalClosed.pre iBot).app spaces.{u}
  let sqBot : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ spaces.{u} :=
    uncurry (SSet.yonedaEquiv.symm (rightConeEdge cBot v_U).edge)
  have hsqBot_left : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ sqBot =
      SSet.yonedaEquiv.symm (sheafValueMap h U).edge := by
    have h0 : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ sqBot =
        (functionSpaceVertexEquiv _ _).symm ((simplicialRightConeDiagram.app K_U ≫ cBot).app (op ⦋0⦌) v_U) := by
      have h1 : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm (rightConeEdge cBot v_U).edge =
          SSet.yonedaEquiv.symm ((simplicialRightConeDiagram.app K_U ≫ cBot).app (op ⦋0⦌) v_U) :=
        (rightConeEdge cBot v_U).δ_one_yonedaEquiv_symm
      have hcomp : lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ sqBot =
          lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
            ((Δ[1] : SSet.{u + 1}) ◁ stdSimplex.δ (1 : Fin 2)) ≫
            uncurry (SSet.yonedaEquiv.symm (rightConeEdge cBot v_U).edge) := by
        rw [← Category.assoc, lift_whiskerLeft, stdSimplex.δ_one_eq_const, SSet.comp_const]
      rw [hcomp, ← uncurry_natural_left, h1]
      rw [show (simplicialRightConeDiagram.app K_U ≫ cBot).app (op ⦋0⦌) v_U =
        functionSpaceVertexEquiv _ _ ((functionSpaceVertexEquiv _ _).symm _) from (Equiv.apply_symm_apply _ _).symm,
        uncurry_functionSpaceVertex', lift_fst_assoc, Category.id_comp, Equiv.apply_symm_apply]
    rw [h0]
    have h2 : (functionSpaceVertexEquiv _ _).symm
        ((simplicialRightConeDiagram.app K_U ≫ cBot).app (op ⦋0⦌) v_U) =
        iBot ≫ sq_shv ≫ sheafEvaluation spaces.{u} U := by
      have hbase_v := hq_base v_U
      have hV : (nerveEquiv v_U).unop.1 = U := rfl
      rw [hV] at hbase_v
      apply (functionSpaceVertexEquiv _ _).injective
      rw [Equiv.apply_symm_apply]
      apply SSet.yonedaEquiv.symm.injective
      apply uncurry_injective
      rw [uncurry_functionSpaceVertex']
      dsimp only [cBot]
      rw [← Category.assoc, ← SSet.yonedaEquiv_symm_comp, ← Category.assoc, uncurry_pre_app, ← hbase_v]
      have h3 := uncurry_functionSpaceVertex' ((functionSpaceVertexEquiv _ _).symm
        ((simplicialRightConeDiagram.app K_U ≫ q).app (op ⦋0⦌) v_U))
      rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_symm_comp] at h3
      rw [h3, whiskerRight_fst_assoc]
    rw [h2, ← Category.assoc, hsq_bot]
    exact SSet.yonedaEquiv_symm_comp h.edge (sheafEvaluation spaces.{u} U)
  have hsqBot_right : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ sqBot =
      SSet.yonedaEquiv.symm ac.edge := by
    have h1 : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm (rightConeEdge cBot v_U).edge =
        SSet.yonedaEquiv.symm (colimitConeApex cBot) :=
      (rightConeEdge cBot v_U).δ_zero_yonedaEquiv_symm
    have hcomp : lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ sqBot =
        lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
          ((Δ[1] : SSet.{u + 1}) ◁ stdSimplex.δ (0 : Fin 2)) ≫
          uncurry (SSet.yonedaEquiv.symm (rightConeEdge cBot v_U).edge) := by
      rw [← Category.assoc, lift_whiskerLeft, stdSimplex.δ_zero_eq_const, SSet.comp_const]
    rw [hcomp, ← uncurry_natural_left, h1]
    have hApexBot : (functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) spaces.{u}).symm
        (colimitConeApex cBot) = iBot ≫ (functionSpaceVertexEquiv _ _).symm (colimitConeApex q) :=
      colimitConeApex_pre q iBot
    rw [show colimitConeApex cBot =
        functionSpaceVertexEquiv _ _ (iBot ≫ (functionSpaceVertexEquiv _ _).symm (colimitConeApex q)) from by
        rw [← hApexBot, Equiv.apply_symm_apply],
      uncurry_functionSpaceVertex', lift_fst_assoc, Category.id_comp, hac_edge]
    exact (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm
  have hsqBot_eval (i : Fin 2) :
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ sqBot =
        SSet.yonedaEquiv.symm (rightConeEdge (cBot ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm i) spaces.{u}) v_U).edge := by
    rw [← comp_evalAtVertex]
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv _) ≫ _ = SSet.yonedaEquiv.symm (SSet.yonedaEquiv _)
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Category.assoc, Category.assoc]
  have hcBot1 : cBot ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) spaces.{u} =
      c₁ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) spaces.{u} := by
    dsimp only [cBot, c₁]
    rw [Category.assoc, Category.assoc, pre_comp_evalAtVertex, pre_comp_evalAtVertex]
    rfl
  have hBot0_src : ((simplicialRightConeDiagram.app K_U ≫ cBot ≫
      evalAtVertex (stdSimplex.obj₀Equiv.symm 0) spaces.{u}).app (op ⦋0⦌) v_U) = sheafValue t U := by
    have h1 := congrArg (fun g ↦ SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ g)) hsqBot_left
    have h2 : stdSimplex.δ (1 : Fin 2) ≫ lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) =
        stdSimplex.δ (1 : Fin 2) ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, Category.comp_id, stdSimplex.δ_one_eq_const,
          Category.assoc, lift_fst, SSet.comp_const]
      · rw [Category.assoc, lift_snd, SSet.comp_const, Category.assoc, lift_snd,
          Category.comp_id, stdSimplex.δ_one_eq_const]
    have h3 : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫
        SSet.yonedaEquiv.symm (rightConeEdge (cBot ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) spaces.{u}) v_U).edge) =
        (simplicialRightConeDiagram.app K_U ≫ cBot ≫
          evalAtVertex (stdSimplex.obj₀Equiv.symm 0) spaces.{u}).app (op ⦋0⦌) v_U := by
      rw [yonedaEquiv_δ_comp, Equiv.apply_symm_apply]; exact Edge.src_eq _
    rw [← h3, ← hsqBot_eval 0, ← Category.assoc, ← h2, Category.assoc]
    exact h1.trans (by rw [yonedaEquiv_δ_comp, Equiv.apply_symm_apply]; exact Edge.src_eq _)
  have hBot0_tgt : colimitConeApex (cBot ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) spaces.{u}) =
      ((functionSpaceVertexEquiv _ _).symm (colimitConeApex q)).app (op ⦋0⦌) (squareShapeVertex 1 0) := by
    rw [hSInf_eval]
    dsimp only [cBot]
    rw [Category.assoc, pre_comp_evalAtVertex]
    rfl
  have hBot1_src : ((simplicialRightConeDiagram.app K_U ≫ c₁ ≫
      evalAtVertex (stdSimplex.obj₀Equiv.symm 1) spaces.{u}).app (op ⦋0⦌) v_U) = sheafValue G'' U := by
    have h1 := congrArg (fun g ↦ SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ g)) hsqBot_left
    have h2 : stdSimplex.δ (0 : Fin 2) ≫ lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) =
        stdSimplex.δ (1 : Fin 2) ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, Category.comp_id, stdSimplex.δ_zero_eq_const,
          Category.assoc, lift_fst, SSet.comp_const]
      · rw [Category.assoc, lift_snd, SSet.comp_const, Category.assoc, lift_snd,
          Category.comp_id, stdSimplex.δ_one_eq_const]
    have h3 : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫
        SSet.yonedaEquiv.symm (rightConeEdge (cBot ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) spaces.{u}) v_U).edge) =
        (simplicialRightConeDiagram.app K_U ≫ c₁ ≫
          evalAtVertex (stdSimplex.obj₀Equiv.symm 1) spaces.{u}).app (op ⦋0⦌) v_U := by
      rw [yonedaEquiv_δ_comp, Equiv.apply_symm_apply, hcBot1]; exact Edge.src_eq _
    rw [← h3, ← hsqBot_eval 1, ← Category.assoc, ← h2, Category.assoc]
    exact h1.trans (by rw [yonedaEquiv_δ_comp, Equiv.apply_symm_apply]; exact Edge.tgt_eq _)
  have hBot1_tgt : colimitConeApex (c₁ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) spaces.{u}) =
      ((functionSpaceVertexEquiv _ _).symm (colimitConeApex q)).app (op ⦋0⦌) (squareShapeVertex 1 1) := by
    rw [← hcBot1]
    dsimp only [cBot]
    rw [Category.assoc, pre_comp_evalAtVertex, hSInf_eval]
    rfl
  refine ⟨hBot1_src, hBot1_tgt,
    (rightConeEdge (cBot ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) spaces.{u}) v_U).ofEq hBot0_src hBot0_tgt, ?_⟩
  exact homMk_comp_eq_of_square (s := sqBot) hsqBot_left.symm
    (by rw [hsqBot_eval 0]; rfl) (by rw [hsqBot_eval 1, hcBot1]; rfl) hsqBot_right.symm

private theorem stalk_bottom_pi0_eq {X : Type u} [TopologicalSpace X]
    (K : ((Opens X)ᵒᵖ × ULift.{u} (Fin 2)) ⥤ SSet.{u})
    (hK : ∀ p, (K.obj p).KanComplex)
    (hsG₀ : IsSheaf (strictPresheafDiagramOfSpace (prodIntervalIncl _ 1 ⋙ K) (fun _ ↦ hK _)))
    (x : ULift.{u + 1} X)
    (U : Opens (ULift.{u + 1} X)) (hxU : x ∈ U)
    {U₀_op : {V : Opens X // x.down ∈ V}ᵒᵖ}
    (hφU : (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr U = U₀_op.unop.1)
    {y : (colimit (openNhdsInclusion x.down ⋙ (prodIntervalIncl _ 1 ⋙ K))) _⦋0⦌}
    {s₀ : ((prodIntervalIncl _ 1 ⋙ K).obj (op U₀_op.unop.1)) _⦋0⦌}
    (hs₀ : (colimit.ι (openNhdsInclusion x.down ⋙ (prodIntervalIncl _ 1 ⋙ K)) U₀_op).app (op ⦋0⦌) s₀ = y)
    {t : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (ht : IsFinal _ t)
    (h : Edge t ((infSheaves U spaces.{u}).app (op ⦋0⦌) (sheafOfDiagram _ hsG₀)))
    (hG'U : sheafValue (sheafOfDiagram _ hsG₀) U =
      spaces.ofKan ((strictKanDiagram (prodIntervalIncl _ 1 ⋙ K) (fun _ ↦ hK _)).obj
        (op ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr U))))
    (hh : ∀ (V : Opens (ULift.{u + 1} X)) (p : π₀ (sheafSections t V)),
      mapπ₀ (spacesHom (sheafValueMap h V)).hom p =
        mapπ₀ (sheafSectionsRestriction (sheafOfDiagram _ hsG₀) (inf_le_right : V ⊓ U ≤ U))
          (π₀.mk ((eqToIso (congrArg (fun v ↦ (spaces.vertexEquiv v).obj) hG'U)).inv.app (op ⦋0⦌)
            (((prodIntervalIncl _ 1 ⋙ K).map (eqToHom (congrArg op hφU.symm))).app (op ⦋0⦌) s₀))))
    (sq_shv : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}))
    (hsq_bot : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ sq_shv =
      SSet.yonedaEquiv.symm h.edge)
    (q : simplicialRightCone (nerve {V : Opens (ULift.{u + 1} X) // x ∈ V ∧ V ≤ U}ᵒᵖ) ⟶
      (ihom ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])).obj spaces.{u})
    (hq_base : ∀ k, (functionSpaceVertexEquiv _ _).symm
      ((simplicialRightConeDiagram.app _ ≫ q).app (op ⦋0⦌) k) =
      sq_shv ≫ sheafEvaluation spaces.{u} (nerveEquiv k).unop.1)
    (SInf : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ spaces.{u})
    (hSInf_def : SInf = (functionSpaceVertexEquiv _ _).symm (colimitConeApex q))
    (hSInf_eval : ∀ a, SInf.app (op ⦋0⦌) a = colimitConeApex (q ≫ evalAtVertex a spaces.{u}))
    (ht_x_fin : IsFinal spaces.{u} (SInf.app (op ⦋0⦌) (squareShapeVertex 1 0)))
    (ac : Edge (SInf.app (op ⦋0⦌) (squareShapeVertex 1 0)) (SInf.app (op ⦋0⦌) (squareShapeVertex 1 1)))
    (hac_edge : ac.edge = SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ SInf))
    {FInfKan GInfKan : KanCat.{u}}
    (hGInf : GInfKan = ⟨colimit (openNhdsInclusion x.down ⋙ (prodIntervalIncl _ 1 ⋙ K)),
      kanComplex_colimit_of_filtered _ fun _ ↦ hK _⟩)
    (stalk_f : Edge (spaces.ofKan FInfKan) (spaces.ofKan GInfKan))
    (c₁ c₂ : simplicialRightCone (nerve {V : Opens (ULift.{u + 1} X) // x ∈ V ∧ V ≤ U}ᵒᵖ) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u})
    (hc₁_def : c₁ = q ≫ (MonoidalClosed.pre (lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)))).app spaces.{u})
    (Q₀ : simplicialRightCone (nerve {V : Opens (ULift.{u + 1} X) // x ∈ V}ᵒᵖ) ⊗
      (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u})
    (hQ₀_def : Q₀ = simplicialRightConeFunctor.map (nerveOpLiftIso (nhdsOrderIso' x)).hom ▷ Δ[1] ≫
      strictKanArrowCone ((openNhdsInclusion x.down).prod (𝟭 (ULift.{u} (Fin 2))) ⋙ K) fun _ ↦ hK _)
    (hc₂_def : c₂ = curry ((β_ (Δ[1] : SSet.{u + 1}) _).hom ≫
      (simplicialRightConeFunctor.map (nhdsSubToNhdsNerve x U) ▷ Δ[1]) ≫ Q₀))
    (hc_base_eq : simplicialRightConeDiagram.app _ ≫ c₁ = simplicialRightConeDiagram.app _ ≫ c₂)
    (hApex_c₂ : (functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) spaces.{u}).symm (colimitConeApex c₂) =
      SSet.yonedaEquiv.symm stalk_f.edge)
    (he₁_tgt : spaces.{u}.δ (0 : Fin 2) (Edge.mk' (SSet.yonedaEquiv
      ((functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) spaces.{u}).symm (colimitConeApex c₁)))).edge =
      SInf.app (op ⦋0⦌) (squareShapeVertex 1 1))
    (he₂_tgt : spaces.{u}.δ (0 : Fin 2) (Edge.mk' (SSet.yonedaEquiv
      ((functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) spaces.{u}).symm (colimitConeApex c₂)))).edge =
      spaces.ofKan GInfKan)
    (cc' : Edge (spaces.{u}.δ (0 : Fin 2) (Edge.mk' (SSet.yonedaEquiv
      ((functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) spaces.{u}).symm (colimitConeApex c₁)))).edge)
      (spaces.{u}.δ (0 : Fin 2) (Edge.mk' (SSet.yonedaEquiv
        ((functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) spaces.{u}).symm (colimitConeApex c₂)))).edge))
    (hcompat : ∀ (z : spaces.{u} _⦋0⦌)
      (hz₁ : (simplicialRightConeDiagram.app _ ≫ c₁ ≫
        evalAtVertex (stdSimplex.obj₀Equiv.symm 1) spaces.{u}).app (op ⦋0⦌)
          (posetOpVertex (⟨U, hxU, le_rfl⟩ : {V : Opens (ULift.{u + 1} X) // x ∈ V ∧ V ≤ U})) = z)
      (hz₂ : (simplicialRightConeDiagram.app _ ≫ c₂ ≫
        evalAtVertex (stdSimplex.obj₀Equiv.symm 1) spaces.{u}).app (op ⦋0⦌)
          (posetOpVertex (⟨U, hxU, le_rfl⟩ : {V : Opens (ULift.{u + 1} X) // x ∈ V ∧ V ≤ U})) = z)
      (ht₁ : colimitConeApex (c₁ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) spaces.{u}) =
        spaces.{u}.δ (0 : Fin 2) (Edge.mk' (SSet.yonedaEquiv
          ((functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) spaces.{u}).symm (colimitConeApex c₁)))).edge)
      (ht₂ : colimitConeApex (c₂ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) spaces.{u}) =
        spaces.{u}.δ (0 : Fin 2) (Edge.mk' (SSet.yonedaEquiv
          ((functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) spaces.{u}).symm (colimitConeApex c₂)))).edge),
      homMk ((rightConeEdge (c₁ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) spaces.{u})
          (posetOpVertex (⟨U, hxU, le_rfl⟩ : {V : Opens (ULift.{u + 1} X) // x ∈ V ∧ V ≤ U}))).ofEq hz₁ ht₁) ≫
        homMk cc' =
        homMk ((rightConeEdge (c₂ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) spaces.{u})
          (posetOpVertex (⟨U, hxU, le_rfl⟩ : {V : Opens (ULift.{u + 1} X) // x ∈ V ∧ V ≤ U}))).ofEq hz₂ ht₂))
    (ac' : Edge (SInf.app (op ⦋0⦌) (squareShapeVertex 1 0)) (spaces.ofKan GInfKan))
    (hac' : homMk ac' = homMk ac ≫ homMk (cc'.ofEq he₁_tgt he₂_tgt))
    (m : π₀ (spaces.vertexEquiv (SInf.app (op ⦋0⦌) (squareShapeVertex 1 0))).obj) :
    mapπ₀ (spacesHom ac').hom m =
      π₀.mk ((eqToIso (congrArg (fun C : KanCat.{u} ↦ C.obj) hGInf)).inv.app (op ⦋0⦌) y) := by
  subst hGInf hSInf_def hc₁_def hc₂_def hQ₀_def
  let φ := (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr
  let eNhds := nerveOpLiftIso (nhdsOrderIso' x)
  let G₀ : (Opens X)ᵒᵖ ⥤ SSet.{u} := prodIntervalIncl _ 1 ⋙ K
  have hG₀ : ∀ V, (G₀.obj V).KanComplex := fun _ ↦ hK _
  let G' := sheafOfDiagram _ hsG₀
  let GInfKan : KanCat.{u} :=
    ⟨colimit (openNhdsInclusion x.down ⋙ G₀), kanComplex_colimit_of_filtered _ fun _ ↦ hK _⟩
  let K_U := nerve {V : Opens (ULift.{u + 1} X) // x ∈ V ∧ V ≤ U}ᵒᵖ
  let v_U : K_U _⦋0⦌ := posetOpVertex (⟨U, hxU, le_rfl⟩ : {V : Opens (ULift.{u + 1} X) // x ∈ V ∧ V ≤ U})
  let iRight : (Δ[1] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] :=
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1))
  obtain ⟨hBot1_src, hBot1_tgt, eTopBot, hsqBot_comm⟩ :=
    stalk_sqBot_comm x U hxU h sq_shv hsq_bot q hq_base _ rfl hSInf_eval ac hac_edge
  let eBotBot : Edge (sheafValue ((infSheaves U spaces.{u}).app (op ⦋0⦌) G') U)
      (((functionSpaceVertexEquiv _ _).symm (colimitConeApex q)).app (op ⦋0⦌) (squareShapeVertex 1 1)) :=
    (rightConeEdge ((q ≫ (MonoidalClosed.pre iRight).app spaces.{u}) ≫
      evalAtVertex (stdSimplex.obj₀Equiv.symm 1) spaces.{u}) v_U).ofEq hBot1_src hBot1_tgt
  let c₂ : simplicialRightCone K_U ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u} :=
    curry ((β_ (Δ[1] : SSet.{u + 1}) _).hom ≫
      (simplicialRightConeFunctor.map (nhdsSubToNhdsNerve x U) ▷ Δ[1]) ≫
        simplicialRightConeFunctor.map eNhds.hom ▷ Δ[1] ≫
          strictKanArrowCone ((openNhdsInclusion x.down).prod (𝟭 (ULift.{u} (Fin 2))) ⋙ K) fun _ ↦ hK _)
  have hc₂1_src : ((simplicialRightConeDiagram.app K_U ≫ c₂ ≫
      evalAtVertex (stdSimplex.obj₀Equiv.symm 1) spaces.{u}).app (op ⦋0⦌) v_U) =
      sheafValue ((infSheaves U spaces.{u}).app (op ⦋0⦌) G') U := by
    rw [← Category.assoc, ← hc_base_eq, Category.assoc]
    exact hBot1_src
  have hc₂1_tgt : colimitConeApex (c₂ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) spaces.{u}) =
      spaces.ofKan GInfKan := by
    have h1 : colimitConeApex (c₂ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) spaces.{u}) =
        (evalAtVertex (stdSimplex.obj₀Equiv.symm 1) spaces.{u}).app (op ⦋0⦌) (colimitConeApex c₂) := by
      rw [colimitConeApex, colimitConeApex, ← SSet.yonedaEquiv_comp, Category.assoc]
    rw [h1, ← SSet.yonedaEquiv_comp, comp_evalAtVertex]
    have h2 : uncurry (simplicialJoinInr ((𝟭 SSet).obj K_U) Δ[0] ≫ c₂) =
        fst (Δ[1] : SSet.{u + 1}) Δ[0] ≫ SSet.yonedaEquiv.symm stalk_f.edge := by
      have hcol : colimitConeApex c₂ = functionSpaceVertexEquiv _ _ (SSet.yonedaEquiv.symm stalk_f.edge) := by
        rw [← hApex_c₂, Equiv.apply_symm_apply]
      have h := (congrArg (fun v ↦ uncurry (SSet.yonedaEquiv.symm v)) hcol).trans
        (uncurry_functionSpaceVertex' (SSet.yonedaEquiv.symm stalk_f.edge))
      rwa [colimitConeApex, Equiv.symm_apply_apply] at h
    have h3 : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm stalk_f.edge =
        SSet.const (stdSimplex.obj₀Equiv.symm 1) ≫ SSet.yonedaEquiv.symm stalk_f.edge := by
      rw [stdSimplex.δ_zero_eq_const]
    rw [h2, ← Category.assoc, lift_fst, ← h3, yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact stalk_f.tgt_eq
  let eColimU : Edge (sheafValue ((infSheaves U spaces.{u}).app (op ⦋0⦌) G') U)
      (spaces.ofKan GInfKan) :=
    (rightConeEdge (c₂ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) spaces.{u}) v_U).ofEq hc₂1_src hc₂1_tgt
  have hcc_compat : homMk eBotBot ≫ homMk (cc'.ofEq he₁_tgt he₂_tgt) = homMk eColimU := by
    have h := hcompat (sheafValue ((infSheaves U spaces.{u}).app (op ⦋0⦌) G') U)
      hBot1_src hc₂1_src (hBot1_tgt.trans he₁_tgt.symm) (hc₂1_tgt.trans he₂_tgt.symm)
    have hkey : ∀ {a b c b' c' : spaces.{u} _⦋0⦌} (e₁ : Edge a b) (e₂ : Edge b c) (e₃ : Edge a c)
        (hb : b = b') (hc : c = c'),
        homMk e₁ ≫ homMk e₂ = homMk e₃ →
        homMk (e₁.ofEq rfl hb) ≫ homMk (e₂.ofEq hb hc) = homMk (e₃.ofEq rfl hc) := by
      rintro a b c b' c' e₁ e₂ e₃ rfl rfl hEq; exact hEq
    exact hkey _ cc' _ he₁_tgt he₂_tgt h
  have heColimU_edge : eColimU.edge =
      (spacesEdgeOfHom (X := (strictKanDiagram G₀ hG₀).obj (op (φ U))) (Y := GInfKan)
        (ObjectProperty.homMk (colimit.ι (openNhdsInclusion x.down ⋙ G₀) (op ⟨φ U, hxU⟩)))).edge :=
    stalk_eColimU_edge K hK x U hxU
  have hEqHo : homMk eTopBot ≫ homMk ac' = homMk (sheafValueMap h U) ≫ homMk eColimU := by
    rw [hac', ← Category.assoc, ← hsqBot_comm, Category.assoc, hcc_compat]
  have heColimU_edge' : eColimU.edge =
      (spacesEdgeOfHom (X := (strictKanDiagram G₀ hG₀).obj (op (φ U))) (Y := GInfKan)
        (ObjectProperty.homMk (colimit.ι (openNhdsInclusion x.down ⋙ G₀) (op ⟨φ U, hxU⟩) ≫
          eqToHom (rfl : colimit (openNhdsInclusion x.down ⋙ G₀) = GInfKan.obj)))).edge := by
    rw [eqToHom_refl, Category.comp_id]
    exact heColimU_edge
  simpa only [eqToIso_refl, Iso.refl_inv, eqToHom_refl, NatTrans.id_app, types_id_apply] using
    stalk_pi0_finish (hG'U := hG'U) hxU hφU rfl hs₀ ht ht_x_fin hh hEqHo heColimU_edge' m

private theorem stalk_q_base {X : Type u} [TopologicalSpace X]
    (x : ULift.{u + 1} X) (U : Opens (ULift.{u + 1} X))
    (sq_shv : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}))
    (k : (nerve {V : Opens (ULift.{u + 1} X) // x ∈ V ∧ V ≤ U}ᵒᵖ) _⦋0⦌) :
    let K_U := nerve {V : Opens (ULift.{u + 1} X) // x ∈ V ∧ V ≤ U}ᵒᵖ
    haveI : FunctorToTypes.Small.{u} K_U := small_nhdsSub x U
    let inclU : K_U ⟶ nerve (Opens (ULift.{u + 1} X))ᵒᵖ := nhdsSubToNhdsNerve x U ≫ openNhdsNerve x
    let dSq : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (ihom K_U).obj spaces.{u} :=
      sq_shv ≫ (sheavesOfSpace (ULift.{u + 1} X) spaces.{u}).ι ≫ (MonoidalClosed.pre inclU).app spaces.{u}
    let q : simplicialRightCone K_U ⟶ (ihom ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])).obj spaces.{u} :=
      spaceColimitCone K_U ≫ (MonoidalClosed.pre dSq).app spaces.{u}
    (functionSpaceVertexEquiv _ _).symm ((simplicialRightConeDiagram.app K_U ≫ q).app (op ⦋0⦌) k) =
      sq_shv ≫ sheafEvaluation spaces.{u} (nerveEquiv k).unop.1 := by
  intro K_U inclU dSq q
  let V : Opens (ULift.{u + 1} X) := (nerveEquiv k).unop.1
  have hk_eq : inclU.app (op ⦋0⦌) k = posetOpVertex V := ComposableArrows.ext₀ rfl
  apply (functionSpaceVertexEquiv _ _).injective
  rw [Equiv.apply_symm_apply]
  apply SSet.yonedaEquiv.symm.injective
  apply uncurry_injective
  rw [uncurry_functionSpaceVertex', ← SSet.yonedaEquiv_symm_comp, uncurry_natural_left]
  dsimp only [q]
  rw [← Category.assoc, spaceColimitCone_base, ← uncurry_natural_left, ← Category.assoc,
    uncurry_pre_app, uncurry_natural_left, uncurry_curry, ← Category.assoc, ← Category.assoc]
  have hpair' : (dSq ▷ (Δ[0] : SSet.{u + 1})) ≫ (((ihom K_U).obj spaces.{u}) ◁ SSet.yonedaEquiv.symm k) ≫
      (β_ ((ihom K_U).obj spaces.{u}) K_U).hom =
      fst _ (Δ[0] : SSet.{u + 1}) ≫ lift (SSet.const k) dSq := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, braiding_hom_fst, whiskerLeft_snd, whiskerRight_snd_assoc,
        Category.assoc, lift_fst, SSet.yonedaEquiv_symm_zero, SSet.comp_const, SSet.comp_const]
    · rw [Category.assoc, Category.assoc, braiding_hom_snd, whiskerLeft_fst, whiskerRight_fst,
        Category.assoc, lift_snd]
  change (dSq ▷ (Δ[0] : SSet.{u + 1})) ≫ (((ihom K_U).obj spaces.{u}) ◁ SSet.yonedaEquiv.symm k) ≫
    (β_ ((ihom K_U).obj spaces.{u}) K_U).hom ≫ (ihom.ev K_U).app spaces.{u} = _
  rw [← Category.assoc (((ihom K_U).obj spaces.{u}) ◁ SSet.yonedaEquiv.symm k),
    ← Category.assoc (dSq ▷ (Δ[0] : SSet.{u + 1})) _ ((ihom.ev K_U).app spaces.{u}),
    hpair', Category.assoc]
  refine congrArg (fst ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) (Δ[0] : SSet.{u + 1}) ≫ ·) ?_
  refine (comp_evalAtVertex k dSq).symm.trans ?_
  dsimp only [dSq]
  rw [Category.assoc, Category.assoc, pre_comp_evalAtVertex, hk_eq]
  rfl

private theorem stalk_q_eval_base {X : Type u} [TopologicalSpace X]
    (x : ULift.{u + 1} X) (U : Opens (ULift.{u + 1} X))
    (sq_shv : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}))
    (a : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) _⦋0⦌) :
    let K_U := nerve {V : Opens (ULift.{u + 1} X) // x ∈ V ∧ V ≤ U}ᵒᵖ
    haveI : FunctorToTypes.Small.{u} K_U := small_nhdsSub x U
    let inclU : K_U ⟶ nerve (Opens (ULift.{u + 1} X))ᵒᵖ := nhdsSubToNhdsNerve x U ≫ openNhdsNerve x
    let dSq : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (ihom K_U).obj spaces.{u} :=
      sq_shv ≫ (sheavesOfSpace (ULift.{u + 1} X) spaces.{u}).ι ≫ (MonoidalClosed.pre inclU).app spaces.{u}
    let q : simplicialRightCone K_U ⟶ (ihom ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])).obj spaces.{u} :=
      spaceColimitCone K_U ≫ (MonoidalClosed.pre dSq).app spaces.{u}
    simplicialRightConeDiagram.app K_U ≫ q ≫ evalAtVertex a spaces.{u} =
      inclU ≫ sheafDiagram (sq_shv.app (op ⦋0⦌) a) := by
  intro K_U inclU dSq q
  have : FunctorToTypes.Small.{u} K_U := small_nhdsSub x U
  have hq_eval : q ≫ evalAtVertex a spaces.{u} =
      spaceColimitCone K_U ≫ evalAtVertex (dSq.app (op ⦋0⦌) a) spaces.{u} := by
    dsimp only [q]
    rw [Category.assoc, pre_comp_evalAtVertex]
  rw [hq_eval]
  have h := (spaceColimitFunctor_vertex
    ((functionSpaceVertexEquiv K_U spaces.{u}).symm (dSq.app (op ⦋0⦌) a))).1
  rw [Equiv.apply_symm_apply] at h
  refine h.trans ?_
  apply (functionSpaceVertexEquiv K_U spaces.{u}).injective
  rw [Equiv.apply_symm_apply]
  dsimp only [dSq]
  change ((MonoidalClosed.pre inclU).app spaces.{u}).app (op ⦋0⦌)
    ((sheavesOfSpace _ _).ι.app (op ⦋0⦌) (sq_shv.app (op ⦋0⦌) a)) = _
  apply SSet.yonedaEquiv.symm.injective
  apply uncurry_injective
  rw [uncurry_functionSpaceVertex', ← SSet.yonedaEquiv_symm_comp, uncurry_pre_app,
    ← SSet.yonedaEquiv_symm_comp,
    show SSet.yonedaEquiv.symm (sq_shv.app (op ⦋0⦌) a) ≫ (sheavesOfSpace _ _).ι =
      SSet.yonedaEquiv.symm (functionSpaceVertexEquiv _ _ (sheafDiagram (sq_shv.app (op ⦋0⦌) a))) from by
      rw [sheafDiagram, Equiv.apply_symm_apply]; exact SSet.yonedaEquiv_symm_comp _ _,
    uncurry_functionSpaceVertex', whiskerRight_fst_assoc]

private theorem squareSide_endpoints {C : SSet.{u + 1}}
    (S : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ C) :
    ∃ (xa : Edge (S.app (op ⦋0⦌) (squareShapeVertex 0 0)) (S.app (op ⦋0⦌) (squareShapeVertex 1 0)))
      (xb : Edge (S.app (op ⦋0⦌) (squareShapeVertex 0 0)) (S.app (op ⦋0⦌) (squareShapeVertex 0 1)))
      (ac : Edge (S.app (op ⦋0⦌) (squareShapeVertex 1 0)) (S.app (op ⦋0⦌) (squareShapeVertex 1 1)))
      (bc : Edge (S.app (op ⦋0⦌) (squareShapeVertex 0 1)) (S.app (op ⦋0⦌) (squareShapeVertex 1 1))),
      IsSquareWithSides S xa xb ac bc ∧
      ac.edge = SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ S) ∧
      bc.edge = SSet.yonedaEquiv (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ S) := by
  let iLeft : (Δ[1] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] :=
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0))
  let iTop : (Δ[1] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] :=
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _)
  let iBot : (Δ[1] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] :=
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _)
  let iRight : (Δ[1] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] :=
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1))
  have h1 (j k : Fin 2) (m : (Δ[1] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ⊗ Δ[1])
      (hm : stdSimplex.δ (1 : Fin 2) ≫ m = SSet.const (squareShapeVertex j k)) :
      C.δ (1 : Fin 2) (SSet.yonedaEquiv (m ≫ S)) = S.app (op ⦋0⦌) (squareShapeVertex j k) := by
    rw [← yonedaEquiv_δ_comp, ← Category.assoc, hm, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  have h0 (j k : Fin 2) (m : (Δ[1] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ⊗ Δ[1])
      (hm : stdSimplex.δ (0 : Fin 2) ≫ m = SSet.const (squareShapeVertex j k)) :
      C.δ (0 : Fin 2) (SSet.yonedaEquiv (m ≫ S)) = S.app (op ⦋0⦌) (squareShapeVertex j k) := by
    rw [← yonedaEquiv_δ_comp, ← Category.assoc, hm, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  refine ⟨Edge.mk (SSet.yonedaEquiv (iLeft ≫ S))
      (h1 0 0 iLeft (CartesianMonoidalCategory.hom_ext _ _
        (by rw [Category.assoc, lift_fst, Category.comp_id, stdSimplex.δ_one_eq_const]; rfl)
        (by rw [Category.assoc, lift_snd, SSet.comp_const]; rfl)))
      (h0 1 0 iLeft (CartesianMonoidalCategory.hom_ext _ _
        (by rw [Category.assoc, lift_fst, Category.comp_id, stdSimplex.δ_zero_eq_const]; rfl)
        (by rw [Category.assoc, lift_snd, SSet.comp_const]; rfl))),
    Edge.mk (SSet.yonedaEquiv (iTop ≫ S))
      (h1 0 0 iTop (CartesianMonoidalCategory.hom_ext _ _
        (by rw [Category.assoc, lift_fst, SSet.comp_const]; rfl)
        (by rw [Category.assoc, lift_snd, Category.comp_id, stdSimplex.δ_one_eq_const]; rfl)))
      (h0 0 1 iTop (CartesianMonoidalCategory.hom_ext _ _
        (by rw [Category.assoc, lift_fst, SSet.comp_const]; rfl)
        (by rw [Category.assoc, lift_snd, Category.comp_id, stdSimplex.δ_zero_eq_const]; rfl))),
    Edge.mk (SSet.yonedaEquiv (iBot ≫ S))
      (h1 1 0 iBot (CartesianMonoidalCategory.hom_ext _ _
        (by rw [Category.assoc, lift_fst, SSet.comp_const]; rfl)
        (by rw [Category.assoc, lift_snd, Category.comp_id, stdSimplex.δ_one_eq_const]; rfl)))
      (h0 1 1 iBot (CartesianMonoidalCategory.hom_ext _ _
        (by rw [Category.assoc, lift_fst, SSet.comp_const]; rfl)
        (by rw [Category.assoc, lift_snd, Category.comp_id, stdSimplex.δ_zero_eq_const]; rfl))),
    Edge.mk (SSet.yonedaEquiv (iRight ≫ S))
      (h1 0 1 iRight (CartesianMonoidalCategory.hom_ext _ _
        (by rw [Category.assoc, lift_fst, Category.comp_id, stdSimplex.δ_one_eq_const]; rfl)
        (by rw [Category.assoc, lift_snd, SSet.comp_const]; rfl)))
      (h0 1 1 iRight (CartesianMonoidalCategory.hom_ext _ _
        (by rw [Category.assoc, lift_fst, Category.comp_id, stdSimplex.δ_zero_eq_const]; rfl)
        (by rw [Category.assoc, lift_snd, SSet.comp_const]; rfl))),
    ⟨Equiv.symm_apply_apply _ _, Equiv.symm_apply_apply _ _,
      Equiv.symm_apply_apply _ _, Equiv.symm_apply_apply _ _⟩, rfl, rfl⟩

private theorem isIso_homMk_of_isFinal' {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}
    (hx : IsFinal C x) (hy : IsFinal C y) (e : Edge x y) : IsIso (homMk e) := by
  obtain ⟨tx⟩ := ((SimplicialMap.isHFinal_iff_isFinal x).2 hx).isTerminal_homotopyCategory
  obtain ⟨ty⟩ := ((SimplicialMap.isHFinal_iff_isFinal y).2 hy).isTerminal_homotopyCategory
  exact isIso_of_isTerminal tx ty _

/-- Replace the right side of a pullback square of spaces by an equivalent edge `f`. If the two
corners on the left are final, then `f` is the right side of a pullback square with the same
property and with a prescribed bottom side. -/
private theorem exists_isPullbackSquare_of_isoSides {S s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ spaces.{u}}
    (hS : IsPullbackSquare S) {x a b c F G : spaces.{u} _⦋0⦌} (hx : IsFinal spaces.{u} x)
    (ha : IsFinal spaces.{u} a) {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    (hsides : IsSquareWithSides S xa xb ac bc) {bb : Edge b F} {cc : Edge c G} {f : Edge F G}
    (hs : IsSquareWithSides s bc bb cc f) (hbb : IsIso (homMk bb)) (hcc : IsIso (homMk cc))
    {ac' : Edge a G} (hac' : homMk ac ≫ homMk cc = homMk ac') :
    ∃ (x' : spaces.{u} _⦋0⦌) (s' : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ spaces.{u}) (xa' : Edge x' a)
      (xb' : Edge x' F), IsFinal spaces.{u} x' ∧ IsPullbackSquare s' ∧
        IsSquareWithSides s' xa' xb' ac' f := by
  obtain ⟨P⟩ := nonempty_slicePullback spaces_arrowTarget_isCartesianFibration ac'
  let z := overcategoryVertex f
  let x' := (simplicialOvercategoryProjection (SSet.const a)).app (op ⦋0⦌)
    (P.functor.app (op ⦋0⦌) z)
  let xa' : Edge x' a := overVertexEdgeStruct _ (P.functor.app (op ⦋0⦌) z)
  let xb' : Edge x' F :=
    (P.edge z).ofEq rfl (simplicialOvercategoryProjection_overcategoryVertex _)
  have hs' : IsSquareWithSides (P.objectSquare z) xa' xb' ac' f :=
    ⟨P.yonedaEquiv_symm_overVertexEdgeStruct_functor z, (P.objectSquare_zero z).symm,
      (P.objectSquare_one z).symm, (by
        rw [← overVertexEdgeStruct_overcategoryVertex f]
        exact P.yonedaEquiv_symm_overVertexEdgeStruct z)⟩
  have hxa : IsIso (homMk xa) := isIso_homMk_of_isFinal' hx ha xa
  have hxa' : IsIso (homMk xa') :=
    (hS.isIso_homMk_iff (P.isPullbackSquare_objectSquare z) hsides hs hs' hbb hcc hac').1 hxa
  refine ⟨x', P.objectSquare z, xa', xb', ?_, P.isPullbackSquare_objectSquare z, hs'⟩
  rw [← SimplicialMap.isHFinal_iff_isFinal,
    SimplicialMap.isHFinal_iff_of_homotopyCategoryIso (asIso (homMk xa')),
    SimplicialMap.isHFinal_iff_isFinal]
  exact ha

/-- The corners `(0, 0)` and `(1, 0)` of the square of a slice pullback over an object. -/
private theorem objectSquare_corners {C : SSet.{u + 1}} [C.Quasicategory] {t z : C _⦋0⦌}
    {e : Edge t z}
    (P : SlicePullback (SSet.const t) (SSet.const z) (SSet.yonedaEquiv.symm e.edge))
    (x₀ : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ C)) _⦋0⦌) :
    (P.objectSquare x₀).app (op ⦋0⦌) (squareShapeVertex 0 0) =
        (simplicialOvercategoryProjection (SSet.const t)).app (op ⦋0⦌)
          (P.functor.app (op ⦋0⦌) x₀) ∧
      (P.objectSquare x₀).app (op ⦋0⦌) (squareShapeVertex 1 0) = t := by
  have key (i j : Fin 2) (hij : stdSimplex.δ i = SSet.const (stdSimplex.obj₀Equiv.symm j)) :
      (P.objectSquare x₀).app (op ⦋0⦌) (squareShapeVertex j 0) =
        C.δ i (overVertexEdgeStruct t (P.functor.app (op ⦋0⦌) x₀)).edge := by
    have h2 := congrArg (fun m ↦ SSet.yonedaEquiv (stdSimplex.δ i ≫ m))
      (P.yonedaEquiv_symm_overVertexEdgeStruct_functor x₀).symm
    rw [← Category.assoc] at h2
    have h3 : stdSimplex.δ i ≫ lift (𝟙 (Δ[1] : SSet.{u + 1}))
        (SSet.const (stdSimplex.obj₀Equiv.symm 0)) = SSet.const (squareShapeVertex j 0) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, Category.comp_id, hij]; rfl
      · rw [Category.assoc, lift_snd, SSet.comp_const]; rfl
    rw [h3, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h2
    refine h2.trans ?_
    rw [yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  exact ⟨(key 1 0 stdSimplex.δ_one_eq_const).trans (overVertexEdgeStruct t _).src_eq,
    (key 0 1 stdSimplex.δ_zero_eq_const).trans (overVertexEdgeStruct t _).tgt_eq⟩

/-- Both ends of the strict colimit cone of a map of Kan-valued presheaves over the lifted open
neighbourhoods of `x` are colimit cones. -/
private theorem isColimitDiagram_ends_strictStalkCone {X : Type u} [TopologicalSpace X]
    (x : ULift.{u + 1} X) (K : (Opens X)ᵒᵖ × ULift.{u} (Fin 2) ⥤ SSet.{u})
    (hK : ∀ p, (K.obj p).KanComplex) :
    IsColimitDiagram (ι₀ ≫ simplicialRightConeFunctor.map (nerveOpLiftIso (nhdsOrderIso' x)).hom ▷
      Δ[1] ≫ strictKanArrowCone
        ((openNhdsInclusion x.down).prod (𝟭 (ULift.{u} (Fin 2))) ⋙ K) fun _ ↦ hK _) ∧
    IsColimitDiagram (ι₁ ≫ simplicialRightConeFunctor.map (nerveOpLiftIso (nhdsOrderIso' x)).hom ▷
      Δ[1] ≫ strictKanArrowCone
        ((openNhdsInclusion x.down).prod (𝟭 (ULift.{u} (Fin 2))) ⋙ K) fun _ ↦ hK _) := by
  constructor
  · rw [SSet.ι₀_comp_assoc]
    exact ((isCofinal_of_isIso (nerveOpLiftIso (nhdsOrderIso' x)).hom).isColimitDiagram_reindex_iff
      _).2 (isColimitDiagram_ι₀_strictKanArrowCone _ _)
  · rw [SSet.ι₁_comp_assoc]
    exact ((isCofinal_of_isIso (nerveOpLiftIso (nhdsOrderIso' x)).hom).isColimitDiagram_reindex_iff
      _).2 (isColimitDiagram_ι₁_strictKanArrowCone _ _)

set_option backward.isDefEq.respectTransparency false in
/-- **Infinitely connective morphisms of sheaves induce stalk equivalences**:
for any space `X` and any `∞`-connective morphism `f : F ⟶ G` in `Shv(ULift X)`, `f` is an
equivalence on stalks at every point `x`. -/
private theorem isStalkEquivalence_of_isNConnective_top {X : Type u} [TopologicalSpace X]
    {F G : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    {f : Edge F G} (hf : IsNConnective ⊤ f) (x : ULift.{u + 1} X) :
    IsStalkEquivalence f x := by
  let φ := (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr
  let eO := nerveOpLiftIso φ
  obtain ⟨K, hK, hsF₀, hsG₀, f', hf'_tr, htr_hom, hf'_hom⟩ := exists_strictSheafEdge_areHomotopic f
  let tr : nerve (Opens (ULift.{u + 1} X))ᵒᵖ ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
    eO.hom ▷ Δ[1] ≫ strictKanArrowDiagram K hK
  let F₀ : (Opens X)ᵒᵖ ⥤ SSet.{u} := prodIntervalIncl _ 0 ⋙ K
  let G₀ : (Opens X)ᵒᵖ ⥤ SSet.{u} := prodIntervalIncl _ 1 ⋙ K
  have hF₀ : ∀ V, (F₀.obj V).KanComplex := fun _ ↦ hK _
  have hG₀ : ∀ V, (G₀.obj V).KanComplex := fun _ ↦ hK _
  let F' := sheafOfDiagram _ hsF₀
  let G' := sheafOfDiagram _ hsG₀
  have hf' : IsNConnective ⊤ f' := (isNConnective_iff_of_areHomotopic hf'_hom ⊤).1 hf
  -- Strict stalk cone of `K` at `x`:
  let eNhds := nerveOpLiftIso (nhdsOrderIso' x)
  let Q₀ : simplicialRightCone (nerve {V : Opens (ULift.{u + 1} X) // x ∈ V}ᵒᵖ) ⊗
      (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
    simplicialRightConeFunctor.map eNhds.hom ▷ Δ[1] ≫
      strictKanArrowCone ((openNhdsInclusion x.down).prod (𝟭 (ULift.{u} (Fin 2))) ⋙ K) fun _ ↦ hK _
  have hQ₀_base : simplicialRightConeDiagram.app _ ▷ Δ[1] ≫ Q₀ = openNhdsNerve x ▷ Δ[1] ≫ tr := by
    dsimp only [Q₀, tr]
    rw [← Category.assoc, ← comp_whiskerRight, ← simplicialRightConeDiagram.naturality,
      comp_whiskerRight, Category.assoc, strictKanArrowCone_base, ← strictKanArrowDiagram_restrict,
      ← Category.assoc, ← Category.assoc, ← comp_whiskerRight, ← comp_whiskerRight]
    rfl
  obtain ⟨hQ₀_0, hQ₀_1⟩ : IsColimitDiagram (ι₀ ≫ Q₀) ∧ IsColimitDiagram (ι₁ ≫ Q₀) :=
    isColimitDiagram_ends_strictStalkCone x K hK
  -- Reduce `IsStalkEquivalence f x` to `IsIso (homMk stalk_f)`:
  let FInfKan : KanCat.{u} :=
    ⟨colimit (openNhdsInclusion x.down ⋙ F₀), kanComplex_colimit_of_filtered _ fun _ ↦ hK _⟩
  let GInfKan : KanCat.{u} :=
    ⟨colimit (openNhdsInclusion x.down ⋙ G₀), kanComplex_colimit_of_filtered _ fun _ ↦ hK _⟩
  let stalkHom : FInfKan ⟶ GInfKan :=
    ObjectProperty.homMk (colimMap (Functor.whiskerLeft (openNhdsInclusion x.down)
      (prodIntervalTransformation K)))
  let stalk_f : Edge (spaces.ofKan FInfKan) (spaces.ofKan GInfKan) := spacesEdgeOfHom stalkHom
  have hQ₀_apex : transformationEdge Q₀ (simplicialRightConeVertex _) =
      SSet.yonedaEquiv.symm stalk_f.edge := by
    have h1 : transformationEdge Q₀ (simplicialRightConeVertex _) =
        lift (SSet.const (simplicialRightConeVertex _)) (𝟙 _) ≫
          strictKanArrowCone ((openNhdsInclusion x.down).prod (𝟭 (ULift.{u} (Fin 2))) ⋙ K)
            fun _ ↦ hK _ := by
      rw [transformationEdge, ← Category.assoc, lift_whiskerRight, SSet.const_comp,
        simplicialRightConeVertex_map]
    rw [h1, lift_apex_strictKanArrowCone]
    rfl
  suffices hStalkIso : IsIso (homMk stalk_f) by
    have : FunctorToTypes.Small.{u} (nerve {V : Opens (ULift.{u + 1} X) // x ∈ V}ᵒᵖ) :=
      small_nhds' x
    obtain ⟨Q, hQ⟩ := exists_isStalkTransformation f x
    refine hQ.isStalkEquivalence_iff.2 ?_
    refine (isEquivalenceEdge_transformationEdge_iff_of_isColimitDiagram ?_ hQ.2 hQ.3 hQ₀_0 hQ₀_1).2 ?_
    · rw [hQ.base, hQ₀_base]
      exact htr_hom.comp_left _
    · rw [hQ₀_apex]
      exact isIso_homMk_of_edge_eq' stalk_f _ (Equiv.apply_symm_apply _ _).symm hStalkIso
  -- Prove `IsIso (homMk stalk_f)` by `isIso_homMk_of_contractible_fibres`:
  refine isIso_homMk_of_contractible_fibres stalk_f fun y ↦ ?_
  -- Lift `y : G_∞ _⦋0⦌` to a section `s₀ : (G₀.obj (op U₀.1)) _⦋0⦌` for some `U₀ ∋ x.down`:
  have hColim0 : IsColimit ((SSet.evaluation.obj (op ⦋0⦌)).mapCocone
      (colimit.cocone (openNhdsInclusion x.down ⋙ G₀))) :=
    isColimitOfPreserves (SSet.evaluation.obj (op ⦋0⦌)) (colimit.isColimit _)
  obtain ⟨U₀_op, s₀, hs₀⟩ := Types.jointly_surjective_of_isColimit hColim0 y
  let U : Opens (ULift.{u + 1} X) := φ.symm U₀_op.unop.1
  have hxU : x ∈ U := U₀_op.unop.2
  have hφU : φ U = U₀_op.unop.1 := φ.apply_symm_apply _
  have hG'U : sheafValue G' U = spaces.ofKan ((strictKanDiagram G₀ hG₀).obj (op (φ U))) := by
    rw [sheafValue, sheafDiagram_sheafOfDiagram]; exact strictPresheafDiagram_vertex _ G₀ hG₀ U
  let s : (sheafSections G' U) _⦋0⦌ :=
    (eqToIso (congrArg (fun v ↦ (spaces.vertexEquiv v).obj) hG'U)).inv.app (op ⦋0⦌)
      ((G₀.map (eqToHom (congrArg op hφU.symm))).app (op ⦋0⦌) s₀)
  -- Fibre of `f'` over `s` via `FibreLocalFillers`:
  obtain ⟨t, ht, h, hh⟩ := exists_edge_isFinal_infSheaves G' s
  obtain ⟨P⟩ := nonempty_slicePullback isCartesianFibration_arrowTarget_sheavesOfSpace_spaces h
  let x₀ := overcategoryVertex (f'.map (infSheaves U spaces.{u}))
  let E := sheafFibre P f'
  let sq_shv : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) :=
    P.objectSquare x₀
  -- Restrict `sq_shv` to `K_U := nerve {V // x ∈ V ∧ V ≤ U}ᵒᵖ` and take colimit via `spaceColimitCone K_U`:
  let K_U := nerve {V : Opens (ULift.{u + 1} X) // x ∈ V ∧ V ≤ U}ᵒᵖ
  have : FunctorToTypes.Small.{u} K_U := small_nhdsSub x U
  have hK_U_filt : IsKappaFiltered K_U Cardinal.aleph0.{u} := isKappaFiltered_nhdsSub x hxU
  let inclU : K_U ⟶ nerve (Opens (ULift.{u + 1} X))ᵒᵖ := nhdsSubToNhdsNerve x U ≫ openNhdsNerve x
  let dSq : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (ihom K_U).obj spaces.{u} :=
    sq_shv ≫ (sheavesOfSpace (ULift.{u + 1} X) spaces.{u}).ι ≫ (MonoidalClosed.pre inclU).app spaces.{u}
  let q : simplicialRightCone K_U ⟶ (ihom ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])).obj spaces.{u} :=
    spaceColimitCone K_U ≫ (MonoidalClosed.pre dSq).app spaces.{u}
  have hpre_eval {A B : SSet.{u + 1}} (m : A ⟶ B) (a : A _⦋0⦌) :
      (MonoidalClosed.pre m).app spaces.{u} ≫ evalAtVertex a spaces.{u} =
        evalAtVertex (m.app (op ⦋0⦌) a) spaces.{u} := by
    rw [comp_evalAtVertex a ((MonoidalClosed.pre m).app spaces.{u}),
      ← Category.id_comp ((MonoidalClosed.pre m).app spaces.{u}), uncurry_pre_app,
      uncurry_id_eq_ev, ← Category.assoc, lift_whiskerRight, SSet.const_comp,
      ← uncurry_id_eq_ev, ← comp_evalAtVertex (m.app (op ⦋0⦌) a) (𝟙 _), Category.id_comp]
  have hq_eval (a : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) _⦋0⦌) :
      q ≫ evalAtVertex a spaces.{u} =
        spaceColimitCone K_U ≫ evalAtVertex (dSq.app (op ⦋0⦌) a) spaces.{u} := by
    dsimp only [q]
    rw [Category.assoc, hpre_eval]
  have hq_colim (a : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) _⦋0⦌) :
      IsColimitDiagram (q ≫ evalAtVertex a spaces.{u}) := by
    rw [hq_eval]
    exact (isColimitDiagram_functorSpaces_iff _).1 (isColimitDiagram_spaceColimitCone K_U) _
  -- Base of `q` at any vertex `k : K_U _⦋0⦌` is `sq_shv ≫ sheafEvaluation k`:
  have hq_base (k : K_U _⦋0⦌) :
      (functionSpaceVertexEquiv _ _).symm ((simplicialRightConeDiagram.app K_U ≫ q).app (op ⦋0⦌) k) =
        sq_shv ≫ sheafEvaluation spaces.{u} (nerveEquiv k).unop.1 :=
    stalk_q_base x U sq_shv k
  -- Therefore `SInf := colimitConeApex q` is an `IsPullbackSquare`:
  let SInf : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ spaces.{u} :=
    (functionSpaceVertexEquiv _ _).symm (colimitConeApex q)
  have hSInf_pb : IsPullbackSquare SInf := by
    have h := hK_U_filt.isPullbackSquare_comp_of_pointwise_colimitDiagram
      (𝟙 ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])) q hq_colim (fun k ↦ by
        rw [Category.id_comp, hq_base k]
        exact (isPullbackSquare_sheavesOfSpace_iff admitsFiniteColimits_op_spaces _).1
          (P.isPullbackSquare_objectSquare x₀) (nerveEquiv k).unop.1)
    rwa [Category.id_comp] at h
  -- Identify the four corners and four edges of `SInf`:
  have hSInf_eval (a : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) _⦋0⦌) :
      SInf.app (op ⦋0⦌) a = colimitConeApex (q ≫ evalAtVertex a spaces.{u}) := by
    have h1 : SInf.app (op ⦋0⦌) a = (evalAtVertex a spaces.{u}).app (op ⦋0⦌) (colimitConeApex q) := by
      have h := evalAtVertex_functionSpaceVertexEquiv SInf a
      rw [Equiv.apply_symm_apply] at h
      exact h.symm
    exact h1.trans (by
      rw [colimitConeApex, colimitConeApex, ← SSet.yonedaEquiv_comp, Category.assoc])
  -- Helper: the base of `q ≫ evalAtVertex a` is `inclU ≫ sheafDiagram (sq_shv(a))`:
  have hq_eval_base (a : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) _⦋0⦌) :
      simplicialRightConeDiagram.app K_U ≫ q ≫ evalAtVertex a spaces.{u} =
        inclU ≫ sheafDiagram (sq_shv.app (op ⦋0⦌) a) :=
    stalk_q_eval_base x U sq_shv a
  -- `(0, 0)` corner of `SInf` is final (`E_x`):
  obtain ⟨hsq00, hsq10⟩ : sq_shv.app (op ⦋0⦌) (squareShapeVertex 0 0) = E ∧
      sq_shv.app (op ⦋0⦌) (squareShapeVertex 1 0) = t := objectSquare_corners P x₀
  have hE_x_fin : IsFinal spaces.{u} (SInf.app (op ⦋0⦌) (squareShapeVertex 0 0)) := by
    rw [hSInf_eval]
    refine isFinal_colimit_of_local_boundary_fillers E hxU (fun k V hVU g z hz ↦
      hf'.exists_local_boundary_filler_sheafFibre ht P le_top hVU g hz) ?_ (hq_colim _)
    rw [hq_eval_base, hsq00]; exact Category.assoc _ _ _
  have ht_x_fin : IsFinal spaces.{u} (SInf.app (op ⦋0⦌) (squareShapeVertex 1 0)) := by
    rw [hSInf_eval]
    refine isFinal_colimit_of_isFinal_sheaf ht hxU ?_ (hq_colim _)
    rw [hq_eval_base, hsq10]; exact Category.assoc _ _ _
  -- Extract the four sides of `SInf`:
  let iRight : (Δ[1] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] :=
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1))
  obtain ⟨xa, xb, ac, bc, hSInf_sides, hac_edge, hbc_edge⟩ := squareSide_endpoints SInf
  -- Compare the right edge cone `c₁` of `q` with the restricted strict stalk cone `c₂` from `Q₀`:
  let c₁ : simplicialRightCone K_U ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u} :=
    q ≫ (MonoidalClosed.pre iRight).app spaces.{u}
  let Q_U : simplicialRightCone K_U ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
    (simplicialRightConeFunctor.map (nhdsSubToNhdsNerve x U) ▷ Δ[1]) ≫ Q₀
  let c₂ : simplicialRightCone K_U ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u} :=
    curry ((β_ (Δ[1] : SSet.{u + 1}) (simplicialRightCone K_U)).hom ≫ Q_U)
  have hc₁_colim : IsColimitDiagram c₁ := by
    refine (isColimitDiagram_functorSpaces_iff _).2 fun i ↦ ?_
    dsimp only [c₁]
    rw [Category.assoc, hpre_eval]
    exact hq_colim _
  have hc₂_colim : IsColimitDiagram c₂ :=
    isColimitDiagram_arrowCone_reindex (isCofinal_nhdsSubToNhdsNerve x hxU) Q₀ hQ₀_0 hQ₀_1
  -- Show `c₁` and `c₂` have the exact same base `K_U ⟶ Fun(Δ[1], spaces)`:
  have hc_base_eq : simplicialRightConeDiagram.app K_U ≫ c₁ =
      simplicialRightConeDiagram.app K_U ≫ c₂ := by
    have hR : iRight ≫ sq_shv = SSet.yonedaEquiv.symm (f'.map (infSheaves U spaces.{u})).edge :=
      (P.yonedaEquiv_symm_overVertexEdgeStruct x₀).symm.trans
        (congrArg SSet.yonedaEquiv.symm (overVertexEdgeStruct_overcategoryVertex _))
    simpa only [c₁, c₂, Q_U, q, Category.assoc] using
      stalk_right_cone_base_eq x U f' sq_shv tr hf'_tr Q₀ hQ₀_base hR
  -- Apply `exists_arrowColimitIsoSquare` at `v_U := posetOpVertex ⟨U, hxU, le_rfl⟩`:
  let v_U : K_U _⦋0⦌ := posetOpVertex (⟨U, hxU, le_rfl⟩ : {V : Opens (ULift.{u + 1} X) // x ∈ V ∧ V ≤ U})
  have hApex_c₁ : (functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) spaces.{u}).symm (colimitConeApex c₁) =
      iRight ≫ SInf :=
    colimitConeApex_pre q iRight
  have hApex_c₂ : (functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) spaces.{u}).symm (colimitConeApex c₂) =
      SSet.yonedaEquiv.symm stalk_f.edge :=
    (colimitConeApex_arrowCone_reindex (nhdsSubToNhdsNerve x U) Q₀).trans hQ₀_apex
  obtain ⟨s₂, bb', cc', hs₂', hbb'Iso, hcc'Iso, hcompat⟩ :=
    exists_arrowColimitIsoSquare hc_base_eq hc₁_colim hc₂_colim v_U
  -- Transport `bb'`, `cc'` along the equalities `hApex_c₁`, `hApex_c₂`:
  have he₁_eq : (Edge.mk' (SSet.yonedaEquiv
      ((functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) spaces.{u}).symm (colimitConeApex c₁)))).edge =
      bc.edge := by
    rw [hApex_c₁, hbc_edge]; rfl
  have he₂_eq : (Edge.mk' (SSet.yonedaEquiv
      ((functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) spaces.{u}).symm (colimitConeApex c₂)))).edge =
      stalk_f.edge := by
    rw [hApex_c₂, Equiv.apply_symm_apply]; rfl
  have he₁_src : spaces.{u}.δ (1 : Fin 2) (Edge.mk' (SSet.yonedaEquiv
      ((functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) spaces.{u}).symm (colimitConeApex c₁)))).edge =
      SInf.app (op ⦋0⦌) (squareShapeVertex 0 1) := by
    rw [he₁_eq]; exact bc.src_eq
  have he₁_tgt : spaces.{u}.δ (0 : Fin 2) (Edge.mk' (SSet.yonedaEquiv
      ((functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) spaces.{u}).symm (colimitConeApex c₁)))).edge =
      SInf.app (op ⦋0⦌) (squareShapeVertex 1 1) := by
    rw [he₁_eq]; exact bc.tgt_eq
  have he₂_src : spaces.{u}.δ (1 : Fin 2) (Edge.mk' (SSet.yonedaEquiv
      ((functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) spaces.{u}).symm (colimitConeApex c₂)))).edge =
      spaces.ofKan FInfKan := by
    rw [he₂_eq]; exact stalk_f.src_eq
  have he₂_tgt : spaces.{u}.δ (0 : Fin 2) (Edge.mk' (SSet.yonedaEquiv
      ((functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) spaces.{u}).symm (colimitConeApex c₂)))).edge =
      spaces.ofKan GInfKan := by
    rw [he₂_eq]; exact stalk_f.tgt_eq
  let bb : Edge (SInf.app (op ⦋0⦌) (squareShapeVertex 0 1)) (spaces.ofKan FInfKan) :=
    bb'.ofEq he₁_src he₂_src
  let cc : Edge (SInf.app (op ⦋0⦌) (squareShapeVertex 1 1)) (spaces.ofKan GInfKan) :=
    cc'.ofEq he₁_tgt he₂_tgt
  have hbbIso : IsIso (homMk bb) := isIso_homMk_of_edge_eq' bb' bb rfl hbb'Iso
  have hccIso : IsIso (homMk cc) := isIso_homMk_of_edge_eq' cc' cc rfl hcc'Iso
  have hs₂ : IsSquareWithSides s₂ bc bb cc stalk_f :=
    ⟨(congrArg SSet.yonedaEquiv.symm he₁_eq.symm).trans hs₂'.left, hs₂'.top, hs₂'.bottom,
      (congrArg SSet.yonedaEquiv.symm he₂_eq.symm).trans hs₂'.right⟩
  -- Pick `ac' : Edge t_x G_∞` representing `homMk ac ≫ homMk cc`:
  obtain ⟨ac', hac'⟩ := exists_edge_of_homotopyCategory_hom (homMk ac ≫ homMk cc)
  -- Form pullback square `s₃` of `(ac', stalk_f)` in `spaces`:
  obtain ⟨x', s₃, xa', xb', hx'_fin, hs₃_pb, hs₃⟩ := exists_isPullbackSquare_of_isoSides hSInf_pb
    hE_x_fin ht_x_fin hSInf_sides hs₂ hbbIso hccIso hac'.symm
  -- Finally, show `∀ m, mapπ₀ (spacesHom ac').hom m = π₀.mk y`:
  refine ⟨x', SInf.app (op ⦋0⦌) (squareShapeVertex 1 0), hx'_fin, ht_x_fin, s₃, xa', xb', ac',
    hs₃_pb, hs₃, fun m ↦ ?_⟩
  simpa only [eqToIso_refl, Iso.refl_inv, NatTrans.id_app, types_id_apply] using
    stalk_bottom_pi0_eq K hK hsG₀ x U hxU hφU hs₀ ht h hG'U hh sq_shv (P.objectSquare_one x₀)
      q hq_base SInf rfl hSInf_eval ht_x_fin ac hac_edge rfl stalk_f c₁ c₂ rfl Q₀ rfl rfl
      hc_base_eq hApex_c₂ he₁_tgt he₂_tgt cc' hcompat ac' hac' m

end StalkHelpers

end StalkEquivalences

/-! #### Hypercompleteness of skyscraper sheaves and stage sheaves -/

section SkyscraperHypercompleteness

open MorphismProperty

set_option backward.isDefEq.respectTransparency false

private theorem rightFibrations_fatOvercategoryProjection' {K C : SSet.{u + 1}} [C.Quasicategory]
    (p : K ⟶ C) : rightFibrations (fatOvercategoryProjection p) :=
  (isRightFibration_iff_rightFibrations _).1 (isRightFibration_fatOvercategoryProjection p)

/-- Yoneda isomorphism of simplicial sets from a natural family of probe equivalences. -/
private def ssetIsoOfProbeEquiv {X Y : SSet.{u + 1}}
    (e : ∀ M : SSet.{u + 1}, (M ⟶ X) ≃ (M ⟶ Y))
    (hnat : ∀ {N M : SSet.{u + 1}} (u : N ⟶ M) (f : M ⟶ X), e N (u ≫ f) = u ≫ e M f) :
    X ≅ Y where
  hom := e X (𝟙 X)
  inv := (e Y).symm (𝟙 Y)
  hom_inv_id := by
    apply (e X).injective
    rw [hnat, Equiv.apply_symm_apply, Category.comp_id]
  inv_hom_id := by
    rw [← hnat, Category.comp_id, Equiv.apply_symm_apply]

private theorem comp_ssetIsoOfProbeEquiv_hom {X Y M : SSet.{u + 1}}
    (e : ∀ N : SSet.{u + 1}, (N ⟶ X) ≃ (N ⟶ Y))
    (hnat : ∀ {N₁ N₂ : SSet.{u + 1}} (u : N₁ ⟶ N₂) (f : N₂ ⟶ X), e N₁ (u ≫ f) = u ≫ e N₂ f)
    (f : M ⟶ X) :
    f ≫ (ssetIsoOfProbeEquiv e hnat).hom = e M f := by
  change f ≫ e X (𝟙 X) = e M f
  rw [← hnat, Category.comp_id]

private theorem sectionSpaceHomEquiv_comp_eqToHom {B X Y T : SSet.{u + 1}} (p : X ⟶ Y)
    {b₁ b₂ : B ⟶ Y} (h : b₁ = b₂) (s : T ⟶ sectionSpace p b₁) :
    (sectionSpaceHomEquiv p b₂ T (s ≫ eqToHom (congrArg (sectionSpace p) h))).val =
      (sectionSpaceHomEquiv p b₁ T s).val := by
  subst h; simp

private theorem sectionSpaceHomEquiv_comp_comp_eqToHom {B X Y T U : SSet.{u + 1}} (p : X ⟶ Y)
    {b₁ b₂ : B ⟶ Y} (h : b₁ = b₂) (s : T ⟶ U) (t : U ⟶ sectionSpace p b₁) :
    (sectionSpaceHomEquiv p b₂ T (s ≫ t ≫ eqToHom (congrArg (sectionSpace p) h))).val =
      (sectionSpaceHomEquiv p b₁ T (s ≫ t)).val := by
  subst h; simp

private theorem sectionSpaceRestriction_postcompose' {A B E₁ E₂ S : SSet.{u + 1}}
    (p₁ : E₁ ⟶ S) (p₂ : E₂ ⟶ S) (Φ : E₁ ⟶ E₂) (hΦ : Φ ≫ p₂ = p₁)
    (g : B ⟶ S) (k : A ⟶ B) :
    sectionSpaceRestriction k p₁ g ≫ sectionSpacePostcompose p₁ p₂ Φ hΦ (k ≫ g) =
      sectionSpacePostcompose p₁ p₂ Φ hΦ g ≫ sectionSpaceRestriction k p₂ g :=
  sectionSpaceRestriction_postcompose (P := Over.mk p₁) (Q := Over.mk p₂) (Over.homMk Φ hΦ) g k

/-- Maps `M ⋄ Δ[0] ⟶ X` sending `Δ[0]` to `y` biject with cylinders `M ⊗ Δ[1] ⟶ X` sending
`M × {1}` to `y`. -/
private def fatJoinPointEquiv (M X : SSet.{u + 1}) (y : X _⦋0⦌) :
    { f : fatJoin M (Δ[0] : SSet.{u + 1}) ⟶ X // fatJoinInr M Δ[0] ≫ f = SSet.const y } ≃
      { h : M ⊗ (Δ[1] : SSet.{u + 1}) ⟶ X // SSet.ι₁ ≫ h = SSet.const y } where
  toFun f :=
    let ptM : M ⟶ M ⊗ (Δ[0] : SSet.{u + 1}) := lift (𝟙 M) (stdSimplex.isTerminalObj₀.from M)
    ⟨(ptM ▷ Δ[1]) ≫ fatJoinCylinder M Δ[0] ≫ f.val, by
      rw [SSet.ι₁_comp_assoc, ι₁_fatJoinCylinder_assoc, f.property, SSet.comp_const, SSet.comp_const]⟩
  invFun h :=
    ⟨fatJoin.desc (SSet.ι₀ ≫ h.val) ((fst M (Δ[0] : SSet.{u + 1}) ▷ Δ[1]) ≫ h.val) (SSet.const y)
      (by rw [SSet.ι₀_comp_assoc])
      (by rw [SSet.ι₁_comp_assoc, h.property, SSet.comp_const, SSet.comp_const]),
      fatJoin.inr_desc _ _ _ _ _⟩
  left_inv f := by
    apply Subtype.ext
    apply fatJoin.hom_ext
    · rw [fatJoin.inl_desc]
      let ptM : M ⟶ M ⊗ (Δ[0] : SSet.{u + 1}) := lift (𝟙 M) (stdSimplex.isTerminalObj₀.from M)
      change SSet.ι₀ ≫ (ptM ▷ Δ[1]) ≫ fatJoinCylinder M Δ[0] ≫ f.val = fatJoinInl M Δ[0] ≫ f.val
      rw [SSet.ι₀_comp_assoc, ι₀_fatJoinCylinder_assoc, lift_fst_assoc, Category.id_comp]
    · rw [fatJoin.cylinder_desc]
      let ptM : M ⟶ M ⊗ (Δ[0] : SSet.{u + 1}) := lift (𝟙 M) (stdSimplex.isTerminalObj₀.from M)
      have hfp : fst M (Δ[0] : SSet.{u + 1}) ≫ ptM = 𝟙 (M ⊗ (Δ[0] : SSet.{u + 1})) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, lift_fst, Category.comp_id, Category.id_comp]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      change (fst M (Δ[0] : SSet.{u + 1}) ▷ Δ[1]) ≫ (ptM ▷ Δ[1]) ≫
        fatJoinCylinder M Δ[0] ≫ f.val = fatJoinCylinder M Δ[0] ≫ f.val
      rw [← comp_whiskerRight_assoc, hfp, id_whiskerRight, Category.id_comp]
    · rw [fatJoin.inr_desc, f.property]
  right_inv h := by
    apply Subtype.ext
    let ptM : M ⟶ M ⊗ (Δ[0] : SSet.{u + 1}) := lift (𝟙 M) (stdSimplex.isTerminalObj₀.from M)
    change (ptM ▷ Δ[1]) ≫ fatJoinCylinder M Δ[0] ≫ fatJoin.desc _ _ _ _ _ = h.val
    rw [fatJoin.cylinder_desc, ← comp_whiskerRight_assoc, lift_fst, id_whiskerRight, Category.id_comp]

/-- Universal property of `X^{/y}` in terms of cylinders `M ⊗ Δ[1] ⟶ X` ending at `y`. -/
private def fatOvercategoryPointHomEquiv {X : SSet.{u + 1}} (y : X _⦋0⦌) (M : SSet.{u + 1}) :
    (M ⟶ fatOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) ≃
      { h : M ⊗ (Δ[1] : SSet.{u + 1}) ⟶ X // SSet.ι₁ ≫ h = SSet.const y } :=
  (fatOvercategoryHomEquiv (SSet.const y) M).trans (fatJoinPointEquiv M X y)

private theorem fatOvercategoryPointHomEquiv_ι₀ {X : SSet.{u + 1}} (y : X _⦋0⦌) {M : SSet.{u + 1}}
    (f : M ⟶ fatOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) :
    SSet.ι₀ ≫ (fatOvercategoryPointHomEquiv y M f).val =
      f ≫ fatOvercategoryProjection (SSet.const y) := by
  rw [fatOvercategoryProjection_homEquiv]
  change SSet.ι₀ ≫ (lift (𝟙 M) (stdSimplex.isTerminalObj₀.from M) ▷ Δ[1]) ≫
    fatJoinCylinder M Δ[0] ≫ (fatOvercategoryHomEquiv (SSet.const y) M f).val = _
  rw [SSet.ι₀_comp_assoc, ι₀_fatJoinCylinder_assoc, lift_fst_assoc, Category.id_comp]

private theorem fatOvercategoryPointHomEquiv_naturality {X M N : SSet.{u + 1}} (y : X _⦋0⦌)
    (g : N ⟶ M) (f : M ⟶ fatOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) :
    (fatOvercategoryPointHomEquiv y N (g ≫ f)).val =
      (g ▷ Δ[1]) ≫ (fatOvercategoryPointHomEquiv y M f).val := by
  change (lift (𝟙 N) (stdSimplex.isTerminalObj₀.from N) ▷ Δ[1]) ≫ fatJoinCylinder N Δ[0] ≫
      (fatOvercategoryHomEquiv (SSet.const y) N (g ≫ f)).val =
    (g ▷ Δ[1]) ≫ (lift (𝟙 M) (stdSimplex.isTerminalObj₀.from M) ▷ Δ[1]) ≫
      fatJoinCylinder M Δ[0] ≫ (fatOvercategoryHomEquiv (SSet.const y) M f).val
  rw [fatOvercategoryHomEquiv_naturality, fatJoin.cylinder_map_assoc,
    ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
  congr 2

private theorem fatOvercategoryPointHomEquiv_change {X Y M : SSet.{u + 1}} (y : X _⦋0⦌)
    (q : X ⟶ Y) (f : M ⟶ fatOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) :
    (fatOvercategoryPointHomEquiv (q.app (op ⦋0⦌) y) M
      (f ≫ fatOvercategoryChange (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X) (𝟙 Δ[0]) q
        (by rw [Category.id_comp, SSet.const_comp]))).val =
      (fatOvercategoryPointHomEquiv y M f).val ≫ q := by
  change (lift (𝟙 M) (stdSimplex.isTerminalObj₀.from M) ▷ Δ[1]) ≫ fatJoinCylinder M Δ[0] ≫
      (fatOvercategoryHomEquiv _ M _).val = _
  rw [fatOvercategoryHomEquiv_change, fatJoin.map_id, Category.id_comp, ← Category.assoc,
    ← Category.assoc]
  rfl

private theorem range_le_fullSubcategory_of_cylinder {C M : SSet.{u + 1}}
    (P : C.HomotopyCategory → Prop) {h : M ⊗ (Δ[1] : SSet.{u + 1}) ⟶ C}
    {f₀ : M ⟶ (fullSubcategory C P).toSSet} {z : (fullSubcategory C P).toSSet _⦋0⦌}
    (h0 : SSet.ι₀ ≫ h = f₀ ≫ (fullSubcategory C P).ι)
    (h1 : SSet.ι₁ ≫ h = SSet.const ((fullSubcategory C P).ι.app (op ⦋0⦌) z)) :
    Subcomplex.range h ≤ fullSubcategory C P := by
  refine range_le_fullSubcategory_of_vertices _ _ fun ⟨m, t⟩ ↦ ?_
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  fin_cases i
  · have hι₀ : (SSet.ι₀ : M ⟶ M ⊗ Δ[1]).app (op ⦋0⦌) m = (m, stdSimplex.obj₀Equiv.symm 0) := by
      apply Prod.ext rfl
      apply SSet.stdSimplex.ext; intro j; fin_cases j; rfl
    have hv : h.app (op ⦋0⦌) (m, stdSimplex.obj₀Equiv.symm 0) =
        (fullSubcategory C P).ι.app (op ⦋0⦌) (f₀.app (op ⦋0⦌) m) := by
      rw [← hι₀]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h0 (op ⦋0⦌)) m
    exact (mem_fullSubcategory_obj_zero P _).1 (hv ▸ (f₀.app (op ⦋0⦌) m).property)
  · have hι₁ : (SSet.ι₁ : M ⟶ M ⊗ Δ[1]).app (op ⦋0⦌) m = (m, stdSimplex.obj₀Equiv.symm 1) := by
      apply Prod.ext rfl
      apply SSet.stdSimplex.ext; intro j; fin_cases j; rfl
    have hv : h.app (op ⦋0⦌) (m, stdSimplex.obj₀Equiv.symm 1) =
        (fullSubcategory C P).ι.app (op ⦋0⦌) z := by
      rw [← hι₁]
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋0⦌)) m).trans ?_
      rw [← Equiv.apply_symm_apply SSet.yonedaEquiv m, ← SSet.yonedaEquiv_comp,
        SSet.comp_const, SSet.yonedaEquiv_const]
    exact (mem_fullSubcategory_obj_zero P _).1 (hv ▸ z.property)

/-- The fat overcategory of a full subcategory is the pullback of the ambient fat overcategory. -/
private theorem fatOvercategory_fullSubcategory_isPullback {C : SSet.{u + 1}}
    (P : C.HomotopyCategory → Prop) (z : (fullSubcategory C P).toSSet _⦋0⦌) :
    let U := fullSubcategory C P
    let zC : C _⦋0⦌ := U.ι.app (op ⦋0⦌) z
    let chg : fatOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ U.toSSet) ⟶
        fatOvercategory (SSet.const zC : (Δ[0] : SSet.{u + 1}) ⟶ C) :=
      fatOvercategoryChange (SSet.const z) (𝟙 Δ[0]) U.ι (by rw [Category.id_comp, SSet.const_comp])
    IsPullback chg (fatOvercategoryProjection (SSet.const z))
      (fatOvercategoryProjection (SSet.const zC)) U.ι := by
  intro U zC chg
  have hcomm : chg ≫ fatOvercategoryProjection (SSet.const zC) =
      fatOvercategoryProjection (SSet.const z) ≫ U.ι :=
    fatOvercategoryChange_projection _ _ _ _
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hcomm ?_ ?_ ?_ ?_)
  · intro s
    let h := (fatOvercategoryPointHomEquiv zC s.pt s.fst).val
    have hh0 : SSet.ι₀ ≫ h = s.snd ≫ U.ι :=
      (fatOvercategoryPointHomEquiv_ι₀ zC s.fst).trans s.condition
    have hh1 : SSet.ι₁ ≫ h = SSet.const zC := (fatOvercategoryPointHomEquiv zC s.pt s.fst).property
    have hrange : Subcomplex.range h ≤ U := range_le_fullSubcategory_of_cylinder P hh0 hh1
    let hU : s.pt ⊗ Δ[1] ⟶ U.toSSet := Subcomplex.lift h hrange
    have hhU1 : SSet.ι₁ ≫ hU = SSet.const z := by
      apply (cancel_mono U.ι).1
      rw [Category.assoc, Subcomplex.lift_ι, hh1, SSet.const_comp]
    exact (fatOvercategoryPointHomEquiv z s.pt).symm ⟨hU, hhU1⟩
  · intro s
    apply (fatOvercategoryPointHomEquiv zC s.pt).injective
    apply Subtype.ext
    rw [fatOvercategoryPointHomEquiv_change, Equiv.apply_symm_apply]
    exact Subcomplex.lift_ι _ (range_le_fullSubcategory_of_cylinder P
      ((fatOvercategoryPointHomEquiv_ι₀ zC s.fst).trans s.condition)
      (fatOvercategoryPointHomEquiv zC s.pt s.fst).property)
  · intro s
    apply (cancel_mono U.ι).1
    rw [← fatOvercategoryPointHomEquiv_ι₀, Category.assoc, Equiv.apply_symm_apply]
    change (SSet.ι₀ ≫ Subcomplex.lift _ (range_le_fullSubcategory_of_cylinder P
      ((fatOvercategoryPointHomEquiv_ι₀ zC s.fst).trans s.condition)
      (fatOvercategoryPointHomEquiv zC s.pt s.fst).property)) ≫ U.ι = s.snd ≫ U.ι
    rw [Category.assoc, Subcomplex.lift_ι]
    exact (fatOvercategoryPointHomEquiv_ι₀ zC s.fst).trans s.condition
  · intro s m hm1 _
    apply (fatOvercategoryPointHomEquiv z s.pt).injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply]
    apply (cancel_mono U.ι).1
    rw [Subcomplex.lift_ι, ← fatOvercategoryPointHomEquiv_change, hm1]

/-- Probe equivalence for `(Fun(A, C))^{/const K₀} ≅ Fun(A, C^{/K₀})`. -/
private def fatOvercategoryConstIhomProbeEquiv (A C : SSet.{u + 1}) (K₀ : C _⦋0⦌) (M : SSet.{u + 1}) :
    let z₀ : ((ihom A).obj C) _⦋0⦌ := functionSpaceVertexEquiv A C (SSet.const K₀)
    (M ⟶ fatOvercategory (SSet.const z₀ : (Δ[0] : SSet.{u + 1}) ⟶ (ihom A).obj C)) ≃
      (M ⟶ (ihom A).obj (fatOvercategory (SSet.const K₀ : (Δ[0] : SSet.{u + 1}) ⟶ C))) := by
  intro z₀
  have hz₀ : ∀ {N : SSet.{u + 1}},
      uncurry (SSet.const z₀ : N ⟶ (ihom A).obj C) = SSet.const K₀ := by
    intro N
    rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from N) z₀,
      show SSet.const z₀ = SSet.yonedaEquiv.symm z₀ from (SSet.yonedaEquiv_symm_zero z₀).symm,
      uncurry_natural_left, uncurry_functionSpaceVertex', whiskerLeft_fst_assoc, SSet.comp_const]
  exact
    { toFun f := curry ((fatOvercategoryPointHomEquiv K₀ (A ⊗ M)).symm
        ⟨(α_ A M Δ[1]).hom ≫ uncurry (fatOvercategoryPointHomEquiv z₀ M f).val, by
          rw [← Category.assoc,
            show SSet.ι₁ ≫ (α_ A M Δ[1]).hom = A ◁ SSet.ι₁ by
              apply CartesianMonoidalCategory.hom_ext
              · simp
              · apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const],
            ← uncurry_natural_left, (fatOvercategoryPointHomEquiv z₀ M f).property]
          exact hz₀⟩)
      invFun g := (fatOvercategoryPointHomEquiv z₀ M).symm
        ⟨curry ((α_ A M Δ[1]).inv ≫ (fatOvercategoryPointHomEquiv K₀ (A ⊗ M) (uncurry g)).val), by
          apply uncurry_injective
          rw [uncurry_natural_left, uncurry_curry, ← Category.assoc,
            show (A ◁ SSet.ι₁) ≫ (α_ A M Δ[1]).inv = SSet.ι₁ by
              apply CartesianMonoidalCategory.hom_ext
              · apply CartesianMonoidalCategory.hom_ext <;> simp
              · simp [SSet.comp_const],
            (fatOvercategoryPointHomEquiv K₀ (A ⊗ M) (uncurry g)).property]
          exact hz₀.symm⟩
      left_inv f := by
        apply (fatOvercategoryPointHomEquiv z₀ M).injective
        apply Subtype.ext
        rw [Equiv.apply_symm_apply]
        apply uncurry_injective
        rw [uncurry_curry, uncurry_curry, Equiv.apply_symm_apply, Iso.inv_hom_id_assoc]
      right_inv g := by
        apply uncurry_injective
        rw [uncurry_curry]
        apply (fatOvercategoryPointHomEquiv K₀ (A ⊗ M)).injective
        apply Subtype.ext
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        dsimp only
        rw [uncurry_curry, Iso.hom_inv_id_assoc] }

private theorem fatOvercategoryConstIhomProbeEquiv_naturality (A C : SSet.{u + 1}) (K₀ : C _⦋0⦌)
    {N M : SSet.{u + 1}} (u : N ⟶ M)
    (f : M ⟶ fatOvercategory (SSet.const (functionSpaceVertexEquiv A C (SSet.const K₀)) :
      (Δ[0] : SSet.{u + 1}) ⟶ (ihom A).obj C)) :
    fatOvercategoryConstIhomProbeEquiv A C K₀ N (u ≫ f) =
      u ≫ fatOvercategoryConstIhomProbeEquiv A C K₀ M f := by
  apply uncurry_injective
  rw [uncurry_natural_left]
  dsimp only [fatOvercategoryConstIhomProbeEquiv, Equiv.coe_fn_mk]
  rw [uncurry_curry, uncurry_curry]
  apply (fatOvercategoryPointHomEquiv K₀ (A ⊗ N)).injective
  apply Subtype.ext
  rw [Equiv.apply_symm_apply]
  dsimp only
  rw [fatOvercategoryPointHomEquiv_naturality, fatOvercategoryPointHomEquiv_naturality,
    Equiv.apply_symm_apply]
  dsimp only
  rw [uncurry_natural_left, associator_naturality_middle_assoc]

/-- For a constant diagram `const K₀ : A ⟶ C`, `(Fun(A, C))^{/const K₀} ≅ Fun(A, C^{/K₀})` over
`Fun(A, C)`. -/
private def fatOvercategory_const_ihomIso (A C : SSet.{u + 1}) (K₀ : C _⦋0⦌) :
    let z₀ : ((ihom A).obj C) _⦋0⦌ := functionSpaceVertexEquiv A C (SSet.const K₀)
    fatOvercategory (SSet.const z₀ : (Δ[0] : SSet.{u + 1}) ⟶ (ihom A).obj C) ≅
      (ihom A).obj (fatOvercategory (SSet.const K₀ : (Δ[0] : SSet.{u + 1}) ⟶ C)) :=
  ssetIsoOfProbeEquiv (fatOvercategoryConstIhomProbeEquiv A C K₀)
    (fatOvercategoryConstIhomProbeEquiv_naturality A C K₀)

private theorem fatOvercategory_const_ihomIso_projection (A C : SSet.{u + 1}) (K₀ : C _⦋0⦌) :
    let z₀ : ((ihom A).obj C) _⦋0⦌ := functionSpaceVertexEquiv A C (SSet.const K₀)
    (fatOvercategory_const_ihomIso A C K₀).hom ≫
        (ihom A).map (fatOvercategoryProjection (SSet.const K₀ : (Δ[0] : SSet.{u + 1}) ⟶ C)) =
      fatOvercategoryProjection (SSet.const z₀ : (Δ[0] : SSet.{u + 1}) ⟶ (ihom A).obj C) := by
  intro z₀
  apply uncurry_injective
  rw [MonoidalClosed.uncurry_natural_right]
  have h1 : (fatOvercategory_const_ihomIso A C K₀).hom =
      fatOvercategoryConstIhomProbeEquiv A C K₀ _ (𝟙 _) := rfl
  rw [h1]
  dsimp only [fatOvercategoryConstIhomProbeEquiv, Equiv.coe_fn_mk]
  rw [uncurry_curry, ← fatOvercategoryPointHomEquiv_ι₀, Equiv.apply_symm_apply,
    ← Category.assoc,
    show SSet.ι₀ ≫ (α_ A (fatOvercategory (SSet.const z₀)) Δ[1]).hom = A ◁ SSet.ι₀ by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const],
    ← uncurry_natural_left, fatOvercategoryPointHomEquiv_ι₀, Category.id_comp]

/-- Probe equivalence for `sectionSpace ((ihom A).map p) (curry g) ≅ sectionSpace p g`. -/
private def sectionSpaceIhomProbeEquiv {A B X Y : SSet.{u + 1}} (p : X ⟶ Y) (g : A ⊗ B ⟶ Y)
    (T : SSet.{u + 1}) :
    (T ⟶ sectionSpace ((ihom A).map p) (curry g)) ≃ (T ⟶ sectionSpace p g) :=
  ((sectionSpaceHomEquiv ((ihom A).map p) (curry g) T).trans
    ({ toFun s := ⟨(α_ A B T).hom ≫ uncurry s.val, by
        rw [Category.assoc, ← MonoidalClosed.uncurry_natural_right, s.property,
          uncurry_natural_left, uncurry_curry, ← Category.assoc]
        exact congrArg (· ≫ g) (by apply CartesianMonoidalCategory.hom_ext <;> simp)⟩
       invFun s := ⟨curry ((α_ A B T).inv ≫ s.val), by
        apply uncurry_injective
        rw [MonoidalClosed.uncurry_natural_right, uncurry_curry, Category.assoc, s.property,
          uncurry_natural_left, uncurry_curry, ← Category.assoc]
        exact congrArg (· ≫ g) (by apply CartesianMonoidalCategory.hom_ext <;> simp)⟩
       left_inv s := by
        apply Subtype.ext; dsimp only; apply uncurry_injective
        rw [uncurry_curry, Iso.inv_hom_id_assoc]
       right_inv s := by
        apply Subtype.ext; dsimp only; rw [uncurry_curry, Iso.hom_inv_id_assoc] } :
      { s : B ⊗ T ⟶ (ihom A).obj X // s ≫ (ihom A).map p = fst B T ≫ curry g } ≃
        { s : (A ⊗ B) ⊗ T ⟶ X // s ≫ p = fst (A ⊗ B) T ≫ g })).trans
    (sectionSpaceHomEquiv p g T).symm

private theorem sectionSpaceIhomProbeEquiv_naturality {A B X Y T' T : SSet.{u + 1}}
    (p : X ⟶ Y) (g : A ⊗ B ⟶ Y) (u : T' ⟶ T)
    (s : T ⟶ sectionSpace ((ihom A).map p) (curry g)) :
    sectionSpaceIhomProbeEquiv p g T' (u ≫ s) = u ≫ sectionSpaceIhomProbeEquiv p g T s := by
  apply (sectionSpaceHomEquiv p g T').injective
  apply Subtype.ext
  rw [sectionSpaceHomEquiv_comp_parameter]
  dsimp only [sectionSpaceIhomProbeEquiv, Equiv.trans_apply, Equiv.coe_fn_mk]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  dsimp only
  rw [sectionSpaceHomEquiv_comp_parameter, uncurry_natural_left, associator_naturality_right_assoc]

/-- Sections of `(ihom A).map p` over `curry g` are canonically isomorphic to sections of `p` over `g`. -/
private def sectionSpace_ihom_iso {A B X Y : SSet.{u + 1}} (p : X ⟶ Y) (g : A ⊗ B ⟶ Y) :
    sectionSpace ((ihom A).map p) (curry g) ≅ sectionSpace p g :=
  ssetIsoOfProbeEquiv (sectionSpaceIhomProbeEquiv p g) (sectionSpaceIhomProbeEquiv_naturality p g)

private theorem sectionSpace_ihom_iso_restriction {A B B' X Y : SSet.{u + 1}} (p : X ⟶ Y)
    (g : A ⊗ B ⟶ Y) (k : B' ⟶ B) :
    sectionSpaceRestriction k ((ihom A).map p) (curry g) ≫
        eqToHom (congrArg (sectionSpace ((ihom A).map p)) (curry_natural_left k g).symm) ≫
        (sectionSpace_ihom_iso p ((A ◁ k) ≫ g)).hom =
      (sectionSpace_ihom_iso p g).hom ≫ sectionSpaceRestriction (A ◁ k) p g := by
  let T := sectionSpace ((ihom A).map p) (curry g)
  apply (sectionSpaceHomEquiv p ((A ◁ k) ≫ g) T).injective
  apply Subtype.ext
  have hcur : k ≫ curry g = curry ((A ◁ k) ≫ g) := (curry_natural_left k g).symm
  have hL : (sectionSpaceHomEquiv p ((A ◁ k) ≫ g) T
      ((sectionSpaceRestriction k ((ihom A).map p) (curry g) ≫
        eqToHom (congrArg (sectionSpace ((ihom A).map p)) hcur)) ≫
        (sectionSpace_ihom_iso p ((A ◁ k) ≫ g)).hom)).val =
      (α_ A B' T).hom ≫ uncurry ((k ▷ T) ≫
        (sectionSpaceHomEquiv ((ihom A).map p) (curry g) T (𝟙 T)).val) := by
    dsimp only [sectionSpace_ihom_iso]
    rw [comp_ssetIsoOfProbeEquiv_hom]
    dsimp only [sectionSpaceIhomProbeEquiv, Equiv.trans_apply, Equiv.coe_fn_mk]
    rw [Equiv.apply_symm_apply]
    dsimp only
    rw [sectionSpaceHomEquiv_comp_eqToHom _ hcur,
      ← Category.id_comp (sectionSpaceRestriction k ((ihom A).map p) (curry g)),
      sectionSpaceHomEquiv_comp_restriction]
  have hR : (sectionSpaceHomEquiv p ((A ◁ k) ≫ g) T
      ((sectionSpace_ihom_iso p g).hom ≫ sectionSpaceRestriction (A ◁ k) p g)).val =
      ((A ◁ k) ▷ T) ≫ (α_ A B T).hom ≫
        uncurry (sectionSpaceHomEquiv ((ihom A).map p) (curry g) T (𝟙 T)).val := by
    rw [sectionSpaceHomEquiv_comp_restriction]
    have h1 : (sectionSpace_ihom_iso p g).hom = sectionSpaceIhomProbeEquiv p g T (𝟙 T) := rfl
    rw [h1]
    dsimp only [sectionSpaceIhomProbeEquiv, Equiv.trans_apply, Equiv.coe_fn_mk]
    rw [Equiv.apply_symm_apply]
  have hL' : (sectionSpaceHomEquiv p ((A ◁ k) ≫ g) T
      (sectionSpaceRestriction k ((ihom A).map p) (curry g) ≫
        eqToHom (congrArg (sectionSpace ((ihom A).map p)) hcur) ≫
        (sectionSpace_ihom_iso p ((A ◁ k) ≫ g)).hom)).val =
      (α_ A B' T).hom ≫ uncurry ((k ▷ T) ≫
        (sectionSpaceHomEquiv ((ihom A).map p) (curry g) T (𝟙 T)).val) := by
    refine (congrArg (fun f ↦ (sectionSpaceHomEquiv p ((A ◁ k) ≫ g) T f).val)
      (Category.assoc _ _ _).symm).trans hL
  rw [hL', hR, uncurry_natural_left, associator_naturality_middle_assoc]

/-- The skyscraper sheaf of spaces at `x : CoherentSpaceU.{u}` with Kan complex fiber `K`. -/
private def skyKanSheaf (x : CoherentSpaceU.{u}) (K : SSet.{u}) [K.KanComplex] :
    (sheavesOfSpace (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
  sheafOfDiagram _
    ((isSimplicialPresheafSheaf_iff_isSheaf (Homeomorph.ulift.{u + 1, u} (X := CoherentSpaceU.{u}))
        (skyKanPresheaf x K) (kanComplex_skyKanPresheaf x)).1
      (isSimplicialPresheafSheaf_skyKanPresheaf x))

private theorem skyKanDiagram_restrict_openNhds (x : CoherentSpaceU.{u}) (K : SSet.{u}) [K.KanComplex] :
    openNhdsNerve (ULift.up x) ≫ sheafDiagram (skyKanSheaf x K) =
      SSet.const (spaces.ofKan ⟨propSSetPower True K, kanComplex_propSSetPower True⟩) := by
  let Ktrue : KanCat.{u} := ⟨propSSetPower True K, kanComplex_propSSetPower True⟩
  rw [skyKanSheaf, sheafDiagram_sheafOfDiagram]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
  change (ordinaryToSimplicialNerve KanCat.{u}).app d _ =
    (spaces.{u}.map (SimplexCategory.const ⦋d.unop.len⦌ ⦋0⦌ 0).op) (spaces.ofKan Ktrue)
  have hrhs : (spaces.{u}.map (SimplexCategory.const ⦋d.unop.len⦌ ⦋0⦌ 0).op) (spaces.ofKan Ktrue) =
      (ordinaryToSimplicialNerve KanCat.{u}).app d
        ((Functor.const (Fin (d.unop.len + 1))).obj Ktrue) := by
    have hnat := ConcreteCategory.congr_hom
      ((ordinaryToSimplicialNerve KanCat.{u}).naturality (SimplexCategory.const ⦋d.unop.len⦌ ⦋0⦌ 0).op)
      (nerveVertex Ktrue)
    exact hnat.symm.trans (congrArg ((ordinaryToSimplicialNerve KanCat.{u}).app d)
      (ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ by
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        exact (nerveVertex Ktrue).map_id 0)))
  rw [hrhs]
  refine congrArg ((ordinaryToSimplicialNerve KanCat.{u}).app d) ?_
  have hobj (i : Fin (d.unop.len + 1)) :
      ((strictKanDiagram (skyKanPresheaf x K) (kanComplex_skyKanPresheaf x)).obj
        (op ((Homeomorph.ulift.{u + 1, u}).opensCongr (s.obj i).unop.1))) = Ktrue := by
    have hx : x ∈ (Homeomorph.ulift.{u + 1, u}).opensCongr (s.obj i).unop.1 := (s.obj i).unop.2
    have hp : (x ∈ (Homeomorph.ulift.{u + 1, u}).opensCongr (s.obj i).unop.1) = True :=
      propext ⟨fun _ ↦ trivial, fun _ ↦ hx⟩
    exact ObjectProperty.FullSubcategory.ext (congrArg (fun p ↦ propSSetPower p K) hp)
  refine ComposableArrows.ext hobj fun i hi ↦ ?_
  apply ObjectProperty.hom_ext
  have hEq : ∀ {p q : Prop} (hp : p = True) (hq : q = True) (hpq : q → p),
      ({ app := fun _ ↦ TypeCat.ofHom fun f (h : PLift q) ↦ f ⟨hpq h.down⟩
         naturality := fun _ _ _ ↦ rfl } : propSSetPower p K ⟶ propSSetPower q K) =
      eqToHom (congrArg (fun r ↦ propSSetPower r K) hp) ≫
        𝟙 (propSSetPower True K) ≫ eqToHom (congrArg (fun r ↦ propSSetPower r K) hq).symm := by
    rintro p q rfl rfl hpq
    apply SSet.hom_ext; intro e; apply ConcreteCategory.hom_ext; intro f; funext h; rfl
  have hx0 : (x ∈ (Homeomorph.ulift.{u + 1, u}).opensCongr (s.obj ⟨i, Nat.lt_of_lt_of_le hi (Nat.le_succ _)⟩).unop.1) = True :=
    propext ⟨fun _ ↦ trivial, fun _ ↦ (s.obj ⟨i, Nat.lt_of_lt_of_le hi (Nat.le_succ _)⟩).unop.2⟩
  have hx1 : (x ∈ (Homeomorph.ulift.{u + 1, u}).opensCongr (s.obj ⟨i + 1, Nat.succ_lt_succ hi⟩).unop.1) = True :=
    propext ⟨fun _ ↦ trivial, fun _ ↦ (s.obj ⟨i + 1, Nat.succ_lt_succ hi⟩).unop.2⟩
  have h := hEq hx0 hx1 (fun h' ↦ leOfHom (s.map' i (i + 1)).unop h')
  have hmap : ∀ {A B : KanCat.{u}} (hAB : A = B),
      (eqToHom hAB).hom = eqToHom (congrArg ObjectProperty.FullSubcategory.obj hAB) := by
    rintro A _ rfl; rfl
  refine h.trans ?_
  change _ =
    ((eqToHom (hobj ⟨i, Nat.lt_of_lt_of_le hi (Nat.le_succ _)⟩)).hom ≫
      𝟙 Ktrue.obj ≫ (eqToHom (hobj ⟨i + 1, Nat.succ_lt_succ hi⟩).symm).hom)
  rw [hmap, hmap]

private theorem skyKanDiagram_vertex_notMem (x : CoherentSpaceU.{u}) (K : SSet.{u}) [K.KanComplex]
    {U : Opens (ULift.{u + 1} CoherentSpaceU.{u})} (hxU : ULift.up x ∉ U) :
    (sheafDiagram (skyKanSheaf x K)).app (op ⦋0⦌) (posetOpVertex U) =
      spaces.ofKan ⟨propSSetPower False K, kanComplex_propSSetPower False⟩ := by
  rw [skyKanSheaf, sheafDiagram_sheafOfDiagram, strictPresheafDiagram_vertex]
  have hp : (x ∈ (Homeomorph.ulift.{u + 1, u}).opensCongr U) = False :=
    propext ⟨hxU, False.elim⟩
  exact congrArg spaces.ofKan (ObjectProperty.FullSubcategory.ext (congrArg (fun p ↦ propSSetPower p K) hp))

/-- Glues four compatible morphisms on the ranges of four monomorphisms into a morphism on their
union subcomplex. -/
private theorem exists_map_from_four_ranges {X Y Z₁ Z₂ Z₃ Z₄ : SSet.{u + 1}}
    (m₁ : Z₁ ⟶ X) (m₂ : Z₂ ⟶ X) (m₃ : Z₃ ⟶ X) (m₄ : Z₄ ⟶ X)
    (hm₁ : ∀ d, Function.Injective (m₁.app d))
    (hm₂ : ∀ d, Function.Injective (m₂.app d))
    (hm₃ : ∀ d, Function.Injective (m₃.app d))
    (hm₄ : ∀ d, Function.Injective (m₄.app d))
    (g₁ : Z₁ ⟶ Y) (g₂ : Z₂ ⟶ Y) (g₃ : Z₃ ⟶ Y) (g₄ : Z₄ ⟶ Y)
    (h12 : ∀ {d} {x₁} {x₂}, m₁.app d x₁ = m₂.app d x₂ → g₁.app d x₁ = g₂.app d x₂)
    (h13 : ∀ {d} {x₁} {x₃}, m₁.app d x₁ = m₃.app d x₃ → g₁.app d x₁ = g₃.app d x₃)
    (h14 : ∀ {d} {x₁} {x₄}, m₁.app d x₁ = m₄.app d x₄ → g₁.app d x₁ = g₄.app d x₄)
    (h23 : ∀ {d} {x₂} {x₃}, m₂.app d x₂ = m₃.app d x₃ → g₂.app d x₂ = g₃.app d x₃)
    (h24 : ∀ {d} {x₂} {x₄}, m₂.app d x₂ = m₄.app d x₄ → g₂.app d x₂ = g₄.app d x₄)
    (h34 : ∀ {d} {x₃} {x₄}, m₃.app d x₃ = m₄.app d x₄ → g₃.app d x₃ = g₄.app d x₄) :
    let L : X.Subcomplex :=
      ((Subcomplex.range m₁ ⊔ Subcomplex.range m₂) ⊔ Subcomplex.range m₃) ⊔ Subcomplex.range m₄
    ∃ fL : L.toSSet ⟶ Y,
      (∀ d x₁ (h : m₁.app d x₁ ∈ L.obj d), fL.app d ⟨m₁.app d x₁, h⟩ = g₁.app d x₁) ∧
      (∀ d x₂ (h : m₂.app d x₂ ∈ L.obj d), fL.app d ⟨m₂.app d x₂, h⟩ = g₂.app d x₂) ∧
      (∀ d x₃ (h : m₃.app d x₃ ∈ L.obj d), fL.app d ⟨m₃.app d x₃, h⟩ = g₃.app d x₃) ∧
      (∀ d x₄ (h : m₄.app d x₄ ∈ L.obj d), fL.app d ⟨m₄.app d x₄, h⟩ = g₄.app d x₄) := by
  intro L
  let R₁ := Subcomplex.range m₁
  let R₂ := Subcomplex.range m₂
  let R₃ := Subcomplex.range m₃
  let R₄ := Subcomplex.range m₄
  classical
  let fL_app (d : SimplexCategoryᵒᵖ) (s : L.obj d) : Y.obj d :=
    if h1 : s.1 ∈ R₁.obj d then g₁.app d (Classical.choose h1)
    else if h2 : s.1 ∈ R₂.obj d then g₂.app d (Classical.choose h2)
    else if h3 : s.1 ∈ R₃.obj d then g₃.app d (Classical.choose h3)
    else g₄.app d (Classical.choose (show s.1 ∈ R₄.obj d from by
      rcases s.2 with ((h | h) | h) | h
      · exact (h1 h).elim
      · exact (h2 h).elim
      · exact (h3 h).elim
      · exact h))
  have hfL1 (d : SimplexCategoryᵒᵖ) (x₁ : Z₁.obj d) (hs : m₁.app d x₁ ∈ L.obj d) :
      fL_app d ⟨m₁.app d x₁, hs⟩ = g₁.app d x₁ := by
    have h1 : m₁.app d x₁ ∈ R₁.obj d := ⟨x₁, rfl⟩
    dsimp only [fL_app]
    rw [dite_eq_left h1, hm₁ d (Classical.choose_spec h1)]
  have hfL2 (d : SimplexCategoryᵒᵖ) (x₂ : Z₂.obj d) (hs : m₂.app d x₂ ∈ L.obj d) :
      fL_app d ⟨m₂.app d x₂, hs⟩ = g₂.app d x₂ := by
    dsimp only [fL_app]
    by_cases h1 : m₂.app d x₂ ∈ R₁.obj d
    · rw [dite_eq_left h1]; exact h12 (Classical.choose_spec h1)
    · rw [dite_eq_right h1]
      have h2 : m₂.app d x₂ ∈ R₂.obj d := ⟨x₂, rfl⟩
      rw [dite_eq_left h2, hm₂ d (Classical.choose_spec h2)]
  have hfL3 (d : SimplexCategoryᵒᵖ) (x₃ : Z₃.obj d) (hs : m₃.app d x₃ ∈ L.obj d) :
      fL_app d ⟨m₃.app d x₃, hs⟩ = g₃.app d x₃ := by
    dsimp only [fL_app]
    by_cases h1 : m₃.app d x₃ ∈ R₁.obj d
    · rw [dite_eq_left h1]; exact h13 (Classical.choose_spec h1)
    · rw [dite_eq_right h1]
      by_cases h2 : m₃.app d x₃ ∈ R₂.obj d
      · rw [dite_eq_left h2]; exact h23 (Classical.choose_spec h2)
      · rw [dite_eq_right h2]
        have h3 : m₃.app d x₃ ∈ R₃.obj d := ⟨x₃, rfl⟩
        rw [dite_eq_left h3, hm₃ d (Classical.choose_spec h3)]
  have hfL4 (d : SimplexCategoryᵒᵖ) (x₄ : Z₄.obj d) (hs : m₄.app d x₄ ∈ L.obj d) :
      fL_app d ⟨m₄.app d x₄, hs⟩ = g₄.app d x₄ := by
    dsimp only [fL_app]
    by_cases h1 : m₄.app d x₄ ∈ R₁.obj d
    · rw [dite_eq_left h1]; exact h14 (Classical.choose_spec h1)
    · rw [dite_eq_right h1]
      by_cases h2 : m₄.app d x₄ ∈ R₂.obj d
      · rw [dite_eq_left h2]; exact h24 (Classical.choose_spec h2)
      · rw [dite_eq_right h2]
        by_cases h3 : m₄.app d x₄ ∈ R₃.obj d
        · rw [dite_eq_left h3]; exact h34 (Classical.choose_spec h3)
        · rw [dite_eq_right h3]
          have h4 : m₄.app d x₄ ∈ R₄.obj d := ⟨x₄, rfl⟩
          exact congrArg (g₄.app d) (hm₄ d (Classical.choose_spec (show m₄.app d x₄ ∈ R₄.obj d from h4)))
  refine ⟨{ app := fun d ↦ TypeCat.ofHom (fL_app d)
            naturality := fun d₁ d₂ φ ↦ ConcreteCategory.hom_ext _ _ fun ⟨s, hs⟩ ↦ by
              rcases hs with ((⟨x₁, rfl⟩ | ⟨x₂, rfl⟩) | ⟨x₃, rfl⟩) | ⟨x₄, rfl⟩
              · have hm : X.map φ (m₁.app d₁ x₁) = m₁.app d₂ (Z₁.map φ x₁) :=
                  (ConcreteCategory.congr_hom (m₁.naturality φ) x₁).symm
                let s₁ : L.obj d₁ := ⟨m₁.app d₁ x₁, Or.inl (Or.inl (Or.inl ⟨x₁, rfl⟩))⟩
                have hsub : L.toSSet.map φ s₁ = ⟨m₁.app d₂ (Z₁.map φ x₁),
                    Or.inl (Or.inl (Or.inl ⟨_, rfl⟩))⟩ := Subtype.ext hm
                change fL_app d₂ (L.toSSet.map φ s₁) = Y.map φ (fL_app d₁ s₁)
                rw [hsub, hfL1, hfL1]
                exact ConcreteCategory.congr_hom (g₁.naturality φ) x₁
              · have hm : X.map φ (m₂.app d₁ x₂) = m₂.app d₂ (Z₂.map φ x₂) :=
                  (ConcreteCategory.congr_hom (m₂.naturality φ) x₂).symm
                let s₂ : L.obj d₁ := ⟨m₂.app d₁ x₂, Or.inl (Or.inl (Or.inr ⟨x₂, rfl⟩))⟩
                have hsub : L.toSSet.map φ s₂ = ⟨m₂.app d₂ (Z₂.map φ x₂),
                    Or.inl (Or.inl (Or.inr ⟨_, rfl⟩))⟩ := Subtype.ext hm
                change fL_app d₂ (L.toSSet.map φ s₂) = Y.map φ (fL_app d₁ s₂)
                rw [hsub, hfL2, hfL2]
                exact ConcreteCategory.congr_hom (g₂.naturality φ) x₂
              · have hm : X.map φ (m₃.app d₁ x₃) = m₃.app d₂ (Z₃.map φ x₃) :=
                  (ConcreteCategory.congr_hom (m₃.naturality φ) x₃).symm
                let s₃ : L.obj d₁ := ⟨m₃.app d₁ x₃, Or.inl (Or.inr ⟨x₃, rfl⟩)⟩
                have hsub : L.toSSet.map φ s₃ = ⟨m₃.app d₂ (Z₃.map φ x₃),
                    Or.inl (Or.inr ⟨_, rfl⟩)⟩ := Subtype.ext hm
                change fL_app d₂ (L.toSSet.map φ s₃) = Y.map φ (fL_app d₁ s₃)
                rw [hsub, hfL3, hfL3]
                exact ConcreteCategory.congr_hom (g₃.naturality φ) x₃
              · have hm : X.map φ (m₄.app d₁ x₄) = m₄.app d₂ (Z₄.map φ x₄) :=
                  (ConcreteCategory.congr_hom (m₄.naturality φ) x₄).symm
                let s₄ : L.obj d₁ := ⟨m₄.app d₁ x₄, Or.inr ⟨x₄, rfl⟩⟩
                have hsub : L.toSSet.map φ s₄ = ⟨m₄.app d₂ (Z₄.map φ x₄),
                    Or.inr ⟨_, rfl⟩⟩ := Subtype.ext hm
                change fL_app d₂ (L.toSSet.map φ s₄) = Y.map φ (fL_app d₁ s₄)
                rw [hsub, hfL4, hfL4]
                exact ConcreteCategory.congr_hom (g₄.naturality φ) x₄ },
    hfL1, hfL2, hfL3, hfL4⟩

/-- Helper for Claim 1: given four compatible maps on the four faces `(B ⊗ K') ⊗ Δ[1]`,
`(B ⊗ M) × {0}`, `(B ⊗ M) × {1}`, and `(A₀ ⊗ M) ⊗ Δ[1]` of `(B ⊗ M) ⊗ Δ[1]`, where every
vertex outside `A₀` at `t = 1` maps to a final object `b₀` of `spaces.{u}`, there exists a global
extension `H : (B ⊗ M) ⊗ Δ[1] ⟶ spaces.{u}`. -/
private theorem exists_cylinder_extension_of_four_pieces
    (x : CoherentSpaceU.{u})
    (Z_P : nerve (Opens (ULift.{u + 1} CoherentSpaceU.{u}))ᵒᵖ ⟶ spaces.{u})
    (b₀ : spaces.{u} _⦋0⦌) (hb₀ : IsFinal spaces.{u} b₀)
    (hZ_notMem : ∀ {U : Opens (ULift.{u + 1} CoherentSpaceU.{u})},
      ULift.up x ∉ U → Z_P.app (op ⦋0⦌) (posetOpVertex U) = b₀)
    {K' M : SSet.{u + 1}} (i : K' ⟶ M) [Mono i]
    (F₀ : nerve (Opens (ULift.{u + 1} CoherentSpaceU.{u}))ᵒᵖ ⊗ M ⟶ spaces.{u})
    (H_A : (nerve {V : Opens (ULift.{u + 1} CoherentSpaceU.{u}) // ULift.up x ∈ V}ᵒᵖ ⊗ M) ⊗
      (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u})
    (H_K : (nerve (Opens (ULift.{u + 1} CoherentSpaceU.{u}))ᵒᵖ ⊗ K') ⊗
      (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u})
    (hHA0 : SSet.ι₀ ≫ H_A = (openNhdsNerve (ULift.up x) ▷ M) ≫ F₀)
    (hHA1 : SSet.ι₁ ≫ H_A =
      fst (nerve {V : Opens (ULift.{u + 1} CoherentSpaceU.{u}) // ULift.up x ∈ V}ᵒᵖ) M ≫
        openNhdsNerve (ULift.up x) ≫ Z_P)
    (hHK0 : SSet.ι₀ ≫ H_K =
      (nerve (Opens (ULift.{u + 1} CoherentSpaceU.{u}))ᵒᵖ ◁ i) ≫ F₀)
    (hHK1 : SSet.ι₁ ≫ H_K =
      fst (nerve (Opens (ULift.{u + 1} CoherentSpaceU.{u}))ᵒᵖ) K' ≫ Z_P)
    (hHKA : ((openNhdsNerve (ULift.up x) ▷ K') ▷ Δ[1]) ≫ H_K =
      ((nerve {V : Opens (ULift.{u + 1} CoherentSpaceU.{u}) // ULift.up x ∈ V}ᵒᵖ ◁ i) ▷ Δ[1]) ≫ H_A) :
    let B := nerve (Opens (ULift.{u + 1} CoherentSpaceU.{u}))ᵒᵖ
    let A₀ := nerve {V : Opens (ULift.{u + 1} CoherentSpaceU.{u}) // ULift.up x ∈ V}ᵒᵖ
    let j : A₀ ⟶ B := openNhdsNerve (ULift.up x)
    ∃ H : (B ⊗ M) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u},
      ((B ◁ i) ▷ Δ[1]) ≫ H = H_K ∧
      SSet.ι₀ ≫ H = F₀ ∧
      SSet.ι₁ ≫ H = fst B M ≫ Z_P ∧
      ((j ▷ M) ▷ Δ[1]) ≫ H = H_A := by
  intro B A₀ j
  have hj_inj : ∀ d, Function.Injective (j.app d) := fun d a₁ a₂ h ↦ by
    apply ComposableArrows.ext (fun k ↦ ?_) (fun k hk ↦ Subsingleton.elim _ _)
    have hk := congrArg (fun c : ComposableArrows (Opens (ULift.{u + 1} CoherentSpaceU.{u}))ᵒᵖ d.unop.len ↦
      (c.obj k).unop) h
    exact congrArg op (Subtype.ext hk)
  have hi_inj : ∀ d, Function.Injective (i.app d) := fun d ↦ (mono_iff_injective (i.app d)).1 inferInstance
  let m₁ : (B ⊗ K') ⊗ (Δ[1] : SSet.{u + 1}) ⟶ (B ⊗ M) ⊗ Δ[1] := (B ◁ i) ▷ Δ[1]
  let m₂ : B ⊗ M ⟶ (B ⊗ M) ⊗ (Δ[1] : SSet.{u + 1}) := SSet.ι₀
  let m₃ : B ⊗ M ⟶ (B ⊗ M) ⊗ (Δ[1] : SSet.{u + 1}) := SSet.ι₁
  let m₄ : (A₀ ⊗ M) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ (B ⊗ M) ⊗ Δ[1] := (j ▷ M) ▷ Δ[1]
  let L : ((B ⊗ M) ⊗ (Δ[1] : SSet.{u + 1})).Subcomplex :=
    ((Subcomplex.range m₁ ⊔ Subcomplex.range m₂) ⊔ Subcomplex.range m₃) ⊔ Subcomplex.range m₄
  have hm₁ : ∀ d, Function.Injective (m₁.app d) := fun d ⟨⟨b₁, k₁⟩, t₁⟩ ⟨⟨b₂, k₂⟩, t₂⟩ hEq ↦ by
    have hb : b₁ = b₂ := congrArg (fun p ↦ p.1.1) hEq
    have hk : k₁ = k₂ := hi_inj d (congrArg (fun p ↦ p.1.2) hEq)
    have ht : t₁ = t₂ := congrArg (fun p ↦ p.2) hEq
    subst hb hk ht; rfl
  have hm₂ : ∀ d, Function.Injective (m₂.app d) := fun d _ _ hEq ↦ congrArg Prod.fst hEq
  have hm₃ : ∀ d, Function.Injective (m₃.app d) := fun d _ _ hEq ↦ congrArg Prod.fst hEq
  have hm₄ : ∀ d, Function.Injective (m₄.app d) := fun d ⟨⟨a₁, m₁'⟩, t₁⟩ ⟨⟨a₂, m₂'⟩, t₂⟩ hEq ↦ by
    have ha : a₁ = a₂ := hj_inj d (congrArg (fun p ↦ p.1.1) hEq)
    have hm : m₁' = m₂' := congrArg (fun p ↦ p.1.2) hEq
    have ht : t₁ = t₂ := congrArg (fun p ↦ p.2) hEq
    subst ha hm ht; rfl
  have h12 : ∀ {d} {x₁ : ((B ⊗ K') ⊗ Δ[1]).obj d} {x₂ : (B ⊗ M).obj d},
      m₁.app d x₁ = m₂.app d x₂ → H_K.app d x₁ = F₀.app d x₂ := by
    intro d ⟨⟨b, k⟩, t⟩ ⟨b', m'⟩ hEq
    have hb : b = b' := congrArg (fun p ↦ p.1.1) hEq
    have hm : i.app d k = m' := congrArg (fun p ↦ p.1.2) hEq
    have ht : t = (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (B ⊗ M) ⟶ Δ[1]).app d (b', m') :=
      congrArg (fun p ↦ p.2) hEq
    subst hb hm ht
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hHK0 d) ((b, k) : (B ⊗ K').obj d)
  have h13 : ∀ {d} {x₁ : ((B ⊗ K') ⊗ Δ[1]).obj d} {x₃ : (B ⊗ M).obj d},
      m₁.app d x₁ = m₃.app d x₃ → H_K.app d x₁ = (fst B M ≫ Z_P).app d x₃ := by
    intro d ⟨⟨b, k⟩, t⟩ ⟨b', m'⟩ hEq
    have hb : b = b' := congrArg (fun p ↦ p.1.1) hEq
    have ht : t = (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (B ⊗ M) ⟶ Δ[1]).app d (b', m') :=
      congrArg (fun p ↦ p.2) hEq
    subst hb ht
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hHK1 d) ((b, k) : (B ⊗ K').obj d)
  have h14 : ∀ {d} {x₁ : ((B ⊗ K') ⊗ Δ[1]).obj d} {x₄ : ((A₀ ⊗ M) ⊗ Δ[1]).obj d},
      m₁.app d x₁ = m₄.app d x₄ → H_K.app d x₁ = H_A.app d x₄ := by
    intro d ⟨⟨b, k⟩, t⟩ ⟨⟨a, m'⟩, t'⟩ hEq
    have hb : b = j.app d a := congrArg (fun p ↦ p.1.1) hEq
    have hm : i.app d k = m' := congrArg (fun p ↦ p.1.2) hEq
    have ht : t = t' := congrArg (fun p ↦ p.2) hEq
    subst hb hm ht
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hHKA d) (((a, k), t) : ((A₀ ⊗ K') ⊗ Δ[1]).obj d)
  have h23 : ∀ {d} {x₂ x₃ : (B ⊗ M).obj d}, m₂.app d x₂ = m₃.app d x₃ →
      F₀.app d x₂ = (fst B M ≫ Z_P).app d x₃ := by
    intro d x₂ x₃ hEq
    have ht : (0 : Fin 2) = 1 :=
      congrArg (fun p : ((B ⊗ M) ⊗ Δ[1]).obj d ↦
        (stdSimplex.asOrderHom p.2) (0 : Fin (d.unop.len + 1))) hEq
    exact absurd ht (by decide)
  have h24 : ∀ {d} {x₂ : (B ⊗ M).obj d} {x₄ : ((A₀ ⊗ M) ⊗ Δ[1]).obj d},
      m₂.app d x₂ = m₄.app d x₄ → F₀.app d x₂ = H_A.app d x₄ := by
    intro d ⟨b, m'⟩ ⟨⟨a, m''⟩, t⟩ hEq
    have hb : b = j.app d a := congrArg (fun p ↦ p.1.1) hEq
    have hm : m' = m'' := congrArg (fun p ↦ p.1.2) hEq
    have ht : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (B ⊗ M) ⟶ Δ[1]).app d (b, m') = t :=
      congrArg (fun p ↦ p.2) hEq
    subst hb hm ht
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hHA0 d) ((a, m') : (A₀ ⊗ M).obj d)).symm
  have h34 : ∀ {d} {x₃ : (B ⊗ M).obj d} {x₄ : ((A₀ ⊗ M) ⊗ Δ[1]).obj d},
      m₃.app d x₃ = m₄.app d x₄ → (fst B M ≫ Z_P).app d x₃ = H_A.app d x₄ := by
    intro d ⟨b, m'⟩ ⟨⟨a, m''⟩, t⟩ hEq
    have hb : b = j.app d a := congrArg (fun p ↦ p.1.1) hEq
    have hm : m' = m'' := congrArg (fun p ↦ p.1.2) hEq
    have ht : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (B ⊗ M) ⟶ Δ[1]).app d (b, m') = t :=
      congrArg (fun p ↦ p.2) hEq
    subst hb hm ht
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hHA1 d) ((a, m') : (A₀ ⊗ M).obj d)).symm
  obtain ⟨fL, hfL1, hfL2, hfL3, hfL4⟩ :=
    exists_map_from_four_ranges m₁ m₂ m₃ m₄ hm₁ hm₂ hm₃ hm₄ H_K F₀ (fst B M ≫ Z_P) H_A
      h12 h13 h14 h23 h24 h34
  obtain ⟨H, hH⟩ := hb₀.exists_extension_of_mono L.ι fL
    (fun ⟨⟨v, m⟩, t⟩ ↦ by
      obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
      fin_cases k
      · exact ⟨⟨((v, m), stdSimplex.obj₀Equiv.symm 0), Or.inl (Or.inl (Or.inr ⟨(v, m), rfl⟩))⟩, rfl⟩
      · exact ⟨⟨((v, m), stdSimplex.obj₀Equiv.symm 1), Or.inl (Or.inr ⟨(v, m), rfl⟩)⟩, rfl⟩)
    (fun d c ↦ by
      rcases hcs : c.simplex with ⟨⟨σ, τ⟩, u⟩
      have hu_last : (stdSimplex.asOrderHom u) (Fin.last (d + 1)) = 1 := by
        by_contra hne
        have hu0 : ∀ k : Fin (d + 2), (stdSimplex.asOrderHom u) k = 0 := fun k ↦ by
          have hle : (stdSimplex.asOrderHom u) k ≤ (stdSimplex.asOrderHom u) (Fin.last (d + 1)) :=
            (stdSimplex.asOrderHom u).monotone (Fin.le_last k)
          have hlast0 : (stdSimplex.asOrderHom u) (Fin.last (d + 1)) = 0 := by
            generalize (stdSimplex.asOrderHom u) (Fin.last (d + 1)) = w at hne ⊢
            fin_cases w
            · rfl
            · exact (hne rfl).elim
          rw [hlast0] at hle
          exact le_antisymm hle (Fin.zero_le _)
        apply c.notMem
        refine ⟨⟨((σ, τ), u), Or.inl (Or.inl (Or.inr ⟨(σ, τ), ?_⟩))⟩, hcs.symm⟩
        change ((σ, τ), _) = ((σ, τ), u)
        refine Prod.ext rfl ?_
        apply SSet.stdSimplex.ext; intro k
        exact (hu0 k).symm
      have hσ_notMem : ULift.up x ∉ (σ.obj (Fin.last (d + 1))).unop := by
        intro hxLast
        have hxAll : ∀ k : Fin (d + 2), ULift.up x ∈ (σ.obj k).unop := fun k ↦
          leOfHom (σ.map' k.val (d + 1) (Nat.le_of_lt_succ k.isLt)).unop hxLast
        let σA : A₀ _⦋d + 1⦌ :=
          ComposableArrows.mkOfObjOfMapSucc
            (fun k ↦ op ⟨(σ.obj k).unop, hxAll k⟩)
            (fun k ↦ (homOfLE (leOfHom (σ.map' k.val (k.val + 1)).unop)).op)
        have hjσ : j.app (op ⦋d + 1⦌) σA = σ := by
          apply ComposableArrows.ext (fun k ↦ rfl) (fun k hk ↦ Subsingleton.elim _ _)
        apply c.notMem
        refine ⟨⟨((σ, τ), u), Or.inr ⟨((σA, τ), u), ?_⟩⟩, hcs.symm⟩
        change ((j.app (op ⦋d + 1⦌) σA, τ), u) = ((σ, τ), u)
        rw [hjσ]
      let v_last : B _⦋0⦌ := B.map (SimplexCategory.const ⦋0⦌ ⦋d + 1⦌ (Fin.last (d + 1))).op σ
      let m_last : M _⦋0⦌ := M.map (SimplexCategory.const ⦋0⦌ ⦋d + 1⦌ (Fin.last (d + 1))).op τ
      refine ⟨⟨m₃.app (op ⦋0⦌) (v_last, m_last), Or.inl (Or.inr ⟨(v_last, m_last), rfl⟩)⟩, ?_, ?_⟩
      · change ((v_last, m_last), _) = ((v_last, m_last), _)
        refine Prod.ext rfl ?_
        apply SSet.stdSimplex.ext; intro k
        fin_cases k
        exact hu_last.symm
      · rw [hfL3]
        have hv_eq : v_last = posetOpVertex (σ.obj (Fin.last (d + 1))).unop := ComposableArrows.ext₀ rfl
        change Z_P.app (op ⦋0⦌) v_last = b₀
        rw [hv_eq]
        exact hZ_notMem hσ_notMem)
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x₁
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hH d)
      ⟨m₁.app d x₁, Or.inl (Or.inl (Or.inl ⟨x₁, rfl⟩))⟩).trans (hfL1 d x₁ _)
  · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x₂
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hH d)
      ⟨m₂.app d x₂, Or.inl (Or.inl (Or.inr ⟨x₂, rfl⟩))⟩).trans (hfL2 d x₂ _)
  · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x₃
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hH d)
      ⟨m₃.app d x₃, Or.inl (Or.inr ⟨x₃, rfl⟩)⟩).trans (hfL3 d x₃ _)
  · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x₄
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hH d)
      ⟨m₄.app d x₄, Or.inr ⟨x₄, rfl⟩⟩).trans (hfL4 d x₄ _)

/-- **Claim 1**: Restricting maps into the skyscraper presheaf `Z_P` along the open-neighborhood
sieve `A₀ ↪ B` induces a trivial Kan fibration on fat overcategories:
`Fun(B, 𝒮)^{/Z_P} ⟶ Fun(A₀, 𝒮)^{/Z_P|_{A₀}} ×_{Fun(A₀, 𝒮)} Fun(B, 𝒮)`. -/
private theorem rlp_monomorphisms_fatOvercategory_sieveRestriction
    (x : CoherentSpaceU.{u}) (K : SSet.{u}) [K.KanComplex] :
    let B := nerve (Opens (ULift.{u + 1} CoherentSpaceU.{u}))ᵒᵖ
    let A₀ := nerve {V : Opens (ULift.{u + 1} CoherentSpaceU.{u}) // ULift.up x ∈ V}ᵒᵖ
    let j : A₀ ⟶ B := openNhdsNerve (ULift.up x)
    let Z_P : B ⟶ spaces.{u} := sheafDiagram (skyKanSheaf x K)
    let zP : ((ihom B).obj spaces.{u}) _⦋0⦌ := functionSpaceVertexEquiv B spaces.{u} Z_P
    let z₀ : ((ihom A₀).obj spaces.{u}) _⦋0⦌ := functionSpaceVertexEquiv A₀ spaces.{u} (j ≫ Z_P)
    let chg : fatOvercategory (SSet.const zP : (Δ[0] : SSet.{u + 1}) ⟶ (ihom B).obj spaces.{u}) ⟶
        fatOvercategory (SSet.const z₀ : (Δ[0] : SSet.{u + 1}) ⟶ (ihom A₀).obj spaces.{u}) :=
      fatOvercategoryChange (SSet.const zP) (𝟙 Δ[0]) ((MonoidalClosed.pre j).app spaces.{u})
        (by rw [Category.id_comp, SSet.const_comp, functionSpaceVertexEquiv_pre])
    let Φ : fatOvercategory (SSet.const zP : (Δ[0] : SSet.{u + 1}) ⟶ (ihom B).obj spaces.{u}) ⟶
        pullback (fatOvercategoryProjection (SSet.const z₀)) ((MonoidalClosed.pre j).app spaces.{u}) :=
      pullback.lift chg (fatOvercategoryProjection (SSet.const zP))
        (fatOvercategoryChange_projection _ _ _ _)
    (monomorphisms SSet.{u + 1}).rlp Φ := by
  intro B A₀ j Z_P zP z₀ chg Φ K' M i hi
  have : Mono i := hi
  constructor
  intro top bot sq
  let F₀ : B ⊗ M ⟶ spaces.{u} := uncurry (bot ≫ pullback.snd _ _)
  let H_A : (A₀ ⊗ M) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
    (α_ A₀ M Δ[1]).hom ≫ uncurry (fatOvercategoryPointHomEquiv z₀ M (bot ≫ pullback.fst _ _)).val
  let H_K : (B ⊗ K') ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
    (α_ B K' Δ[1]).hom ≫ uncurry (fatOvercategoryPointHomEquiv zP K' top).val
  have hHA0 : SSet.ι₀ ≫ H_A = (j ▷ M) ≫ F₀ := by
    dsimp only [H_A, F₀]
    rw [← Category.assoc,
      show SSet.ι₀ ≫ (α_ A₀ M Δ[1]).hom = A₀ ◁ SSet.ι₀ by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const],
      ← uncurry_natural_left, fatOvercategoryPointHomEquiv_ι₀, Category.assoc,
      pullback.condition, ← Category.assoc, uncurry_pre_app]
  have hHA1 : SSet.ι₁ ≫ H_A = fst A₀ M ≫ j ≫ Z_P := by
    dsimp only [H_A]
    rw [← Category.assoc,
      show SSet.ι₁ ≫ (α_ A₀ M Δ[1]).hom = A₀ ◁ SSet.ι₁ by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const],
      ← uncurry_natural_left, (fatOvercategoryPointHomEquiv z₀ M _).property,
      ← SSet.comp_const (stdSimplex.isTerminalObj₀.from M) z₀,
      show SSet.const z₀ = SSet.yonedaEquiv.symm z₀ from (SSet.yonedaEquiv_symm_zero z₀).symm,
      uncurry_natural_left, uncurry_functionSpaceVertex', whiskerLeft_fst_assoc]
  have hHK0 : SSet.ι₀ ≫ H_K = (B ◁ i) ≫ F₀ := by
    dsimp only [H_K, F₀]
    rw [← Category.assoc,
      show SSet.ι₀ ≫ (α_ B K' Δ[1]).hom = B ◁ SSet.ι₀ by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const],
      ← uncurry_natural_left, fatOvercategoryPointHomEquiv_ι₀]
    have hbot : top ≫ fatOvercategoryProjection (SSet.const zP) = i ≫ bot ≫ pullback.snd _ _ := by
      have h1 : Φ ≫ pullback.snd _ _ = fatOvercategoryProjection (SSet.const zP) :=
        pullback.lift_snd _ _ _
      rw [← h1, ← Category.assoc, sq.w, Category.assoc]
    rw [hbot, uncurry_natural_left]
  have hHK1 : SSet.ι₁ ≫ H_K = fst B K' ≫ Z_P := by
    dsimp only [H_K]
    rw [← Category.assoc,
      show SSet.ι₁ ≫ (α_ B K' Δ[1]).hom = B ◁ SSet.ι₁ by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const],
      ← uncurry_natural_left, (fatOvercategoryPointHomEquiv zP K' top).property,
      ← SSet.comp_const (stdSimplex.isTerminalObj₀.from K') zP,
      show SSet.const zP = SSet.yonedaEquiv.symm zP from (SSet.yonedaEquiv_symm_zero zP).symm,
      uncurry_natural_left, uncurry_functionSpaceVertex', whiskerLeft_fst_assoc]
  have hHKA : ((j ▷ K') ▷ Δ[1]) ≫ H_K = ((A₀ ◁ i) ▷ Δ[1]) ≫ H_A := by
    dsimp only [H_K, H_A]
    rw [← Category.assoc, ← Category.assoc, associator_naturality_left,
      associator_naturality_middle, Category.assoc, Category.assoc,
      ← uncurry_pre_app, ← uncurry_natural_left]
    congr 2
    have h1 : (fatOvercategoryPointHomEquiv zP K' top).val ≫ (MonoidalClosed.pre j).app spaces.{u} =
        (fatOvercategoryPointHomEquiv z₀ K' (top ≫ chg)).val := by
      have hc := fatOvercategoryPointHomEquiv_change zP ((MonoidalClosed.pre j).app spaces.{u}) top
      have hzEq : ((MonoidalClosed.pre j).app spaces.{u}).app (op ⦋0⦌) zP = z₀ :=
        functionSpaceVertexEquiv_pre j Z_P
      cases hzEq; exact hc.symm
    have h2 : top ≫ chg = i ≫ bot ≫ pullback.fst _ _ := by
      have h1' : Φ ≫ pullback.fst _ _ = chg := pullback.lift_fst _ _ _
      rw [← h1', ← Category.assoc, sq.w, Category.assoc]
    rw [h1, h2, fatOvercategoryPointHomEquiv_naturality]
  let b₀ : spaces.{u} _⦋0⦌ := spaces.ofKan ⟨propSSetPower False K, kanComplex_propSSetPower False⟩
  have hb₀ : IsFinal spaces.{u} b₀ :=
    isFinal_ofKan_of_iso_stdSimplexZero (kanComplex_propSSetPower False)
      (propSSetPowerIsoOfFalse not_false K)
  obtain ⟨H, hH_m₁, hH_m₂, hH_m₃, hH_m₄⟩ :=
    exists_cylinder_extension_of_four_pieces x Z_P b₀ hb₀
      (fun hxU ↦ skyKanDiagram_vertex_notMem x K hxU) i F₀ H_A H_K hHA0 hHA1 hHK0 hHK1 hHKA
  let hM : M ⊗ (Δ[1] : SSet.{u + 1}) ⟶ (ihom B).obj spaces.{u} := curry ((α_ B M Δ[1]).inv ≫ H)
  have hhM1 : SSet.ι₁ ≫ hM = SSet.const zP := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, ← Category.assoc,
      show (B ◁ SSet.ι₁) ≫ (α_ B M Δ[1]).inv = SSet.ι₁ by
        apply CartesianMonoidalCategory.hom_ext
        · apply CartesianMonoidalCategory.hom_ext <;> simp
        · simp [SSet.comp_const],
      hH_m₃, ← SSet.comp_const (stdSimplex.isTerminalObj₀.from M) zP,
      show SSet.const zP = SSet.yonedaEquiv.symm zP from (SSet.yonedaEquiv_symm_zero zP).symm,
      uncurry_natural_left, uncurry_functionSpaceVertex', whiskerLeft_fst_assoc]
  let l : M ⟶ fatOvercategory (SSet.const zP) :=
    (fatOvercategoryPointHomEquiv zP M).symm ⟨hM, hhM1⟩
  refine ⟨⟨l, ?_, ?_⟩⟩
  · apply (fatOvercategoryPointHomEquiv zP K').injective
    apply Subtype.ext
    rw [fatOvercategoryPointHomEquiv_naturality, Equiv.apply_symm_apply]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, associator_inv_naturality_middle_assoc, hH_m₁]
    exact Iso.inv_hom_id_assoc _ _
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      apply (fatOvercategoryPointHomEquiv z₀ M).injective
      apply Subtype.ext
      have hc := fatOvercategoryPointHomEquiv_change zP ((MonoidalClosed.pre j).app spaces.{u}) l
      have hzEq : ((MonoidalClosed.pre j).app spaces.{u}).app (op ⦋0⦌) zP = z₀ :=
        functionSpaceVertexEquiv_pre j Z_P
      have h1 : (fatOvercategoryPointHomEquiv z₀ M (l ≫ chg)).val =
          hM ≫ (MonoidalClosed.pre j).app spaces.{u} := by
        cases hzEq
        exact hc.trans (congrArg (· ≫ _) (congrArg Subtype.val
          (Equiv.apply_symm_apply (fatOvercategoryPointHomEquiv zP M) ⟨hM, hhM1⟩)))
      rw [h1]
      apply uncurry_injective
      rw [uncurry_pre_app, uncurry_curry, associator_inv_naturality_left_assoc, hH_m₄]
      exact Iso.inv_hom_id_assoc _ _
    · rw [Category.assoc, pullback.lift_snd, ← fatOvercategoryPointHomEquiv_ι₀, Equiv.apply_symm_apply]
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, ← Category.assoc,
        show (B ◁ SSet.ι₀) ≫ (α_ B M Δ[1]).inv = SSet.ι₀ by
          apply CartesianMonoidalCategory.hom_ext
          · apply CartesianMonoidalCategory.hom_ext <;> simp
          · simp [SSet.comp_const],
        hH_m₂]

private theorem pointOvercategoryComparison_sectionEquivalence' {C : SSet.{u + 1}} [C.Quasicategory]
    (y : C _⦋0⦌) :
    RightFibrationSectionEquivalence
      (Over.homMk (fatOvercategoryComparison (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ C))
        (fatOvercategoryComparison_projection _) :
        Over.mk (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ C)) ⟶
          Over.mk (fatOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ C))) := by
  let p := (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ C)
  let f : Over.mk (simplicialOvercategoryProjection p) ⟶ Over.mk (fatOvercategoryProjection p) :=
    Over.homMk (fatOvercategoryComparison p) (fatOvercategoryComparison_projection p)
  have hp := (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection p)
  have hq := rightFibrations_fatOvercategoryProjection' p
  apply ((rightFibrationPointwiseEquivalence_tfae f hp hq).out 1 3).1
  intro v
  have heq : vertexFiberMap (simplicialOvercategoryProjection p)
      (fatOvercategoryProjection p) (fatOvercategoryComparison p)
      (fatOvercategoryComparison_projection p) v = fatOvercategoryFiberComparison p v := by
    apply pullback.hom_ext
    · rw [fatOvercategoryFiberComparison_fst, vertexFiberMap, pullback.lift_fst]
    · rw [fatOvercategoryFiberComparison_snd, vertexFiberMap, pullback.lift_snd]
  exact heq.symm ▸ hasSimplicialHomotopyInverse_fatOvercategoryFiberComparison p v

private theorem isIso_sectionSpacePostcompose_of_iso {B E₁ E₂ S : SSet.{u + 1}}
    (p₁ : E₁ ⟶ S) (p₂ : E₂ ⟶ S) (e : E₁ ≅ E₂) (he : e.hom ≫ p₂ = p₁) (g : B ⟶ S) :
    IsIso (sectionSpacePostcompose p₁ p₂ e.hom he g) := by
  have he' : e.inv ≫ p₁ = p₂ := by rw [← he, Iso.inv_hom_id_assoc]
  refine ⟨⟨sectionSpacePostcompose p₂ p₁ e.inv he' g, ?_, ?_⟩⟩
  · apply (sectionSpaceHomEquiv p₁ g _).injective; apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_postcompose, ← Category.id_comp (sectionSpacePostcompose p₁ p₂ e.hom he g),
      sectionSpaceHomEquiv_comp_postcompose, Category.assoc, e.hom_inv_id, Category.comp_id]
  · apply (sectionSpaceHomEquiv p₂ g _).injective; apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_postcompose, ← Category.id_comp (sectionSpacePostcompose p₂ p₁ e.inv he' g),
      sectionSpaceHomEquiv_comp_postcompose, Category.assoc, e.inv_hom_id, Category.comp_id]

private theorem geometric_sectionSpaceRestriction_fat_of_isEquivalenceEdge {C : SSet.{u + 1}}
    [C.Quasicategory] (y : C _⦋0⦌) {g : (Δ[1] : SSet.{u + 1}) ⟶ C} (hg : IsEquivalenceEdge g) :
    simplicialGeometricWeakEquivalences
      (sectionSpaceRestriction (stdSimplex.δ (1 : Fin 2))
        (fatOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ C)) g) := by
  have hloc : IsLocal {g} y := by
    intro e he
    have heg : e = g := he
    subst heg
    let : C.op.Quasicategory := quasicategory_op
    let L := SSet.uliftFunctor.{u + 2, u + 1}
    let : (L.obj C.op).Quasicategory := (quasicategory_ulift_iff C.op).2 inferInstance
    let eOp := uliftStdMapEquiv.{u + 1, u + 2} ⦋1⦌ C.op (edgeOp e)
    let a := Edge.mk' (SSet.yonedaEquiv eOp)
    have ho := isEquivalenceEdge_op_iff.2 hg
    have hc := (edge_mem_equivalenceCore_iff_isIso_homMk _).2 ho
    have hu : (ULift.up (SSet.yonedaEquiv (edgeOp e)) : (L.obj C.op) _⦋1⦌) ∈
        (equivalenceCore (L.obj C.op)).obj (op ⦋1⦌) :=
      (mem_equivalenceCore_uliftFunctor_iff _).2 hc
    let : IsIso (HomotopyCategory.homMk a) :=
      (edge_mem_equivalenceCore_iff_isIso_homMk a).1 hu
    change IsEquivalenceEdge (eOp ≫ representedBy y)
    let b := Edge.mk' (SSet.yonedaEquiv (eOp ≫ representedBy y))
    have he' : (a.map (representedBy y)).edge = b.edge :=
      (SSet.yonedaEquiv_comp eOp (representedBy y)).symm
    apply isIso_homMk_of_edge_eq (a.map (representedBy y)) b he'
    rw [← SSet.mapHomotopyCategory_map_homMk]
    exact (SSet.mapHomotopyCategory (representedBy y)).map_isIso (HomotopyCategory.homMk a)
  have hiso := (isLocal_iff_nativePrecomposition {g} y).1 hloc g rfl
  rw [nativePrecomposition, isIso_reverseEdgeTransport_iff_geometricRestriction] at hiso
  let pS := leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ C)
  let pO := simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ C)
  let pF := fatOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ C)
  have hpS : rightFibrations pS := rightFibrations_leftJoinExtensionsProjection _
  have hpO : rightFibrations pO :=
    (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)
  have hpF : rightFibrations pF := rightFibrations_fatOvercategoryProjection' _
  let : (sectionSpace pS g).KanComplex := sectionSpace_kanComplex_of_rightFibration _ hpS _
  let : (sectionSpace pS (stdSimplex.δ 1 ≫ g)).KanComplex := sectionSpace_kanComplex_of_rightFibration _ hpS _
  let : (sectionSpace pO g).KanComplex := sectionSpace_kanComplex_of_rightFibration _ hpO _
  let : (sectionSpace pO (stdSimplex.δ 1 ≫ g)).KanComplex := sectionSpace_kanComplex_of_rightFibration _ hpO _
  let : (sectionSpace pF g).KanComplex := sectionSpace_kanComplex_of_rightFibration _ hpF _
  let : (sectionSpace pF (stdSimplex.δ 1 ≫ g)).KanComplex := sectionSpace_kanComplex_of_rightFibration _ hpF _
  rw [← hasSimplicialHomotopyInverse_iff_geometric] at hiso ⊢
  let eIso := simplicialOvercategoryIsoShared (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ C)
  have heIso_w : eIso.hom ≫ pS = pO := simplicialOvercategoryIsoShared_projection _
  have hSO : HasSimplicialHomotopyInverse (sectionSpaceRestriction (stdSimplex.δ 1) pO g) := by
    let v : Over.mk pO ⟶ Over.mk pS := Over.homMk eIso.hom heIso_w
    let : IsIso (sectionSpacePostcompose pO pS eIso.hom heIso_w g) :=
      isIso_sectionSpacePostcompose_of_iso pO pS eIso heIso_w g
    let : IsIso (sectionSpacePostcompose pO pS eIso.hom heIso_w (stdSimplex.δ 1 ≫ g)) :=
      isIso_sectionSpacePostcompose_of_iso pO pS eIso heIso_w (stdSimplex.δ 1 ≫ g)
    exact hasSimplicialHomotopyInverse_of_iso_square _ _
      (asIso (sectionSpacePostcompose pO pS eIso.hom heIso_w g)).inv
      (asIso (sectionSpacePostcompose pO pS eIso.hom heIso_w (stdSimplex.δ 1 ≫ g))).inv
      (by
        rw [asIso_inv, asIso_inv, IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]
        exact (sectionSpaceRestriction_postcompose v g (stdSimplex.δ 1)).symm)
      hiso
  exact (sectionSpaceRestriction_equivalence_iff_of_sectionEquivalence _
    (pointOvercategoryComparison_sectionEquivalence' y) g (stdSimplex.δ 1)).1 hSO

/-- Probe equivalence for `sectionSpaceIsoOfIsPullback`. -/
private def sectionSpacePullbackProbeEquiv {B E₁ E₂ S₁ S₂ : SSet.{u + 1}}
    {a : E₁ ⟶ E₂} {p₁ : E₁ ⟶ S₁} {p₂ : E₂ ⟶ S₂} {u : S₁ ⟶ S₂}
    (hpb : IsPullback a p₁ p₂ u) (g : B ⟶ S₁) (T : SSet.{u + 1}) :
    (T ⟶ sectionSpace p₁ g) ≃ (T ⟶ sectionSpace p₂ (g ≫ u)) :=
  ((sectionSpaceHomEquiv p₁ g T).trans
    ({ toFun s := ⟨s.val ≫ a, by rw [Category.assoc, hpb.w, ← Category.assoc, s.property, Category.assoc]⟩
       invFun s := ⟨hpb.lift s.val (fst B T ≫ g) (by rw [s.property, Category.assoc]),
        IsPullback.lift_snd _ _ _ _⟩
       left_inv s := by
        apply Subtype.ext
        exact hpb.hom_ext (IsPullback.lift_fst _ _ _ _) (IsPullback.lift_snd _ _ _ _ |>.trans s.property.symm)
       right_inv s := by
        apply Subtype.ext
        exact IsPullback.lift_fst _ _ _ _ } :
      { s : B ⊗ T ⟶ E₁ // s ≫ p₁ = fst B T ≫ g } ≃
        { s : B ⊗ T ⟶ E₂ // s ≫ p₂ = fst B T ≫ g ≫ u })).trans
    (sectionSpaceHomEquiv p₂ (g ≫ u) T).symm

private theorem sectionSpacePullbackProbeEquiv_naturality {B E₁ E₂ S₁ S₂ T' T : SSet.{u + 1}}
    {a : E₁ ⟶ E₂} {p₁ : E₁ ⟶ S₁} {p₂ : E₂ ⟶ S₂} {u : S₁ ⟶ S₂}
    (hpb : IsPullback a p₁ p₂ u) (g : B ⟶ S₁) (w : T' ⟶ T) (s : T ⟶ sectionSpace p₁ g) :
    sectionSpacePullbackProbeEquiv hpb g T' (w ≫ s) = w ≫ sectionSpacePullbackProbeEquiv hpb g T s := by
  apply (sectionSpaceHomEquiv p₂ (g ≫ u) T').injective
  apply Subtype.ext
  rw [sectionSpaceHomEquiv_comp_parameter]
  dsimp only [sectionSpacePullbackProbeEquiv, Equiv.trans_apply, Equiv.coe_fn_mk]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  change (sectionSpaceHomEquiv p₁ g T' (w ≫ s)).val ≫ a =
    (B ◁ w) ≫ (sectionSpaceHomEquiv p₁ g T s).val ≫ a
  rw [sectionSpaceHomEquiv_comp_parameter, Category.assoc]

/-- Section spaces are preserved under pullback of the fibration along a base map. -/
private def sectionSpaceIsoOfIsPullback {B E₁ E₂ S₁ S₂ : SSet.{u + 1}}
    {a : E₁ ⟶ E₂} {p₁ : E₁ ⟶ S₁} {p₂ : E₂ ⟶ S₂} {u : S₁ ⟶ S₂}
    (hpb : IsPullback a p₁ p₂ u) (g : B ⟶ S₁) :
    sectionSpace p₁ g ≅ sectionSpace p₂ (g ≫ u) :=
  ssetIsoOfProbeEquiv (sectionSpacePullbackProbeEquiv hpb g)
    (sectionSpacePullbackProbeEquiv_naturality hpb g)

private theorem sectionSpaceIsoOfIsPullback_restriction {A B E₁ E₂ S₁ S₂ : SSet.{u + 1}}
    {a : E₁ ⟶ E₂} {p₁ : E₁ ⟶ S₁} {p₂ : E₂ ⟶ S₂} {u : S₁ ⟶ S₂}
    (hpb : IsPullback a p₁ p₂ u) (g : B ⟶ S₁) (k : A ⟶ B) :
    sectionSpaceRestriction k p₁ g ≫ (sectionSpaceIsoOfIsPullback hpb (k ≫ g)).hom =
      (sectionSpaceIsoOfIsPullback hpb g).hom ≫
        sectionSpaceRestriction k p₂ (g ≫ u) ≫
        eqToHom (congrArg (sectionSpace p₂) (Category.assoc k g u).symm) := by
  let T := sectionSpace p₁ g
  apply (sectionSpaceHomEquiv p₂ ((k ≫ g) ≫ u) T).injective
  apply Subtype.ext
  have hL : (sectionSpaceHomEquiv p₂ ((k ≫ g) ≫ u) T
      (sectionSpaceRestriction k p₁ g ≫ (sectionSpaceIsoOfIsPullback hpb (k ≫ g)).hom)).val =
      (k ▷ T) ≫ (sectionSpaceHomEquiv p₁ g T (𝟙 T)).val ≫ a := by
    dsimp only [sectionSpaceIsoOfIsPullback]
    rw [comp_ssetIsoOfProbeEquiv_hom]
    dsimp only [sectionSpacePullbackProbeEquiv, Equiv.trans_apply, Equiv.coe_fn_mk]
    rw [Equiv.apply_symm_apply]
    change (sectionSpaceHomEquiv p₁ (k ≫ g) T (sectionSpaceRestriction k p₁ g)).val ≫ a = _
    rw [← Category.id_comp (sectionSpaceRestriction k p₁ g),
      sectionSpaceHomEquiv_comp_restriction, Category.assoc]
  have hR : (sectionSpaceHomEquiv p₂ ((k ≫ g) ≫ u) T
      ((sectionSpaceIsoOfIsPullback hpb g).hom ≫ sectionSpaceRestriction k p₂ (g ≫ u) ≫
        eqToHom (congrArg (sectionSpace p₂) (Category.assoc k g u).symm))).val =
      (k ▷ T) ≫ (sectionSpaceHomEquiv p₁ g T (𝟙 T)).val ≫ a := by
    rw [sectionSpaceHomEquiv_comp_comp_eqToHom _ (Category.assoc k g u).symm,
      sectionSpaceHomEquiv_comp_restriction]
    have h1 : (sectionSpaceIsoOfIsPullback hpb g).hom = sectionSpacePullbackProbeEquiv hpb g T (𝟙 T) := rfl
    rw [h1]
    dsimp only [sectionSpacePullbackProbeEquiv, Equiv.trans_apply, Equiv.coe_fn_mk]
    rw [Equiv.apply_symm_apply]
  rw [hL, hR]

/-- Postcomposition along a map in `(monomorphisms SSet).rlp` over a base induces a trivial Kan
fibration on section spaces. -/
private theorem rlp_monomorphisms_sectionSpacePostcompose {B E₁ E₂ S : SSet.{u + 1}}
    {p₁ : E₁ ⟶ S} {p₂ : E₂ ⟶ S} (Φ : E₁ ⟶ E₂) (hΦ : Φ ≫ p₂ = p₁)
    (hrlp : (monomorphisms SSet.{u + 1}).rlp Φ) (g : B ⟶ S) :
    (monomorphisms SSet.{u + 1}).rlp (sectionSpacePostcompose p₁ p₂ Φ hΦ g) := by
  intro K L i hi
  have : Mono i := hi
  have hmono : Mono (B ◁ i) := by
    rw [NatTrans.mono_iff_mono_app]
    intro d
    rw [mono_iff_injective]
    intro ⟨b₁, k₁⟩ ⟨b₂, k₂⟩ hEq
    change (b₁, i.app d k₁) = (b₂, i.app d k₂) at hEq
    exact Prod.ext (congrArg (fun p : B.obj d × L.obj d ↦ p.1) hEq)
      ((mono_iff_injective (i.app d)).1 inferInstance
        (congrArg (fun p : B.obj d × L.obj d ↦ p.2) hEq))
  have : HasLiftingProperty (B ◁ i) Φ := hrlp _ hmono
  constructor
  intro top bot sq
  let a := sectionSpaceHomEquiv p₁ g K top
  let b := sectionSpaceHomEquiv p₂ g L bot
  have hsq : CommSq a.val (B ◁ i) Φ b.val :=
    ⟨by
      change (sectionSpaceHomEquiv p₁ g K top).val ≫ Φ = (B ◁ i) ≫ (sectionSpaceHomEquiv p₂ g L bot).val
      rw [← sectionSpaceHomEquiv_comp_postcompose p₁ p₂ Φ hΦ g top, sq.w,
        sectionSpaceHomEquiv_comp_parameter]⟩
  let l : B ⊗ L ⟶ E₁ := hsq.lift
  have hl_sec : l ≫ p₁ = fst B L ≫ g := by
    rw [← hΦ, ← Category.assoc, hsq.fac_right]
    exact b.property
  let liftSec : L ⟶ sectionSpace p₁ g := (sectionSpaceHomEquiv p₁ g L).symm ⟨l, hl_sec⟩
  refine ⟨⟨liftSec, ?_, ?_⟩⟩
  · apply (sectionSpaceHomEquiv p₁ g K).injective; apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_parameter, Equiv.apply_symm_apply]
    exact hsq.fac_left
  · apply (sectionSpaceHomEquiv p₂ g L).injective; apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_postcompose, Equiv.apply_symm_apply]
    exact hsq.fac_right

/-- Section-space restriction along a composite factors as the composite of restrictions. -/
private theorem sectionSpaceRestriction_comp {A B C X Y : SSet.{u + 1}}
    (f : A ⟶ B) (g : B ⟶ C) (p : X ⟶ Y) (b : C ⟶ Y) :
    sectionSpaceRestriction g p b ≫ sectionSpaceRestriction f p (g ≫ b) =
      sectionSpaceRestriction (f ≫ g) p b ≫
        eqToHom (congrArg (sectionSpace p) (Category.assoc f g b)) := by
  apply (sectionSpaceHomEquiv p (f ≫ g ≫ b) _).injective
  apply Subtype.ext
  rw [sectionSpaceHomEquiv_comp_eqToHom _ (Category.assoc f g b),
    sectionSpaceHomEquiv_comp_restriction, ← Category.id_comp (sectionSpaceRestriction g p b),
    sectionSpaceHomEquiv_comp_restriction, ← Category.id_comp (sectionSpaceRestriction (f ≫ g) p b),
    sectionSpaceHomEquiv_comp_restriction, ← comp_whiskerRight_assoc]

private def sectionSpaceIsoOfShapeIso {A B X Y : SSet.{u + 1}} (e : A ≅ B)
    (p : X ⟶ Y) (b : B ⟶ Y) : sectionSpace p b ≅ sectionSpace p (e.hom ≫ b) where
  hom := sectionSpaceRestriction e.hom p b
  inv := sectionSpaceRestriction e.inv p (e.hom ≫ b) ≫
    eqToHom (congrArg (sectionSpace p) (by rw [← Category.assoc, e.inv_hom_id, Category.id_comp]))
  hom_inv_id := by
    rw [← Category.assoc, sectionSpaceRestriction_comp, Category.assoc, eqToHom_trans]
    apply (sectionSpaceHomEquiv p b _).injective; apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_eqToHom _ (by rw [e.inv_hom_id, Category.id_comp]),
      ← Category.id_comp (sectionSpaceRestriction (e.inv ≫ e.hom) p b),
      sectionSpaceHomEquiv_comp_restriction, e.inv_hom_id, id_whiskerRight, Category.id_comp]
  inv_hom_id := by
    apply (sectionSpaceHomEquiv p (e.hom ≫ b) _).injective; apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_restriction,
      sectionSpaceHomEquiv_comp_eqToHom _ (by rw [← Category.assoc, e.inv_hom_id, Category.id_comp]),
      ← Category.id_comp (sectionSpaceRestriction e.inv p (e.hom ≫ b)),
      sectionSpaceHomEquiv_comp_restriction, ← comp_whiskerRight_assoc,
      e.hom_inv_id, id_whiskerRight, Category.id_comp]

/-- Reindexing a section-space restriction along an isomorphism of shapes preserves geometric
weak equivalences. -/
private theorem geometric_sectionSpaceRestriction_of_iso_square {A A' B B' X Y : SSet.{u + 1}}
    {i : A ⟶ B} {i' : A' ⟶ B'} (eA : A ≅ A') (eB : B ≅ B')
    (hsq : i ≫ eB.hom = eA.hom ≫ i') (p : X ⟶ Y) (b : B ⟶ Y) (b' : B' ⟶ Y)
    (hb : eB.hom ≫ b' = b) :
    simplicialGeometricWeakEquivalences (sectionSpaceRestriction i p b) ↔
      simplicialGeometricWeakEquivalences (sectionSpaceRestriction i' p b') := by
  subst hb
  have h23 : simplicialGeometricWeakEquivalences.{u + 1}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]; infer_instance
  let isoB : sectionSpace p b' ≅ sectionSpace p (eB.hom ≫ b') := sectionSpaceIsoOfShapeIso eB p b'
  have ha : eA.hom ≫ i' ≫ b' = i ≫ eB.hom ≫ b' := by rw [← Category.assoc, ← hsq, Category.assoc]
  let isoA : sectionSpace p (i' ≫ b') ≅ sectionSpace p (i ≫ eB.hom ≫ b') :=
    (sectionSpaceIsoOfShapeIso eA p (i' ≫ b')).trans (eqToIso (congrArg (sectionSpace p) ha))
  have hcomm : isoB.hom ≫ sectionSpaceRestriction i p (eB.hom ≫ b') =
      sectionSpaceRestriction i' p b' ≫ isoA.hom := by
    apply (sectionSpaceHomEquiv p (i ≫ eB.hom ≫ b') _).injective; apply Subtype.ext
    change (sectionSpaceHomEquiv p (i ≫ eB.hom ≫ b') _
        (sectionSpaceRestriction eB.hom p b' ≫ sectionSpaceRestriction i p (eB.hom ≫ b'))).val =
      (sectionSpaceHomEquiv p (i ≫ eB.hom ≫ b') _
        (sectionSpaceRestriction i' p b' ≫ sectionSpaceRestriction eA.hom p (i' ≫ b') ≫
          eqToHom (congrArg (sectionSpace p) ha))).val
    rw [sectionSpaceHomEquiv_comp_restriction, ← Category.id_comp (sectionSpaceRestriction eB.hom p b'),
      sectionSpaceHomEquiv_comp_restriction, ← comp_whiskerRight_assoc,
      sectionSpaceHomEquiv_comp_comp_eqToHom _ ha,
      sectionSpaceHomEquiv_comp_restriction, ← Category.id_comp (sectionSpaceRestriction i' p b'),
      sectionSpaceHomEquiv_comp_restriction, ← comp_whiskerRight_assoc, hsq]
  constructor
  · intro hi
    refine h23.of_postcomp _ isoA.hom (simplicialGeometricWeakEquivalences.of_isIso _) ?_
    rw [← hcomm]
    exact h23.comp_mem _ _ (simplicialGeometricWeakEquivalences.of_isIso _) hi
  · intro hi'
    refine h23.of_precomp isoB.hom _ (simplicialGeometricWeakEquivalences.of_isIso _) ?_
    rw [hcomm]
    exact h23.comp_mem _ _ hi' (simplicialGeometricWeakEquivalences.of_isIso _)

/-- **Every Kan skyscraper sheaf is hypercomplete** in `Shv(ULift CoherentSpaceU)`. -/
private theorem mem_hypercompletion_skyKanSheaf (x : CoherentSpaceU.{u}) (K : SSet.{u}) [K.KanComplex] :
    skyKanSheaf x K ∈ (hypercompletion (sheavesOfSpace (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u})).obj (op ⦋0⦌) := by
  let X := ULift.{u + 1} CoherentSpaceU.{u}
  let Shv := (sheavesOfSpace X spaces.{u} : SSet.{u + 1})
  let U := sheavesOfSpace X spaces.{u}
  let Z := skyKanSheaf x K
  let B := nerve (Opens X)ᵒᵖ
  let A₀ := nerve {V : Opens X // ULift.up x ∈ V}ᵒᵖ
  let j : A₀ ⟶ B := openNhdsNerve (ULift.up x)
  let Z_P : B ⟶ spaces.{u} := sheafDiagram Z
  let zP : ((ihom B).obj spaces.{u}) _⦋0⦌ := functionSpaceVertexEquiv B spaces.{u} Z_P
  let K₀ : spaces.{u} _⦋0⦌ := spaces.ofKan ⟨propSSetPower True K, kanComplex_propSSetPower True⟩
  let z₀ : ((ihom A₀).obj spaces.{u}) _⦋0⦌ := functionSpaceVertexEquiv A₀ spaces.{u} (j ≫ Z_P)
  have hz₀_const : j ≫ Z_P = SSet.const K₀ := skyKanDiagram_restrict_openNhds x K
  have h23 : simplicialGeometricWeakEquivalences.{u + 1}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]; infer_instance
  rw [mem_hypercompletion_vertex_iff_nativePrecomposition]
  intro f hf
  let fE := Edge.mk' (SSet.yonedaEquiv f)
  have hfE : IsNConnective ⊤ fE := hf
  -- Step 1: Pass from `nativePrecomposition Z f` to `sectionSpaceRestriction (δ 1)` on `fatOvercategory (const Z)`:
  rw [nativePrecomposition, isIso_reverseEdgeTransport_iff_geometricRestriction]
  let pS := leftJoinExtensionsProjection (SSet.const Z : (Δ[0] : SSet.{u + 1}) ⟶ Shv)
  let pO := simplicialOvercategoryProjection (SSet.const Z : (Δ[0] : SSet.{u + 1}) ⟶ Shv)
  let pF := fatOvercategoryProjection (SSet.const Z : (Δ[0] : SSet.{u + 1}) ⟶ Shv)
  have hpS : rightFibrations pS := rightFibrations_leftJoinExtensionsProjection _
  have hpO : rightFibrations pO :=
    (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)
  have hpF : rightFibrations pF := rightFibrations_fatOvercategoryProjection' _
  let : (sectionSpace pS f).KanComplex := sectionSpace_kanComplex_of_rightFibration _ hpS _
  let : (sectionSpace pS (stdSimplex.δ 1 ≫ f)).KanComplex := sectionSpace_kanComplex_of_rightFibration _ hpS _
  let : (sectionSpace pO f).KanComplex := sectionSpace_kanComplex_of_rightFibration _ hpO _
  let : (sectionSpace pO (stdSimplex.δ 1 ≫ f)).KanComplex := sectionSpace_kanComplex_of_rightFibration _ hpO _
  let : (sectionSpace pF f).KanComplex := sectionSpace_kanComplex_of_rightFibration _ hpF _
  let : (sectionSpace pF (stdSimplex.δ 1 ≫ f)).KanComplex := sectionSpace_kanComplex_of_rightFibration _ hpF _
  suffices hF : simplicialGeometricWeakEquivalences (sectionSpaceRestriction (stdSimplex.δ 1) pF f) by
    rw [← hasSimplicialHomotopyInverse_iff_geometric] at hF ⊢
    have hO := (sectionSpaceRestriction_equivalence_iff_of_sectionEquivalence _
      (pointOvercategoryComparison_sectionEquivalence' Z) f (stdSimplex.δ 1)).2 hF
    let eIso := simplicialOvercategoryIsoShared (SSet.const Z : (Δ[0] : SSet.{u + 1}) ⟶ Shv)
    have heIso_w : eIso.hom ≫ pS = pO := simplicialOvercategoryIsoShared_projection _
    let v : Over.mk pO ⟶ Over.mk pS := Over.homMk eIso.hom heIso_w
    let : IsIso (sectionSpacePostcompose pO pS eIso.hom heIso_w f) :=
      isIso_sectionSpacePostcompose_of_iso pO pS eIso heIso_w f
    let : IsIso (sectionSpacePostcompose pO pS eIso.hom heIso_w (stdSimplex.δ 1 ≫ f)) :=
      isIso_sectionSpacePostcompose_of_iso pO pS eIso heIso_w (stdSimplex.δ 1 ≫ f)
    exact hasSimplicialHomotopyInverse_of_iso_square _ _
      (asIso (sectionSpacePostcompose pO pS eIso.hom heIso_w f)).hom
      (asIso (sectionSpacePostcompose pO pS eIso.hom heIso_w (stdSimplex.δ 1 ≫ f))).hom
      (sectionSpaceRestriction_postcompose v f (stdSimplex.δ 1)) hO
  -- Step 2: Pullback along `U.ι : Shv ⟶ Fun(B, spaces)`:
  have hzU : U.ι.app (op ⦋0⦌) Z = zP := (Equiv.apply_symm_apply _ _).symm
  let pP := fatOvercategoryProjection (SSet.const zP : (Δ[0] : SSet.{u + 1}) ⟶ (ihom B).obj spaces.{u})
  let chgU : fatOvercategory (SSet.const Z : (Δ[0] : SSet.{u + 1}) ⟶ Shv) ⟶
      fatOvercategory (SSet.const zP : (Δ[0] : SSet.{u + 1}) ⟶ (ihom B).obj spaces.{u}) :=
    fatOvercategoryChange (SSet.const Z) (𝟙 Δ[0]) U.ι (by rw [Category.id_comp, SSet.const_comp, hzU])
  have hpbU : IsPullback chgU pF pP U.ι := by
    have h := fatOvercategory_fullSubcategory_isPullback
      (fun x ↦ sheafObjects X spaces.{u} x) Z
    cases hzU; exact h
  suffices hP : simplicialGeometricWeakEquivalences (sectionSpaceRestriction (stdSimplex.δ 1) pP (f ≫ U.ι)) by
    refine h23.of_postcomp _ (sectionSpaceIsoOfIsPullback hpbU (stdSimplex.δ 1 ≫ f)).hom
      (simplicialGeometricWeakEquivalences.of_isIso _) ?_
    rw [sectionSpaceIsoOfIsPullback_restriction hpbU f (stdSimplex.δ 1)]
    exact h23.comp_mem _ _ (simplicialGeometricWeakEquivalences.of_isIso _)
      (h23.comp_mem _ _ hP (simplicialGeometricWeakEquivalences.of_isIso _))
  -- Step 3: Restrict to `A₀` via Claim 1 (`rlp_monomorphisms_fatOvercategory_sieveRestriction`):
  let p₀ := fatOvercategoryProjection (SSet.const z₀ : (Δ[0] : SSet.{u + 1}) ⟶ (ihom A₀).obj spaces.{u})
  let chgJ : fatOvercategory (SSet.const zP : (Δ[0] : SSet.{u + 1}) ⟶ (ihom B).obj spaces.{u}) ⟶
      fatOvercategory (SSet.const z₀ : (Δ[0] : SSet.{u + 1}) ⟶ (ihom A₀).obj spaces.{u}) :=
    fatOvercategoryChange (SSet.const zP) (𝟙 Δ[0]) ((MonoidalClosed.pre j).app spaces.{u})
      (by rw [Category.id_comp, SSet.const_comp, functionSpaceVertexEquiv_pre])
  let Φ : fatOvercategory (SSet.const zP : (Δ[0] : SSet.{u + 1}) ⟶ (ihom B).obj spaces.{u}) ⟶
      pullback p₀ ((MonoidalClosed.pre j).app spaces.{u}) :=
    pullback.lift chgJ pP (fatOvercategoryChange_projection _ _ _ _)
  have hΦ_rlp : (monomorphisms SSet.{u + 1}).rlp Φ :=
    rlp_monomorphisms_fatOvercategory_sieveRestriction x K
  have hΦ_w : Φ ≫ pullback.snd p₀ ((MonoidalClosed.pre j).app spaces.{u}) = pP :=
    pullback.lift_snd _ _ _
  let qPB := pullback.snd p₀ ((MonoidalClosed.pre j).app spaces.{u})
  suffices h0 : simplicialGeometricWeakEquivalences
      (sectionSpaceRestriction (stdSimplex.δ 1) p₀ ((f ≫ U.ι) ≫ (MonoidalClosed.pre j).app spaces.{u})) by
    have hPB : simplicialGeometricWeakEquivalences
        (sectionSpaceRestriction (stdSimplex.δ 1) qPB (f ≫ U.ι)) := by
      have hpbJ := IsPullback.of_hasPullback p₀ ((MonoidalClosed.pre j).app spaces.{u})
      refine h23.of_postcomp _ (sectionSpaceIsoOfIsPullback hpbJ (stdSimplex.δ 1 ≫ f ≫ U.ι)).hom
        (simplicialGeometricWeakEquivalences.of_isIso _) ?_
      rw [sectionSpaceIsoOfIsPullback_restriction hpbJ (f ≫ U.ι) (stdSimplex.δ 1)]
      exact h23.comp_mem _ _ (simplicialGeometricWeakEquivalences.of_isIso _)
        (h23.comp_mem _ _ h0 (simplicialGeometricWeakEquivalences.of_isIso _))
    have hpost1 : simplicialGeometricWeakEquivalences
        (sectionSpacePostcompose pP qPB Φ hΦ_w (f ≫ U.ι)) :=
      simplicialGeometricWeakEquivalences_of_trivialKanFibrations (by
        rw [trivialKanFibrations_eq_rlp_monomorphisms]
        exact rlp_monomorphisms_sectionSpacePostcompose Φ hΦ_w hΦ_rlp (f ≫ U.ι))
    have hpost0 : simplicialGeometricWeakEquivalences
        (sectionSpacePostcompose pP qPB Φ hΦ_w (stdSimplex.δ 1 ≫ f ≫ U.ι)) :=
      simplicialGeometricWeakEquivalences_of_trivialKanFibrations (by
        rw [trivialKanFibrations_eq_rlp_monomorphisms]
        exact rlp_monomorphisms_sectionSpacePostcompose Φ hΦ_w hΦ_rlp (stdSimplex.δ 1 ≫ f ≫ U.ι))
    refine h23.of_postcomp _ (sectionSpacePostcompose pP qPB Φ hΦ_w (stdSimplex.δ 1 ≫ f ≫ U.ι)) hpost0 ?_
    rw [sectionSpaceRestriction_postcompose' pP qPB Φ hΦ_w (f ≫ U.ι) (stdSimplex.δ 1)]
    exact h23.comp_mem _ _ hpost1 hPB
  -- Step 4: Identify `p₀` with `(ihom A₀).map pK` and uncurry to `sectionSpace pK ((j ▷ Δ[1]) ≫ sheafTransformation fE)`:
  let pK := fatOvercategoryProjection (SSet.const K₀ : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})
  have hpK : rightFibrations pK := rightFibrations_fatOvercategoryProjection' _
  let trA : A₀ ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} := (j ▷ Δ[1]) ≫ sheafTransformation fE
  have hcur_trA : (f ≫ U.ι) ≫ (MonoidalClosed.pre j).app spaces.{u} = curry trA := by
    apply uncurry_injective
    rw [uncurry_pre_app, uncurry_curry]
    dsimp only [trA, sheafTransformation]
    have hfEq : SSet.yonedaEquiv.symm fE.edge = f := Equiv.symm_apply_apply SSet.yonedaEquiv f
    rw [hfEq]
  let z₀' : ((ihom A₀).obj spaces.{u}) _⦋0⦌ := functionSpaceVertexEquiv A₀ spaces.{u} (SSet.const K₀)
  have hz₀_eq : z₀ = z₀' := congrArg (functionSpaceVertexEquiv A₀ spaces.{u}) hz₀_const
  let p₀' := fatOvercategoryProjection (SSet.const z₀' : (Δ[0] : SSet.{u + 1}) ⟶ (ihom A₀).obj spaces.{u})
  suffices hA_ι₀ : simplicialGeometricWeakEquivalences (sectionSpaceRestriction SSet.ι₀ pK trA) by
    -- Pass from `SSet.ι₀ : A₀ ⟶ A₀ ⊗ Δ[1]` to `A₀ ◁ δ 1 : A₀ ⊗ Δ[0] ⟶ A₀ ⊗ Δ[1]`:
    have hA_δ1 : simplicialGeometricWeakEquivalences
        (sectionSpaceRestriction (A₀ ◁ stdSimplex.δ (1 : Fin 2)) pK trA) := by
      let eA : A₀ ≅ A₀ ⊗ (Δ[0] : SSet.{u + 1}) :=
        { hom := lift (𝟙 A₀) (stdSimplex.isTerminalObj₀.from A₀)
          inv := fst A₀ Δ[0]
          hom_inv_id := lift_fst _ _
          inv_hom_id := by
            apply CartesianMonoidalCategory.hom_ext
            · rw [Category.assoc, lift_fst, Category.comp_id, Category.id_comp]
            · exact stdSimplex.isTerminalObj₀.hom_ext _ _ }
      refine (geometric_sectionSpaceRestriction_of_iso_square eA (Iso.refl (A₀ ⊗ Δ[1])) ?_ pK trA trA
        (Category.id_comp trA)).1 hA_ι₀
      rw [Iso.refl_hom, Category.comp_id]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, whiskerLeft_fst, lift_fst]; exact lift_fst _ _
      · rw [Category.assoc, whiskerLeft_snd, stdSimplex.δ_one_eq_const, SSet.comp_const]; rfl
    -- Pass via `sectionSpace_ihom_iso`:
    have hihom : simplicialGeometricWeakEquivalences
        (sectionSpaceRestriction (stdSimplex.δ 1) ((ihom A₀).map pK) (curry trA)) := by
      refine h23.of_postcomp _
        (eqToHom (congrArg (sectionSpace ((ihom A₀).map pK)) (curry_natural_left (stdSimplex.δ 1) trA).symm) ≫
          (sectionSpace_ihom_iso pK ((A₀ ◁ stdSimplex.δ 1) ≫ trA)).hom)
        (h23.comp_mem _ _ (simplicialGeometricWeakEquivalences.of_isIso _)
          (simplicialGeometricWeakEquivalences.of_isIso _)) ?_
      rw [sectionSpace_ihom_iso_restriction pK trA (stdSimplex.δ 1)]
      exact h23.comp_mem _ _ (simplicialGeometricWeakEquivalences.of_isIso _) hA_δ1
    -- Pass via `fatOvercategory_const_ihomIso A₀ spaces.{u} K₀`:
    let eI := fatOvercategory_const_ihomIso A₀ spaces.{u} K₀
    have heI_w : eI.hom ≫ (ihom A₀).map pK = p₀' :=
      fatOvercategory_const_ihomIso_projection A₀ spaces.{u} K₀
    have hp₀' : simplicialGeometricWeakEquivalences
        (sectionSpaceRestriction (stdSimplex.δ 1) p₀' (curry trA)) := by
      have : IsIso (sectionSpacePostcompose p₀' ((ihom A₀).map pK) eI.hom heI_w (curry trA)) :=
        isIso_sectionSpacePostcompose_of_iso p₀' ((ihom A₀).map pK) eI heI_w (curry trA)
      have : IsIso (sectionSpacePostcompose p₀' ((ihom A₀).map pK) eI.hom heI_w
          (stdSimplex.δ 1 ≫ curry trA)) :=
        isIso_sectionSpacePostcompose_of_iso p₀' ((ihom A₀).map pK) eI heI_w (stdSimplex.δ 1 ≫ curry trA)
      refine h23.of_postcomp _ (sectionSpacePostcompose p₀' ((ihom A₀).map pK) eI.hom heI_w
          (stdSimplex.δ 1 ≫ curry trA)) (simplicialGeometricWeakEquivalences.of_isIso _) ?_
      rw [sectionSpaceRestriction_postcompose' p₀' ((ihom A₀).map pK) eI.hom heI_w (curry trA) (stdSimplex.δ 1)]
      exact h23.comp_mem _ _ (simplicialGeometricWeakEquivalences.of_isIso _) hihom
    have htrans : ∀ (w : ((ihom A₀).obj spaces.{u}) _⦋0⦌), w = z₀' →
        simplicialGeometricWeakEquivalences
          (sectionSpaceRestriction (stdSimplex.δ 1)
            (fatOvercategoryProjection (SSet.const w : (Δ[0] : SSet.{u + 1}) ⟶ (ihom A₀).obj spaces.{u}))
            (curry trA)) := by
      rintro _ rfl; exact hp₀'
    rw [hcur_trA]
    exact htrans z₀ hz₀_eq
  -- Step 5: Compare `A₀ ⊗ Δ[1] ↪ A₀▹ ⊗ Δ[1] ↩ Δ[0] ⊗ Δ[1]` using a stalk transformation `Q`:
  have : FunctorToTypes.Small.{u} A₀ := small_nhds' (ULift.up x)
  obtain ⟨Q, hQ⟩ := exists_isStalkTransformation fE (ULift.up x)
  have hColim_inl {q : simplicialRightCone A₀ ⟶ spaces.{u}} (hq : IsColimitDiagram q) :
      simplicialGeometricWeakEquivalences
        (sectionSpaceRestriction (simplicialRightConeDiagram.app A₀) pK q) := by
    have hO : HasSimplicialHomotopyInverse
        (sectionSpaceRestriction (simplicialJoinInl A₀ Δ[0])
          (simplicialOvercategoryProjection (SSet.const K₀ : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) q) :=
      (isColimitDiagram_iff_representableSectionRestriction q).1 hq K₀
    have hF := (sectionSpaceRestriction_equivalence_iff_of_sectionEquivalence _
      (pointOvercategoryComparison_sectionEquivalence' K₀) q (simplicialJoinInl A₀ Δ[0])).1 hO
    let : (sectionSpace pK q).KanComplex := sectionSpace_kanComplex_of_rightFibration _ hpK _
    let : (sectionSpace pK (simplicialRightConeDiagram.app A₀ ≫ q)).KanComplex :=
      sectionSpace_kanComplex_of_rightFibration _ hpK _
    exact (hasSimplicialHomotopyInverse_iff_geometric _).1 hF
  have hRightAnodyne {M N : SSet.{u + 1}} (r : M ⟶ N) (hr : rightAnodyneExtensions r)
      (q : N ⟶ spaces.{u}) :
      simplicialGeometricWeakEquivalences (sectionSpaceRestriction r pK q) := by
    have hH := (isRightCofinal_of_rightAnodyne hr).hasSimplicialHomotopyInverse_restriction hpK q
    let : (sectionSpace pK q).KanComplex := sectionSpace_kanComplex_of_rightFibration _ hpK _
    let : (sectionSpace pK (r ≫ q)).KanComplex := sectionSpace_kanComplex_of_rightFibration _ hpK _
    exact (hasSimplicialHomotopyInverse_iff_geometric _).1 hH
  -- 2-of-3 helper for any `u : M ⟶ N` and `R : N ⊗ Δ[1] ⟶ spaces`:
  have hSquare {M N : SSet.{u + 1}} (u : M ⟶ N) (R : N ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u})
      (h0 : simplicialGeometricWeakEquivalences (sectionSpaceRestriction u pK (SSet.ι₀ ≫ R)))
      (h1 : simplicialGeometricWeakEquivalences (sectionSpaceRestriction u pK (SSet.ι₁ ≫ R))) :
      simplicialGeometricWeakEquivalences (sectionSpaceRestriction SSet.ι₀ pK ((u ▷ Δ[1]) ≫ R)) ↔
        simplicialGeometricWeakEquivalences (sectionSpaceRestriction SSet.ι₀ pK R) := by
    have hι₁_eq : u ≫ SSet.ι₁ ≫ R = SSet.ι₁ ≫ (u ▷ Δ[1]) ≫ R := by
      rw [← Category.assoc, ← SSet.ι₁_comp u, Category.assoc]
    have hι₀_eq : u ≫ SSet.ι₀ ≫ R = SSet.ι₀ ≫ (u ▷ Δ[1]) ≫ R := by
      rw [← Category.assoc, ← SSet.ι₀_comp u, Category.assoc]
    have hu1 : simplicialGeometricWeakEquivalences (sectionSpaceRestriction (u ▷ Δ[1]) pK R) := by
      have hcomm1 : sectionSpaceRestriction (u ▷ Δ[1]) pK R ≫
            sectionSpaceRestriction SSet.ι₁ pK ((u ▷ Δ[1]) ≫ R) =
          sectionSpaceRestriction SSet.ι₁ pK R ≫ sectionSpaceRestriction u pK (SSet.ι₁ ≫ R) ≫
            eqToHom (congrArg (sectionSpace pK) hι₁_eq) := by
        apply (sectionSpaceHomEquiv pK (SSet.ι₁ ≫ (u ▷ Δ[1]) ≫ R) _).injective
        apply Subtype.ext
        rw [sectionSpaceHomEquiv_comp_restriction, ← Category.id_comp (sectionSpaceRestriction (u ▷ Δ[1]) pK R),
          sectionSpaceHomEquiv_comp_restriction, ← comp_whiskerRight_assoc,
          sectionSpaceHomEquiv_comp_comp_eqToHom _ hι₁_eq,
          sectionSpaceHomEquiv_comp_restriction, ← Category.id_comp (sectionSpaceRestriction SSet.ι₁ pK R),
          sectionSpaceHomEquiv_comp_restriction, ← comp_whiskerRight_assoc, SSet.ι₁_comp]
      refine h23.of_postcomp _ (sectionSpaceRestriction SSet.ι₁ pK ((u ▷ Δ[1]) ≫ R))
        (hRightAnodyne SSet.ι₁ (rightAnodyneExtensions_terminalCylinderEndpoint M) _) ?_
      rw [hcomm1]
      exact h23.comp_mem _ _ (hRightAnodyne SSet.ι₁ (rightAnodyneExtensions_terminalCylinderEndpoint N) _)
        (h23.comp_mem _ _ h1 (simplicialGeometricWeakEquivalences.of_isIso _))
    have hcomm0 : sectionSpaceRestriction (u ▷ Δ[1]) pK R ≫
          sectionSpaceRestriction SSet.ι₀ pK ((u ▷ Δ[1]) ≫ R) =
        sectionSpaceRestriction SSet.ι₀ pK R ≫ sectionSpaceRestriction u pK (SSet.ι₀ ≫ R) ≫
          eqToHom (congrArg (sectionSpace pK) hι₀_eq) := by
      apply (sectionSpaceHomEquiv pK (SSet.ι₀ ≫ (u ▷ Δ[1]) ≫ R) _).injective
      apply Subtype.ext
      rw [sectionSpaceHomEquiv_comp_restriction, ← Category.id_comp (sectionSpaceRestriction (u ▷ Δ[1]) pK R),
        sectionSpaceHomEquiv_comp_restriction, ← comp_whiskerRight_assoc,
        sectionSpaceHomEquiv_comp_comp_eqToHom _ hι₀_eq,
        sectionSpaceHomEquiv_comp_restriction, ← Category.id_comp (sectionSpaceRestriction SSet.ι₀ pK R),
        sectionSpaceHomEquiv_comp_restriction, ← comp_whiskerRight_assoc, SSet.ι₀_comp]
    constructor
    · intro hM
      have hcomp := h23.comp_mem _ _ hu1 hM
      rw [hcomm0] at hcomp
      exact h23.of_postcomp _ _
        (h23.comp_mem _ _ h0
          (simplicialGeometricWeakEquivalences.of_isIso (eqToHom (congrArg (sectionSpace pK) hι₀_eq))))
        hcomp
    · intro hN
      have hcomp := h23.comp_mem _ _ hN
        (h23.comp_mem _ _ h0
          (simplicialGeometricWeakEquivalences.of_isIso (eqToHom (congrArg (sectionSpace pK) hι₀_eq))))
      rw [← hcomm0] at hcomp
      exact h23.of_precomp _ _ hu1 hcomp
  dsimp only [trA]
  rw [← hQ.base]
  refine (hSquare (simplicialRightConeDiagram.app A₀) Q (hColim_inl hQ.2) (hColim_inl hQ.3)).2 ?_
  refine (hSquare (simplicialRightConePoint.app A₀) Q
    (hRightAnodyne _ (rightAnodyneExtensions_simplicialJoinInr_point A₀) _)
    (hRightAnodyne _ (rightAnodyneExtensions_simplicialJoinInr_point A₀) _)).1 ?_
  -- Step 6: Identify `(simplicialRightConePoint.app A₀ ▷ Δ[1]) ≫ Q` with `transformationEdge Q apex`:
  let eB : (Δ[0] : SSet.{u + 1}) ⊗ Δ[1] ≅ Δ[1] :=
    { hom := snd Δ[0] Δ[1]
      inv := lift (stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 Δ[1])
      hom_inv_id := by
        apply CartesianMonoidalCategory.hom_ext
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        · rw [Category.assoc, lift_snd, Category.comp_id, Category.id_comp]
      inv_hom_id := lift_snd _ _ }
  refine (geometric_sectionSpaceRestriction_of_iso_square (i' := stdSimplex.δ (1 : Fin 2))
    (Iso.refl Δ[0]) eB ?_ pK
    ((simplicialRightConePoint.app A₀ ▷ Δ[1]) ≫ Q)
    (transformationEdge Q (simplicialRightConeVertex A₀)) ?_).2 ?_
  · rw [Iso.refl_hom, Category.id_comp]
    change lift (𝟙 Δ[0]) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ snd Δ[0] Δ[1] = stdSimplex.δ 1
    rw [lift_snd, stdSimplex.δ_one_eq_const]
  · dsimp only [eB, transformationEdge]
    rw [← Category.assoc]
    refine congrArg (· ≫ Q) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · rw [Category.assoc, lift_fst, SSet.comp_const, whiskerRight_fst]
      have hpt : simplicialRightConePoint.app A₀ = SSet.const (simplicialRightConeVertex A₀) :=
        SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm
      rw [hpt, SSet.comp_const]
    · rw [Category.assoc, lift_snd, Category.comp_id, whiskerRight_snd]; rfl
  · exact geometric_sectionSpaceRestriction_fat_of_isEquivalenceEdge K₀
      (hQ.isStalkEquivalence_iff.1 (isStalkEquivalence_of_isNConnective_top hfE (ULift.up x)))

/-! #### Strict Kan pullback squares of sheaves and hypercompleteness of `stageSheaf n` -/

section StageSheafHypercompleteness

open HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

/-- The chart `Δ¹ ⊗ Δ¹ ⟶ UL.obj (nerve SquarePoset.{u})`. -/
private def squareConeChart' :
    (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (SSet.uliftFunctor.{u + 1, u}).obj (nerve SquarePoset.{u}) :=
  horn22LeftConeIsoSquare.inv ≫ liftedSquareConeChart

private theorem uliftTarget_naturality_down {A : SSet.{u + 1}} {B : SSet.{u}}
    (f : A ⟶ (SSet.uliftFunctor.{u + 1, u}).obj B) {d₁ d₂ : SimplexCategoryᵒᵖ}
    (φ : d₁ ⟶ d₂) (x : A.obj d₁) :
    (f.app d₂ (A.map φ x)).down = B.map φ (f.app d₁ x).down :=
  congrArg ULift.down (ConcreteCategory.congr_hom (f.naturality φ) x)

/-- The chart `Δ¹ ⊗ Δ¹ ⟶ UL.obj (nerve SquarePoset.{u})` sends `squareShapeVertex i j` to
`ULift.up (nerveVertex ⟨(i, j)⟩)`. -/
private theorem squareChart_app_vertex (i j : Fin 2) :
    squareConeChart'.app (op ⦋0⦌) (squareShapeVertex i j) =
      ULift.up (nerveVertex (⟨(i, j)⟩ : SquarePoset.{u})) := by
  let X0 : SSet.{u} := (SimplicialObject.const (Type u)).obj (ULift.{u} (Fin 0))
  let X1 : SSet.{u} := (SimplicialObject.const (Type u)).obj (ULift.{u} (Fin 1))
  let X2 : SSet.{u} := (SimplicialObject.const (Type u)).obj (ULift.{u} (Fin 2))
  let X3 : SSet.{u} := (SimplicialObject.const (Type u)).obj (ULift.{u} (Fin 3))
  let f01 : X0 ⟶ X1 := { app := fun _ ↦ TypeCat.ofHom fun x ↦ x.down.elim0, naturality := fun _ _ _ ↦ rfl }
  let f02 : X0 ⟶ X2 := { app := fun _ ↦ TypeCat.ofHom fun x ↦ x.down.elim0, naturality := fun _ _ _ ↦ rfl }
  let f13 : X1 ⟶ X3 :=
    { app := fun _ ↦ TypeCat.ofHom fun x ↦ ULift.up (Fin.castLE (show 1 ≤ 3 by decide) x.down)
      naturality := fun _ _ _ ↦ rfl }
  let f23 : X2 ⟶ X3 :=
    { app := fun _ ↦ TypeCat.ofHom fun x ↦ ULift.up (Fin.castLE (show 2 ≤ 3 by decide) x.down)
      naturality := fun _ _ _ ↦ rfl }
  have hw : f01 ≫ f13 = f02 ≫ f23 := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; exact x.down.elim0
  let v := squareConeChart'.app (op ⦋0⦌) (squareShapeVertex i j)
  have hv_obj : spaces.ofKan ((strictKanDiagram (strictSquareDiagram f01 f02 f13 f23 hw)
      (strictSquareDiagram_kanComplex f01 f02 f13 f23 hw)).obj (v.down.obj 0)) =
      (strictKanSquareNerve f01 f02 f13 f23 hw).app (op ⦋0⦌) (squareTensorVertex i j) := by
    have h1 : v = ULift.up (nerveEquiv.symm (v.down.obj 0)) := ULift.ext (ComposableArrows.ext₀ rfl)
    change _ = (strictKanDiagramNerve (strictSquareDiagram f01 f02 f13 f23 hw)
      (strictSquareDiagram_kanComplex f01 f02 f13 f23 hw)).app (op ⦋0⦌) v
    rw [h1, strictKanDiagramNerve_vertex]; rfl
  have hv_eq : v.down.obj 0 = ⟨(i, j)⟩ := by
    have hcard : ∀ (a b : SquarePoset.{u}),
        spaces.ofKan ((strictKanDiagram (strictSquareDiagram f01 f02 f13 f23 hw)
          (strictSquareDiagram_kanComplex f01 f02 f13 f23 hw)).obj a) =
        spaces.ofKan ((strictKanDiagram (strictSquareDiagram f01 f02 f13 f23 hw)
          (strictSquareDiagram_kanComplex f01 f02 f13 f23 hw)).obj b) → a = b := by
      intro ⟨⟨a1, a2⟩⟩ ⟨⟨b1, b2⟩⟩ hEq
      have hobj : ((strictKanDiagram (strictSquareDiagram f01 f02 f13 f23 hw)
            (strictSquareDiagram_kanComplex f01 f02 f13 f23 hw)).obj ⟨(a1, a2)⟩).obj _⦋0⦌ =
          ((strictKanDiagram (strictSquareDiagram f01 f02 f13 f23 hw)
            (strictSquareDiagram_kanComplex f01 f02 f13 f23 hw)).obj ⟨(b1, b2)⟩).obj _⦋0⦌ :=
        congrArg (fun x : spaces.{u} _⦋0⦌ ↦ (spaces.vertexEquiv x).obj _⦋0⦌) hEq
      have hc : ∀ m k : ℕ, (ULift.{u} (Fin m) = ULift.{u} (Fin k)) → m = k := fun m k heq ↦ by
        have hEquiv : Fin m ≃ Fin k := Equiv.ulift.symm.trans ((Equiv.cast heq).trans Equiv.ulift)
        simpa using Fintype.card_congr hEquiv
      fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2
      all_goals
        first
        | rfl
        | (dsimp only [strictKanDiagram, strictSquareDiagram, squarePosetDiagram,
            SimplicialObject.const, Functor.const_obj_obj, X0, X1, X2, X3] at hobj
           exact absurd (hc _ _ hobj) (by decide))
    apply hcard
    rw [hv_obj]
    fin_cases i <;> fin_cases j
    · exact strictKanSquareNerve_vertex₀₀ f01 f02 f13 f23 hw
    · exact strictKanSquareNerve_vertex₀₁ f01 f02 f13 f23 hw
    · exact strictKanSquareNerve_vertex₁₀ f01 f02 f13 f23 hw
    · exact strictKanSquareNerve_vertex₁₁ f01 f02 f13 f23 hw
  exact ULift.ext (ComposableArrows.ext₀ hv_eq)

/-- Kan-valued product functor `(Opens X)ᵒᵖ × SquarePoset ⥤ KanCat` of a strict commutative square
of Kan presheaves on `CoherentSpaceU.{u}`. -/
private def strictKanSquareKanFunctor
    {P A B S : (Opens CoherentSpaceU.{u})ᵒᵖ ⥤ SSet.{u}}
    (a : P ⟶ A) (b : P ⟶ B) (p : A ⟶ S) (q : B ⟶ S) (w : a ≫ p = b ≫ q)
    (hP : ∀ U, (P.obj U).KanComplex) (hA : ∀ U, (A.obj U).KanComplex)
    (hB : ∀ U, (B.obj U).KanComplex) (hS : ∀ U, (S.obj U).KanComplex) :
    (Opens (ULift.{u + 1} CoherentSpaceU.{u}))ᵒᵖ × SquarePoset.{u} ⥤ KanCat.{u} :=
  let sqPre : SquarePoset.{u} ⥤ (Opens CoherentSpaceU.{u})ᵒᵖ ⥤ SSet.{u} :=
    squarePosetDiagram (ComposableArrows.mk₁ (ComposableArrows.homMk₁ a q w.symm :
      ComposableArrows.mk₁ b ⟶ ComposableArrows.mk₁ p))
  have hsqKan : ∀ (s : SquarePoset.{u}) (U : (Opens CoherentSpaceU.{u})ᵒᵖ),
      ((sqPre.obj s).obj U).KanComplex := fun s U ↦ by
    rcases s with ⟨⟨i, j⟩⟩
    fin_cases i <;> fin_cases j
    · exact hP U
    · exact hB U
    · exact hA U
    · exact hS U
  { obj := fun x ↦ ⟨(sqPre.obj x.2).obj (op ((Homeomorph.ulift.{u + 1, u}).opensCongr x.1.unop)),
      hsqKan x.2 _⟩
    map := fun {x y} f ↦ ObjectProperty.homMk
      ((sqPre.obj x.2).map (homOfLE (show (Homeomorph.ulift.{u + 1, u}).opensCongr y.1.unop ≤
          (Homeomorph.ulift.{u + 1, u}).opensCongr x.1.unop from fun a ha ↦ leOfHom f.1.unop ha)).op ≫
        (sqPre.map f.2).app (op ((Homeomorph.ulift.{u + 1, u}).opensCongr y.1.unop)))
    map_id := fun x ↦ by
      apply ObjectProperty.hom_ext
      change (sqPre.obj x.2).map _ ≫ (sqPre.map (𝟙 x.2)).app _ = 𝟙 _
      rw [show (homOfLE (show (Homeomorph.ulift.{u + 1, u}).opensCongr x.1.unop ≤
          (Homeomorph.ulift.{u + 1, u}).opensCongr x.1.unop from fun _ ha ↦ ha)).op = 𝟙 _ from
        Subsingleton.elim _ _]
      simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
    map_comp := fun {x y z} f g ↦ by
      apply ObjectProperty.hom_ext
      change (sqPre.obj x.2).map _ ≫ (sqPre.map (f.2 ≫ g.2)).app _ =
        ((sqPre.obj x.2).map _ ≫ (sqPre.map f.2).app _) ≫
          ((sqPre.obj y.2).map _ ≫ (sqPre.map g.2).app _)
      rw [CategoryTheory.Functor.map_comp, NatTrans.comp_app, Category.assoc,
        ← NatTrans.naturality_assoc (sqPre.map f.2), ← CategoryTheory.Functor.map_comp_assoc]
      exact congrArg (· ≫ _) (congrArg ((sqPre.obj x.2).map) (Subsingleton.elim _ _)) }

/-- Presheaf-valued square `Δ¹ ⊗ Δ¹ ⟶ Fun(nerve (Opens X)ᵒᵖ, spaces)` associated to a strict
commutative square of Kan presheaves on `CoherentSpaceU.{u}`. -/
private def strictKanSquarePresheaves
    {P A B S : (Opens CoherentSpaceU.{u})ᵒᵖ ⥤ SSet.{u}}
    (a : P ⟶ A) (b : P ⟶ B) (p : A ⟶ S) (q : B ⟶ S) (w : a ≫ p = b ≫ q)
    (hP : ∀ U, (P.obj U).KanComplex) (hA : ∀ U, (A.obj U).KanComplex)
    (hB : ∀ U, (B.obj U).KanComplex) (hS : ∀ U, (S.obj U).KanComplex) :
    (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶
      (ihom (nerve (Opens (ULift.{u + 1} CoherentSpaceU.{u}))ᵒᵖ)).obj spaces.{u} :=
  let X := ULift.{u + 1} CoherentSpaceU.{u}
  let sqKan := strictKanSquareKanFunctor a b p q w hP hA hB hS
  let uncurryMap : nerve (Opens X)ᵒᵖ ⊗ ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) ⟶ spaces.{u} :=
    { app := fun d ↦ TypeCat.ofHom fun pair ↦
        (ordinaryToSimplicialNerve KanCat.{u}).app d
          ((Functor.prod' pair.1 (squareConeChart'.app d pair.2).down) ⋙ sqKan)
      naturality := fun d₁ d₂ φ ↦ ConcreteCategory.hom_ext _ _ fun ⟨σ, τ⟩ ↦ by
        have hnat := ConcreteCategory.congr_hom ((ordinaryToSimplicialNerve KanCat.{u}).naturality φ)
          ((Functor.prod' σ (squareConeChart'.app d₁ τ).down) ⋙ sqKan)
        refine (congrArg ((ordinaryToSimplicialNerve KanCat.{u}).app d₂) ?_).trans hnat
        change Functor.prod' ((nerve (Opens X)ᵒᵖ).map φ σ)
            (squareConeChart'.app d₂ (((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]).map φ τ)).down ⋙ sqKan = _
        rw [uliftTarget_naturality_down squareConeChart' φ τ]
        exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ by
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl) }
  curry uncurryMap

private theorem strictKanSquarePresheaves_vertex
    {P A B S : (Opens CoherentSpaceU.{u})ᵒᵖ ⥤ SSet.{u}}
    (a : P ⟶ A) (b : P ⟶ B) (p : A ⟶ S) (q : B ⟶ S) (w : a ≫ p = b ≫ q)
    (hP : ∀ U, (P.obj U).KanComplex) (hA : ∀ U, (A.obj U).KanComplex)
    (hB : ∀ U, (B.obj U).KanComplex) (hS : ∀ U, (S.obj U).KanComplex)
    (i j : Fin 2) :
    let X := ULift.{u + 1} CoherentSpaceU.{u}
    let sqPre : SquarePoset.{u} ⥤ (Opens CoherentSpaceU.{u})ᵒᵖ ⥤ SSet.{u} :=
      squarePosetDiagram (ComposableArrows.mk₁ (ComposableArrows.homMk₁ a q w.symm :
        ComposableArrows.mk₁ b ⟶ ComposableArrows.mk₁ p))
    have hsqKan : ∀ (s : SquarePoset.{u}) (U : (Opens CoherentSpaceU.{u})ᵒᵖ),
        ((sqPre.obj s).obj U).KanComplex := fun s U ↦ by
      rcases s with ⟨⟨i', j'⟩⟩; fin_cases i' <;> fin_cases j'
      · exact hP U
      · exact hB U
      · exact hA U
      · exact hS U
    (functionSpaceVertexEquiv (nerve (Opens X)ᵒᵖ) spaces.{u}).symm
      ((strictKanSquarePresheaves a b p q w hP hA hB hS).app (op ⦋0⦌) (squareShapeVertex i j)) =
      strictPresheafDiagramOfSpace (sqPre.obj ⟨(i, j)⟩) (hsqKan ⟨(i, j)⟩) := by
  intro X sqPre hsqKan
  let sPre := strictKanSquarePresheaves a b p q w hP hA hB hS
  let sqKan := strictKanSquareKanFunctor a b p q w hP hA hB hS
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro σ
  have hu : uncurry (SSet.yonedaEquiv.symm (sPre.app (op ⦋0⦌) (squareShapeVertex i j))) =
      (nerve (Opens X)ᵒᵖ ◁ SSet.yonedaEquiv.symm (squareShapeVertex i j)) ≫ uncurry sPre := by
    rw [← SSet.yonedaEquiv_symm_comp, uncurry_natural_left]
  have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app
    (uncurry_functionSpaceVertex' ((functionSpaceVertexEquiv _ _).symm
      (sPre.app (op ⦋0⦌) (squareShapeVertex i j)))) d)
    ((σ, stdSimplex.objMk (OrderHom.const _ (0 : Fin 1))) : (nerve (Opens X)ᵒᵖ ⊗ Δ[0]).obj d)
  rw [Equiv.apply_symm_apply, hu] at h1
  refine h1.symm.trans ?_
  dsimp only [sPre, strictKanSquarePresheaves]
  rw [uncurry_curry]
  refine congrArg ((ordinaryToSimplicialNerve KanCat.{u}).app d) ?_
  have hch : (squareConeChart'.app d (((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]).map
        (SimplexCategory.const d.unop ⦋0⦌ 0).op (squareShapeVertex i j))).down =
      (nerve SquarePoset.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
        (nerveVertex (⟨(i, j)⟩ : SquarePoset.{u})) :=
    (uliftTarget_naturality_down squareConeChart' _ _).trans
      (congrArg ((nerve SquarePoset.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op)
        (congrArg ULift.down (squareChart_app_vertex i j)))
  change Functor.prod' σ (squareConeChart'.app d
      (((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
        (squareShapeVertex i j))).down ⋙ sqKan = _
  rw [hch]
  refine ComposableArrows.ext (fun _ ↦ rfl) fun k hk ↦ ?_
  apply ObjectProperty.hom_ext
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  change (sqPre.obj ⟨(i, j)⟩).map _ ≫ (sqPre.map (𝟙 ⟨(i, j)⟩)).app _ =
    (sqPre.obj ⟨(i, j)⟩).map _
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.comp_id]
  exact congrArg ((sqPre.obj ⟨(i, j)⟩).map) (Subsingleton.elim _ _)

/-- Given a strict commutative square of Kan sheaves on `CoherentSpaceU.{u}`, constructs the
corresponding square `Δ¹ ⊗ Δ¹ ⟶ Shv(ULift CoherentSpaceU)` whose sections at each open `U`
coincide with `strictKanSquareNerve`. -/
private def strictKanSquareSheaves
    {P A B S : (Opens CoherentSpaceU.{u})ᵒᵖ ⥤ SSet.{u}}
    (a : P ⟶ A) (b : P ⟶ B) (p : A ⟶ S) (q : B ⟶ S) (w : a ≫ p = b ≫ q)
    (hP : ∀ U, (P.obj U).KanComplex) (hA : ∀ U, (A.obj U).KanComplex)
    (hB : ∀ U, (B.obj U).KanComplex) (hS : ∀ U, (S.obj U).KanComplex)
    (hshP : IsSheaf (strictPresheafDiagramOfSpace P hP))
    (hshA : IsSheaf (strictPresheafDiagramOfSpace A hA))
    (hshB : IsSheaf (strictPresheafDiagramOfSpace B hB))
    (hshS : IsSheaf (strictPresheafDiagramOfSpace S hS)) :
    (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶
      (sheavesOfSpace (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u} : SSet.{u + 1}) :=
  Subcomplex.lift (strictKanSquarePresheaves a b p q w hP hA hB hS) <|
    range_le_fullSubcategory_of_vertices _ _ fun ⟨v1, v2⟩ ↦ by
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v1
      obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v2
      change IsSheaf ((functionSpaceVertexEquiv _ _).symm
        ((strictKanSquarePresheaves a b p q w hP hA hB hS).app (op ⦋0⦌) (squareShapeVertex i j)))
      rw [strictKanSquarePresheaves_vertex a b p q w hP hA hB hS i j]
      fin_cases i <;> fin_cases j
      · exact hshP
      · exact hshB
      · exact hshA
      · exact hshS

private theorem strictKanSquareSheaves_vertex
    {P A B S : (Opens CoherentSpaceU.{u})ᵒᵖ ⥤ SSet.{u}}
    (a : P ⟶ A) (b : P ⟶ B) (p : A ⟶ S) (q : B ⟶ S) (w : a ≫ p = b ≫ q)
    (hP : ∀ U, (P.obj U).KanComplex) (hA : ∀ U, (A.obj U).KanComplex)
    (hB : ∀ U, (B.obj U).KanComplex) (hS : ∀ U, (S.obj U).KanComplex)
    (hshP : IsSheaf (strictPresheafDiagramOfSpace P hP))
    (hshA : IsSheaf (strictPresheafDiagramOfSpace A hA))
    (hshB : IsSheaf (strictPresheafDiagramOfSpace B hB))
    (hshS : IsSheaf (strictPresheafDiagramOfSpace S hS)) :
    let sq := strictKanSquareSheaves a b p q w hP hA hB hS hshP hshA hshB hshS
    sq.app (op ⦋0⦌) (squareShapeVertex 0 0) = sheafOfDiagram _ hshP ∧
    sq.app (op ⦋0⦌) (squareShapeVertex 1 0) = sheafOfDiagram _ hshA ∧
    sq.app (op ⦋0⦌) (squareShapeVertex 0 1) = sheafOfDiagram _ hshB ∧
    sq.app (op ⦋0⦌) (squareShapeVertex 1 1) = sheafOfDiagram _ hshS := by
  intro sq
  have hv (i j : Fin 2) :
      ((sheavesOfSpace (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u}).ι.app (op ⦋0⦌))
        (sq.app (op ⦋0⦌) (squareShapeVertex i j)) =
        (strictKanSquarePresheaves a b p q w hP hA hB hS).app (op ⦋0⦌) (squareShapeVertex i j) :=
    rfl
  refine ⟨Subtype.ext ((functionSpaceVertexEquiv _ _).symm.injective ?_),
          Subtype.ext ((functionSpaceVertexEquiv _ _).symm.injective ?_),
          Subtype.ext ((functionSpaceVertexEquiv _ _).symm.injective ?_),
          Subtype.ext ((functionSpaceVertexEquiv _ _).symm.injective ?_)⟩
  · exact (congrArg (functionSpaceVertexEquiv _ _).symm (hv 0 0)).trans
      ((strictKanSquarePresheaves_vertex a b p q w hP hA hB hS 0 0).trans
        (sheafDiagram_sheafOfDiagram _ hshP).symm)
  · exact (congrArg (functionSpaceVertexEquiv _ _).symm (hv 1 0)).trans
      ((strictKanSquarePresheaves_vertex a b p q w hP hA hB hS 1 0).trans
        (sheafDiagram_sheafOfDiagram _ hshA).symm)
  · exact (congrArg (functionSpaceVertexEquiv _ _).symm (hv 0 1)).trans
      ((strictKanSquarePresheaves_vertex a b p q w hP hA hB hS 0 1).trans
        (sheafDiagram_sheafOfDiagram _ hshB).symm)
  · exact (congrArg (functionSpaceVertexEquiv _ _).symm (hv 1 1)).trans
      ((strictKanSquarePresheaves_vertex a b p q w hP hA hB hS 1 1).trans
        (sheafDiagram_sheafOfDiagram _ hshS).symm)

private theorem isPullbackSquare_strictKanSquareSheaves
    {P A B S : (Opens CoherentSpaceU.{u})ᵒᵖ ⥤ SSet.{u}}
    {a : P ⟶ A} {b : P ⟶ B} {p : A ⟶ S} {q : B ⟶ S}
    (hpb : IsPullback a b p q) (hp : ∀ U, Fibration (p.app U))
    (hP : ∀ U, (P.obj U).KanComplex) (hA : ∀ U, (A.obj U).KanComplex)
    (hB : ∀ U, (B.obj U).KanComplex) (hS : ∀ U, (S.obj U).KanComplex)
    (hshP : IsSheaf (strictPresheafDiagramOfSpace P hP))
    (hshA : IsSheaf (strictPresheafDiagramOfSpace A hA))
    (hshB : IsSheaf (strictPresheafDiagramOfSpace B hB))
    (hshS : IsSheaf (strictPresheafDiagramOfSpace S hS)) :
    IsPullbackSquare (strictKanSquareSheaves a b p q hpb.w hP hA hB hS hshP hshA hshB hshS) := by
  let X := ULift.{u + 1} CoherentSpaceU.{u}
  refine (isPullbackSquare_sheavesOfSpace_iff (X := X) admitsFiniteColimits_op_spaces _).2 fun U ↦ ?_
  let U' : (Opens CoherentSpaceU.{u})ᵒᵖ := op ((Homeomorph.ulift.{u + 1, u}).opensCongr U)
  let : (P.obj U').KanComplex := hP U'
  let : (A.obj U').KanComplex := hA U'
  let : (B.obj U').KanComplex := hB U'
  let : (S.obj U').KanComplex := hS U'
  let : Fibration (p.app U') := hp U'
  have hpbU : IsPullback (a.app U') (b.app U') (p.app U') (q.app U') :=
    hpb.map ((CategoryTheory.evaluation _ _).obj U')
  have heval : strictKanSquareSheaves a b p q hpb.w hP hA hB hS hshP hshA hshB hshS ≫
      sheafEvaluation spaces.{u} U =
      strictKanSquareNerve (a.app U') (b.app U') (p.app U') (q.app U')
        (NatTrans.congr_app hpb.w U') := by
    rw [sheafEvaluation, ← Category.assoc,
      show strictKanSquareSheaves a b p q hpb.w hP hA hB hS hshP hshA hshB hshS ≫
          (sheavesOfSpace X spaces.{u}).ι =
          strictKanSquarePresheaves a b p q hpb.w hP hA hB hS from Subcomplex.lift_ι _ _,
      comp_evalAtVertex]
    dsimp only [strictKanSquarePresheaves]
    rw [uncurry_curry]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro τ
    let ρ : ComposableArrows SquarePoset.{u} d.unop.len := (squareConeChart'.app d τ).down
    let σU : ComposableArrows (Opens X)ᵒᵖ d.unop.len :=
      (SSet.const (posetOpVertex U) : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ nerve (Opens X)ᵒᵖ).app d τ
    change (ordinaryToSimplicialNerve KanCat.{u}).app d
        (Functor.prod' σU ρ ⋙ strictKanSquareKanFunctor a b p q hpb.w hP hA hB hS) =
      (ordinaryToSimplicialNerve KanCat.{u}).app d
        (ρ ⋙ strictKanDiagram (strictSquareDiagram (a.app U') (b.app U') (p.app U') (q.app U')
          (NatTrans.congr_app hpb.w U'))
          (strictSquareDiagram_kanComplex (a.app U') (b.app U') (p.app U') (q.app U')
            (NatTrans.congr_app hpb.w U')))
    refine congrArg ((ordinaryToSimplicialNerve KanCat.{u}).app d) ?_
    refine ComposableArrows.ext (fun k ↦ ?_) fun k hk ↦ ?_
    · apply ObjectProperty.FullSubcategory.ext
      change ((squarePosetDiagram (ComposableArrows.mk₁ (ComposableArrows.homMk₁ a q hpb.w.symm :
          ComposableArrows.mk₁ b ⟶ ComposableArrows.mk₁ p))).obj (ρ.obj k)).obj U' =
        (strictSquareDiagram (a.app U') (b.app U') (p.app U') (q.app U')
          (NatTrans.congr_app hpb.w U')).obj (ρ.obj k)
      rcases ρ.obj k with ⟨⟨i, j⟩⟩
      fin_cases i <;> fin_cases j <;> rfl
    · apply ObjectProperty.hom_ext
      let sqPre := squarePosetDiagram (ComposableArrows.mk₁ (ComposableArrows.homMk₁ a q hpb.w.symm :
        ComposableArrows.mk₁ b ⟶ ComposableArrows.mk₁ p))
      let sqDia := strictSquareDiagram (a.app U') (b.app U') (p.app U') (q.app U')
        (NatTrans.congr_app hpb.w U')
      have heqHom : ∀ {K₁ K₂ : KanCat.{u}} (h : K₁ = K₂),
          (eqToHom h).hom = eqToHom (congrArg ObjectProperty.FullSubcategory.obj h) := by
        rintro K _ rfl; rfl
      have hmap : ∀ {s₁ s₂ : SquarePoset.{u}} (f : s₁ ⟶ s₂)
          (h₁ : (sqPre.obj s₁).obj U' = sqDia.obj s₁)
          (h₂ : sqDia.obj s₂ = (sqPre.obj s₂).obj U'),
          (sqPre.obj s₁).map (𝟙 U') ≫ (sqPre.map f).app U' =
          eqToHom h₁ ≫ sqDia.map f ≫ eqToHom h₂ := by
        rintro ⟨⟨i₁, j₁⟩⟩ ⟨⟨i₂, j₂⟩⟩ f h₁ h₂
        fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂
        all_goals
          first
          | (exfalso; have h := leOfHom f; simp [Prod.le_def] at h; done)
          | (simp only [eqToHom_refl, Category.comp_id, Category.id_comp,
              CategoryTheory.Functor.map_id];
             rw [Subsingleton.elim f (𝟙 _), CategoryTheory.Functor.map_id,
              CategoryTheory.Functor.map_id, NatTrans.id_app]; rfl)
          | (simp only [eqToHom_refl, Category.comp_id, Category.id_comp,
              CategoryTheory.Functor.map_id];
             simp [sqPre, sqDia, squarePosetDiagram, strictSquareDiagram])
      have hcomp : ∀ {K₁ K₂ K₃ : KanCat.{u}} (f : K₁ ⟶ K₂) (g : K₂ ⟶ K₃),
          (f ≫ g).hom = f.hom ≫ g.hom := fun _ _ ↦ rfl
      rw [hcomp, hcomp, heqHom, heqHom]
      change (sqPre.obj (ρ.obj ⟨k, Nat.lt_of_lt_of_le hk (Nat.le_succ _)⟩)).map _ ≫
          (sqPre.map (ρ.map' k (k + 1))).app U' =
        eqToHom _ ≫ sqDia.map (ρ.map' k (k + 1)) ≫ eqToHom _
      rw [show (homOfLE _ : (Homeomorph.ulift.{u + 1, u}).opensCongr U ⟶
          (Homeomorph.ulift.{u + 1, u}).opensCongr U).op = 𝟙 U' from Subsingleton.elim _ _]
      exact hmap (ρ.map' k (k + 1)) _ _
  rw [heval]
  exact isPullbackSquare_strictKanSquareNerve (a.app U') (b.app U') (p.app U') (q.app U') hpbU

/-- **Every filtered stage sheaf is hypercomplete** in `Shv(ULift CoherentSpaceU)`. -/
private theorem mem_hypercompletion_stageFilteredSheaf (n : ℕ)
    (C : Finset (StrictChain n)) (hC : IsDownwardClosedChains C) :
    sheafOfDiagram _
      ((isSimplicialPresheafSheaf_iff_isSheaf (Homeomorph.ulift.{u + 1, u} (X := CoherentSpaceU.{u}))
        (stageFilteredPresheaf.{u} n C hC) (kanComplex_stageFilteredPresheaf n C hC)).1
        (isSimplicialPresheafSheaf_stageFilteredPresheaf n C hC)) ∈
      (hypercompletion (sheavesOfSpace (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u})).obj (op ⦋0⦌) := by
  let X := ULift.{u + 1} CoherentSpaceU.{u}
  refine downwardClosedChains_induction
    (fun C hC ↦
      sheafOfDiagram _
        ((isSimplicialPresheafSheaf_iff_isSheaf (Homeomorph.ulift.{u + 1, u} (X := CoherentSpaceU.{u}))
          (stageFilteredPresheaf.{u} n C hC) (kanComplex_stageFilteredPresheaf n C hC)).1
          (isSimplicialPresheafSheaf_stageFilteredPresheaf n C hC)) ∈
        (hypercompletion (sheavesOfSpace X spaces.{u})).obj (op ⦋0⦌))
    ?_ (fun C hC c hc hproper hC' ih ↦ ?_) C hC
  · -- Base case `C = ∅`: the sheaf is final, hence hypercomplete.
    let F₀ := sheafOfDiagram _
      ((isSimplicialPresheafSheaf_iff_isSheaf (Homeomorph.ulift.{u + 1, u} (X := CoherentSpaceU.{u}))
        (stageFilteredPresheaf.{u} n ∅ (fun _ hc ↦ (Finset.notMem_empty _ hc).elim))
        (kanComplex_stageFilteredPresheaf n ∅ _)).1
        (isSimplicialPresheafSheaf_stageFilteredPresheaf n ∅ _))
    have hfin : IsFinal (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) F₀ := by
      refine (isFinal_sheavesOfSpace_iff (X := X) (C := spaces.{u})
        ⟨spaces.ofKan ⟨(stageFilteredPresheaf.{u} n ∅ (fun _ hc ↦ (Finset.notMem_empty _ hc).elim)).obj (op ⊤),
            kanComplex_stageFilteredPresheaf n ∅ _ (op ⊤)⟩,
          isFinal_ofKan_of_iso_stdSimplexZero (kanComplex_stageFilteredPresheaf n ∅ _ (op ⊤))
            (stageFilteredPresheafEmptyIso n (op ⊤))⟩ F₀).2 fun U ↦ ?_
      rw [sheafEvaluation_app_vertex, show ((functionSpaceVertexEquiv _ _).symm F₀.val) =
        sheafDiagram F₀ from rfl, sheafDiagram_sheafOfDiagram, strictPresheafDiagram_vertex]
      exact isFinal_ofKan_of_iso_stdSimplexZero
        (kanComplex_stageFilteredPresheaf n ∅ _ (op ((Homeomorph.ulift.{u + 1, u}).opensCongr U)))
        (stageFilteredPresheafEmptyIso n (op ((Homeomorph.ulift.{u + 1, u}).opensCongr U)))
    exact (mem_hypercompletion_vertex_iff _).2 (isLocal_of_isFinal hfin)
  · -- Inductive step `C ↦ insert c C`: cell-attachment pullback square with skyscraper corners.
    obtain ⟨a, b, q, hpb⟩ := stageFilteredPresheaf_cell_isPullback C hC c hc hproper
    let k := c.1.card - 1
    let K := (stagePresheaf.{u} n).obj (op c.minElem)
    let : K.KanComplex := kanComplex_stagePresheaf n _
    let x := stageSectU.{u} n c.maxElem
    let p := skyKanPresheafMap x ((pre (SSet.boundary k).ι).app K)
    let hP := kanComplex_stageFilteredPresheaf n (insert c C) hC'
    let hA := kanComplex_skyKanPresheaf x (A := (ihom (Δ[k] : SSet.{u})).obj K)
    let hB := kanComplex_stageFilteredPresheaf n C hC
    let hS := kanComplex_skyKanPresheaf x (A := (ihom (∂Δ[k] : SSet.{u})).obj K)
    let hshP := (isSimplicialPresheafSheaf_iff_isSheaf (Homeomorph.ulift.{u + 1, u}) _ hP).1
      (isSimplicialPresheafSheaf_stageFilteredPresheaf n (insert c C) hC')
    let hshA := (isSimplicialPresheafSheaf_iff_isSheaf (Homeomorph.ulift.{u + 1, u}) _ hA).1
      (isSimplicialPresheafSheaf_skyKanPresheaf x)
    let hshB := (isSimplicialPresheafSheaf_iff_isSheaf (Homeomorph.ulift.{u + 1, u}) _ hB).1
      (isSimplicialPresheafSheaf_stageFilteredPresheaf n C hC)
    let hshS := (isSimplicialPresheafSheaf_iff_isSheaf (Homeomorph.ulift.{u + 1, u}) _ hS).1
      (isSimplicialPresheafSheaf_skyKanPresheaf x)
    let sq := strictKanSquareSheaves a b p q hpb.w hP hA hB hS hshP hshA hshB hshS
    have hsqPB : IsPullbackSquare sq :=
      isPullbackSquare_strictKanSquareSheaves hpb
        (fun U ↦ fibration_skyKanPresheafMap x _ U) hP hA hB hS hshP hshA hshB hshS
    obtain ⟨hv00, hv10, hv01, hv11⟩ :=
      strictKanSquareSheaves_vertex a b p q hpb.w hP hA hB hS hshP hshA hshB hshS
    have hloc10 : IsLocal (infinityConnectiveEdges (sheavesOfSpace X spaces.{u} : SSet.{u + 1}))
        (sq.app (op ⦋0⦌) (squareShapeVertex 1 0)) := by
      rw [hv10]
      exact (mem_hypercompletion_vertex_iff _).1
        (mem_hypercompletion_skyKanSheaf x ((ihom (Δ[k] : SSet.{u})).obj K))
    have hloc01 : IsLocal (infinityConnectiveEdges (sheavesOfSpace X spaces.{u} : SSet.{u + 1}))
        (sq.app (op ⦋0⦌) (squareShapeVertex 0 1)) := by
      rw [hv01]
      exact (mem_hypercompletion_vertex_iff _).1 ih
    have hloc11 : IsLocal (infinityConnectiveEdges (sheavesOfSpace X spaces.{u} : SSet.{u + 1}))
        (sq.app (op ⦋0⦌) (squareShapeVertex 1 1)) := by
      rw [hv11]
      exact (mem_hypercompletion_vertex_iff _).1
        (mem_hypercompletion_skyKanSheaf x ((ihom (∂Δ[k] : SSet.{u})).obj K))
    have hloc00 := isLocal_of_isPullbackSquare hsqPB hloc01 hloc10 hloc11
    rw [hv00] at hloc00
    exact (mem_hypercompletion_vertex_iff _).2 hloc00

/-- **Every stage sheaf `stageSheaf n` is hypercomplete** in `Shv(ULift CoherentSpaceU)`. -/
theorem mem_hypercompletion_stageSheaf (n : ℕ) :
    stageSheaf.{u} n ∈
      (hypercompletion (sheavesOfSpace (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u})).obj (op ⦋0⦌) :=
  mem_hypercompletion_stageFilteredSheaf n (allStrictChains n)
    (fun _ _ c' _ ↦ mem_allStrictChains c')

end StageSheafHypercompleteness

end SkyscraperHypercompleteness

end Hypercompleteness

/-! ### Section 5: Sequential diagram, `F_∞`, HTT Remark 6.5.4.7, and HTT Counterexample 6.5.4.5 -/

section CounterexampleMain

open LeanFormalizations.Quasicategories
open MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open CategoryTheory.MorphismProperty
open scoped CategoryTheory.Prod

private abbrev jMap {X Y X' Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    simplicialJoin X Y ⟶ simplicialJoin X' Y' :=
  simplicialJoinBifunctor.map (f ×ₘ g)

private theorem jMap_comp {X Y X' Y' X'' Y'' : SSet.{u}}
    (f₁ : X ⟶ X') (g₁ : Y ⟶ Y') (f₂ : X' ⟶ X'') (g₂ : Y' ⟶ Y'') :
    jMap f₁ g₁ ≫ jMap f₂ g₂ = jMap (f₁ ≫ f₂) (g₁ ≫ g₂) := by
  dsimp only [jMap]
  rw [← Functor.map_comp]
  rfl

/-! #### 5A. Topological instances and sequential diagram `F_0 → F_1 → ⋯` -/

/-- `CoherentSpaceU.{u}` is compact. -/
theorem compactSpace_coherentSpaceU : CompactSpace CoherentSpaceU.{u} := by
  let : CompactSpace CoherentSpace := compactSpace_coherentSpace
  refine ⟨?_⟩
  have hrange : Set.range (Homeomorph.ulift.{u, 0} (X := CoherentSpace)).symm = Set.univ :=
    (Homeomorph.ulift.{u, 0}).symm.surjective.range_eq
  rw [← hrange]
  exact isCompact_range (Homeomorph.ulift.{u, 0}).symm.continuous

/-- `CoherentSpaceU.{u}` is quasi-separated. -/
theorem quasiSeparatedSpace_coherentSpaceU : QuasiSeparatedSpace CoherentSpaceU.{u} := by
  let : QuasiSeparatedSpace CoherentSpace := quasiSeparatedSpace_coherentSpace
  exact (Homeomorph.ulift.{u, 0} (X := CoherentSpace)).isOpenEmbedding.quasiSeparatedSpace

/-- `CoherentSpaceU.{u}` is prespectral (coherent). -/
theorem prespectralSpace_coherentSpaceU : PrespectralSpace CoherentSpaceU.{u} := by
  let : PrespectralSpace CoherentSpace := prespectralSpace_coherentSpace
  exact (Homeomorph.ulift.{u, 0} (X := CoherentSpace)).isOpenEmbedding.prespectralSpace

private def stageStrictPresheafMapAux (m n : ℕ) (h : m ≤ n) :
    stageStrictPresheaf.{u} m ⟶ stageStrictPresheaf.{u} n :=
  match n, h with
  | 0, h => eqToHom (congrArg stageStrictPresheaf.{u} (Nat.le_zero.1 h))
  | n + 1, h =>
    if heq : m = n + 1 then eqToHom (congrArg stageStrictPresheaf.{u} heq)
    else
      stageStrictPresheafMapAux m n (Nat.le_of_lt_succ (lt_of_le_of_ne h heq)) ≫
        stageStrictPresheafStep.{u} n

/-- Transition morphism `stageStrictPresheaf m ⟶ stageStrictPresheaf n` for `m ≤ n`. -/
private def stageStrictPresheafMap {m n : ℕ} (h : m ≤ n) :
    stageStrictPresheaf.{u} m ⟶ stageStrictPresheaf.{u} n :=
  stageStrictPresheafMapAux m n h

private theorem stageStrictPresheafMap_refl (m : ℕ) :
    stageStrictPresheafMap.{u} (le_refl m) = 𝟙 _ := by
  cases m with
  | zero => rfl
  | succ m =>
    change (if heq : m + 1 = m + 1 then eqToHom (congrArg stageStrictPresheaf.{u} heq) else _) = 𝟙 _
    rw [dite_eq_left rfl, eqToHom_refl]

private theorem stageStrictPresheafMap_comp {m n k : ℕ} (h₁ : m ≤ n) (h₂ : n ≤ k) :
    stageStrictPresheafMap.{u} h₁ ≫ stageStrictPresheafMap.{u} h₂ =
      stageStrictPresheafMap.{u} (h₁.trans h₂) := by
  induction k with
  | zero =>
    have hnk : n = 0 := Nat.le_zero.1 h₂
    subst hnk
    rw [stageStrictPresheafMap_refl, Category.comp_id]
  | succ k ih =>
    by_cases hnk : n = k + 1
    · subst hnk
      rw [stageStrictPresheafMap_refl, Category.comp_id]
    · have h₂' : n ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne h₂ hnk)
      have hmk : m ≠ k + 1 := by omega
      have hstep1 : stageStrictPresheafMap.{u} h₂ =
          stageStrictPresheafMap.{u} h₂' ≫ stageStrictPresheafStep.{u} k := by
        change (if heq : n = k + 1 then _ else _) = _
        rw [dite_eq_right hnk]; rfl
      have hstep2 : stageStrictPresheafMap.{u} (h₁.trans h₂) =
          stageStrictPresheafMap.{u} (h₁.trans h₂') ≫ stageStrictPresheafStep.{u} k := by
        change (if heq : m = k + 1 then _ else _) = _
        rw [dite_eq_right hmk]; rfl
      rw [hstep1, hstep2, ← Category.assoc, ih h₂']

/-- Evaluation of the strict sequential diagram at an open `U : (Opens CoherentSpaceU)ᵒᵖ`. -/
private def stageSeqAt (U : (Opens CoherentSpaceU.{u})ᵒᵖ) : ULift.{u} ℕ ⥤ SSet.{u} where
  obj n := (stageStrictPresheaf.{u} n.down).obj U
  map f := (stageStrictPresheafMap.{u} (leOfHom (X := ULift.{u} ℕ) f)).app U
  map_id n := by rw [stageStrictPresheafMap_refl]; rfl
  map_comp f g := by rw [← stageStrictPresheafMap_comp]; rfl

private def stageSeqKanFunctor :
    (Opens (ULift.{u + 1} CoherentSpaceU.{u}))ᵒᵖ × ULift.{u} ℕ ⥤ KanCat.{u} where
  obj p :=
    ⟨(stageStrictPresheaf.{u} p.2.down).obj (op ((Homeomorph.ulift.{u + 1, u}).opensCongr p.1.unop)),
      kanComplex_stageStrictPresheaf p.2.down _⟩
  map {p q} f :=
    ObjectProperty.homMk
      ((stageStrictPresheaf.{u} p.2.down).map
        (homOfLE (by
          intro x hx
          exact (leOfHom f.1.unop) hx :
            (Homeomorph.ulift.{u + 1, u}).opensCongr q.1.unop ≤
              (Homeomorph.ulift.{u + 1, u}).opensCongr p.1.unop)).op ≫
        (stageStrictPresheafMap.{u} (leOfHom (X := ULift.{u} ℕ) f.2)).app
          (op ((Homeomorph.ulift.{u + 1, u}).opensCongr q.1.unop)))
  map_id p := by
    apply ObjectProperty.hom_ext
    change (stageStrictPresheaf.{u} p.2.down).map (𝟙 _) ≫
      (stageStrictPresheafMap.{u} (le_refl p.2.down)).app _ = 𝟙 _
    rw [CategoryTheory.Functor.map_id, stageStrictPresheafMap_refl, NatTrans.id_app,
      Category.id_comp]
  map_comp {p q r} f g := by
    apply ObjectProperty.hom_ext
    let U₁ : (Opens CoherentSpaceU.{u})ᵒᵖ := op ((Homeomorph.ulift.{u + 1, u}).opensCongr p.1.unop)
    let U₂ : (Opens CoherentSpaceU.{u})ᵒᵖ := op ((Homeomorph.ulift.{u + 1, u}).opensCongr q.1.unop)
    let U₃ : (Opens CoherentSpaceU.{u})ᵒᵖ := op ((Homeomorph.ulift.{u + 1, u}).opensCongr r.1.unop)
    let u₁₂ : U₁ ⟶ U₂ := (homOfLE (fun x hx ↦ (leOfHom f.1.unop) hx)).op
    let u₂₃ : U₂ ⟶ U₃ := (homOfLE (fun x hx ↦ (leOfHom g.1.unop) hx)).op
    change (stageStrictPresheaf.{u} p.2.down).map (u₁₂ ≫ u₂₃) ≫
        (stageStrictPresheafMap.{u}
          ((leOfHom (X := ULift.{u} ℕ) f.2).trans (leOfHom (X := ULift.{u} ℕ) g.2))).app U₃ =
      ((stageStrictPresheaf.{u} p.2.down).map u₁₂ ≫
          (stageStrictPresheafMap.{u} (leOfHom (X := ULift.{u} ℕ) f.2)).app U₂) ≫
        ((stageStrictPresheaf.{u} q.2.down).map u₂₃ ≫
          (stageStrictPresheafMap.{u} (leOfHom (X := ULift.{u} ℕ) g.2)).app U₃)
    rw [CategoryTheory.Functor.map_comp,
      ← stageStrictPresheafMap_comp (leOfHom (X := ULift.{u} ℕ) f.2) (leOfHom (X := ULift.{u} ℕ) g.2),
      NatTrans.comp_app, Category.assoc, Category.assoc]
    congr 1
    rw [← Category.assoc,
      (stageStrictPresheafMap.{u} (leOfHom (X := ULift.{u} ℕ) f.2)).naturality u₂₃,
      Category.assoc]

private def uliftNatDownFunctor : ULift.{u + 1} ℕ ⥤ ULift.{u} ℕ where
  obj n := ⟨n.down⟩
  map f := homOfLE (leOfHom (X := ULift.{u + 1} ℕ) f)

private def uliftNatUpFunctor : ULift.{u} ℕ ⥤ ULift.{u + 1} ℕ where
  obj n := ⟨n.down⟩
  map f := homOfLE (leOfHom (X := ULift.{u} ℕ) f)

/-- Canonical isomorphism `nerve (ULift.{u + 1} ℕ) ≅ L.obj (nerve (ULift.{u} ℕ))`. -/
private def uliftNatNerveIso :
    nerve (ULift.{u + 1} ℕ) ≅ (SSet.uliftFunctor.{u + 1, u}).obj (nerve (ULift.{u} ℕ)) where
  hom :=
    { app := fun _ ↦ TypeCat.ofHom fun ρ ↦ ULift.up (ρ ⋙ uliftNatDownFunctor.{u})
      naturality := fun _ _ _ ↦ rfl }
  inv :=
    { app := fun _ ↦ TypeCat.ofHom fun ρ ↦ ρ.down ⋙ uliftNatUpFunctor.{u}
      naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro ρ
    exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)
  inv_hom_id := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro ρ
    apply ULift.ext
    exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)

private abbrev nerveToFunctor {C : Type*} [Category C] {d : SimplexCategoryᵒᵖ}
    (σ : (nerve C).obj d) : Fin (d.unop.len + 1) ⥤ C := σ

private def counterexamplePresheafSeq :
    nerve (ULift.{u + 1} ℕ) ⟶
      (ihom (nerve (Opens (ULift.{u + 1} CoherentSpaceU.{u}))ᵒᵖ)).obj spaces.{u} :=
  curry
    { app := fun d ↦ TypeCat.ofHom fun p ↦
        (ordinaryToSimplicialNerve KanCat.{u}).app d
          (Functor.prod'
            (nerveToFunctor ((fst (nerve (Opens (ULift.{u + 1} CoherentSpaceU.{u}))ᵒᵖ) (nerve (ULift.{u + 1} ℕ))).app d p))
            (nerveToFunctor ((snd (nerve (Opens (ULift.{u + 1} CoherentSpaceU.{u}))ᵒᵖ) (nerve (ULift.{u + 1} ℕ))).app d p) ⋙
              uliftNatDownFunctor.{u}) ⋙
            stageSeqKanFunctor.{u})
      naturality := fun _ _ φ ↦ ConcreteCategory.hom_ext _ _ fun p ↦
        ConcreteCategory.congr_hom ((ordinaryToSimplicialNerve KanCat.{u}).naturality φ)
          (Functor.prod'
            (nerveToFunctor ((fst (nerve (Opens (ULift.{u + 1} CoherentSpaceU.{u}))ᵒᵖ) (nerve (ULift.{u + 1} ℕ))).app _ p))
            (nerveToFunctor ((snd (nerve (Opens (ULift.{u + 1} CoherentSpaceU.{u}))ᵒᵖ) (nerve (ULift.{u + 1} ℕ))).app _ p) ⋙
              uliftNatDownFunctor.{u}) ⋙
            stageSeqKanFunctor.{u}) }

private theorem counterexamplePresheafSeq_vertex (n : ℕ) :
    counterexamplePresheafSeq.{u}.app (op ⦋0⦌) (nerveVertex (⟨n⟩ : ULift.{u + 1} ℕ)) =
      functionSpaceVertexEquiv _ _
        (strictPresheafDiagramOfSpace (stageStrictPresheaf.{u} n) (kanComplex_stageStrictPresheaf n)) := by
  apply (functionSpaceVertexEquiv _ _).symm.injective
  rw [Equiv.symm_apply_apply]
  have hsymm : (functionSpaceVertexEquiv _ _).symm
      (counterexamplePresheafSeq.{u}.app (op ⦋0⦌) (nerveVertex ⟨n⟩)) =
      lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫
        uncurry (SSet.yonedaEquiv.symm (nerveVertex (⟨n⟩ : ULift.{u + 1} ℕ)) ≫
          counterexamplePresheafSeq.{u}) := by
    rw [SSet.yonedaEquiv_symm_comp]; rfl
  rw [hsymm, uncurry_natural_left]
  dsimp only [counterexamplePresheafSeq]
  rw [uncurry_curry]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro σ
  refine congrArg ((ordinaryToSimplicialNerve KanCat.{u}).app d) ?_
  have h_eqToHom : ∀ {X Y : KanCat.{u}} (f g : X ⟶ Y), f = g →
      f = eqToHom rfl ≫ g ≫ eqToHom rfl := fun f g h ↦ by
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id, h]
  refine ComposableArrows.ext (fun _ ↦ rfl) fun k hk ↦ ?_
  refine h_eqToHom _ _ ?_
  apply ObjectProperty.hom_ext
  exact (congrArg ((stageStrictPresheaf.{u} n).map _ ≫ ·)
    (congr_app (stageStrictPresheafMap_refl.{u} n) _)).trans (Category.comp_id _)

/-- The sequential diagram `F_0 → F_1 → ⋯` of HTT Counterexample 6.5.4.5 in
`Shv(ULift CoherentSpaceU)`. -/
def counterexampleSeq :
    nerve (ULift.{u + 1} ℕ) ⟶
      (sheavesOfSpace (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u} : SSet.{u + 1}) :=
  Subcomplex.lift counterexamplePresheafSeq.{u}
    (range_le_fullSubcategory_of_vertices _ _ fun v ↦ by
      obtain ⟨⟨n⟩, rfl⟩ := nerveVertex_surjective v
      rw [counterexamplePresheafSeq_vertex n]
      exact (mem_fullSubcategory_obj_zero _ _).1 (stageSheaf.{u} n).property)

/-- On the `n`-th vertex, `counterexampleSeq` evaluates to `stageSheaf n`. -/
theorem counterexampleSeq_vertex (n : ℕ) :
    counterexampleSeq.{u}.app (op ⦋0⦌) (nerveVertex (⟨n⟩ : ULift.{u + 1} ℕ)) = stageSheaf.{u} n := by
  apply Subtype.ext
  have hι : counterexampleSeq.{u} ≫
      (sheavesOfSpace (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u}).ι =
      counterexamplePresheafSeq.{u} := Subcomplex.lift_ι _ _
  have h := ConcreteCategory.congr_hom (congr_app hι (op ⦋0⦌)) (nerveVertex (⟨n⟩ : ULift.{u + 1} ℕ))
  exact h.trans (counterexamplePresheafSeq_vertex n)

set_option backward.isDefEq.respectTransparency false in
/-- Evaluating `counterexampleSeq` at an open `U` yields the strict Kan diagram `stageSeqAt U'`. -/
private theorem counterexampleSeq_eval (U : Opens (ULift.{u + 1} CoherentSpaceU.{u})) :
    counterexampleSeq.{u} ≫ sheafEvaluation spaces.{u} U =
      uliftNatNerveIso.{u}.hom ≫
        strictKanDiagramNerve (stageSeqAt.{u} (op ((Homeomorph.ulift.{u + 1, u}).opensCongr U)))
          (fun n ↦ kanComplex_stageStrictPresheaf n.down _) := by
  let U' : (Opens CoherentSpaceU.{u})ᵒᵖ := op ((Homeomorph.ulift.{u + 1, u}).opensCongr U)
  rw [sheafEvaluation, ← Category.assoc,
    show counterexampleSeq.{u} ≫ (sheavesOfSpace _ spaces.{u}).ι = counterexamplePresheafSeq.{u} from
      Subcomplex.lift_ι _ _,
    comp_evalAtVertex]
  dsimp only [counterexamplePresheafSeq]
  rw [uncurry_curry]
  have h_eqToHom : ∀ {X Y : KanCat.{u}} (f g : X ⟶ Y), f = g →
      f = eqToHom rfl ≫ g ≫ eqToHom rfl := fun f g h ↦ by
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id, h]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro ρ
  let ρ' : ComposableArrows (ULift.{u + 1} ℕ) d.unop.len := ρ
  refine congrArg ((ordinaryToSimplicialNerve KanCat.{u}).app d) ?_
  refine ComposableArrows.ext (fun _ ↦ rfl) fun k hk ↦ ?_
  refine h_eqToHom _ _ ?_
  apply ObjectProperty.hom_ext
  have hid : ∀ (m : ℕ) (f : U' ⟶ U'), (stageStrictPresheaf.{u} m).map f = 𝟙 _ := fun m f ↦ by
    rw [Subsingleton.elim f (𝟙 U'), CategoryTheory.Functor.map_id]
  exact (congrArg (· ≫ _) (hid _ _)).trans (Category.id_comp _)

/-- The sequential diagram `F_0 → F_1 → ⋯` of HTT Counterexample 6.5.4.5 valued in the
hypercompletion `Shv(ULift CoherentSpaceU)^`. -/
def counterexampleHyperSeq :
    nerve (ULift.{u + 1} ℕ) ⟶
      (hypercompletion (sheavesOfSpace (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u}) :
        SSet.{u + 1}) :=
  Subcomplex.lift counterexampleSeq.{u}
    (range_le_fullSubcategory_of_vertices _ _ fun v ↦ by
      obtain ⟨⟨n⟩, rfl⟩ := nerveVertex_surjective v
      rw [counterexampleSeq_vertex n]
      exact (mem_fullSubcategory_obj_zero _ _).1 (mem_hypercompletion_stageSheaf.{u} n))

/-- The composite of `counterexampleHyperSeq` with the hypercompletion inclusion is
`counterexampleSeq`. -/
@[reassoc]
theorem counterexampleHyperSeq_comp_inclusion :
    counterexampleHyperSeq.{u} ≫
        hypercompletionInclusion
          (sheavesOfSpace (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u}) =
      counterexampleSeq.{u} :=
  Subcomplex.lift_ι _ _

private theorem isFiltered_uliftNat : CategoryTheory.IsFiltered (ULift.{w} ℕ) :=
  { nonempty := ⟨⟨0⟩⟩
    cocone_objs := fun a b ↦
      ⟨⟨max a.down b.down⟩, homOfLE (le_max_left _ _), homOfLE (le_max_right _ _), trivial⟩
    cocone_maps := fun _ b _ _ ↦ ⟨b, 𝟙 b, Subsingleton.elim _ _⟩ }

private theorem isFiltered_nerve_uliftNat :
    HigherToposTheory.IsFiltered (nerve (ULift.{u + 1} ℕ)) := by
  let : CategoryTheory.IsFiltered (ULift.{u + 1} ℕ) := isFiltered_uliftNat.{u + 1}
  exact isFiltered_nerve_iff_ordinary.2 inferInstance

private theorem isKappaFiltered_nerve_uliftNat :
    HigherToposTheory.IsKappaFiltered.{u + 1, v} (nerve (ULift.{u + 1} ℕ)) Cardinal.aleph0.{v} := by
  have h1 : HigherToposTheory.IsKappaFiltered (nerve (ULift.{u + 1} ℕ))
      (Cardinal.lift.{v} Cardinal.aleph0.{u + 1}) :=
    (isKappaFiltered_lift_iff.{u + 1, u + 1, v} (nerve (ULift.{u + 1} ℕ))
      Cardinal.aleph0.{u + 1}).2 isFiltered_nerve_uliftNat.{u}
  rw [Cardinal.lift_aleph0, ← Cardinal.lift_aleph0.{u + 1, v}] at h1
  exact (isKappaFiltered_lift_iff.{u + 1, v, u + 1} (nerve (ULift.{u + 1} ℕ))
    Cardinal.aleph0.{v}).1 h1

private theorem small_nerve_uliftNat : FunctorToTypes.Small.{u} (nerve (ULift.{u + 1} ℕ)) := by
  intro d
  have hEq : (nerve (ULift.{u + 1} ℕ)).obj d ≃ (nerve (ULift.{u} ℕ)).obj d :=
    { toFun := fun ρ ↦ (uliftNatNerveIso.{u}.hom.app d ρ).down
      invFun := fun ρ ↦ uliftNatNerveIso.{u}.inv.app d ⟨ρ⟩
      left_inv := fun ρ ↦ ConcreteCategory.congr_hom
        (congr_app uliftNatNerveIso.{u}.hom_inv_id d) ρ
      right_inv := fun ρ ↦ congrArg ULift.down (ConcreteCategory.congr_hom
        (congr_app uliftNatNerveIso.{u}.inv_hom_id d) ⟨ρ⟩) }
  exact small_of_injective hEq.injective

/-! #### 5B. Cone legs, colimit comparison on compact opens, `F_∞`, and `∞`-connectivity -/

/-- The apex vertex of a right cone `q : simplicialRightCone K ⟶ C`. -/
private abbrev rightConeApex {K C : SSet.{u}} (q : simplicialRightCone K ⟶ C) : C _⦋0⦌ :=
  SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ q)

private theorem rightConeApex_eq_app {K C : SSet.{u}} (q : simplicialRightCone K ⟶ C) :
    rightConeApex q = (simplicialRightConePoint.app K ≫ q).app (op ⦋0⦌)
      (SSet.stdSimplex.obj₀Equiv.symm 0) :=
  congrArg ((simplicialRightConePoint.app K ≫ q).app (op ⦋0⦌))
    (by apply SSet.stdSimplex.ext; intro _; exact Subsingleton.elim (α := Fin 1) _ _)

/-- The canonical 1-simplex in `Δ[0] ⋆ Δ[0]` from the left vertex to the right vertex. -/
private def joinZeroZeroEdge : (Δ[1] : SSet.{u}) ⟶ simplicialJoin (Δ[0] : SSet.{u}) Δ[0] :=
  (simplicialJoinStdIso 0 0).inv

private theorem yonedaEquiv_δ {C : SSet.{u}} {n : ℕ} (i : Fin (n + 2))
    (m : (Δ[n + 1] : SSet.{u}) ⟶ C) :
    C.δ i (SSet.yonedaEquiv m) = SSet.yonedaEquiv (stdSimplex.δ i ≫ m) := by
  rw [SSet.yonedaEquiv_comp, show stdSimplex.δ i = stdSimplex.map (SimplexCategory.δ i) from rfl,
    SSet.yonedaEquiv_map]
  exact (ConcreteCategory.congr_hom (m.naturality (SimplexCategory.δ i).op)
    (SSet.yonedaEquiv (𝟙 (Δ[n + 1] : SSet.{u})))).symm

private theorem joinZeroZeroEdge_δ1 :
    stdSimplex.δ (1 : Fin 2) ≫ joinZeroZeroEdge.{u} = simplicialJoinInl Δ[0] Δ[0] := by
  apply (cancel_mono (simplicialJoinStdIso 0 0).hom).1
  rw [Category.assoc, joinZeroZeroEdge, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl]
  apply SSet.yonedaEquiv.injective
  rw [show stdSimplex.δ (1 : Fin 2) = stdSimplex.map (SimplexCategory.δ 1) from rfl,
    SSet.yonedaEquiv_map, SSet.yonedaEquiv_map]
  apply SSet.stdSimplex.ext; intro i; fin_cases i
  change (SimplexCategory.δ (1 : Fin 2)).toOrderHom 0 =
    (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌).toOrderHom 0
  rw [AugmentedSimplexCategory.inl'_eval]
  rfl

private theorem joinZeroZeroEdge_δ0 :
    stdSimplex.δ (0 : Fin 2) ≫ joinZeroZeroEdge.{u} = simplicialJoinInr Δ[0] Δ[0] := by
  apply (cancel_mono (simplicialJoinStdIso 0 0).hom).1
  rw [Category.assoc, joinZeroZeroEdge, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr]
  apply SSet.yonedaEquiv.injective
  rw [show stdSimplex.δ (0 : Fin 2) = stdSimplex.map (SimplexCategory.δ 0) from rfl,
    SSet.yonedaEquiv_map, SSet.yonedaEquiv_map]
  apply SSet.stdSimplex.ext; intro i; fin_cases i
  change (SimplexCategory.δ (0 : Fin 2)).toOrderHom 0 =
    (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌).toOrderHom 0
  rw [AugmentedSimplexCategory.inr'_eval]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The leg edge of a right cone `q : K ⋆ Δ[0] ⟶ C` from vertex `k : K _⦋0⦌` to the apex. -/
private def rightConeLeg {K C : SSet.{u}} (q : simplicialRightCone K ⟶ C) (k : K _⦋0⦌) :
    Edge ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k) (rightConeApex q) :=
  let m : (Δ[1] : SSet.{u}) ⟶ C :=
    joinZeroZeroEdge ≫ jMap (SSet.const k) (𝟙 Δ[0]) ≫ q
  Edge.mk (SSet.yonedaEquiv m)
    (by
      rw [yonedaEquiv_δ]
      have h : stdSimplex.δ (1 : Fin 2) ≫ m =
          SSet.const ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k) := by
        dsimp only [m]
        rw [← Category.assoc, joinZeroZeroEdge_δ1, ← Category.assoc,
          simplicialJoinInl_naturality, Category.assoc]
        change SSet.const k ≫ simplicialRightConeDiagram.app K ≫ q = _
        exact SSet.const_comp _ _
      rw [h, SSet.yonedaEquiv_const])
    (by
      rw [yonedaEquiv_δ]
      have h : stdSimplex.δ (0 : Fin 2) ≫ m = SSet.const (rightConeApex q) := by
        dsimp only [m]
        rw [← Category.assoc, joinZeroZeroEdge_δ0, ← Category.assoc,
          simplicialJoinInr_naturality, Category.id_comp]
        change simplicialRightConePoint.app K ≫ q = SSet.const (rightConeApex q)
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const]
      rw [h, SSet.yonedaEquiv_const])

set_option backward.isDefEq.respectTransparency false in
private theorem rightConeLeg_comp {K C D : SSet.{u}} (q : simplicialRightCone K ⟶ C) (F : C ⟶ D)
    (k : K _⦋0⦌) :
    ((rightConeLeg q k).map F).edge = (rightConeLeg (q ≫ F) k).edge := by
  change F.app (op ⦋1⦌) (SSet.yonedaEquiv (joinZeroZeroEdge ≫ jMap (SSet.const k) (𝟙 Δ[0]) ≫ q)) =
    SSet.yonedaEquiv (joinZeroZeroEdge ≫ jMap (SSet.const k) (𝟙 Δ[0]) ≫ q ≫ F)
  rw [← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem rightConeLeg_precomp {K K' C : SSet.{u}} (f : K ⟶ K')
    (q : simplicialRightCone K' ⟶ C) (k : K _⦋0⦌) :
    (rightConeLeg (simplicialRightConeFunctor.map f ≫ q) k).edge =
      (rightConeLeg q (f.app (op ⦋0⦌) k)).edge := by
  change SSet.yonedaEquiv (joinZeroZeroEdge ≫ jMap (SSet.const k) (𝟙 Δ[0]) ≫
      jMap f (𝟙 Δ[0]) ≫ q) =
    SSet.yonedaEquiv (joinZeroZeroEdge ≫ jMap (SSet.const (f.app (op ⦋0⦌) k)) (𝟙 Δ[0]) ≫ q)
  rw [← Category.assoc (jMap _ _), jMap_comp, SSet.const_comp, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Two colimit diagrams with the same base have isomorphic apices in the homotopy category,
compatibly with every cone leg. -/
private theorem exists_colimitConeApex_iso_of_base_eq {K C : SSet.{u}} [C.Quasicategory]
    {q r : simplicialRightCone K ⟶ C}
    (hbase : simplicialRightConeDiagram.app K ≫ q = simplicialRightConeDiagram.app K ≫ r)
    (hq : IsColimitDiagram q) (hr : IsColimitDiagram r) :
    ∃ (e : Edge (rightConeApex q) (rightConeApex r))
      (eInv : Edge (rightConeApex r) (rightConeApex q)),
      HomotopyCategory.homMk e ≫ HomotopyCategory.homMk eInv = 𝟙 _ ∧
      HomotopyCategory.homMk eInv ≫ HomotopyCategory.homMk e = 𝟙 _ ∧
      ∀ k : K _⦋0⦌,
        ∃ legR' : Edge ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k) (rightConeApex r),
          legR'.edge = (rightConeLeg r k).edge ∧
          HomotopyCategory.homMk (rightConeLeg q k) ≫ HomotopyCategory.homMk e =
            HomotopyCategory.homMk legR' := by
  let p := simplicialRightConeDiagram.app K ≫ q
  let : (simplicialUndercategory p).Quasicategory := quasicategory_simplicialUndercategory p
  let vq : (simplicialUndercategory p) _⦋0⦌ := (simplicialUndercategoryVertexEquiv p).symm ⟨q, rfl⟩
  let vr : (simplicialUndercategory p) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv p).symm ⟨r, hbase.symm⟩
  have hvq : SimplicialMap.IsHInitial vq := by
    rw [← isInfinityColimit_iff_isHInitial, isInfinityColimit_iff_isColimitDiagram]
    simpa only [vq, Equiv.apply_symm_apply] using hq
  have hvr : SimplicialMap.IsHInitial vr := by
    rw [← isInfinityColimit_iff_isHInitial, isInfinityColimit_iff_isColimitDiagram]
    simpa only [vr, Equiv.apply_symm_apply] using hr
  obtain ⟨iq⟩ := hvq.isInitial_homotopyCategory
  obtain ⟨ir⟩ := hvr.isInitial_homotopyCategory
  let iso : HomotopyCategory.mk vq ≅ HomotopyCategory.mk vr := iq.uniqueUpToIso ir
  obtain ⟨α, hα⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom iso.hom
  obtain ⟨β, hβ⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom iso.inv
  have hαβ : HomotopyCategory.homMk α ≫ HomotopyCategory.homMk β = 𝟙 _ := by
    rw [hα, hβ]; exact iso.hom_inv_id
  have hβα : HomotopyCategory.homMk β ≫ HomotopyCategory.homMk α = 𝟙 _ := by
    rw [hα, hβ]; exact iso.inv_hom_id
  let π := simplicialUndercategoryProjection p
  have hπ_vq : π.app (op ⦋0⦌) vq = rightConeApex q := by
    rw [← Equiv.apply_symm_apply SSet.yonedaEquiv vq, ← SSet.yonedaEquiv_comp,
      simplicialUndercategoryProjection_homEquiv]
    have hval := (simplicialUndercategoryVertexEquiv p).apply_symm_apply ⟨q, rfl⟩
    change SSet.yonedaEquiv (simplicialRightConePoint.app K ≫
      (simplicialUndercategoryVertexEquiv p vq).val) = _
    rw [hval]
  have hπ_vr : π.app (op ⦋0⦌) vr = rightConeApex r := by
    rw [← Equiv.apply_symm_apply SSet.yonedaEquiv vr, ← SSet.yonedaEquiv_comp,
      simplicialUndercategoryProjection_homEquiv]
    have hval := (simplicialUndercategoryVertexEquiv p).apply_symm_apply ⟨r, hbase.symm⟩
    change SSet.yonedaEquiv (simplicialRightConePoint.app K ≫
      (simplicialUndercategoryVertexEquiv p vr).val) = _
    rw [hval]
  let e : Edge (rightConeApex q) (rightConeApex r) :=
    Edge.mk ((α.map π).edge) ((α.map π).src_eq.trans hπ_vq) ((α.map π).tgt_eq.trans hπ_vr)
  let eInv : Edge (rightConeApex r) (rightConeApex q) :=
    Edge.mk ((β.map π).edge) ((β.map π).src_eq.trans hπ_vr) ((β.map π).tgt_eq.trans hπ_vq)
  have he_inv : HomotopyCategory.homMk e ≫ HomotopyCategory.homMk eInv = 𝟙 _ := by
    have h1 : HomotopyCategory.homMk (α.map π) ≫ HomotopyCategory.homMk (β.map π) = 𝟙 _ := by
      have hmap : (SSet.mapHomotopyCategory π).map (HomotopyCategory.homMk α ≫ HomotopyCategory.homMk β) =
          𝟙 _ := by rw [hαβ, CategoryTheory.Functor.map_id]
      rw [CategoryTheory.Functor.map_comp, SSet.mapHomotopyCategory_map_homMk,
        SSet.mapHomotopyCategory_map_homMk] at hmap
      exact hmap
    have he1 : ∀ {x y x' y' : C _⦋0⦌} (hx : x = x') (hy : y = y')
        (f : Edge x y) (g : Edge y x) (f' : Edge x' y') (g' : Edge y' x'),
        f'.edge = f.edge → g'.edge = g.edge →
        HomotopyCategory.homMk f ≫ HomotopyCategory.homMk g = 𝟙 _ →
        HomotopyCategory.homMk f' ≫ HomotopyCategory.homMk g' = 𝟙 _ := by
      rintro x y _ _ rfl rfl f g f' g' hf hg hfg
      rw [Edge.ext hf, Edge.ext hg]; exact hfg
    exact he1 hπ_vq hπ_vr (α.map π) (β.map π) e eInv rfl rfl h1
  have heInv_e : HomotopyCategory.homMk eInv ≫ HomotopyCategory.homMk e = 𝟙 _ := by
    have h1 : HomotopyCategory.homMk (β.map π) ≫ HomotopyCategory.homMk (α.map π) = 𝟙 _ := by
      have hmap : (SSet.mapHomotopyCategory π).map (HomotopyCategory.homMk β ≫ HomotopyCategory.homMk α) =
          𝟙 _ := by rw [hβα, CategoryTheory.Functor.map_id]
      rw [CategoryTheory.Functor.map_comp, SSet.mapHomotopyCategory_map_homMk,
        SSet.mapHomotopyCategory_map_homMk] at hmap
      exact hmap
    have he1 : ∀ {x y x' y' : C _⦋0⦌} (hx : x = x') (hy : y = y')
        (f : Edge x y) (g : Edge y x) (f' : Edge x' y') (g' : Edge y' x'),
        f'.edge = f.edge → g'.edge = g.edge →
        HomotopyCategory.homMk f ≫ HomotopyCategory.homMk g = 𝟙 _ →
        HomotopyCategory.homMk f' ≫ HomotopyCategory.homMk g' = 𝟙 _ := by
      rintro x y _ _ rfl rfl f g f' g' hf hg hfg
      rw [Edge.ext hf, Edge.ext hg]; exact hfg
    exact he1 hπ_vr hπ_vq (β.map π) (α.map π) eInv e rfl rfl h1
  refine ⟨e, eInv, he_inv, heInv_e, fun k ↦ ?_⟩
  let mα : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ C :=
    (simplicialUndercategoryHomEquiv p Δ[1] (SSet.yonedaEquiv.symm α.edge)).val
  have hmα_d1 : jMap (𝟙 K) (stdSimplex.δ (1 : Fin 2)) ≫ mα = q := by
    have hδ : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm α.edge = SSet.yonedaEquiv.symm vq := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact α.src_eq
    have hnat := simplicialUndercategoryHomEquiv_naturality p (stdSimplex.δ (1 : Fin 2))
      (SSet.yonedaEquiv.symm α.edge)
    rw [hδ] at hnat
    exact hnat.symm.trans (congrArg Subtype.val
      ((simplicialUndercategoryVertexEquiv p).apply_symm_apply ⟨q, rfl⟩))
  have hmα_d0 : jMap (𝟙 K) (stdSimplex.δ (0 : Fin 2)) ≫ mα = r := by
    have hδ : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm α.edge = SSet.yonedaEquiv.symm vr := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact α.tgt_eq
    have hnat := simplicialUndercategoryHomEquiv_naturality p (stdSimplex.δ (0 : Fin 2))
      (SSet.yonedaEquiv.symm α.edge)
    rw [hδ] at hnat
    exact hnat.symm.trans (congrArg Subtype.val
      ((simplicialUndercategoryVertexEquiv p).apply_symm_apply ⟨r, hbase.symm⟩))
  let σ : (Δ[2] : SSet.{u}) ⟶ C :=
    (simplicialJoinStdIso 0 1).inv ≫ jMap (SSet.const k) (𝟙 Δ[1]) ≫ mα
  have hδ12_ext : ∀ (f g : (Δ[1] : SSet.{u}) ⟶ Δ[2]),
      stdSimplex.δ (1 : Fin 2) ≫ f = stdSimplex.δ (1 : Fin 2) ≫ g →
      stdSimplex.δ (0 : Fin 2) ≫ f = stdSimplex.δ (0 : Fin 2) ≫ g → f = g := by
    intro f g h0 h1
    apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.ext; intro i; fin_cases i
    · have h0' := congrArg (fun x ↦ (stdSimplex.asOrderHom x) 0) (congrArg SSet.yonedaEquiv h0)
      rw [← yonedaEquiv_δ, ← yonedaEquiv_δ] at h0'
      exact h0'
    · have h1' := congrArg (fun x ↦ (stdSimplex.asOrderHom x) 0) (congrArg SSet.yonedaEquiv h1)
      rw [← yonedaEquiv_δ, ← yonedaEquiv_δ] at h1'
      exact h1'
  have hσ_d2 : stdSimplex.δ (2 : Fin 3) ≫ σ =
      joinZeroZeroEdge ≫ jMap (SSet.const k) (𝟙 Δ[0]) ≫ q := by
    have hδ2 : stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso 0 1).inv =
        joinZeroZeroEdge ≫ jMap (𝟙 Δ[0]) (stdSimplex.δ (1 : Fin 2)) := by
      apply (cancel_mono (simplicialJoinStdIso 0 1).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      refine hδ12_ext _ _ ?_ ?_
      · rw [← Category.assoc, ← Category.assoc, joinZeroZeroEdge_δ1,
          simplicialJoinInl_naturality, Category.id_comp, simplicialJoinStdIso_inl]
        apply SSet.yonedaEquiv.injective
        apply SSet.stdSimplex.ext; intro j; fin_cases j
        change (SimplexCategory.δ (2 : Fin 3)).toOrderHom ((SimplexCategory.δ (1 : Fin 2)).toOrderHom 0) =
          (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌).toOrderHom 0
        rw [AugmentedSimplexCategory.inl'_eval]; rfl
      · rw [← Category.assoc, ← Category.assoc, joinZeroZeroEdge_δ0,
          simplicialJoinInr_naturality, Category.assoc, simplicialJoinStdIso_inr]
        apply SSet.yonedaEquiv.injective
        apply SSet.stdSimplex.ext; intro j; fin_cases j
        change (SimplexCategory.δ (2 : Fin 3)).toOrderHom ((SimplexCategory.δ (0 : Fin 2)).toOrderHom 0) =
          (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌).toOrderHom ((SimplexCategory.δ (1 : Fin 2)).toOrderHom 0)
        rw [AugmentedSimplexCategory.inr'_eval]; rfl
    dsimp only [σ]
    rw [← Category.assoc, hδ2, Category.assoc, ← Category.assoc (jMap _ _),
      jMap_comp, Category.id_comp, Category.comp_id]
    have hsplit : jMap (SSet.const k : (Δ[0] : SSet.{u}) ⟶ K) (stdSimplex.δ (1 : Fin 2)) =
        jMap (SSet.const k : (Δ[0] : SSet.{u}) ⟶ K) (𝟙 Δ[0]) ≫ jMap (𝟙 K) (stdSimplex.δ (1 : Fin 2)) := by
      rw [jMap_comp, Category.comp_id, Category.id_comp]
    rw [hsplit, Category.assoc, hmα_d1]
  have hσ_d1 : stdSimplex.δ (1 : Fin 3) ≫ σ =
      joinZeroZeroEdge ≫ jMap (SSet.const k) (𝟙 Δ[0]) ≫ r := by
    have hδ1 : stdSimplex.δ (1 : Fin 3) ≫ (simplicialJoinStdIso 0 1).inv =
        joinZeroZeroEdge ≫ jMap (𝟙 Δ[0]) (stdSimplex.δ (0 : Fin 2)) := by
      apply (cancel_mono (simplicialJoinStdIso 0 1).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      refine hδ12_ext _ _ ?_ ?_
      · rw [← Category.assoc, ← Category.assoc, joinZeroZeroEdge_δ1,
          simplicialJoinInl_naturality, Category.id_comp, simplicialJoinStdIso_inl]
        apply SSet.yonedaEquiv.injective
        apply SSet.stdSimplex.ext; intro j; fin_cases j
        change (SimplexCategory.δ (1 : Fin 3)).toOrderHom ((SimplexCategory.δ (1 : Fin 2)).toOrderHom 0) =
          (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌).toOrderHom 0
        rw [AugmentedSimplexCategory.inl'_eval]; rfl
      · rw [← Category.assoc, ← Category.assoc, joinZeroZeroEdge_δ0,
          simplicialJoinInr_naturality, Category.assoc, simplicialJoinStdIso_inr]
        apply SSet.yonedaEquiv.injective
        apply SSet.stdSimplex.ext; intro j; fin_cases j
        change (SimplexCategory.δ (1 : Fin 3)).toOrderHom ((SimplexCategory.δ (0 : Fin 2)).toOrderHom 0) =
          (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌).toOrderHom ((SimplexCategory.δ (0 : Fin 2)).toOrderHom 0)
        rw [AugmentedSimplexCategory.inr'_eval]; rfl
    dsimp only [σ]
    rw [← Category.assoc, hδ1, Category.assoc, ← Category.assoc (jMap _ _),
      jMap_comp, Category.id_comp, Category.comp_id]
    have hsplit : jMap (SSet.const k : (Δ[0] : SSet.{u}) ⟶ K) (stdSimplex.δ (0 : Fin 2)) =
        jMap (SSet.const k : (Δ[0] : SSet.{u}) ⟶ K) (𝟙 Δ[0]) ≫ jMap (𝟙 K) (stdSimplex.δ (0 : Fin 2)) := by
      rw [jMap_comp, Category.comp_id, Category.id_comp]
    rw [hsplit, Category.assoc, hmα_d0]
  have hσ_d0 : stdSimplex.δ (0 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm e.edge := by
    have hδ0 : stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso 0 1).inv =
        simplicialJoinInr Δ[0] Δ[1] := by
      apply (cancel_mono (simplicialJoinStdIso 0 1).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr]
      apply SSet.yonedaEquiv.injective
      apply SSet.stdSimplex.ext; intro i; fin_cases i
      · change (SimplexCategory.δ (0 : Fin 3)).toOrderHom 0 =
          (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌).toOrderHom 0
        rw [AugmentedSimplexCategory.inr'_eval]; rfl
      · change (SimplexCategory.δ (0 : Fin 3)).toOrderHom 1 =
          (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌).toOrderHom 1
        rw [AugmentedSimplexCategory.inr'_eval]; rfl
    dsimp only [σ]
    rw [← Category.assoc, hδ0, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
    have hproj : simplicialJoinInr K Δ[1] ≫ mα = SSet.yonedaEquiv.symm α.edge ≫ π :=
      (simplicialUndercategoryProjection_homEquiv p (SSet.yonedaEquiv.symm α.edge)).symm
    rw [hproj]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  have hbase_k : (simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k =
      (simplicialRightConeDiagram.app K ≫ r).app (op ⦋0⦌) k :=
    ConcreteCategory.congr_hom (congr_app hbase (op ⦋0⦌)) k
  let legR' : Edge ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k) (rightConeApex r) :=
    Edge.mk (rightConeLeg r k).edge ((rightConeLeg r k).src_eq.trans hbase_k.symm)
      (rightConeLeg r k).tgt_eq
  have hcs : Edge.CompStruct (rightConeLeg q k) e legR' :=
    Edge.CompStruct.mk (SSet.yonedaEquiv σ)
      (by rw [yonedaEquiv_δ, hσ_d2]; rfl)
      (by rw [yonedaEquiv_δ, hσ_d0, Equiv.apply_symm_apply])
      (by rw [yonedaEquiv_δ, hσ_d1]; rfl)
  exact ⟨legR', rfl, HomotopyCategory.homMk_comp_homMk hcs⟩

set_option backward.isDefEq.respectTransparency false in
/-- On a strict Kan cocone, the apex is `spaces.ofKan ⟨c.pt, hc⟩` and the `a`-th leg has
underlying Kan map `c.ι.app a` (up to `eqToHom` on the endpoint identifications). -/
private theorem strictKanCoconeNerve_apex_and_leg {D : Type u} [SmallCategory D]
    {F : D ⥤ SSet.{u}} (c : Cocone F) (hF : ∀ a, (F.obj a).KanComplex) (hc : c.pt.KanComplex) :
    let q := strictKanCoconeNerve c hF hc
    ∃ hA : rightConeApex q = spaces.ofKan ⟨c.pt, hc⟩,
      ∀ a : D,
        ∃ h0 : (simplicialRightConeDiagram.app _ ≫ q).app (op ⦋0⦌)
            (ULift.up (nerveEquiv.symm a)) = spaces.ofKan ⟨F.obj a, hF a⟩,
          (spacesHom (rightConeLeg q (ULift.up (nerveEquiv.symm a)))).hom =
            eqToHom (congrArg (fun v ↦ (spaces.vertexEquiv v).obj) h0) ≫
              c.ι.app a ≫
              eqToHom (congrArg (fun v ↦ (spaces.vertexEquiv v).obj) hA.symm) := by
  let q := strictKanCoconeNerve c hF hc
  have hApexInv : simplicialRightConePoint.app ((SSet.uliftFunctor.{u + 1, u}).obj (nerve D)) ≫
      (liftedOrdinaryRightConeIso D).inv =
      SSet.const (ULift.up (nerveEquiv.symm (OrdinaryRightCone.apex D))) := by
    apply (cancel_mono (liftedOrdinaryRightConeIso D).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    dsimp only [liftedOrdinaryRightConeIso, HigherToposTheory.L]
    rw [Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc]
    let vApex : (nerve (OrdinaryRightCone D)) _⦋0⦌ := nerveEquiv.symm (OrdinaryRightCone.apex D)
    have hconst : (SSet.const (ULift.up vApex) :
        (Δ[0] : SSet.{u + 1}) ⟶ (SSet.uliftFunctor.{u + 1, u}).obj (nerve (OrdinaryRightCone D))) =
        (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
          (SSet.uliftFunctor.{u + 1, u}).map (SSet.const vApex) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp]
      rfl
    have hstep1 : (SSet.uliftFunctor.{u + 1, u}).map (SSet.const vApex) ≫
        (SSet.uliftFunctor.{u + 1, u}).map (OrdinaryRightCone.nerveIso D).hom =
        (SSet.uliftFunctor.{u + 1, u}).map (LeanFormalizations.Quasicategories.simplicialJoinInr (nerve D) Δ[0]) := by
      rw [← CategoryTheory.Functor.map_comp, OrdinaryRightCone.nerveIso_hom_apex]; rfl
    have hstep2 : (SSet.uliftFunctor.{u + 1, u}).map (LeanFormalizations.Quasicategories.simplicialJoinInr (nerve D) Δ[0]) ≫
        (uliftJoinStdIso.{u, u + 1} (nerve D) ⦋0⦌).hom =
        (uliftStdIso.{u, u + 1} ⦋0⦌).hom ≫ LeanFormalizations.Quasicategories.simplicialJoinInr _ Δ[0] := by
      rw [uliftJoinStdIso, Iso.trans_hom, ← Category.assoc, uliftJoinIso_inr,
        Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom,
        LeanFormalizations.Quasicategories.simplicialJoinInr_naturality]
    change LeanFormalizations.Quasicategories.simplicialJoinInr _ Δ[0] =
      (SSet.const (ULift.up vApex) :
        (Δ[0] : SSet.{u + 1}) ⟶ (SSet.uliftFunctor.{u + 1, u}).obj (nerve (OrdinaryRightCone D))) ≫
        (SSet.uliftFunctor.{u + 1, u}).map (OrdinaryRightCone.nerveIso D).hom ≫
        (uliftJoinStdIso.{u, u + 1} (nerve D) ⦋0⦌).hom
    rw [hconst, Category.assoc, ← Category.assoc ((SSet.uliftFunctor.{u + 1, u}).map _),
      hstep1, hstep2, Iso.inv_hom_id_assoc]
  have hA : rightConeApex q = spaces.ofKan ⟨c.pt, hc⟩ := by
    change SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ (liftedOrdinaryRightConeIso D).inv ≫
      strictKanDiagramNerve (coconeExtendToRightCone c) _) = _
    rw [← Category.assoc, hApexInv, SSet.const_comp, SSet.yonedaEquiv_const]
    exact strictKanDiagramNerve_vertex (coconeExtendToRightCone c) _ (OrdinaryRightCone.apex D)
  refine ⟨hA, fun a ↦ ?_⟩
  have h0 : (simplicialRightConeDiagram.app _ ≫ q).app (op ⦋0⦌)
      (ULift.up (nerveEquiv.symm a)) = spaces.ofKan ⟨F.obj a, hF a⟩ := by
    rw [strictKanCoconeNerve_base]
    exact strictKanDiagramNerve_vertex F hF a
  refine ⟨h0, ?_⟩
  let e := rightConeLeg q (ULift.up (nerveEquiv.symm a))
  let edgeCone : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve (OrdinaryRightCone D))) _⦋1⦌ :=
    (liftedOrdinaryRightConeIso D).inv.app (op ⦋1⦌)
      (SSet.yonedaEquiv (joinZeroZeroEdge ≫
        jMap (SSet.const (ULift.up (nerveEquiv.symm a))) (𝟙 Δ[0])))
  have hsrc : edgeCone.down.obj 0 = (OrdinaryRightCone.incl D).obj a := by
    have h1 := congrArg (fun x : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve (OrdinaryRightCone D))) _⦋0⦌ ↦
        x.down.obj 0)
      (show ((SSet.uliftFunctor.{u + 1, u}).obj (nerve (OrdinaryRightCone D))).δ 1 edgeCone =
          ULift.up (nerveEquiv.symm ((OrdinaryRightCone.incl D).obj a)) by
        dsimp only [edgeCone]
        rw [← SSet.δ_naturality_apply, yonedaEquiv_δ, ← Category.assoc, joinZeroZeroEdge_δ1,
          simplicialJoinInl_naturality]
        have hbaseInv : simplicialRightConeDiagram.app ((SSet.uliftFunctor.{u + 1, u}).obj (nerve D)) ≫
            (liftedOrdinaryRightConeIso D).inv =
            (SSet.uliftFunctor.{u + 1, u}).map (nerveMap (OrdinaryRightCone.incl D)) := by
          apply (cancel_mono (liftedOrdinaryRightConeIso D).hom).1
          rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
          exact (liftedOrdinaryRightConeIso_base D).symm
        change ((liftedOrdinaryRightConeIso D).inv).app (op ⦋0⦌)
          (SSet.yonedaEquiv (SSet.const (ULift.up (nerveEquiv.symm a)) ≫
            simplicialRightConeDiagram.app ((SSet.uliftFunctor.{u + 1, u}).obj (nerve D)))) = _
        rw [← SSet.yonedaEquiv_comp, Category.assoc, hbaseInv, SSet.const_comp,
          SSet.yonedaEquiv_const]
        rfl)
    exact h1
  have htgt : edgeCone.down.obj 1 = OrdinaryRightCone.apex D := by
    have h1 := congrArg (fun x : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve (OrdinaryRightCone D))) _⦋0⦌ ↦
        x.down.obj 0)
      (show ((SSet.uliftFunctor.{u + 1, u}).obj (nerve (OrdinaryRightCone D))).δ 0 edgeCone =
          ULift.up (nerveEquiv.symm (OrdinaryRightCone.apex D)) by
        dsimp only [edgeCone]
        rw [← SSet.δ_naturality_apply, yonedaEquiv_δ, ← Category.assoc, joinZeroZeroEdge_δ0,
          simplicialJoinInr_naturality, Category.id_comp]
        change ((liftedOrdinaryRightConeIso D).inv).app (op ⦋0⦌)
          (SSet.yonedaEquiv (simplicialRightConePoint.app ((SSet.uliftFunctor.{u + 1, u}).obj (nerve D)))) = _
        rw [← SSet.yonedaEquiv_comp, hApexInv, SSet.yonedaEquiv_const])
    exact h1
  let toApex : (OrdinaryRightCone.incl D).obj a ⟶ OrdinaryRightCone.apex D :=
    Join.edge a (ULift.up 0)
  have hedgeCone : edgeCone = ULift.up (ComposableArrows.mk₁ toApex) := by
    apply ULift.ext
    refine ComposableArrows.ext (fun k ↦ ?_) fun k hk ↦ ?_
    · fin_cases k
      · exact hsrc
      · exact htgt
    · dsimp only [Opposite.unop_op, SimplexCategory.len_mk] at hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hsub : Subsingleton (edgeCone.down.obj ⟨0, by decide⟩ ⟶ edgeCone.down.obj ⟨0 + 1, by decide⟩) := by
        change Subsingleton (edgeCone.down.obj 0 ⟶ edgeCone.down.obj 1)
        rw [hsrc, htgt]
        exact inferInstanceAs (Subsingleton PUnit)
      exact @Subsingleton.elim _ hsub _ _
  have he_edge : e.edge = (spacesEdgeOfHom (ObjectProperty.homMk (c.ι.app a) :
      (⟨F.obj a, hF a⟩ : KanCat.{u}) ⟶ ⟨c.pt, hc⟩)).edge := by
    change (strictKanDiagramNerve (coconeExtendToRightCone c) _).app (op ⦋1⦌) edgeCone = _
    rw [hedgeCone]
    apply congrArg ((ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌))
    refine ComposableArrows.ext (fun k ↦ ?_) fun k hk ↦ ?_
    · fin_cases k <;> rfl
    · dsimp only [Opposite.unop_op, SimplexCategory.len_mk] at hk
      have hk0 : k = 0 := by omega
      subst hk0
      apply ObjectProperty.hom_ext
      rfl
  have hspaces : ∀ {x y : spaces.{u} _⦋0⦌} {A B : KanCat.{u}}
      (hx : x = spaces.ofKan A) (hy : y = spaces.ofKan B) (f : A ⟶ B) (e' : Edge x y),
      e'.edge = (spacesEdgeOfHom f).edge →
      (spacesHom e').hom =
        eqToHom (congrArg (fun v ↦ (spaces.vertexEquiv v).obj) hx) ≫ f.hom ≫
        eqToHom (congrArg (fun v ↦ (spaces.vertexEquiv v).obj) hy.symm) := by
    rintro x y A B rfl rfl f e' he'
    have heq : e' = spacesEdgeOfHom f := Edge.ext he'
    rw [heq, spacesHom_spacesEdgeOfHom]
    simp
  exact hspaces h0 hA (ObjectProperty.homMk (c.ι.app a)) e he_edge

/-- **Existence of the filtered colimit `FInf` of `counterexampleSeq` in `Shv(ULift CoherentSpaceU)`**,
whose evaluation on every compact open is a colimit diagram in `spaces`. -/
private theorem exists_colimitDiagram_counterexampleSeq :
    ∃ q : simplicialRightCone (nerve (ULift.{u + 1} ℕ)) ⟶
        (sheavesOfSpace (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u} : SSet.{u + 1}),
      simplicialRightConeDiagram.app _ ≫ q = counterexampleSeq.{u} ∧
      IsColimitDiagram q ∧
      ∀ U : Opens (ULift.{u + 1} CoherentSpaceU.{u}),
        IsCompact (U : Set (ULift.{u + 1} CoherentSpaceU.{u})) →
        IsColimitDiagram (q ≫ sheafEvaluation spaces.{u} U) := by
  let : CompactSpace CoherentSpaceU.{u} := compactSpace_coherentSpaceU
  let : QuasiSeparatedSpace CoherentSpaceU.{u} := quasiSeparatedSpace_coherentSpaceU
  let : PrespectralSpace CoherentSpaceU.{u} := prespectralSpace_coherentSpaceU
  have hEmb := (Homeomorph.ulift.{u + 1, u} (X := CoherentSpaceU.{u})).isOpenEmbedding
  let : QuasiSeparatedSpace (ULift.{u + 1} CoherentSpaceU.{u}) := hEmb.quasiSeparatedSpace
  let : PrespectralSpace (ULift.{u + 1} CoherentSpaceU.{u}) := hEmb.prespectralSpace
  let : FunctorToTypes.Small.{u} (nerve (ULift.{u + 1} ℕ)) := small_nerve_uliftNat
  exact (isKappaFiltered_nerve_uliftNat.{u, u}).exists_colimitDiagram_sheavesOfSpace
    counterexampleSeq.{u}

/-- Comparison on any compact open `U` between the sections of `F_∞` and the strict sequential
colimit `colimit (stageSeqAt U')`. -/
private theorem compactOpen_colimit_comparison
    {q : simplicialRightCone (nerve (ULift.{u + 1} ℕ)) ⟶
      (sheavesOfSpace (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u} : SSet.{u + 1})}
    (hbase : simplicialRightConeDiagram.app _ ≫ q = counterexampleSeq.{u})
    (U : Opens (ULift.{u + 1} CoherentSpaceU.{u}))
    (hqU : IsColimitDiagram (q ≫ sheafEvaluation spaces.{u} U)) :
    let U' : (Opens CoherentSpaceU.{u})ᵒᵖ := op ((Homeomorph.ulift.{u + 1, u}).opensCongr U)
    let D := stageSeqAt.{u} U'
    let : CategoryTheory.IsFiltered (ULift.{u} ℕ) := isFiltered_uliftNat.{u}
    let hKan : (colimit D).KanComplex :=
      kanComplex_colimit_of_filtered D (fun n ↦ kanComplex_stageStrictPresheaf n.down U')
    ∃ (e : Edge (spaces.ofKan ⟨colimit D, hKan⟩) (sheafValue (rightConeApex q) U))
      (eInv : Edge (sheafValue (rightConeApex q) U) (spaces.ofKan ⟨colimit D, hKan⟩)),
      HomotopyCategory.homMk e ≫ HomotopyCategory.homMk eInv = 𝟙 _ ∧
      HomotopyCategory.homMk eInv ≫ HomotopyCategory.homMk e = 𝟙 _ ∧
      ∀ n : ℕ,
        let c_n : Edge (stageSheaf.{u} n) (rightConeApex q) :=
          Edge.mk (rightConeLeg q (nerveVertex ⟨n⟩)).edge
            ((rightConeLeg q (nerveVertex ⟨n⟩)).src_eq.trans
              ((ConcreteCategory.congr_hom (congr_app hbase (op ⦋0⦌)) _).trans
                (counterexampleSeq_vertex n)))
            (rightConeLeg q (nerveVertex ⟨n⟩)).tgt_eq
        ∀ (K : SSet.{u}) (g : K ⟶ (stageStrictPresheaf.{u} n).obj U'),
          simplicialMapClass (g ≫ colimit.ι D ⟨n⟩ ≫ (spacesHom e).hom) =
            simplicialMapClass
              (g ≫ eqToHom (by
                  dsimp only [sheafSections, sheafValue, stageSheaf]
                  rw [sheafDiagram_sheafOfDiagram, strictPresheafDiagram_vertex]
                  rfl) ≫
                sheafSectionsMap c_n U) := by
  intro U' D _ hKan
  let hF : ∀ n : ULift.{u} ℕ, (D.obj n).KanComplex := fun n ↦ kanComplex_stageStrictPresheaf n.down U'
  let r₀ := strictKanCoconeNerve (colimit.cocone D) hF hKan
  have hr₀ : IsColimitDiagram r₀ :=
    isColimitDiagram_strictKanCoconeNerve_of_geometric (colimit.cocone D) hF hKan
      (by
        have hdesc : colimit.desc D (colimit.cocone D) = 𝟙 (colimit D) :=
          colimit.hom_ext fun j ↦ by simp
        rw [hdesc]
        exact simplicialGeometricWeakEquivalences.of_isIso _)
  let r : simplicialRightCone (nerve (ULift.{u + 1} ℕ)) ⟶ spaces.{u} :=
    simplicialRightConeFunctor.map uliftNatNerveIso.{u}.hom ≫ r₀
  have hr : IsColimitDiagram r := (isColimitDiagram_iff_of_iso uliftNatNerveIso.{u} r₀).1 hr₀
  have hbase_r : simplicialRightConeDiagram.app _ ≫ r =
      simplicialRightConeDiagram.app _ ≫ (q ≫ sheafEvaluation spaces.{u} U) := by
    dsimp only [r, r₀]
    rw [← Category.assoc]
    have hnat : simplicialRightConeDiagram.app (nerve (ULift.{u + 1} ℕ)) ≫
        simplicialRightConeFunctor.map uliftNatNerveIso.{u}.hom =
        uliftNatNerveIso.{u}.hom ≫
          simplicialRightConeDiagram.app ((SSet.uliftFunctor.{u + 1, u}).obj (nerve (ULift.{u} ℕ))) :=
      simplicialJoinInl_naturality uliftNatNerveIso.{u}.hom (𝟙 Δ[0])
    rw [hnat, Category.assoc, strictKanCoconeNerve_base, ← Category.assoc, hbase,
      counterexampleSeq_eval U]
  obtain ⟨e₀, eInv₀, he₀, heInv₀, hlegs⟩ :=
    exists_colimitConeApex_iso_of_base_eq hbase_r hr hqU
  obtain ⟨hA_r, hleg_r⟩ := strictKanCoconeNerve_apex_and_leg (colimit.cocone D) hF hKan
  have hApex_r : rightConeApex r = spaces.ofKan ⟨colimit D, hKan⟩ := by
    have hpt : simplicialRightConePoint.app (nerve (ULift.{u + 1} ℕ)) ≫
        simplicialRightConeFunctor.map uliftNatNerveIso.{u}.hom =
        simplicialRightConePoint.app ((SSet.uliftFunctor.{u + 1, u}).obj (nerve (ULift.{u} ℕ))) := by
      change simplicialJoinInr _ _ ≫ simplicialJoinBifunctor.map (uliftNatNerveIso.{u}.hom ×ₘ 𝟙 Δ[0]) = _
      rw [simplicialJoinInr_naturality, Category.id_comp]; rfl
    change SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫
      simplicialRightConeFunctor.map uliftNatNerveIso.{u}.hom ≫ r₀) = _
    rw [← Category.assoc, hpt]
    exact hA_r
  have hApex_qU : rightConeApex (q ≫ sheafEvaluation spaces.{u} U) = sheafValue (rightConeApex q) U := by
    change SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ q ≫ sheafEvaluation spaces.{u} U) = _
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    exact sheafEvaluation_app_vertex (rightConeApex q) U
  let e : Edge (spaces.ofKan ⟨colimit D, hKan⟩) (sheafValue (rightConeApex q) U) :=
    Edge.mk e₀.edge (e₀.src_eq.trans hApex_r) (e₀.tgt_eq.trans hApex_qU)
  let eInv : Edge (sheafValue (rightConeApex q) U) (spaces.ofKan ⟨colimit D, hKan⟩) :=
    Edge.mk eInv₀.edge (eInv₀.src_eq.trans hApex_qU) (eInv₀.tgt_eq.trans hApex_r)
  have htransInv : ∀ {x y x' y' : spaces.{u} _⦋0⦌} (hx : x = x') (hy : y = y')
      (a : Edge x y) (b : Edge y x) (a' : Edge x' y') (b' : Edge y' x'),
      a'.edge = a.edge → b'.edge = b.edge →
      HomotopyCategory.homMk a ≫ HomotopyCategory.homMk b = 𝟙 _ →
      HomotopyCategory.homMk a' ≫ HomotopyCategory.homMk b' = 𝟙 _ := by
    rintro x y _ _ rfl rfl a b a' b' ha hb hab
    rw [Edge.ext ha, Edge.ext hb]; exact hab
  refine ⟨e, eInv, htransInv hApex_r hApex_qU e₀ eInv₀ e eInv rfl rfl he₀,
    htransInv hApex_qU hApex_r eInv₀ e₀ eInv e rfl rfl heInv₀, fun n K g ↦ ?_⟩
  let c_n : Edge (stageSheaf.{u} n) (rightConeApex q) :=
    Edge.mk (rightConeLeg q (nerveVertex ⟨n⟩)).edge
      ((rightConeLeg q (nerveVertex ⟨n⟩)).src_eq.trans
        ((ConcreteCategory.congr_hom (congr_app hbase (op ⦋0⦌)) _).trans
          (counterexampleSeq_vertex n)))
      (rightConeLeg q (nerveVertex ⟨n⟩)).tgt_eq
  obtain ⟨legQ', hlegQ'_edge, hcomp_n⟩ := hlegs (nerveVertex ⟨n⟩)
  obtain ⟨h0_n, hleg_n⟩ := hleg_r ⟨n⟩
  have heval_c : (sheafValueMap c_n U).edge = legQ'.edge := by
    rw [hlegQ'_edge, ← rightConeLeg_comp q (sheafEvaluation spaces.{u} U) (nerveVertex ⟨n⟩)]
    rfl
  have hleg_pre : (rightConeLeg r (nerveVertex ⟨n⟩)).edge =
      (rightConeLeg r₀ (ULift.up (nerveEquiv.symm ⟨n⟩))).edge :=
    rightConeLeg_precomp uliftNatNerveIso.{u}.hom r₀ (nerveVertex ⟨n⟩)
  -- Transport `hcomp_n` to `simplicialMapClasses K` via `simplicialMapClasses_map_spacesHom_comp`:
  have hsrc_eq : (simplicialRightConeDiagram.app _ ≫ r).app (op ⦋0⦌) (nerveVertex ⟨n⟩) =
      sheafValue (stageSheaf.{u} n) U := by
    rw [hbase_r, ← Category.assoc, hbase]
    change (sheafEvaluation spaces.{u} U).app (op ⦋0⦌) (counterexampleSeq.{u}.app (op ⦋0⦌) (nerveVertex ⟨n⟩)) = _
    rw [counterexampleSeq_vertex n, sheafEvaluation_app_vertex]
    rfl
  have h0_eq : (simplicialRightConeDiagram.app _ ≫ r).app (op ⦋0⦌) (nerveVertex ⟨n⟩) =
      spaces.ofKan ⟨D.obj ⟨n⟩, hF ⟨n⟩⟩ := by
    rw [hsrc_eq]
    dsimp only [sheafValue, stageSheaf]
    rw [sheafDiagram_sheafOfDiagram, strictPresheafDiagram_vertex]
    rfl
  -- Compare `spacesHom (rightConeLeg r (nerveVertex ⟨n⟩))` with `colimit.ι D ⟨n⟩` and `spacesHom legQ'` with `sheafSectionsMap c_n U`:
  have hFinal : ∀ {x y z : spaces.{u} _⦋0⦌}
      {f : Edge x y} {e1 : Edge y z} {h : Edge x z}
      (hx1 : x = spaces.ofKan ⟨D.obj ⟨n⟩, hF ⟨n⟩⟩)
      (hx2 : x = sheafValue (stageSheaf.{u} n) U)
      (hy : y = spaces.ofKan ⟨colimit D, hKan⟩)
      (hz : z = sheafValue (rightConeApex q) U),
      HomotopyCategory.homMk f ≫ HomotopyCategory.homMk e1 = HomotopyCategory.homMk h →
      f.edge = (rightConeLeg r₀ (ULift.up (nerveEquiv.symm ⟨n⟩))).edge →
      e1.edge = e.edge →
      h.edge = (sheafValueMap c_n U).edge →
      simplicialMapClass (g ≫ colimit.ι D ⟨n⟩ ≫ (spacesHom e).hom) =
        simplicialMapClass (g ≫ eqToHom (by
            dsimp only [sheafSections, sheafValue, stageSheaf]
            rw [sheafDiagram_sheafOfDiagram, strictPresheafDiagram_vertex]
            rfl) ≫ sheafSectionsMap c_n U) := by
    rintro x y z f e1 h rfl hx2 rfl rfl hcomp hf he1 hh
    have hact := simplicialMapClasses_map_spacesHom_comp hcomp (simplicialMapClass g)
    have he1_id : e1 = e := Edge.ext he1
    subst he1_id
    have hf_val : (spacesHom f).hom = colimit.ι D ⟨n⟩ := by
      have aux : ∀ {a b : spaces.{u} _⦋0⦌} (ha : a = spaces.ofKan ⟨D.obj ⟨n⟩, hF ⟨n⟩⟩)
          (hb : b = spaces.ofKan ⟨colimit D, hKan⟩) (rLeg : Edge a b),
          f.edge = rLeg.edge →
          (spacesHom rLeg).hom =
            eqToHom (congrArg (fun v ↦ (spaces.vertexEquiv v).obj) ha) ≫
              (colimit.cocone D).ι.app ⟨n⟩ ≫
              eqToHom (congrArg (fun v ↦ (spaces.vertexEquiv v).obj) hb.symm) →
          (spacesHom f).hom = colimit.ι D ⟨n⟩ := by
        rintro a b rfl rfl rLeg hfr hleg'
        rw [Edge.ext hfr, hleg']
        simp only [eqToHom_refl, Category.id_comp]
        rfl
      exact aux h0_n hA_r (rightConeLeg r₀ (ULift.up (nerveEquiv.symm ⟨n⟩))) hf hleg_n
    have hh_val : (spacesHom h).hom =
        eqToHom (congrArg (fun v ↦ (spaces.vertexEquiv v).obj) hx2) ≫ sheafSectionsMap c_n U := by
      have aux : ∀ {x' : spaces.{u} _⦋0⦌} (hx' : x' = sheafValue (stageSheaf.{u} n) U)
          (h' : Edge x' (sheafValue (rightConeApex q) U)),
          h'.edge = (sheafValueMap c_n U).edge →
          (spacesHom h').hom =
            eqToHom (congrArg (fun v ↦ (spaces.vertexEquiv v).obj) hx') ≫ sheafSectionsMap c_n U := by
        rintro x' rfl h' hh'
        rw [Edge.ext hh', eqToHom_refl, Category.id_comp]
      exact aux hx2 h hh
    rw [hf_val, hh_val] at hact
    have hL1 : ((simplicialMapClasses K).map (colimit.ι D ⟨n⟩)) (simplicialMapClass g) =
        simplicialMapClass (g ≫ colimit.ι D ⟨n⟩) :=
      simplicialMapClasses_map_class g (colimit.ι D ⟨n⟩)
    have hL2 : ((simplicialMapClasses K).map (spacesHom e).hom) (simplicialMapClass (g ≫ colimit.ι D ⟨n⟩)) =
        simplicialMapClass ((g ≫ colimit.ι D ⟨n⟩) ≫ (spacesHom e).hom) :=
      simplicialMapClasses_map_class (g ≫ colimit.ι D ⟨n⟩) (spacesHom e).hom
    have hR1 : ((simplicialMapClasses K).map
          (eqToHom (congrArg (fun v ↦ (spaces.vertexEquiv v).obj) hx2) ≫ sheafSectionsMap c_n U))
        (simplicialMapClass g) =
        simplicialMapClass (g ≫ eqToHom (congrArg (fun v ↦ (spaces.vertexEquiv v).obj) hx2) ≫
          sheafSectionsMap c_n U) :=
      simplicialMapClasses_map_class g _
    exact (congrArg simplicialMapClass (Category.assoc _ _ _).symm).trans
      (hL2.symm.trans ((congrArg ((simplicialMapClasses K).map (spacesHom e).hom) hL1.symm).trans
        (hact.trans hR1)))
  exact hFinal h0_eq hsrc_eq hApex_r hApex_qU hcomp_n hleg_pre rfl heval_c.symm

/-- **Empty global sections of `F_∞`**: the colimit `F_∞` of `counterexampleSeq` in
`Shv(ULift CoherentSpaceU)` has no global sections. -/
private theorem isEmpty_sheafSections_colimit_top
    {q : simplicialRightCone (nerve (ULift.{u + 1} ℕ)) ⟶
      (sheavesOfSpace (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u} : SSet.{u + 1})}
    (hbase : simplicialRightConeDiagram.app _ ≫ q = counterexampleSeq.{u})
    (hqTop : IsColimitDiagram (q ≫ sheafEvaluation spaces.{u} ⊤)) :
    IsEmpty ((sheafSections (rightConeApex q) ⊤) _⦋0⦌) := by
  let U' : (Opens CoherentSpaceU.{u})ᵒᵖ := op ((Homeomorph.ulift.{u + 1, u}).opensCongr ⊤)
  let D := stageSeqAt.{u} U'
  let : CategoryTheory.IsFiltered (ULift.{u} ℕ) := isFiltered_uliftNat.{u}
  obtain ⟨_, eInv, -, -, -⟩ := compactOpen_colimit_comparison hbase ⊤ hqTop
  refine ⟨fun s ↦ ?_⟩
  let : Fact (Cardinal.aleph0.{u}).IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  let : IsCardinalFiltered (ULift.{u} ℕ) Cardinal.aleph0.{u} :=
    (isCardinalFiltered_aleph0_iff (ULift.{u} ℕ)).2 isFiltered_uliftNat.{u}
  have hsmall : IsKappaSmall (Δ[0] : SSet.{u}) Cardinal.aleph0.{u} :=
    (isKappaSmall_aleph0_iff (Δ[0] : SSet.{u})).2 inferInstance
  obtain ⟨⟨n⟩, g, -⟩ := exists_factor_of_isKappaSmall (colimit.isColimit D) hsmall
    (SSet.yonedaEquiv.symm s ≫ (spacesHom eInv).hom)
  have hU' : U' = Opposite.op (⊤ : Opens CoherentSpaceU.{u}) := by
    apply Opposite.unop_injective
    ext x; simp [U']
  have hEmpty : IsEmpty ((D.obj ⟨n⟩) _⦋0⦌) := by
    change IsEmpty (((stageStrictPresheaf.{u} n).obj U') _⦋0⦌)
    rw [hU']
    exact isEmpty_stageStrictPresheaf_top n
  exact hEmpty.false (SSet.yonedaEquiv g)

set_option backward.isDefEq.respectTransparency false in
/-- **Every morphism `FInf ⟶ t` to a final sheaf is `∞`-connective.** -/
private theorem isNConnective_top_of_colimit_to_final
    {q : simplicialRightCone (nerve (ULift.{u + 1} ℕ)) ⟶
      (sheavesOfSpace (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u} : SSet.{u + 1})}
    (hbase : simplicialRightConeDiagram.app _ ≫ q = counterexampleSeq.{u})
    (hcompact : ∀ U : Opens (ULift.{u + 1} CoherentSpaceU.{u}),
      IsCompact (U : Set (ULift.{u + 1} CoherentSpaceU.{u})) →
      IsColimitDiagram (q ≫ sheafEvaluation spaces.{u} U))
    {t : (sheavesOfSpace (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (ht : IsFinal _ t) (f : Edge (rightConeApex q) t) :
    IsNConnective ⊤ f := by
  let X := ULift.{u + 1} CoherentSpaceU.{u}
  let FInf := rightConeApex q
  let : PrespectralSpace CoherentSpaceU.{u} := prespectralSpace_coherentSpaceU
  let : PrespectralSpace X :=
    (Homeomorph.ulift.{u + 1, u} (X := CoherentSpaceU.{u})).isOpenEmbedding.prespectralSpace
  refine isNConnective_of_local_boundary_fillers ht f fun k _ V g x hxV ↦ ?_
  -- Step 1: Shrink `V` to a compact open neighborhood `W₀ ≤ V` of `x`:
  obtain ⟨W₀Set, ⟨hW₀Open, hW₀Comp⟩, hxW₀, hW₀Sub⟩ :=
    PrespectralSpace.isTopologicalBasis.exists_subset_of_mem_open hxV V.isOpen
  let W₀ : Opens X := ⟨W₀Set, hW₀Open⟩
  have hW₀V : W₀ ≤ V := hW₀Sub
  let W₀' : Opens CoherentSpaceU.{u} := (Homeomorph.ulift.{u + 1, u}).opensCongr W₀
  let g₀ : (∂Δ[k] : SSet.{u}) ⟶ sheafSections FInf W₀ := g ≫ sheafSectionsRestriction FInf hW₀V
  -- Step 2: Compare `FInf(W₀)` with `colimit (stageSeqAt (op W₀'))` and factor `g₀` through stage `m ≥ k`:
  let D := stageSeqAt.{u} (op W₀')
  let : CategoryTheory.IsFiltered (ULift.{u} ℕ) := isFiltered_uliftNat.{u}
  obtain ⟨e, eInv, -, heInv_e, hleg_n⟩ := compactOpen_colimit_comparison hbase W₀ (hcompact W₀ hW₀Comp)
  let : Fact (Cardinal.aleph0.{u}).IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  let : IsCardinalFiltered (ULift.{u} ℕ) Cardinal.aleph0.{u} :=
    (isCardinalFiltered_aleph0_iff (ULift.{u} ℕ)).2 isFiltered_uliftNat.{u}
  have hsmall : IsKappaSmall (∂Δ[k] : SSet.{u}) Cardinal.aleph0.{u} :=
    (isKappaSmall_aleph0_iff (∂Δ[k] : SSet.{u})).2 inferInstance
  obtain ⟨⟨m₀⟩, g₀', hg₀'⟩ := exists_factor_of_isKappaSmall (colimit.isColimit D) hsmall
    (g₀ ≫ (spacesHom eInv).hom)
  let m := max m₀ k
  let g_m : (∂Δ[k] : SSet.{u}) ⟶ D.obj ⟨m⟩ :=
    g₀' ≫ D.map (homOfLE (X := ULift.{u} ℕ) (le_max_left m₀ k))
  have hg_m : g_m ≫ colimit.ι D ⟨m⟩ = g₀ ≫ (spacesHom eInv).hom := by
    dsimp only [g_m]
    rw [Category.assoc, colimit.w D (homOfLE (X := ULift.{u} ℕ) (le_max_left m₀ k))]
    exact hg₀'
  -- Step 3: Compute `simplicialMapClass g₀` via the `m`-th cone leg `c_m : stageSheaf m ⟶ FInf`:
  let c_m : Edge (stageSheaf.{u} m) FInf :=
    Edge.mk (rightConeLeg q (nerveVertex ⟨m⟩)).edge
      ((rightConeLeg q (nerveVertex ⟨m⟩)).src_eq.trans
        ((ConcreteCategory.congr_hom (congr_app hbase (op ⦋0⦌)) _).trans
          (counterexampleSeq_vertex m)))
      (rightConeLeg q (nerveVertex ⟨m⟩)).tgt_eq
  have hW₀_eq : (stageStrictPresheaf.{u} m).obj (op W₀') = sheafSections (stageSheaf.{u} m) W₀ := by
    dsimp only [sheafSections, sheafValue, stageSheaf]
    rw [sheafDiagram_sheafOfDiagram, strictPresheafDiagram_vertex]
    rfl
  let g_m' : (∂Δ[k] : SSet.{u}) ⟶ sheafSections (stageSheaf.{u} m) W₀ := g_m ≫ eqToHom hW₀_eq
  have hclass_g₀ : simplicialMapClass (g_m' ≫ sheafSectionsMap c_m W₀) = simplicialMapClass g₀ := by
    have h1 : simplicialMapClass (g_m' ≫ sheafSectionsMap c_m W₀) =
        simplicialMapClass (g_m ≫ colimit.ι D ⟨m⟩ ≫ (spacesHom e).hom) := by
      simpa only [g_m', Category.assoc] using (hleg_n m (∂Δ[k]) g_m).symm
    rw [← Category.assoc, hg_m, Category.assoc] at h1
    have h2 := simplicialMapClasses_map_spacesHom_comp
      (heInv_e.trans (HomotopyCategory.homMk_id (sheafValue FInf W₀)).symm)
      (simplicialMapClass g₀)
    simp only [simplicialMapClasses_map_class] at h2
    have hid : (spacesHom (Edge.id (sheafValue FInf W₀))).hom = 𝟙 _ := by
      rw [spacesHom_id]; rfl
    rw [hid, Category.comp_id] at h2
    exact h1.trans (by simpa only [Category.assoc] using h2)
  -- Step 4: Shrink `W₀` at stage `m ≥ k` to `W := W₀ ⊓ basicOpenU m (stageProjU m x.down)`:
  let p := stageProjU.{u} m x.down
  let B_m : Opens X := (Homeomorph.ulift.{u + 1, u}).symm.opensCongr (basicOpenU.{u} m p)
  let W : Opens X := W₀ ⊓ B_m
  have hWW₀ : W ≤ W₀ := inf_le_left
  have hWV : W ≤ V := hWW₀.trans hW₀V
  have hxW : x ∈ W := ⟨hxW₀, le_refl p⟩
  let W' : Opens CoherentSpaceU.{u} := (Homeomorph.ulift.{u + 1, u}).opensCongr W
  have hcomap : Opens.comap (stageSectU.{u} m) W' =
      Opens.comap (stageSectU.{u} m) (basicOpenU.{u} m p) := by
    ext q
    constructor
    · intro hq
      exact hq.2
    · intro hq
      refine ⟨?_, hq⟩
      have hqp : q ≤ p := mem_comap_stageSectU_basicOpenU_iff.{u}.1 hq
      have hsect : stageSect m q ≤ stageSect m p := fun i ↦ by
        change (if h : i < m + 1 then q ⟨i, h⟩ else ThreePt.x) ≤
          (if h : i < m + 1 then p ⟨i, h⟩ else ThreePt.x)
        split_ifs
        · exact hqp _
        · exact le_refl _
      have hp_mem : ULift.up (stageSect m p) ∈ W₀' := by
        let V₀ : Opens CoherentSpace := (Homeomorph.ulift.{u, 0}).opensCongr W₀'
        exact stageSect_stageProj_mem (U := V₀) hxW₀
      exact isOpen_coherentSpaceU_lower hsect hp_mem
  -- Step 5: Obtain a filler in `(stageStrictPresheaf m).obj (op W') = (stageStrictPresheaf m).obj (op (basicOpenU m p))`:
  have hObj_eq : (stageStrictPresheaf.{u} m).obj (op W') =
      (stageStrictPresheaf.{u} m).obj (op (basicOpenU.{u} m p)) := by
    unfold stageStrictPresheaf stageFilteredPresheaf
    dsimp only
    rw [hcomap]
  have hW_eq : (stageStrictPresheaf.{u} m).obj (op W') = sheafSections (stageSheaf.{u} m) W := by
    dsimp only [sheafSections, sheafValue, stageSheaf]
    rw [sheafDiagram_sheafOfDiagram, strictPresheafDiagram_vertex]
    rfl
  let g_mW : (∂Δ[k] : SSet.{u}) ⟶ (stageStrictPresheaf.{u} m).obj (op (basicOpenU.{u} m p)) :=
    g_m' ≫ sheafSectionsRestriction (stageSheaf.{u} m) hWW₀ ≫ eqToHom hW_eq.symm ≫ eqToHom hObj_eq
  obtain ⟨h_m, hh_m⟩ := exists_boundary_extension_stageStrictPresheaf_basic.{u} m p k
    (Or.inr (le_max_right m₀ k)) g_mW
  -- Step 6: Transport the filler from `stageSheaf m` over `W` to `FInf` over `W`:
  refine ⟨W, hWV, hxW, ?_⟩
  let : (sheafSections (stageSheaf.{u} m) W).KanComplex := (spaces.vertexEquiv _).property
  let : (sheafSections FInf W).KanComplex := (spaces.vertexEquiv _).property
  have hfill_m : ∃ h : (Δ[k] : SSet.{u}) ⟶ sheafSections (stageSheaf.{u} m) W,
      (SSet.boundary k).ι ≫ h = g_m' ≫ sheafSectionsRestriction (stageSheaf.{u} m) hWW₀ := by
    refine ⟨h_m ≫ eqToHom hObj_eq.symm ≫ eqToHom hW_eq, ?_⟩
    rw [← Category.assoc, hh_m]
    simp [g_mW, Category.assoc]
  obtain ⟨y, hy⟩ := (exists_simplex_extension_iff_simplicialMapClass_eq_const _).1 hfill_m
  refine (exists_simplex_extension_iff_simplicialMapClass_eq_const _).2
    ⟨(sheafSectionsMap c_m W).app (op ⦋0⦌) y, ?_⟩
  have hrest_comp :
      simplicialMapClass (g ≫ sheafSectionsRestriction FInf hWV) =
      (simplicialMapClasses (∂Δ[k] : SSet.{u})).map (sheafSectionsRestriction FInf hWW₀)
        (simplicialMapClass g₀) := by
    have hcomp_rest : HomotopyCategory.homMk (sheafRestriction FInf hW₀V) ≫
        HomotopyCategory.homMk (sheafRestriction FInf hWW₀) =
        HomotopyCategory.homMk (sheafRestriction FInf hWV) := by
      have hcs : Edge.CompStruct (nerve.edgeMk (homOfLE hW₀V).op)
          (nerve.edgeMk (homOfLE hWW₀).op) (nerve.edgeMk (homOfLE hWV).op) :=
        Edge.CompStruct.mk (ComposableArrows.mk₂ (homOfLE hW₀V).op (homOfLE hWW₀).op)
          (ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl) (fun _ _ ↦ Subsingleton.elim _ _))
          (ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl) (fun _ _ ↦ Subsingleton.elim _ _))
          (ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl) (fun _ _ ↦ Subsingleton.elim _ _))
      have hnerve := HomotopyCategory.homMk_comp_homMk hcs
      have hmap := congrArg (SSet.mapHomotopyCategory (sheafDiagram FInf)).map hnerve
      rw [CategoryTheory.Functor.map_comp, SSet.mapHomotopyCategory_map_homMk,
        SSet.mapHomotopyCategory_map_homMk, SSet.mapHomotopyCategory_map_homMk] at hmap
      exact hmap
    have hact := simplicialMapClasses_map_spacesHom_comp hcomp_rest (simplicialMapClass g)
    simpa only [simplicialMapClasses_map_class, g₀, sheafSectionsRestriction] using hact.symm
  have hnat := simplicialMapClasses_map_sheafSectionsMap_restriction c_m hWW₀
    (simplicialMapClass g_m')
  simp only [simplicialMapClasses_map_class] at hnat
  have hc := congrArg ((simplicialMapClasses (∂Δ[k] : SSet.{u})).map (sheafSectionsMap c_m W)) hy
  rw [simplicialMapClasses_map_class, simplicialMapClasses_map_class, SSet.const_comp] at hc
  rw [hrest_comp, ← hclass_g₀, simplicialMapClasses_map_class, ← hnat, hc]

/-! #### 5C. HTT Remark 6.5.4.7: `Shv(X)` is not hypercomplete and does not have enough points -/

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Remark 6.5.4.7 (witness morphism).** There exists an `∞`-connective morphism
`f : FInf ⟶ t` in `Shv(ULift CoherentSpaceU)` which is not an equivalence. -/
theorem exists_isNConnective_top_not_isIso_sheavesOfSpace :
    ∃ (F G : (sheavesOfSpace (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
      (f : Edge F G),
      IsNConnective ⊤ f ∧ ¬ IsIso (HomotopyCategory.homMk f) := by
  let X := ULift.{u + 1} CoherentSpaceU.{u}
  let : CompactSpace CoherentSpaceU.{u} := compactSpace_coherentSpaceU
  have hCompX : CompactSpace X := by
    refine ⟨?_⟩
    have hrange : Set.range (Homeomorph.ulift.{u + 1, u} (X := CoherentSpaceU.{u})).symm = Set.univ :=
      (Homeomorph.ulift.{u + 1, u}).symm.surjective.range_eq
    rw [← hrange]
    exact isCompact_range (Homeomorph.ulift.{u + 1, u}).symm.continuous
  obtain ⟨q, hbase, _, hcompact⟩ := exists_colimitDiagram_counterexampleSeq.{u}
  obtain ⟨t, ht⟩ := exists_isFinal_sheavesOfSpace (X := X) ⟨_, isFinal_onePointSpace⟩
  let FInf := rightConeApex q
  obtain ⟨htTerm⟩ := ((SimplicialMap.isHFinal_iff_isFinal t).2 ht).isTerminal_homotopyCategory
  obtain ⟨f, _⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
    (htTerm.from (HomotopyCategory.mk FInf))
  refine ⟨FInf, t, f, isNConnective_top_of_colimit_to_final hbase hcompact ht f, fun hiso ↦ ?_⟩
  have hEmpty : IsEmpty ((sheafSections FInf ⊤) _⦋0⦌) :=
    isEmpty_sheafSections_colimit_top hbase (hcompact ⊤ isCompact_univ)
  have htTop : IsFinal spaces.{u} (sheafValue t ⊤) := by
    have h := (isFinal_sheavesOfSpace_iff ⟨_, isFinal_onePointSpace⟩ t).1 ht ⊤
    rwa [sheafEvaluation_app_vertex] at h
  have htNonempty : Nonempty ((sheafSections t ⊤) _⦋0⦌) := by
    obtain ⟨htTopTerm⟩ := ((SimplicialMap.isHFinal_iff_isFinal (sheafValue t ⊤)).2 htTop).isTerminal_homotopyCategory
    obtain ⟨e, _⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
      (htTopTerm.from (HomotopyCategory.mk (spaces.ofKan onePointSpace.{u})))
    exact ⟨(spacesHom e).hom.app (op ⦋0⦌) PUnit.unit⟩
  let Γ := sheafGlobalSections X spaces.{u}
  have hisoΓ : IsIso (HomotopyCategory.homMk (f.map Γ)) := by
    rw [← SSet.mapHomotopyCategory_map_homMk]
    exact (SSet.mapHomotopyCategory Γ).map_isIso _
  obtain ⟨g, _⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
    (inv (HomotopyCategory.homMk (f.map Γ)))
  obtain ⟨y⟩ := htNonempty
  have hΓt : Γ.app (op ⦋0⦌) t = sheafValue t ⊤ := sheafGlobalSections_app_vertex t
  have hΓF : Γ.app (op ⦋0⦌) FInf = sheafValue FInf ⊤ := sheafGlobalSections_app_vertex FInf
  let y' : (spaces.vertexEquiv (Γ.app (op ⦋0⦌) t)).obj _⦋0⦌ :=
    (eqToHom (congrArg (fun v ↦ (spaces.vertexEquiv v).obj) hΓt.symm)).app (op ⦋0⦌) y
  let z : (sheafSections FInf ⊤) _⦋0⦌ :=
    (eqToHom (congrArg (fun v ↦ (spaces.vertexEquiv v).obj) hΓF)).app (op ⦋0⦌)
      ((spacesHom g).hom.app (op ⦋0⦌) y')
  exact hEmpty.false z

/-- **HTT Remark 6.5.4.7.** The ∞-topos `Shv(ULift CoherentSpaceU)` is NOT hypercomplete:
its hypercompletion is a proper sub-∞-category. -/
theorem hypercompletion_sheavesOfSpace_coherentSpace_ne_top :
    hypercompletion (sheavesOfSpace (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u}) ≠ ⊤ := by
  intro htop
  let Shv := (sheavesOfSpace (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u} : SSet.{u + 1})
  obtain ⟨F, G, f, hf, hnotIso⟩ := exists_isNConnective_top_not_isIso_sheavesOfSpace.{u}
  have htrans : ∀ {x y : Shv _⦋0⦌} (e₁ : Edge F G) (e₂ : Edge x y), e₁.edge = e₂.edge →
      (IsNConnective ⊤ e₁ → IsNConnective ⊤ e₂) ∧
        (IsIso (HomotopyCategory.homMk e₂) → IsIso (HomotopyCategory.homMk e₁)) := by
    rintro x y e₁ e₂ h
    have hx : F = x := e₁.src_eq.symm.trans (h ▸ e₂.src_eq)
    have hy : G = y := e₁.tgt_eq.symm.trans (h ▸ e₂.tgt_eq)
    subst hx hy
    have heq : e₁ = e₂ := Edge.ext h
    subst heq
    exact ⟨id, id⟩
  have hfEdge : f.edge = (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm f.edge))).edge :=
    (Equiv.apply_symm_apply SSet.yonedaEquiv f.edge).symm
  have hfMem : SSet.yonedaEquiv.symm f.edge ∈ infinityConnectiveEdges Shv :=
    (htrans f _ hfEdge).1 hf
  have heq := (hypercompletion_eq_top_iff.1 htop) _ hfMem
  exact hnotIso ((htrans f _ hfEdge).2 heq)

/-- **HTT Remark 6.5.4.7.** The hypercompletion inclusion `Shv(ULift CoherentSpaceU)^ ↪ Shv(ULift CoherentSpaceU)`
is NOT an isomorphism. -/
theorem not_isIso_hypercompletionInclusion_sheavesOfSpace_coherentSpace :
    ¬ IsIso (hypercompletionInclusion
      (sheavesOfSpace (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u})) := by
  rw [isIso_hypercompletionInclusion_iff, ← hypercompletion_eq_top_iff]
  exact hypercompletion_sheavesOfSpace_coherentSpace_ne_top

/-- **HTT Remark 6.5.4.7 (failure of Deligne's theorem / not enough points).** There exists an
`∞`-connective morphism in `Shv(ULift CoherentSpaceU)` that induces an equivalence on every
stalk yet is not an equivalence. -/
theorem not_enoughPoints_sheavesOfSpace_coherentSpace :
    ∃ (F G : (sheavesOfSpace (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
      (f : Edge F G),
      IsNConnective ⊤ f ∧
      (∀ x : ULift.{u + 1} CoherentSpaceU.{u}, IsStalkEquivalence f x) ∧
      ¬ IsIso (HomotopyCategory.homMk f) := by
  obtain ⟨F, G, f, hf, hnotIso⟩ := exists_isNConnective_top_not_isIso_sheavesOfSpace.{u}
  exact ⟨F, G, f, hf, fun x ↦ isStalkEquivalence_of_isNConnective_top hf x, hnotIso⟩

/-- **HTT Remark 6.5.4.7.** Stalk equivalences do not detect equivalences in
`Shv(ULift CoherentSpaceU)`. -/
theorem not_forall_isStalkEquivalence_isIso_sheavesOfSpace_coherentSpace :
    ¬ ∀ (F G : (sheavesOfSpace (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
      (f : Edge F G),
      (∀ x : ULift.{u + 1} CoherentSpaceU.{u}, IsStalkEquivalence f x) →
      IsIso (HomotopyCategory.homMk f) := by
  intro hall
  obtain ⟨F, G, f, _, hstalk, hnotIso⟩ := not_enoughPoints_sheavesOfSpace_coherentSpace.{u}
  exact hnotIso (hall F G f hstalk)

/-! #### 5D. Colimit in `Shv(X)^` and HTT Counterexample 6.5.4.5 -/

/-- A final object of `C` lying in a full subcategory `fullSubcategory C P` is final in
`fullSubcategory C P`. -/
private theorem isFinal_fullSubcategory_of_isFinal {C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory) {t : C _⦋0⦌}
    (ht : IsFinal C t) (htP : t ∈ (fullSubcategory C P).obj (op ⦋0⦌)) :
    IsFinal (fullSubcategory C P : SSet.{u}) ⟨t, htP⟩ := by
  intro n f hf
  obtain ⟨g, hg⟩ := ht n (f ≫ (fullSubcategory C P).ι) (congrArg Subtype.val hf)
  have hrange : Subcomplex.range g ≤ fullSubcategory C P := by
    refine range_le_fullSubcategory_of_vertices _ _ fun v ↦ ?_
    -- Every vertex of `Δ[n + 1]` lies in `∂Δ[n + 1]`:
    have hv : v ∈ (SSet.boundary (n + 1)).obj (op ⦋0⦌) := by
      rw [SSet.mem_boundary_iff_notMem_range]
      let j : Fin (n + 2) := SSet.stdSimplex.obj₀Equiv v
      refine ⟨if j = 0 then 1 else 0, ?_⟩
      rintro ⟨i, hi⟩
      fin_cases i
      have hi' : (if j = 0 then (1 : Fin (n + 2)) else 0) = j := hi.symm
      by_cases hj : j = 0
      · rw [ite_eq_left hj, hj] at hi'; exact Fin.zero_ne_one hi'.symm
      · rw [ite_eq_right hj] at hi'; exact hj hi'.symm
    have hfv : g.app (op ⦋0⦌) v = (f ≫ (fullSubcategory C P).ι).app (op ⦋0⦌) ⟨v, hv⟩ := by
      rw [← hg]; rfl
    rw [hfv]
    exact (mem_fullSubcategory_obj_zero P _).1 (f.app (op ⦋0⦌) ⟨v, hv⟩).property
  refine ⟨Subcomplex.lift g hrange, ?_⟩
  apply (cancel_mono (fullSubcategory C P).ι).1
  rw [Category.assoc, Subcomplex.lift_ι]
  exact hg

/-- For any small category `C`, the base inclusion and apex inclusion of `simplicialRightCone (nerve C)`
have disjoint vertex images. -/
private theorem nerveRightCone_disjoint {C : Type u} [SmallCategory C]
    (k : (nerve C) _⦋0⦌) (v : (Δ[0] : SSet.{u}) _⦋0⦌) :
    (simplicialRightConeDiagram.app (nerve C)).app (op ⦋0⦌) k ≠
      (simplicialRightConePoint.app (nerve C)).app (op ⦋0⦌) v := by
  intro heq
  have hinv := congrArg ((OrdinaryRightCone.nerveIso C).inv.app (op ⦋0⦌)) heq
  have hL : (OrdinaryRightCone.nerveIso C).inv.app (op ⦋0⦌)
      ((simplicialRightConeDiagram.app (nerve C)).app (op ⦋0⦌) k) =
      (nerveMap (OrdinaryRightCone.incl C)).app (op ⦋0⦌) k :=
    ConcreteCategory.congr_hom (congr_app (OrdinaryRightCone.nerveIso_inv_base C) (op ⦋0⦌)) k
  have hR : (OrdinaryRightCone.nerveIso C).inv.app (op ⦋0⦌)
      ((simplicialRightConePoint.app (nerve C)).app (op ⦋0⦌) v) =
      nerveEquiv.symm (OrdinaryRightCone.apex C) :=
    ConcreteCategory.congr_hom (congr_app (OrdinaryRightCone.nerveIso_inv_apex C) (op ⦋0⦌)) v
  rw [hL, hR] at hinv
  have hobj : Join.left (k.obj 0) = Join.right (ULift.up (0 : Fin 1)) :=
    congrArg (fun ρ : ComposableArrows (OrdinaryRightCone C) 0 ↦ ρ.obj 0) hinv
  cases hobj

/-- In `simplicialRightCone (nerve C)`, every simplex either lies in the base `nerve C` or has its
last vertex equal to the cone point. -/
private theorem mem_range_rightConeDiagram_or_last_eq_apex {C : Type u} [SmallCategory C] {d : ℕ}
    (σ : (simplicialRightCone (nerve C)) _⦋d⦌) :
    σ ∈ (Subcomplex.range (simplicialRightConeDiagram.app (nerve C))).obj (op ⦋d⦌) ∨
      (simplicialRightCone (nerve C)).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ (Fin.last d)).op σ =
        (simplicialRightConePoint.app (nerve C)).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) := by
  let e := OrdinaryRightCone.nerveIso C
  let ρ : ComposableArrows (OrdinaryRightCone C) d := e.inv.app (op ⦋d⦌) σ
  cases hlast : ρ.obj (Fin.last d) with
  | left a =>
    left
    have hall : ∀ i : Fin (d + 1), ∃ c : C, (OrdinaryRightCone.incl C).obj c = ρ.obj i := by
      intro i
      cases hi : ρ.obj i with
      | left c => exact ⟨c, rfl⟩
      | right b =>
        have hhom : ρ.obj i ⟶ ρ.obj (Fin.last d) := ρ.map (homOfLE (Fin.le_last i))
        rw [hi, hlast] at hhom
        exact PEmpty.elim hhom
    let G := OrdinaryRightCone.incl C
    choose o ho using hall
    let f {k l : Fin (d + 1)} (a : k ⟶ l) :=
      G.preimage (eqToHom (ho k) ≫ ρ.map a ≫ eqToHom (ho l).symm)
    have hf : ∀ {k l : Fin (d + 1)} {a : k ⟶ l}, G.map (f a) ≍ ρ.map a := by
      intro k l a
      apply (conj_eqToHom_iff_heq _ _ (ho k) (ho l)).1
      exact G.map_preimage _
    let ρ₀ : ComposableArrows C d := CategoryTheory.Functor.Faithful.div ρ G o ho @f @hf
    have hρ₀ : (nerveMap G).app (op ⦋d⦌) ρ₀ = ρ :=
      CategoryTheory.Functor.Faithful.div_comp ρ G o ho @f @hf
    refine ⟨ρ₀, ?_⟩
    have hbase : (simplicialRightConeDiagram.app (nerve C)).app (op ⦋d⦌) ρ₀ =
        e.hom.app (op ⦋d⦌) ((nerveMap G).app (op ⦋d⦌) ρ₀) :=
      (ConcreteCategory.congr_hom (congr_app (OrdinaryRightCone.nerveIso_hom_base C) (op ⦋d⦌)) ρ₀).symm
    rw [hbase, hρ₀]
    exact ConcreteCategory.congr_hom (congr_app e.inv_hom_id (op ⦋d⦌)) σ
  | right b =>
    right
    have hb : b = ULift.up (0 : Fin 1) := Subsingleton.elim _ _
    subst hb
    have hρ_last : (nerve (OrdinaryRightCone C)).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ (Fin.last d)).op ρ =
        nerveEquiv.symm (OrdinaryRightCone.apex C) := by
      apply ComposableArrows.ext₀
      exact hlast
    have hmap : e.hom.app (op ⦋0⦌)
          ((nerve (OrdinaryRightCone C)).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ (Fin.last d)).op ρ) =
        (simplicialRightCone (nerve C)).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ (Fin.last d)).op
          (e.hom.app (op ⦋d⦌) ρ) :=
      ConcreteCategory.congr_hom (e.hom.naturality (SimplexCategory.const ⦋0⦌ ⦋d⦌ (Fin.last d)).op) ρ
    have he_inv : e.hom.app (op ⦋d⦌) ρ = σ :=
      ConcreteCategory.congr_hom (congr_app e.inv_hom_id (op ⦋d⦌)) σ
    rw [he_inv, hρ_last] at hmap
    exact hmap.symm.trans (ConcreteCategory.congr_hom
      (congr_app (OrdinaryRightCone.nerveIso_hom_apex C) (op ⦋0⦌)) (SSet.stdSimplex.obj₀Equiv.symm 0))

set_option backward.isDefEq.respectTransparency false in
/-- Step 1 of `exists_colimitDiagram_counterexampleHyperSeq_isFinal`: extend
`counterexampleHyperSeq` to a right cone in `Shv(ULift CoherentSpaceU)^` whose apex is a final
object `t_h`. -/
private theorem exists_counterexampleHyperCone
    {t : (sheavesOfSpace (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (ht : IsFinal _ t)
    (ht_hyp : t ∈ (hypercompletion (sheavesOfSpace (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u})).obj (op ⦋0⦌)) :
    ∃ (c_h : simplicialRightCone (nerve (ULift.{u + 1} ℕ)) ⟶
        (hypercompletion (sheavesOfSpace (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u}) :
          SSet.{u + 1})),
      simplicialRightConeDiagram.app _ ≫ c_h = counterexampleHyperSeq.{u} ∧
      rightConeApex c_h = ⟨t, ht_hyp⟩ := by
  let X := ULift.{u + 1} CoherentSpaceU.{u}
  let Hyp := (hypercompletion (sheavesOfSpace X spaces.{u}) : SSet.{u + 1})
  let : Hyp.Quasicategory := HigherToposTheory.fullSubcategory_quasicategory _
  let K := nerve (ULift.{u + 1} ℕ)
  let t_h : Hyp _⦋0⦌ := ⟨t, ht_hyp⟩
  have ht_h : IsFinal Hyp t_h := isFinal_fullSubcategory_of_isFinal _ ht ht_hyp
  open Classical in
  let S₀ : (simplicialRightCone K).Subcomplex :=
    Subcomplex.range (simplicialRightConeDiagram.app K) ⊔
      Subcomplex.range (simplicialRightConePoint.app K)
  have hdisj : ∀ (d : SimplexCategoryᵒᵖ) (σ : (simplicialRightCone K).obj d),
      σ ∈ (Subcomplex.range (simplicialRightConeDiagram.app K)).obj d →
      σ ∉ (Subcomplex.range (simplicialRightConePoint.app K)).obj d := by
    rintro d σ ⟨k, rfl⟩ ⟨v, hv⟩
    let φ : op d.unop ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ d.unop 0).op
    have h0 := congrArg ((simplicialRightCone K).map φ) hv
    have hnatL : (simplicialRightCone K).map φ ((simplicialRightConeDiagram.app K).app d k) =
        (simplicialRightConeDiagram.app K).app (op ⦋0⦌) (K.map φ k) :=
      (ConcreteCategory.congr_hom ((simplicialRightConeDiagram.app K).naturality φ) k).symm
    have hnatR : (simplicialRightCone K).map φ ((simplicialRightConePoint.app K).app d v) =
        (simplicialRightConePoint.app K).app (op ⦋0⦌) ((Δ[0] : SSet.{u + 1}).map φ v) :=
      (ConcreteCategory.congr_hom ((simplicialRightConePoint.app K).naturality φ) v).symm
    exact nerveRightCone_disjoint _ _ ((hnatL.symm.trans h0.symm).trans hnatR)
  let fS₀ : (S₀ : SSet.{u + 1}) ⟶ Hyp :=
    { app := fun d ↦ TypeCat.ofHom fun ⟨σ, hσ⟩ ↦
        if h1 : σ ∈ (Subcomplex.range (simplicialRightConeDiagram.app K)).obj d then
          counterexampleHyperSeq.{u}.app d (Classical.choose h1)
        else
          (SSet.const t_h : (Δ[0] : SSet.{u + 1}) ⟶ Hyp).app d
            (Classical.choose (hσ.resolve_left h1))
      naturality := fun d₁ d₂ φ ↦ ConcreteCategory.hom_ext _ _ fun ⟨σ, hσ⟩ ↦ by
        change (if h1 : _ then _ else _) = Hyp.map φ (if h1 : _ then _ else _)
        by_cases h1 : σ ∈ (Subcomplex.range (simplicialRightConeDiagram.app K)).obj d₁
        · have hc1 : (simplicialRightConeDiagram.app K).app d₁ (Classical.choose h1) = σ :=
            Classical.choose_spec h1
          have hnat1 : (simplicialRightConeDiagram.app K).app d₂ (K.map φ (Classical.choose h1)) =
              (simplicialRightCone K).map φ ((simplicialRightConeDiagram.app K).app d₁ (Classical.choose h1)) :=
            ConcreteCategory.congr_hom ((simplicialRightConeDiagram.app K).naturality φ) _
          have h1' : (simplicialRightCone K).map φ σ ∈
              (Subcomplex.range (simplicialRightConeDiagram.app K)).obj d₂ :=
            ⟨K.map φ (Classical.choose h1), hnat1.trans (congrArg ((simplicialRightCone K).map φ) hc1)⟩
          rw [dite_eq_left h1, dite_eq_left h1']
          have hc1' : (simplicialRightConeDiagram.app K).app d₂ (Classical.choose h1') =
              (simplicialRightCone K).map φ σ := Classical.choose_spec h1'
          have hinj : Classical.choose h1' = K.map φ (Classical.choose h1) := by
            have : Mono ((simplicialRightConeDiagram.app K).app d₂) :=
              have : Mono (simplicialRightConeDiagram.app K) := mono_rightConeInclusion K
              inferInstance
            apply (mono_iff_injective _).1 this
            exact hc1'.trans ((congrArg ((simplicialRightCone K).map φ) hc1.symm).trans hnat1.symm)
          rw [hinj]
          exact ConcreteCategory.congr_hom (counterexampleHyperSeq.{u}.naturality φ) _
        · have h2 : σ ∈ (Subcomplex.range (simplicialRightConePoint.app K)).obj d₁ :=
            hσ.resolve_left h1
          have hc2 : (simplicialRightConePoint.app K).app d₁ (Classical.choose h2) = σ :=
            Classical.choose_spec h2
          have hnat2 : (simplicialRightConePoint.app K).app d₂ ((Δ[0] : SSet.{u + 1}).map φ (Classical.choose h2)) =
              (simplicialRightCone K).map φ ((simplicialRightConePoint.app K).app d₁ (Classical.choose h2)) :=
            ConcreteCategory.congr_hom ((simplicialRightConePoint.app K).naturality φ) _
          have h2' : (simplicialRightCone K).map φ σ ∈
              (Subcomplex.range (simplicialRightConePoint.app K)).obj d₂ :=
            ⟨(Δ[0] : SSet.{u + 1}).map φ (Classical.choose h2),
              hnat2.trans (congrArg ((simplicialRightCone K).map φ) hc2)⟩
          have h1' : (simplicialRightCone K).map φ σ ∉
              (Subcomplex.range (simplicialRightConeDiagram.app K)).obj d₂ := fun hmem ↦
            hdisj d₂ _ hmem h2'
          rw [dite_eq_right h1, dite_eq_right h1']
          let w1 : (Δ[0] : SSet.{u + 1}).obj d₁ :=
            Classical.choose (show ∃ w, (simplicialRightConePoint.app K).app d₁ w = σ from h2)
          have hconst := ConcreteCategory.congr_hom
            ((SSet.const t_h : (Δ[0] : SSet.{u + 1}) ⟶ Hyp).naturality φ) w1
          have hpt : ∀ (a b : (Δ[0] : SSet.{u + 1}).obj d₂), a = b := fun a b ↦ by
            apply SSet.stdSimplex.ext; intro _; exact Subsingleton.elim (α := Fin 1) _ _
          exact (congrArg ((SSet.const t_h).app d₂)
            (hpt _ ((Δ[0] : SSet.{u + 1}).map φ w1))).trans hconst }
  have hS₀_surj : Function.Surjective (S₀.ι.app (op ⦋0⦌)) := fun v ↦ by
    rcases simplicialJoin_vertex_mem_range K Δ[0] v with ⟨k, rfl⟩ | ⟨w, rfl⟩
    · exact ⟨⟨_, Or.inl ⟨k, rfl⟩⟩, rfl⟩
    · exact ⟨⟨_, Or.inr ⟨w, rfl⟩⟩, rfl⟩
  have hS₀_last : ∀ (d : ℕ) (c : SSet.relativeCellComplexOfMono.Cell S₀.ι (d + 1)),
      ∃ x₀ : (S₀ : SSet.{u + 1}) _⦋0⦌,
        S₀.ι.app (op ⦋0⦌) x₀ =
          (simplicialRightCone K).map (SimplexCategory.const ⦋0⦌ ⦋d + 1⦌ (Fin.last (d + 1))).op c.simplex ∧
        fS₀.app (op ⦋0⦌) x₀ = t_h := by
    intro d cell
    have hnot : cell.simplex ∉ (Subcomplex.range (simplicialRightConeDiagram.app K)).obj (op ⦋d + 1⦌) :=
      fun hmem ↦ cell.notMem ⟨⟨cell.simplex, Or.inl hmem⟩, rfl⟩
    have hlast := (mem_range_rightConeDiagram_or_last_eq_apex cell.simplex).resolve_left hnot
    let vA := (simplicialRightConePoint.app K).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)
    have hvA_not : vA ∉ (Subcomplex.range (simplicialRightConeDiagram.app K)).obj (op ⦋0⦌) := by
      rintro ⟨k, hk⟩
      exact nerveRightCone_disjoint k _ hk
    refine ⟨⟨vA, Or.inr ⟨SSet.stdSimplex.obj₀Equiv.symm 0, rfl⟩⟩, hlast.symm, ?_⟩
    dsimp only [fS₀]
    change (if h : vA ∈ _ then _ else _) = t_h
    rw [dite_eq_right hvA_not]
    simp [SSet.const_app]
  obtain ⟨c_h, hc_h⟩ := ht_h.exists_extension_of_mono S₀.ι fS₀ hS₀_surj hS₀_last
  have hc_base : simplicialRightConeDiagram.app K ≫ c_h = counterexampleHyperSeq.{u} := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro k
    let σ := (simplicialRightConeDiagram.app K).app d k
    have h1 : σ ∈ (Subcomplex.range (simplicialRightConeDiagram.app K)).obj d := ⟨k, rfl⟩
    have hEq := ConcreteCategory.congr_hom (congr_app hc_h d) ⟨σ, Or.inl h1⟩
    change c_h.app d σ = counterexampleHyperSeq.{u}.app d k
    refine hEq.trans ?_
    dsimp only [fS₀]
    change (if h : σ ∈ _ then _ else _) = _
    rw [dite_eq_left h1]
    have : Mono ((simplicialRightConeDiagram.app K).app d) :=
      have : Mono (simplicialRightConeDiagram.app K) := mono_rightConeInclusion K
      inferInstance
    exact congrArg (counterexampleHyperSeq.{u}.app d) ((mono_iff_injective _).1 this (Classical.choose_spec h1))
  have hc_apex : rightConeApex c_h = t_h := by
    let vA := (simplicialRightConePoint.app K).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)
    have hvA_not : vA ∉ (Subcomplex.range (simplicialRightConeDiagram.app K)).obj (op ⦋0⦌) := by
      rintro ⟨k, hk⟩
      exact nerveRightCone_disjoint k _ hk
    have hEq := ConcreteCategory.congr_hom (congr_app hc_h (op ⦋0⦌))
      ⟨vA, Or.inr ⟨SSet.stdSimplex.obj₀Equiv.symm 0, rfl⟩⟩
    rw [rightConeApex_eq_app c_h]
    refine hEq.trans ?_
    dsimp only [fS₀]
    change (if h : vA ∈ _ then _ else _) = t_h
    rw [dite_eq_right hvA_not]
    simp [SSet.const_app]
  exact ⟨c_h, hc_base, hc_apex⟩

set_option backward.isDefEq.respectTransparency false in
/-- Step 2 of `exists_colimitDiagram_counterexampleHyperSeq_isFinal`: construct a cylinder homotopy
`R : K▹ ⊗ Δ[1] ⟶ Shv` from `qInf` to `c_h ≫ ι`, constant along `K ⊗ Δ[1]`. -/
private theorem exists_homotopy_counterexampleSeq_to_hyperCone
    {qInf : simplicialRightCone (nerve (ULift.{u + 1} ℕ)) ⟶
      (sheavesOfSpace (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u} : SSet.{u + 1})}
    (hbaseInf : simplicialRightConeDiagram.app _ ≫ qInf = counterexampleSeq.{u})
    {t : (sheavesOfSpace (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (ht : IsFinal _ t)
    {ht_hyp : t ∈ (hypercompletion (sheavesOfSpace (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u})).obj (op ⦋0⦌)}
    {c_h : simplicialRightCone (nerve (ULift.{u + 1} ℕ)) ⟶
      (hypercompletion (sheavesOfSpace (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u}) : SSet.{u + 1})}
    (hc_base : simplicialRightConeDiagram.app _ ≫ c_h = counterexampleHyperSeq.{u})
    (hc_apex : rightConeApex c_h = ⟨t, ht_hyp⟩) :
    ∃ R : simplicialRightCone (nerve (ULift.{u + 1} ℕ)) ⊗ (Δ[1] : SSet.{u + 1}) ⟶
        (sheavesOfSpace (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u} : SSet.{u + 1}),
      SSet.ι₀ ≫ R = qInf ∧
      SSet.ι₁ ≫ R = c_h ≫ hypercompletionInclusion _ ∧
      (simplicialRightConeDiagram.app _ ▷ Δ[1]) ≫ R =
        fst (nerve (ULift.{u + 1} ℕ)) Δ[1] ≫ counterexampleSeq.{u} := by
  let X := ULift.{u + 1} CoherentSpaceU.{u}
  let Shv := (sheavesOfSpace X spaces.{u} : SSet.{u + 1})
  let ι := hypercompletionInclusion (sheavesOfSpace X spaces.{u})
  let K := nerve (ULift.{u + 1} ℕ)
  open Classical in
  let L₁ : (simplicialRightCone K ⊗ (Δ[1] : SSet.{u + 1})).Subcomplex :=
    Subcomplex.range (simplicialRightConeDiagram.app K ▷ Δ[1])
  let L₂ : (simplicialRightCone K ⊗ (Δ[1] : SSet.{u + 1})).Subcomplex :=
    Subcomplex.range (SSet.ι₀ : simplicialRightCone K ⟶ simplicialRightCone K ⊗ Δ[1])
  let L₃ : (simplicialRightCone K ⊗ (Δ[1] : SSet.{u + 1})).Subcomplex :=
    Subcomplex.range (SSet.ι₁ : simplicialRightCone K ⟶ simplicialRightCone K ⊗ Δ[1])
  let L : (simplicialRightCone K ⊗ (Δ[1] : SSet.{u + 1})).Subcomplex := L₁ ⊔ L₂ ⊔ L₃
  have h12 : ∀ d (x : K.obj d) (s : (Δ[1] : SSet.{u + 1}).obj d) (y : (simplicialRightCone K).obj d),
      (simplicialRightConeDiagram.app K ▷ Δ[1]).app d (x, s) = (SSet.ι₀.app d) y →
      (fst K Δ[1] ≫ counterexampleSeq.{u}).app d (x, s) = qInf.app d y := by
    intro d x s y heq
    have hy : (simplicialRightConeDiagram.app K).app d x = y := congrArg Prod.fst heq
    rw [← hy]
    change counterexampleSeq.{u}.app d x = (simplicialRightConeDiagram.app K ≫ qInf).app d x
    rw [hbaseInf]
    rfl
  have h13 : ∀ d (x : K.obj d) (s : (Δ[1] : SSet.{u + 1}).obj d) (y : (simplicialRightCone K).obj d),
      (simplicialRightConeDiagram.app K ▷ Δ[1]).app d (x, s) = (SSet.ι₁.app d) y →
      (fst K Δ[1] ≫ counterexampleSeq.{u}).app d (x, s) = (c_h ≫ ι).app d y := by
    intro d x s y heq
    have hy : (simplicialRightConeDiagram.app K).app d x = y := congrArg Prod.fst heq
    rw [← hy]
    change counterexampleSeq.{u}.app d x = (simplicialRightConeDiagram.app K ≫ c_h ≫ ι).app d x
    rw [← Category.assoc, hc_base, counterexampleHyperSeq_comp_inclusion]
    rfl
  have h23 : ∀ d (y₁ y₂ : (simplicialRightCone K).obj d),
      (SSet.ι₀.app d) y₁ = (SSet.ι₁.app d) y₂ → False := by
    intro d y₁ y₂ heq
    have h01 := congrArg (fun p : (simplicialRightCone K ⊗ (Δ[1] : SSet.{u + 1})).obj d ↦
      (stdSimplex.asOrderHom p.2) 0) heq
    exact Fin.zero_ne_one h01
  have hMono1 : Mono (simplicialRightConeDiagram.app K ▷ (Δ[1] : SSet.{u + 1})) := by
    have : Mono (simplicialRightConeDiagram.app K) := mono_rightConeInclusion K
    have : ∀ d, Mono ((simplicialRightConeDiagram.app K ▷ (Δ[1] : SSet.{u + 1})).app d) := fun d ↦ by
      apply (mono_iff_injective _).2
      rintro ⟨x₁, s₁⟩ ⟨x₂, s₂⟩ h
      have h' : ((simplicialRightConeDiagram.app K).app d x₁, s₁) =
          ((simplicialRightConeDiagram.app K).app d x₂, s₂) := h
      rcases Prod.mk.inj h' with ⟨h1, h2⟩
      exact Prod.ext ((mono_iff_injective ((simplicialRightConeDiagram.app K).app d)).1 inferInstance h1) h2
    exact NatTrans.mono_of_mono_app _
  let fL : (L : SSet.{u + 1}) ⟶ Shv :=
    { app := fun d ↦ TypeCat.ofHom fun ⟨σ, hσ⟩ ↦
        if h1 : σ ∈ L₁.obj d then (fst K Δ[1] ≫ counterexampleSeq.{u}).app d (Classical.choose h1)
        else if h2 : σ ∈ L₂.obj d then qInf.app d (Classical.choose h2)
        else (c_h ≫ ι).app d (Classical.choose (hσ.resolve_left (fun h12' ↦ h12'.elim h1 h2)))
      naturality := fun d₁ d₂ φ ↦ ConcreteCategory.hom_ext _ _ fun ⟨σ, hσ⟩ ↦ by
        change (if h1 : _ then _ else if h2 : _ then _ else _) =
          Shv.map φ (if h1 : _ then _ else if h2 : _ then _ else _)
        by_cases h1 : σ ∈ L₁.obj d₁
        · have hc1 : (simplicialRightConeDiagram.app K ▷ Δ[1]).app d₁ (Classical.choose h1) = σ :=
            Classical.choose_spec h1
          have hnat1 : (simplicialRightConeDiagram.app K ▷ Δ[1]).app d₂ ((K ⊗ Δ[1]).map φ (Classical.choose h1)) =
              (simplicialRightCone K ⊗ Δ[1]).map φ ((simplicialRightConeDiagram.app K ▷ Δ[1]).app d₁ (Classical.choose h1)) :=
            ConcreteCategory.congr_hom ((simplicialRightConeDiagram.app K ▷ Δ[1]).naturality φ) _
          have h1' : (simplicialRightCone K ⊗ Δ[1]).map φ σ ∈ L₁.obj d₂ :=
            ⟨(K ⊗ Δ[1]).map φ (Classical.choose h1),
              hnat1.trans (congrArg ((simplicialRightCone K ⊗ Δ[1]).map φ) hc1)⟩
          rw [dite_eq_left h1, dite_eq_left h1']
          have hc1' : (simplicialRightConeDiagram.app K ▷ Δ[1]).app d₂ (Classical.choose h1') =
              (simplicialRightCone K ⊗ Δ[1]).map φ σ := Classical.choose_spec h1'
          have hinj : Classical.choose h1' = (K ⊗ Δ[1]).map φ (Classical.choose h1) := by
            apply (mono_iff_injective ((simplicialRightConeDiagram.app K ▷ Δ[1]).app d₂)).1 inferInstance
            exact hc1'.trans ((congrArg ((simplicialRightCone K ⊗ Δ[1]).map φ) hc1.symm).trans hnat1.symm)
          rw [hinj]
          exact ConcreteCategory.congr_hom ((fst K Δ[1] ≫ counterexampleSeq.{u}).naturality φ) _
        · by_cases h2 : σ ∈ L₂.obj d₁
          · have hc2 : SSet.ι₀.app d₁ (Classical.choose h2) = σ := Classical.choose_spec h2
            have hnat2 : SSet.ι₀.app d₂ ((simplicialRightCone K).map φ (Classical.choose h2)) =
                (simplicialRightCone K ⊗ Δ[1]).map φ (SSet.ι₀.app d₁ (Classical.choose h2)) :=
              ConcreteCategory.congr_hom (SSet.ι₀.naturality φ) _
            have h2' : (simplicialRightCone K ⊗ Δ[1]).map φ σ ∈ L₂.obj d₂ :=
              ⟨(simplicialRightCone K).map φ (Classical.choose h2),
                hnat2.trans (congrArg ((simplicialRightCone K ⊗ Δ[1]).map φ) hc2)⟩
            rw [dite_eq_right h1, dite_eq_left h2]
            by_cases h1' : (simplicialRightCone K ⊗ Δ[1]).map φ σ ∈ L₁.obj d₂
            · rw [dite_eq_left h1']
              have hEq := h12 d₂ (Classical.choose h1').1 (Classical.choose h1').2
                ((simplicialRightCone K).map φ (Classical.choose h2))
                ((Classical.choose_spec h1').trans
                  ((congrArg ((simplicialRightCone K ⊗ Δ[1]).map φ) hc2.symm).trans hnat2.symm))
              exact hEq.trans (ConcreteCategory.congr_hom (qInf.naturality φ) _)
            · rw [dite_eq_right h1', dite_eq_left h2']
              have hc2' : SSet.ι₀.app d₂ (Classical.choose h2') =
                  (simplicialRightCone K ⊗ Δ[1]).map φ σ := Classical.choose_spec h2'
              have hinj : Classical.choose h2' = (simplicialRightCone K).map φ (Classical.choose h2) := by
                have : SSet.ι₀.app d₂ (Classical.choose h2') =
                    SSet.ι₀.app d₂ ((simplicialRightCone K).map φ (Classical.choose h2)) :=
                  hc2'.trans ((congrArg ((simplicialRightCone K ⊗ Δ[1]).map φ) hc2.symm).trans hnat2.symm)
                exact congrArg Prod.fst this
              rw [hinj]
              exact ConcreteCategory.congr_hom (qInf.naturality φ) _
          · have h3 : σ ∈ L₃.obj d₁ := hσ.resolve_left (fun h12' ↦ h12'.elim h1 h2)
            have hc3 : SSet.ι₁.app d₁ (Classical.choose h3) = σ := Classical.choose_spec h3
            have hnat3 : SSet.ι₁.app d₂ ((simplicialRightCone K).map φ (Classical.choose h3)) =
                (simplicialRightCone K ⊗ Δ[1]).map φ (SSet.ι₁.app d₁ (Classical.choose h3)) :=
              ConcreteCategory.congr_hom (SSet.ι₁.naturality φ) _
            have h3' : (simplicialRightCone K ⊗ Δ[1]).map φ σ ∈ L₃.obj d₂ :=
              ⟨(simplicialRightCone K).map φ (Classical.choose h3),
                hnat3.trans (congrArg ((simplicialRightCone K ⊗ Δ[1]).map φ) hc3)⟩
            rw [dite_eq_right h1, dite_eq_right h2]
            by_cases h1' : (simplicialRightCone K ⊗ Δ[1]).map φ σ ∈ L₁.obj d₂
            · rw [dite_eq_left h1']
              have hEq := h13 d₂ (Classical.choose h1').1 (Classical.choose h1').2
                ((simplicialRightCone K).map φ (Classical.choose h3))
                ((Classical.choose_spec h1').trans
                  ((congrArg ((simplicialRightCone K ⊗ Δ[1]).map φ) hc3.symm).trans hnat3.symm))
              exact hEq.trans (ConcreteCategory.congr_hom ((c_h ≫ ι).naturality φ) _)
            · have h2' : (simplicialRightCone K ⊗ Δ[1]).map φ σ ∉ L₂.obj d₂ := fun hm2 ↦
                h23 d₂ (Classical.choose hm2) (Classical.choose h3')
                  ((Classical.choose_spec hm2).trans (Classical.choose_spec h3').symm)
              rw [dite_eq_right h1', dite_eq_right h2']
              have hc3' : SSet.ι₁.app d₂ (Classical.choose h3') =
                  (simplicialRightCone K ⊗ Δ[1]).map φ σ := Classical.choose_spec h3'
              have hinj : Classical.choose h3' = (simplicialRightCone K).map φ (Classical.choose h3) := by
                have : SSet.ι₁.app d₂ (Classical.choose h3') =
                    SSet.ι₁.app d₂ ((simplicialRightCone K).map φ (Classical.choose h3)) :=
                  hc3'.trans ((congrArg ((simplicialRightCone K ⊗ Δ[1]).map φ) hc3.symm).trans hnat3.symm)
                exact congrArg Prod.fst this
              exact (congrArg ((c_h ≫ ι).app d₂) hinj).trans
                (ConcreteCategory.congr_hom ((c_h ≫ ι).naturality φ) _) }
  have hL_surj : Function.Surjective (L.ι.app (op ⦋0⦌)) := fun ⟨σ₁, σ₂⟩ ↦ by
    have h01 : σ₂ = SSet.stdSimplex.obj₀Equiv.symm 0 ∨ σ₂ = SSet.stdSimplex.obj₀Equiv.symm 1 := by
      generalize hi : SSet.stdSimplex.obj₀Equiv σ₂ = i
      fin_cases i
      · exact Or.inl (SSet.stdSimplex.obj₀Equiv.injective (by rw [hi, Equiv.apply_symm_apply]; exact Fin.ext rfl))
      · exact Or.inr (SSet.stdSimplex.obj₀Equiv.injective (by rw [hi, Equiv.apply_symm_apply]; exact Fin.ext rfl))
    rcases h01 with rfl | rfl
    · exact ⟨⟨(σ₁, _), Or.inl (Or.inr ⟨σ₁, rfl⟩)⟩, rfl⟩
    · exact ⟨⟨(σ₁, _), Or.inr ⟨σ₁, rfl⟩⟩, rfl⟩
  have hL_last : ∀ (d : ℕ) (cell : SSet.relativeCellComplexOfMono.Cell L.ι (d + 1)),
      ∃ x₀ : (L : SSet.{u + 1}) _⦋0⦌,
        L.ι.app (op ⦋0⦌) x₀ =
          (simplicialRightCone K ⊗ Δ[1]).map
            (SimplexCategory.const ⦋0⦌ ⦋d + 1⦌ (Fin.last (d + 1))).op cell.simplex ∧
        fL.app (op ⦋0⦌) x₀ = t := by
    intro d cell
    have hnot1 : cell.simplex.1 ∉
        (Subcomplex.range (simplicialRightConeDiagram.app K)).obj (op ⦋d + 1⦌) := by
      rintro ⟨k, hk⟩
      exact cell.notMem ⟨⟨cell.simplex, Or.inl (Or.inl ⟨(k, cell.simplex.2), Prod.ext hk rfl⟩)⟩, rfl⟩
    have hlast1 := (mem_range_rightConeDiagram_or_last_eq_apex cell.simplex.1).resolve_left hnot1
    have hlast2 : (Δ[1] : SSet.{u + 1}).map
        (SimplexCategory.const ⦋0⦌ ⦋d + 1⦌ (Fin.last (d + 1))).op cell.simplex.2 =
        SSet.stdSimplex.obj₀Equiv.symm 1 := by
      by_contra hne
      have h0 : (stdSimplex.asOrderHom cell.simplex.2) (Fin.last (d + 1)) = 0 := by
        generalize hj : (stdSimplex.asOrderHom cell.simplex.2) (Fin.last (d + 1)) = j
        fin_cases j
        · rfl
        · exfalso; apply hne
          apply SSet.stdSimplex.ext; intro i; fin_cases i; exact hj
      have hall0 : cell.simplex.2 = (SSet.ι₀.app (op ⦋d + 1⦌) cell.simplex.1).2 := by
        apply SSet.stdSimplex.ext; intro i
        have hle : (stdSimplex.asOrderHom cell.simplex.2) i ≤
            (stdSimplex.asOrderHom cell.simplex.2) (Fin.last (d + 1)) :=
          (stdSimplex.asOrderHom cell.simplex.2).monotone (Fin.le_last i)
        rw [h0] at hle
        exact le_antisymm hle (Fin.zero_le _)
      exact cell.notMem ⟨⟨cell.simplex, Or.inl (Or.inr ⟨cell.simplex.1, Prod.ext rfl hall0.symm⟩)⟩, rfl⟩
    let vA := (simplicialRightConePoint.app K).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)
    let pA : (simplicialRightCone K ⊗ (Δ[1] : SSet.{u + 1})) _⦋0⦌ :=
      (vA, SSet.stdSimplex.obj₀Equiv.symm 1)
    have hpA_not1 : pA ∉ L₁.obj (op ⦋0⦌) := by
      rintro ⟨⟨k, _⟩, hk⟩
      exact nerveRightCone_disjoint k _ (congrArg Prod.fst hk)
    have hpA_not2 : pA ∉ L₂.obj (op ⦋0⦌) := by
      rintro ⟨y, hy⟩
      exact h23 (op ⦋0⦌) y vA hy
    refine ⟨⟨pA, Or.inr ⟨vA, rfl⟩⟩, Prod.ext hlast1.symm hlast2.symm, ?_⟩
    dsimp only [fL]
    change (if h1 : pA ∈ L₁.obj _ then _ else if h2 : pA ∈ L₂.obj _ then _ else _) = t
    rw [dite_eq_right hpA_not1, dite_eq_right hpA_not2]
    have hspec := Classical.choose_spec
      ((Or.inr ⟨vA, rfl⟩ : pA ∈ L.obj (op ⦋0⦌)).resolve_left
        (fun h12' ↦ h12'.elim hpA_not1 hpA_not2))
    have hch : Classical.choose
        ((Or.inr ⟨vA, rfl⟩ : pA ∈ L.obj (op ⦋0⦌)).resolve_left
          (fun h12' ↦ h12'.elim hpA_not1 hpA_not2)) = vA := congrArg Prod.fst hspec
    rw [hch]
    have hvA : (c_h ≫ ι).app (op ⦋0⦌) vA = (rightConeApex c_h).val := by
      change (c_h.app (op ⦋0⦌) vA).val = (rightConeApex c_h).val
      rw [rightConeApex_eq_app c_h]
      rfl
    exact hvA.trans (congrArg Subtype.val hc_apex)
  obtain ⟨R, hR⟩ := ht.exists_extension_of_mono L.ι fL hL_surj hL_last
  have hR_ι₀ : SSet.ι₀ ≫ R = qInf := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro y
    let σ := SSet.ι₀.app d y
    have h2 : σ ∈ L₂.obj d := ⟨y, rfl⟩
    have hEq := ConcreteCategory.congr_hom (congr_app hR d) ⟨σ, Or.inl (Or.inr h2)⟩
    change R.app d σ = qInf.app d y
    refine hEq.trans ?_
    dsimp only [fL]
    change (if h1 : σ ∈ L₁.obj d then _ else if h2' : σ ∈ L₂.obj d then _ else _) = qInf.app d y
    by_cases h1 : σ ∈ L₁.obj d
    · rw [dite_eq_left h1]
      exact h12 d (Classical.choose h1).1 (Classical.choose h1).2 y (Classical.choose_spec h1)
    · rw [dite_eq_right h1, dite_eq_left h2]
      exact congrArg (qInf.app d) (congrArg Prod.fst (Classical.choose_spec h2))
  have hR_ι₁ : SSet.ι₁ ≫ R = c_h ≫ ι := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro y
    let σ := SSet.ι₁.app d y
    have h3 : σ ∈ L₃.obj d := ⟨y, rfl⟩
    have hEq := ConcreteCategory.congr_hom (congr_app hR d) ⟨σ, Or.inr h3⟩
    change R.app d σ = (c_h ≫ ι).app d y
    refine hEq.trans ?_
    dsimp only [fL]
    change (if h1 : σ ∈ L₁.obj d then _ else if h2' : σ ∈ L₂.obj d then _ else _) = (c_h ≫ ι).app d y
    by_cases h1 : σ ∈ L₁.obj d
    · rw [dite_eq_left h1]
      exact h13 d (Classical.choose h1).1 (Classical.choose h1).2 y (Classical.choose_spec h1)
    · have h2 : σ ∉ L₂.obj d := fun hm2 ↦ h23 d (Classical.choose hm2) y (Classical.choose_spec hm2)
      rw [dite_eq_right h1, dite_eq_right h2]
      have hspec := Classical.choose_spec
        ((Or.inr h3 : σ ∈ L.obj d).resolve_left (fun h12' ↦ h12'.elim h1 h2))
      exact congrArg ((c_h ≫ ι).app d) (congrArg Prod.fst hspec)
  have hR_base : (simplicialRightConeDiagram.app K ▷ Δ[1]) ≫ R = fst K Δ[1] ≫ counterexampleSeq.{u} := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro p
    let σ := (simplicialRightConeDiagram.app K ▷ Δ[1]).app d p
    have h1 : σ ∈ L₁.obj d := ⟨p, rfl⟩
    have hEq := ConcreteCategory.congr_hom (congr_app hR d) ⟨σ, Or.inl (Or.inl h1)⟩
    change R.app d σ = (fst K Δ[1] ≫ counterexampleSeq.{u}).app d p
    refine hEq.trans ?_
    dsimp only [fL]
    change (if h1' : σ ∈ L₁.obj d then _ else _) = _
    rw [dite_eq_left h1]
    exact congrArg ((fst K Δ[1] ≫ counterexampleSeq.{u}).app d)
      ((mono_iff_injective ((simplicialRightConeDiagram.app K ▷ Δ[1]).app d)).1 inferInstance
        (Classical.choose_spec h1))
  exact ⟨R, hR_ι₀, hR_ι₁, hR_base⟩

set_option backward.isDefEq.respectTransparency false in
/-- Helper for Step 3 of `exists_colimitDiagram_counterexampleHyperSeq_isFinal`: on the apex edge
`Δ[0] ⊗ Δ[1] ⟶ Shv`, the homotopy `R` is an `∞`-connective morphism `F_∞ ⟶ t`, so every
hypercomplete sheaf `z` sees the restriction along `ι₀` as a geometric weak equivalence. -/
private theorem geometric_apex_cylinder_of_hypercomplete
    {qInf : simplicialRightCone (nerve (ULift.{u + 1} ℕ)) ⟶
      (sheavesOfSpace (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u} : SSet.{u + 1})}
    (hbaseInf : simplicialRightConeDiagram.app _ ≫ qInf = counterexampleSeq.{u})
    (hcompactInf : ∀ U : Opens (ULift.{u + 1} CoherentSpaceU.{u}),
      IsCompact (U : Set (ULift.{u + 1} CoherentSpaceU.{u})) →
      IsColimitDiagram (qInf ≫ sheafEvaluation spaces.{u} U))
    {t : (sheavesOfSpace (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (ht : IsFinal _ t)
    {ht_hyp : t ∈ (hypercompletion (sheavesOfSpace (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u})).obj (op ⦋0⦌)}
    {c_h : simplicialRightCone (nerve (ULift.{u + 1} ℕ)) ⟶
      (hypercompletion (sheavesOfSpace (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u}) : SSet.{u + 1})}
    (hc_apex : rightConeApex c_h = ⟨t, ht_hyp⟩)
    {R : simplicialRightCone (nerve (ULift.{u + 1} ℕ)) ⊗ (Δ[1] : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u} : SSet.{u + 1})}
    (hR_ι₀ : SSet.ι₀ ≫ R = qInf)
    (hR_ι₁ : SSet.ι₁ ≫ R = c_h ≫ hypercompletionInclusion _)
    (z : (hypercompletion (sheavesOfSpace (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u}) :
      SSet.{u + 1}) _⦋0⦌) :
    simplicialGeometricWeakEquivalences
      (sectionSpaceRestriction SSet.ι₀
        (fatOvercategoryProjection (SSet.const z.val : (Δ[0] : SSet.{u + 1}) ⟶ _))
        ((simplicialRightConePoint.app (nerve (ULift.{u + 1} ℕ)) ▷ Δ[1]) ≫ R)) := by
  let X := ULift.{u + 1} CoherentSpaceU.{u}
  let Shv := (sheavesOfSpace X spaces.{u} : SSet.{u + 1})
  let ι := hypercompletionInclusion (sheavesOfSpace X spaces.{u})
  let K := nerve (ULift.{u + 1} ℕ)
  let pF := fatOvercategoryProjection (SSet.const z.val : (Δ[0] : SSet.{u + 1}) ⟶ Shv)
  have hpF : rightFibrations pF := rightFibrations_fatOvercategoryProjection' _
  let eΔ : (Δ[1] : SSet.{u + 1}) ≅ (Δ[0] : SSet.{u + 1}) ⊗ Δ[1] :=
    { hom := lift (stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 Δ[1])
      inv := snd Δ[0] Δ[1]
      hom_inv_id := lift_snd _ _
      inv_hom_id := by
        apply CartesianMonoidalCategory.hom_ext
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        · rw [Category.assoc, lift_snd, Category.comp_id, Category.id_comp] }
  let fEdgeMap : (Δ[1] : SSet.{u + 1}) ⟶ Shv :=
    eΔ.hom ≫ (simplicialRightConePoint.app K ▷ Δ[1]) ≫ R
  have hf_src : (stdSimplex.δ (1 : Fin 2) ≫ fEdgeMap).app (op ⦋0⦌)
      (SSet.stdSimplex.obj₀Equiv.symm 0) = rightConeApex qInf := by
    have h1 : stdSimplex.δ (1 : Fin 2) ≫ eΔ.hom = SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · rw [Category.assoc, lift_snd, Category.comp_id, stdSimplex.δ_one_eq_const]; rfl
    rw [← Category.assoc, h1, ← Category.assoc SSet.ι₀, SSet.ι₀_comp, Category.assoc, hR_ι₀]
    exact (rightConeApex_eq_app qInf).symm
  have hf_tgt : (stdSimplex.δ (0 : Fin 2) ≫ fEdgeMap).app (op ⦋0⦌)
      (SSet.stdSimplex.obj₀Equiv.symm 0) = t := by
    have h0 : stdSimplex.δ (0 : Fin 2) ≫ eΔ.hom = SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · rw [Category.assoc, lift_snd, Category.comp_id, stdSimplex.δ_zero_eq_const]; rfl
    rw [← Category.assoc, h0, ← Category.assoc SSet.ι₁, SSet.ι₁_comp, Category.assoc, hR_ι₁]
    have h_app : (simplicialRightConePoint.app K ≫ c_h ≫ ι).app (op ⦋0⦌)
        (SSet.stdSimplex.obj₀Equiv.symm 0) = (rightConeApex c_h).val := by
      rw [← Category.assoc, NatTrans.comp_app, CategoryTheory.types_comp_apply, ← rightConeApex_eq_app c_h]
      rfl
    exact h_app.trans (congrArg Subtype.val hc_apex)
  let fE : Edge (rightConeApex qInf) t :=
    Edge.mk (SSet.yonedaEquiv fEdgeMap)
      (by
        rw [yonedaEquiv_δ, ← hf_src]
        exact congrArg ((stdSimplex.δ (1 : Fin 2) ≫ fEdgeMap).app (op ⦋0⦌))
          (by apply SSet.stdSimplex.ext; intro _; exact Subsingleton.elim (α := Fin 1) _ _))
      (by
        rw [yonedaEquiv_δ, ← hf_tgt]
        exact congrArg ((stdSimplex.δ (0 : Fin 2) ≫ fEdgeMap).app (op ⦋0⦌))
          (by apply SSet.stdSimplex.ext; intro _; exact Subsingleton.elim (α := Fin 1) _ _))
  have hfInf : fEdgeMap ∈ infinityConnectiveEdges Shv := by
    have hN : IsNConnective ⊤ fE := isNConnective_top_of_colimit_to_final hbaseInf hcompactInf ht fE
    have htrans : ∀ {x y : Shv _⦋0⦌} (e₁ : Edge (rightConeApex qInf) t) (e₂ : Edge x y),
        e₁.edge = e₂.edge → IsNConnective ⊤ e₁ → IsNConnective ⊤ e₂ := by
      rintro x y e₁ e₂ h hN₁
      have hx : rightConeApex qInf = x := e₁.src_eq.symm.trans (h ▸ e₂.src_eq)
      have hy : t = y := e₁.tgt_eq.symm.trans (h ▸ e₂.tgt_eq)
      subst hx hy; cases Edge.ext h; exact hN₁
    exact htrans fE (Edge.mk' (SSet.yonedaEquiv fEdgeMap)) rfl hN
  have hPre := (mem_hypercompletion_vertex_iff_nativePrecomposition z.val).1 z.property fEdgeMap hfInf
  rw [LocalEquivalences.nativePrecomposition,
    LocalEquivalences.isIso_reverseEdgeTransport_iff_geometricRestriction] at hPre
  have hF_edge : simplicialGeometricWeakEquivalences
      (sectionSpaceRestriction (stdSimplex.δ (1 : Fin 2)) pF fEdgeMap) := by
    let pS := leftJoinExtensionsProjection (SSet.const z.val : (Δ[0] : SSet.{u + 1}) ⟶ Shv)
    let pO := simplicialOvercategoryProjection (SSet.const z.val : (Δ[0] : SSet.{u + 1}) ⟶ Shv)
    have hpS : rightFibrations pS := rightFibrations_leftJoinExtensionsProjection _
    have hpO : rightFibrations pO :=
      (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)
    let : (sectionSpace pS fEdgeMap).KanComplex := sectionSpace_kanComplex_of_rightFibration _ hpS _
    let : (sectionSpace pS (stdSimplex.δ 1 ≫ fEdgeMap)).KanComplex :=
      sectionSpace_kanComplex_of_rightFibration _ hpS _
    let : (sectionSpace pO fEdgeMap).KanComplex := sectionSpace_kanComplex_of_rightFibration _ hpO _
    let : (sectionSpace pO (stdSimplex.δ 1 ≫ fEdgeMap)).KanComplex :=
      sectionSpace_kanComplex_of_rightFibration _ hpO _
    let : (sectionSpace pF fEdgeMap).KanComplex := sectionSpace_kanComplex_of_rightFibration _ hpF _
    let : (sectionSpace pF (stdSimplex.δ 1 ≫ fEdgeMap)).KanComplex :=
      sectionSpace_kanComplex_of_rightFibration _ hpF _
    rw [← hasSimplicialHomotopyInverse_iff_geometric] at hPre ⊢
    let eIso := simplicialOvercategoryIsoShared (SSet.const z.val : (Δ[0] : SSet.{u + 1}) ⟶ Shv)
    have heIso_w : eIso.hom ≫ pS = pO := simplicialOvercategoryIsoShared_projection _
    let v : Over.mk pO ⟶ Over.mk pS := Over.homMk eIso.hom heIso_w
    let : IsIso (sectionSpacePostcompose pO pS eIso.hom heIso_w fEdgeMap) :=
      isIso_sectionSpacePostcompose_of_iso pO pS eIso heIso_w fEdgeMap
    let : IsIso (sectionSpacePostcompose pO pS eIso.hom heIso_w (stdSimplex.δ 1 ≫ fEdgeMap)) :=
      isIso_sectionSpacePostcompose_of_iso pO pS eIso heIso_w (stdSimplex.δ 1 ≫ fEdgeMap)
    have hO : HasSimplicialHomotopyInverse (sectionSpaceRestriction (stdSimplex.δ 1) pO fEdgeMap) :=
      hasSimplicialHomotopyInverse_of_iso_square _ _
        (asIso (sectionSpacePostcompose pO pS eIso.hom heIso_w fEdgeMap)).inv
        (asIso (sectionSpacePostcompose pO pS eIso.hom heIso_w (stdSimplex.δ 1 ≫ fEdgeMap))).inv
        (by
          rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
          exact (sectionSpaceRestriction_postcompose v fEdgeMap (stdSimplex.δ 1)).symm)
        hPre
    exact (sectionSpaceRestriction_equivalence_iff_of_sectionEquivalence _
      (pointOvercategoryComparison_sectionEquivalence' z.val) fEdgeMap (stdSimplex.δ 1)).1 hO
  exact (geometric_sectionSpaceRestriction_of_iso_square (Iso.refl Δ[0]) eΔ (by
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [Iso.refl_hom, Category.id_comp, Category.assoc, lift_snd, Category.comp_id,
        stdSimplex.δ_one_eq_const]; rfl) pF fEdgeMap ((simplicialRightConePoint.app K ▷ Δ[1]) ≫ R) rfl).1
    hF_edge

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Counterexample 6.5.4.5 (colimit in the hypercompletion).** The sequential diagram
`counterexampleHyperSeq` has a colimit cone `c_hyper` in `Shv(ULift CoherentSpaceU)^` whose
apex is a final object of `Shv(ULift CoherentSpaceU)^`. -/
theorem exists_colimitDiagram_counterexampleHyperSeq_isFinal :
    ∃ (c : simplicialRightCone (nerve (ULift.{u + 1} ℕ)) ⟶
        (hypercompletion (sheavesOfSpace (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u}) :
          SSet.{u + 1})),
      simplicialRightConeDiagram.app _ ≫ c = counterexampleHyperSeq.{u} ∧
      IsColimitDiagram c ∧
      IsFinal _ ((simplicialRightConePoint.app _ ≫ c).app (op ⦋0⦌)
        (SSet.stdSimplex.obj₀Equiv.symm 0)) := by
  let X := ULift.{u + 1} CoherentSpaceU.{u}
  let Shv := (sheavesOfSpace X spaces.{u} : SSet.{u + 1})
  let Hyp := (hypercompletion (sheavesOfSpace X spaces.{u}) : SSet.{u + 1})
  let : Hyp.Quasicategory := HigherToposTheory.fullSubcategory_quasicategory _
  let ι : Hyp ⟶ Shv := hypercompletionInclusion (sheavesOfSpace X spaces.{u})
  let K := nerve (ULift.{u + 1} ℕ)
  obtain ⟨qInf, hbaseInf, hcolimInf, hcompactInf⟩ := exists_colimitDiagram_counterexampleSeq.{u}
  obtain ⟨t, ht⟩ := exists_isFinal_sheavesOfSpace (X := X) ⟨_, isFinal_onePointSpace⟩
  have ht_hyp : t ∈ (hypercompletion (sheavesOfSpace X spaces.{u})).obj (op ⦋0⦌) :=
    (mem_hypercompletion_vertex_iff t).2 (isLocal_of_isFinal ht)
  let t_h : Hyp _⦋0⦌ := ⟨t, ht_hyp⟩
  have ht_h : IsFinal Hyp t_h := isFinal_fullSubcategory_of_isFinal _ ht ht_hyp
  obtain ⟨c_h, hc_base, hc_apex⟩ := exists_counterexampleHyperCone ht ht_hyp
  obtain ⟨R, hR_ι₀, hR_ι₁, hR_base⟩ :=
    exists_homotopy_counterexampleSeq_to_hyperCone hbaseInf ht hc_base hc_apex
  -- Step 3: Prove `IsColimitDiagram c_h` in `Hyp` by testing at every `z : Hyp _⦋0⦌`:
  have hc_apex' : (simplicialRightConePoint.app K ≫ c_h).app (op ⦋0⦌)
      (SSet.stdSimplex.obj₀Equiv.symm 0) = t_h :=
    (rightConeApex_eq_app c_h).symm.trans hc_apex
  refine ⟨c_h, hc_base, ?_, by rw [hc_apex']; exact ht_h⟩
  have h23_geo : simplicialGeometricWeakEquivalences.{u + 1}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]; infer_instance
  refine (isColimitDiagram_iff_representableSectionRestriction c_h).2 fun z ↦ ?_
  let pF_h := fatOvercategoryProjection (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ Hyp)
  let pF := fatOvercategoryProjection (SSet.const z.val : (Δ[0] : SSet.{u + 1}) ⟶ Shv)
  have hpF_h : rightFibrations pF_h := rightFibrations_fatOvercategoryProjection' _
  have hpF : rightFibrations pF := rightFibrations_fatOvercategoryProjection' _
  refine (sectionSpaceRestriction_equivalence_iff_of_sectionEquivalence _
    (pointOvercategoryComparison_sectionEquivalence' z) c_h (simplicialRightConeDiagram.app K)).2 ?_
  let : (sectionSpace pF_h c_h).KanComplex := sectionSpace_kanComplex_of_rightFibration _ hpF_h _
  let : (sectionSpace pF_h (simplicialRightConeDiagram.app K ≫ c_h)).KanComplex :=
    sectionSpace_kanComplex_of_rightFibration _ hpF_h _
  change HasSimplicialHomotopyInverse (sectionSpaceRestriction (simplicialRightConeDiagram.app K) pF_h c_h)
  rw [hasSimplicialHomotopyInverse_iff_geometric]
  have hpb := fatOvercategory_fullSubcategory_isPullback
    (fun x ↦ LocalEquivalences.IsLocal (infinityConnectiveEdges Shv) (SSet.HomotopyCategory.objEquiv x)) z
  suffices hShv : simplicialGeometricWeakEquivalences
      (sectionSpaceRestriction (simplicialRightConeDiagram.app K) pF (c_h ≫ ι)) by
    refine h23_geo.of_postcomp _
      (sectionSpaceIsoOfIsPullback hpb (simplicialRightConeDiagram.app K ≫ c_h)).hom
      (simplicialGeometricWeakEquivalences.of_isIso _) ?_
    rw [sectionSpaceIsoOfIsPullback_restriction hpb c_h (simplicialRightConeDiagram.app K)]
    exact h23_geo.comp_mem _ _ (simplicialGeometricWeakEquivalences.of_isIso _)
      (h23_geo.comp_mem _ _ hShv (simplicialGeometricWeakEquivalences.of_isIso _))
  -- Now prove `sectionSpaceRestriction (K ↪ K▹) pF (SSet.ι₁ ≫ R)` is a geometric weak equivalence!
  have hRightAnodyne {M N : SSet.{u + 1}} (u : M ⟶ N) (hu : rightAnodyneExtensions u)
      (g : N ⟶ Shv) :
      simplicialGeometricWeakEquivalences (sectionSpaceRestriction u pF g) := by
    have hH := (isRightCofinal_of_rightAnodyne hu).hasSimplicialHomotopyInverse_restriction hpF g
    let : (sectionSpace pF g).KanComplex := sectionSpace_kanComplex_of_rightFibration _ hpF _
    let : (sectionSpace pF (u ≫ g)).KanComplex := sectionSpace_kanComplex_of_rightFibration _ hpF _
    exact (hasSimplicialHomotopyInverse_iff_geometric _).1 hH
  -- (a) At the apex `Δ[0] ⊗ Δ[1] ⟶ Shv`, `R` is an `∞`-connective edge `F_∞ ⟶ t`, so `z ∈ Hyp` sees it as an equiv:
  have hApex_ι₀ : simplicialGeometricWeakEquivalences
      (sectionSpaceRestriction SSet.ι₀ pF ((simplicialRightConePoint.app K ▷ Δ[1]) ≫ R)) :=
    geometric_apex_cylinder_of_hypercomplete hbaseInf hcompactInf ht hc_apex hR_ι₀ hR_ι₁ z
  -- (b) Pull back `hApex_ι₀` along `apex ↪ K▹` (right anodyne on both endpoints) to `sectionSpaceRestriction SSet.ι₀ pF R`:
  have hcomm_cyl : ∀ {M : SSet.{u + 1}} (u : M ⟶ simplicialRightCone K)
      (h₀ : u ≫ SSet.ι₀ ≫ R = SSet.ι₀ ≫ (u ▷ Δ[1]) ≫ R)
      (h₁ : u ≫ SSet.ι₁ ≫ R = SSet.ι₁ ≫ (u ▷ Δ[1]) ≫ R),
      (sectionSpaceRestriction (u ▷ Δ[1]) pF R ≫ sectionSpaceRestriction SSet.ι₀ pF ((u ▷ Δ[1]) ≫ R) =
        sectionSpaceRestriction SSet.ι₀ pF R ≫ sectionSpaceRestriction u pF (SSet.ι₀ ≫ R) ≫
          eqToHom (congrArg (sectionSpace pF) h₀)) ∧
      (sectionSpaceRestriction (u ▷ Δ[1]) pF R ≫ sectionSpaceRestriction SSet.ι₁ pF ((u ▷ Δ[1]) ≫ R) =
        sectionSpaceRestriction SSet.ι₁ pF R ≫ sectionSpaceRestriction u pF (SSet.ι₁ ≫ R) ≫
          eqToHom (congrArg (sectionSpace pF) h₁)) := by
    intro M u h₀ h₁
    constructor
    · apply (sectionSpaceHomEquiv pF (SSet.ι₀ ≫ (u ▷ Δ[1]) ≫ R) _).injective
      apply Subtype.ext
      rw [sectionSpaceHomEquiv_comp_restriction, ← Category.id_comp (sectionSpaceRestriction (u ▷ Δ[1]) pF R),
        sectionSpaceHomEquiv_comp_restriction, ← comp_whiskerRight_assoc,
        sectionSpaceHomEquiv_comp_comp_eqToHom _ h₀,
        sectionSpaceHomEquiv_comp_restriction, ← Category.id_comp (sectionSpaceRestriction SSet.ι₀ pF R),
        sectionSpaceHomEquiv_comp_restriction, ← comp_whiskerRight_assoc, SSet.ι₀_comp]
    · apply (sectionSpaceHomEquiv pF (SSet.ι₁ ≫ (u ▷ Δ[1]) ≫ R) _).injective
      apply Subtype.ext
      rw [sectionSpaceHomEquiv_comp_restriction, ← Category.id_comp (sectionSpaceRestriction (u ▷ Δ[1]) pF R),
        sectionSpaceHomEquiv_comp_restriction, ← comp_whiskerRight_assoc,
        sectionSpaceHomEquiv_comp_comp_eqToHom _ h₁,
        sectionSpaceHomEquiv_comp_restriction, ← Category.id_comp (sectionSpaceRestriction SSet.ι₁ pF R),
        sectionSpaceHomEquiv_comp_restriction, ← comp_whiskerRight_assoc, SSet.ι₁_comp]
  have hR_ι₀_geo : simplicialGeometricWeakEquivalences (sectionSpaceRestriction SSet.ι₀ pF R) := by
    let u := simplicialRightConePoint.app K
    have hu₀ : u ≫ SSet.ι₀ ≫ R = SSet.ι₀ ≫ (u ▷ Δ[1]) ≫ R := by
      rw [← Category.assoc, ← SSet.ι₀_comp u, Category.assoc]
    have hu₁ : u ≫ SSet.ι₁ ≫ R = SSet.ι₁ ≫ (u ▷ Δ[1]) ≫ R := by
      rw [← Category.assoc, ← SSet.ι₁_comp u, Category.assoc]
    obtain ⟨hc0, hc1⟩ := hcomm_cyl u hu₀ hu₁
    have hu_cyl : simplicialGeometricWeakEquivalences (sectionSpaceRestriction (u ▷ Δ[1]) pF R) := by
      refine h23_geo.of_postcomp _ (sectionSpaceRestriction SSet.ι₁ pF ((u ▷ Δ[1]) ≫ R))
        (hRightAnodyne SSet.ι₁ (rightAnodyneExtensions_terminalCylinderEndpoint Δ[0]) _) ?_
      rw [hc1]
      exact h23_geo.comp_mem _ _
        (hRightAnodyne SSet.ι₁ (rightAnodyneExtensions_terminalCylinderEndpoint (simplicialRightCone K)) _)
        (h23_geo.comp_mem _ _ (hRightAnodyne u (rightAnodyneExtensions_simplicialJoinInr_point K) _)
          (simplicialGeometricWeakEquivalences.of_isIso _))
    have hcomp0 := h23_geo.comp_mem _ _ hu_cyl hApex_ι₀
    rw [hc0] at hcomp0
    exact h23_geo.of_postcomp _ _
      (h23_geo.comp_mem _ _ (hRightAnodyne u (rightAnodyneExtensions_simplicialJoinInr_point K) _)
        (simplicialGeometricWeakEquivalences.of_isIso _))
      hcomp0
  -- (c) On the base `K ⊗ Δ[1]`, `R` is constant in `Δ[1]`, so `SSet.ι₀` is a geometric weak equivalence:
  have hBase_ι₀ : simplicialGeometricWeakEquivalences
      (sectionSpaceRestriction SSet.ι₀ pF ((simplicialRightConeDiagram.app K ▷ Δ[1]) ≫ R)) := by
    rw [hR_base]
    have hfst : simplicialGeometricWeakEquivalences
        (sectionSpaceRestriction (fst K Δ[1]) pF counterexampleSeq.{u}) := by
      have hsec : sectionSpaceRestriction (fst K Δ[1]) pF counterexampleSeq.{u} ≫
          sectionSpaceRestriction SSet.ι₁ pF (fst K Δ[1] ≫ counterexampleSeq.{u}) =
          eqToHom (congrArg (sectionSpace pF) (by rw [← Category.assoc, SSet.ι₁_fst, Category.id_comp])) := by
        apply (sectionSpaceHomEquiv pF (SSet.ι₁ ≫ fst K Δ[1] ≫ counterexampleSeq.{u}) _).injective
        apply Subtype.ext
        rw [sectionSpaceHomEquiv_comp_restriction,
          ← Category.id_comp (sectionSpaceRestriction (fst K Δ[1]) pF counterexampleSeq.{u}),
          sectionSpaceHomEquiv_comp_restriction, ← comp_whiskerRight_assoc,
          ← Category.id_comp (eqToHom _),
          sectionSpaceHomEquiv_comp_eqToHom _ (by rw [← Category.assoc, SSet.ι₁_fst, Category.id_comp])]
        simp [SSet.ι₁_fst]
      refine h23_geo.of_postcomp _
        (sectionSpaceRestriction SSet.ι₁ pF (fst K Δ[1] ≫ counterexampleSeq.{u}))
        (hRightAnodyne SSet.ι₁ (rightAnodyneExtensions_terminalCylinderEndpoint K) _) ?_
      rw [hsec]
      exact simplicialGeometricWeakEquivalences.of_isIso _
    have hsec0 : sectionSpaceRestriction (fst K Δ[1]) pF counterexampleSeq.{u} ≫
        sectionSpaceRestriction SSet.ι₀ pF (fst K Δ[1] ≫ counterexampleSeq.{u}) =
        eqToHom (congrArg (sectionSpace pF) (by rw [← Category.assoc, SSet.ι₀_fst, Category.id_comp])) := by
      apply (sectionSpaceHomEquiv pF (SSet.ι₀ ≫ fst K Δ[1] ≫ counterexampleSeq.{u}) _).injective
      apply Subtype.ext
      rw [sectionSpaceHomEquiv_comp_restriction,
        ← Category.id_comp (sectionSpaceRestriction (fst K Δ[1]) pF counterexampleSeq.{u}),
        sectionSpaceHomEquiv_comp_restriction, ← comp_whiskerRight_assoc,
        ← Category.id_comp (eqToHom _),
        sectionSpaceHomEquiv_comp_eqToHom _ (by rw [← Category.assoc, SSet.ι₀_fst, Category.id_comp])]
      simp [SSet.ι₀_fst]
    refine h23_geo.of_precomp (sectionSpaceRestriction (fst K Δ[1]) pF counterexampleSeq.{u}) _ hfst ?_
    rw [hsec0]
    exact simplicialGeometricWeakEquivalences.of_isIso _
  -- (d) Combine (b), (c), and `IsColimitDiagram q_∞` to deduce the result on `SSet.ι₁ ≫ R = c_h ≫ ι`:
  let u := simplicialRightConeDiagram.app K
  have hu₀ : u ≫ SSet.ι₀ ≫ R = SSet.ι₀ ≫ (u ▷ Δ[1]) ≫ R := by
    rw [← Category.assoc, ← SSet.ι₀_comp u, Category.assoc]
  have hu₁ : u ≫ SSet.ι₁ ≫ R = SSet.ι₁ ≫ (u ▷ Δ[1]) ≫ R := by
    rw [← Category.assoc, ← SSet.ι₁_comp u, Category.assoc]
  obtain ⟨hc0, hc1⟩ := hcomm_cyl u hu₀ hu₁
  have hColim_qInf : simplicialGeometricWeakEquivalences (sectionSpaceRestriction u pF (SSet.ι₀ ≫ R)) := by
    rw [hR_ι₀]
    have hO : HasSimplicialHomotopyInverse
        (sectionSpaceRestriction u (simplicialOvercategoryProjection (SSet.const z.val : (Δ[0] : SSet.{u + 1}) ⟶ Shv)) qInf) :=
      (isColimitDiagram_iff_representableSectionRestriction qInf).1 hcolimInf z.val
    have hF := (sectionSpaceRestriction_equivalence_iff_of_sectionEquivalence _
      (pointOvercategoryComparison_sectionEquivalence' z.val) qInf u).1 hO
    let : (sectionSpace pF qInf).KanComplex := sectionSpace_kanComplex_of_rightFibration _ hpF _
    let : (sectionSpace pF (u ≫ qInf)).KanComplex := sectionSpace_kanComplex_of_rightFibration _ hpF _
    exact (hasSimplicialHomotopyInverse_iff_geometric _).1 hF
  have hu_cyl : simplicialGeometricWeakEquivalences (sectionSpaceRestriction (u ▷ Δ[1]) pF R) := by
    refine h23_geo.of_postcomp _ (sectionSpaceRestriction SSet.ι₀ pF ((u ▷ Δ[1]) ≫ R)) hBase_ι₀ ?_
    rw [hc0]
    exact h23_geo.comp_mem _ _ hR_ι₀_geo
      (h23_geo.comp_mem _ _ hColim_qInf (simplicialGeometricWeakEquivalences.of_isIso _))
  have hfinal_comp := h23_geo.comp_mem _ _ hu_cyl
    (hRightAnodyne SSet.ι₁ (rightAnodyneExtensions_terminalCylinderEndpoint K) _)
  rw [hc1] at hfinal_comp
  have h1_with_iso := h23_geo.of_precomp
    (sectionSpaceRestriction SSet.ι₁ pF R) _
    (hRightAnodyne SSet.ι₁ (rightAnodyneExtensions_terminalCylinderEndpoint (simplicialRightCone K)) _)
    hfinal_comp
  have h1_geo := h23_geo.of_postcomp _
    (eqToHom (congrArg (sectionSpace pF) hu₁))
    (simplicialGeometricWeakEquivalences.of_isIso _)
    h1_with_iso
  rwa [hR_ι₁] at h1_geo

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Counterexample 6.5.4.5 (failure of continuity of global sections on the hypercompletion).**
The global sections functor `Γ : Shv(ULift CoherentSpaceU)^ ⟶ 𝒮` on hypercomplete sheaves does
NOT preserve small filtered colimits. -/
theorem not_isSmallKappaContinuous_hypercompletion_sheafGlobalSections :
    ¬ IsSmallKappaContinuous.{u + 1, v, u}
      (hypercompletionInclusion (sheavesOfSpace (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u}) ≫
        sheafGlobalSections (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u})
      Cardinal.aleph0 := by
  intro hCont
  let X := ULift.{u + 1} CoherentSpaceU.{u}
  let Shv := (sheavesOfSpace X spaces.{u} : SSet.{u + 1})
  let Hyp := (hypercompletion (sheavesOfSpace X spaces.{u}) : SSet.{u + 1})
  let : Hyp.Quasicategory := HigherToposTheory.fullSubcategory_quasicategory _
  let ι := hypercompletionInclusion (sheavesOfSpace X spaces.{u})
  let Γ := sheafGlobalSections X spaces.{u}
  let K := nerve (ULift.{u + 1} ℕ)
  obtain ⟨c_h, hc_base, hc_colim, hc_final⟩ :=
    exists_colimitDiagram_counterexampleHyperSeq_isFinal.{u}
  let : FunctorToTypes.Small.{u} K := small_nerve_uliftNat
  have hΓ_colim : IsColimitDiagram (c_h ≫ ι ≫ Γ) :=
    hCont.preserves_colimit (isKappaFiltered_nerve_uliftNat.{u, v}) c_h hc_colim
  -- Build a cocone over the same base `counterexampleSeq ≫ Γ` with apex the empty space `e₀`:
  let U' : (Opens CoherentSpaceU.{u})ᵒᵖ := Opposite.op ((Homeomorph.ulift.{u + 1, u}).opensCongr ⊤)
  have hU' : U' = Opposite.op (⊤ : Opens CoherentSpaceU.{u}) := by
    apply Opposite.unop_injective
    ext x; simp [U']
  let D := stageSeqAt.{u} U'
  let E₀ : SSet.{u} := (SimplicialObject.const (Type u)).obj PEmpty
  let hE₀ : E₀.KanComplex := kanComplex_const PEmpty
  let cEmpty : Cocone D :=
    { pt := E₀
      ι :=
        { app := fun n ↦
            { app := fun d ↦ TypeCat.ofHom fun x ↦ by
                have hEmpty : IsEmpty ((D.obj n) _⦋0⦌) := by
                  change IsEmpty (((stageStrictPresheaf.{u} n.down).obj U') _⦋0⦌)
                  rw [hU']
                  exact isEmpty_stageStrictPresheaf_top n.down
                exact (hEmpty.false ((D.obj n).map (SimplexCategory.const ⦋0⦌ d.unop 0).op x)).elim
              naturality := fun d₁ d₂ _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
                have hEmpty : IsEmpty ((D.obj n) _⦋0⦌) := by
                  change IsEmpty (((stageStrictPresheaf.{u} n.down).obj U') _⦋0⦌)
                  rw [hU']
                  exact isEmpty_stageStrictPresheaf_top n.down
                exact (hEmpty.false ((D.obj n).map (SimplexCategory.const ⦋0⦌ d₁.unop 0).op x)).elim }
          naturality := fun n₁ n₂ _ ↦ by
            apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
            have hEmpty : IsEmpty ((D.obj n₁) _⦋0⦌) := by
              change IsEmpty (((stageStrictPresheaf.{u} n₁.down).obj U') _⦋0⦌)
              rw [hU']
              exact isEmpty_stageStrictPresheaf_top n₁.down
            exact (hEmpty.false ((D.obj n₁).map (SimplexCategory.const ⦋0⦌ d.unop 0).op x)).elim } }
  let qEmpty : simplicialRightCone K ⟶ spaces.{u} :=
    simplicialRightConeFunctor.map uliftNatNerveIso.{u}.hom ≫
      strictKanCoconeNerve cEmpty (fun n ↦ kanComplex_stageStrictPresheaf n.down U') hE₀
  have hbase_eq : simplicialRightConeDiagram.app K ≫ (c_h ≫ ι ≫ Γ) =
      simplicialRightConeDiagram.app K ≫ qEmpty := by
    dsimp only [qEmpty, Γ]
    rw [← Category.assoc, ← Category.assoc, hc_base, counterexampleHyperSeq_comp_inclusion,
      sheafGlobalSections, counterexampleSeq_eval ⊤,
      ← Category.assoc (simplicialRightConeDiagram.app K)]
    have hnat : simplicialRightConeDiagram.app K ≫
        simplicialRightConeFunctor.map uliftNatNerveIso.{u}.hom =
        uliftNatNerveIso.{u}.hom ≫
          simplicialRightConeDiagram.app ((SSet.uliftFunctor.{u + 1, u}).obj (nerve (ULift.{u} ℕ))) :=
      simplicialJoinInl_naturality uliftNatNerveIso.{u}.hom (𝟙 Δ[0])
    rw [hnat, Category.assoc, strictKanCoconeNerve_base]
  -- Since `c_h ≫ ι ≫ Γ` is colimiting, there is a morphism from its apex to `rightConeApex qEmpty = E₀`:
  let p := simplicialRightConeDiagram.app K ≫ (c_h ≫ ι ≫ Γ)
  let : (simplicialUndercategory p).Quasicategory := quasicategory_simplicialUndercategory p
  let v1 : (simplicialUndercategory p) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv p).symm ⟨c_h ≫ ι ≫ Γ, rfl⟩
  let v2 : (simplicialUndercategory p) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv p).symm ⟨qEmpty, hbase_eq.symm⟩
  have hv1 : SimplicialMap.IsHInitial v1 := by
    rw [← isInfinityColimit_iff_isHInitial, isInfinityColimit_iff_isColimitDiagram]
    simpa only [v1, Equiv.apply_symm_apply] using hΓ_colim
  obtain ⟨i1⟩ := hv1.isInitial_homotopyCategory
  obtain ⟨α, _⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
    (i1.to (HomotopyCategory.mk v2))
  let π := simplicialUndercategoryProjection p
  let eMap := α.map π
  have hπ1 : π.app (op ⦋0⦌) v1 = sheafValue (rightConeApex c_h).val ⊤ := by
    have h1 : π.app (op ⦋0⦌) v1 = rightConeApex (c_h ≫ ι ≫ Γ) := by
      rw [← Equiv.apply_symm_apply SSet.yonedaEquiv v1, ← SSet.yonedaEquiv_comp,
        simplicialUndercategoryProjection_homEquiv]
      change SSet.yonedaEquiv (simplicialRightConePoint.app K ≫
        (simplicialUndercategoryVertexEquiv p v1).val) = _
      rw [(simplicialUndercategoryVertexEquiv p).apply_symm_apply]
    have h2 : rightConeApex (c_h ≫ ι ≫ Γ) = Γ.app (op ⦋0⦌) (ι.app (op ⦋0⦌) (rightConeApex c_h)) := by
      change SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c_h ≫ ι ≫ Γ) = _
      rw [← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
    exact h1.trans (h2.trans (sheafGlobalSections_app_vertex (rightConeApex c_h).val))
  have hπ2 : π.app (op ⦋0⦌) v2 = spaces.ofKan ⟨E₀, hE₀⟩ := by
    have h2 : π.app (op ⦋0⦌) v2 = rightConeApex qEmpty := by
      rw [← Equiv.apply_symm_apply SSet.yonedaEquiv v2, ← SSet.yonedaEquiv_comp,
        simplicialUndercategoryProjection_homEquiv]
      change SSet.yonedaEquiv (simplicialRightConePoint.app K ≫
        (simplicialUndercategoryVertexEquiv p v2).val) = _
      rw [(simplicialUndercategoryVertexEquiv p).apply_symm_apply]
    obtain ⟨hA_empty, _⟩ := strictKanCoconeNerve_apex_and_leg cEmpty
      (fun n ↦ kanComplex_stageStrictPresheaf n.down U') hE₀
    have hpt : simplicialRightConePoint.app K ≫ simplicialRightConeFunctor.map uliftNatNerveIso.{u}.hom =
        simplicialRightConePoint.app ((SSet.uliftFunctor.{u + 1, u}).obj (nerve (ULift.{u} ℕ))) := by
      change simplicialJoinInr _ _ ≫ simplicialJoinBifunctor.map (uliftNatNerveIso.{u}.hom ×ₘ 𝟙 Δ[0]) = _
      rw [simplicialJoinInr_naturality, Category.id_comp]; rfl
    refine h2.trans ?_
    change SSet.yonedaEquiv (simplicialRightConePoint.app K ≫
      simplicialRightConeFunctor.map uliftNatNerveIso.{u}.hom ≫ strictKanCoconeNerve cEmpty _ hE₀) = _
    rw [← Category.assoc, hpt]
    exact hA_empty
  -- On the other hand, `(rightConeApex c_h).val` has nonempty global sections because there is a
  -- morphism from any final sheaf `t₀` (in `Hyp`) to `rightConeApex c_h`:
  obtain ⟨t₀, ht₀⟩ := exists_isFinal_sheavesOfSpace (X := X) ⟨_, isFinal_onePointSpace⟩
  let t₀_h : Hyp _⦋0⦌ :=
    ⟨t₀, (mem_hypercompletion_vertex_iff t₀).2 (isLocal_of_isFinal ht₀)⟩
  have hc_final' : IsFinal Hyp (rightConeApex c_h) := by
    rw [rightConeApex_eq_app c_h]; exact hc_final
  obtain ⟨hcTerm⟩ := ((SimplicialMap.isHFinal_iff_isFinal (rightConeApex c_h)).2 hc_final').isTerminal_homotopyCategory
  obtain ⟨eFin, _⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
    (hcTerm.from (HomotopyCategory.mk t₀_h))
  have ht₀Top : IsFinal spaces.{u} (sheafValue t₀ ⊤) := by
    have h := (isFinal_sheavesOfSpace_iff ⟨_, isFinal_onePointSpace⟩ t₀).1 ht₀ ⊤
    rwa [sheafEvaluation_app_vertex] at h
  obtain ⟨ht₀Term⟩ := ((SimplicialMap.isHFinal_iff_isFinal (sheafValue t₀ ⊤)).2 ht₀Top).isTerminal_homotopyCategory
  obtain ⟨ePt, _⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
    (ht₀Term.from (HomotopyCategory.mk (spaces.ofKan onePointSpace.{u})))
  let y₀ : (sheafSections t₀ ⊤) _⦋0⦌ :=
    (spacesHom ePt).hom.app (op ⦋0⦌) PUnit.unit
  have hEq1 : (spaces.vertexEquiv (sheafValue t₀ ⊤)).obj =
      (spaces.vertexEquiv ((ι ≫ Γ).app (op ⦋0⦌) t₀_h)).obj :=
    congrArg (fun v ↦ (spaces.vertexEquiv v).obj) (sheafGlobalSections_app_vertex t₀).symm
  let y₁ : (spaces.vertexEquiv ((ι ≫ Γ).app (op ⦋0⦌) (rightConeApex c_h))).obj _⦋0⦌ :=
    (spacesHom (eFin.map (ι ≫ Γ))).hom.app (op ⦋0⦌) ((eqToHom hEq1).app (op ⦋0⦌) y₀)
  let eMap' : Edge (sheafValue (rightConeApex c_h).val ⊤) (spaces.ofKan ⟨E₀, hE₀⟩) :=
    Edge.mk eMap.edge (eMap.src_eq.trans hπ1) (eMap.tgt_eq.trans hπ2)
  have hEq2 : (spaces.vertexEquiv ((ι ≫ Γ).app (op ⦋0⦌) (rightConeApex c_h))).obj =
      (spaces.vertexEquiv (sheafValue (rightConeApex c_h).val ⊤)).obj :=
    congrArg (fun v ↦ (spaces.vertexEquiv v).obj) (sheafGlobalSections_app_vertex _)
  have hEmpty : PEmpty :=
    ((spacesHom eMap').hom.app (op ⦋0⦌)) ((eqToHom hEq2).app (op ⦋0⦌) y₁)
  exact hEmpty.elim

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Counterexample 6.5.4.5 (non-compactness of the final object).** No final object of the
hypercompletion `Shv(ULift CoherentSpaceU)^` is a compact object. -/
theorem not_isCompactObject_isFinal_hypercompletion_sheavesOfSpace
    {t : (hypercompletion (sheavesOfSpace (ULift.{u + 1} CoherentSpaceU.{u}) spaces.{u}) :
      SSet.{u + 1}) _⦋0⦌} (ht : IsFinal _ t) :
    ¬ IsCompactObject.{u + 1, u} t := by
  intro hComp
  let X := ULift.{u + 1} CoherentSpaceU.{u}
  let Hyp := (hypercompletion (sheavesOfSpace X spaces.{u}) : SSet.{u + 1})
  let : Hyp.Quasicategory := HigherToposTheory.fullSubcategory_quasicategory _
  let ι := hypercompletionInclusion (sheavesOfSpace X spaces.{u})
  let Γ := sheafGlobalSections X spaces.{u}
  let K := nerve (ULift.{u + 1} ℕ)
  obtain ⟨c_h, hc_base, hc_colim, hc_final⟩ :=
    exists_colimitDiagram_counterexampleHyperSeq_isFinal.{u}
  let : FunctorToTypes.Small.{u} K := small_nerve_uliftNat
  have hGeo : simplicialGeometricWeakEquivalences (pullback.fst
      (pullback.snd (simplicialUndercategoryProjection
        (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ Hyp)) c_h)
      (simplicialRightConeDiagram.app K)) :=
    ((isKappaCompactObject_iff_geometric.{u + 1, 0, u} t).1
      ((isCompactObject_iff_isKappaCompactObject.{u + 1, 0, u} t).1 hComp)).2
      (isKappaFiltered_nerve_uliftNat.{u, 0}) c_h hc_colim
  have hBij : Function.Bijective (mapπ₀ (pullback.fst
      (pullback.snd (simplicialUndercategoryProjection
        (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ Hyp)) c_h)
      (simplicialRightConeDiagram.app K))) :=
    (isIso_iff_bijective _).1 (simplicialGeometricWeakEquivalences_invertedBy_components _ hGeo)
  -- Step 1: Construct a 0-simplex in the codomain `pullback (simplicialUndercategoryProjection (const t)) c_h`:
  have hc_final' : IsFinal Hyp (rightConeApex c_h) := by
    rw [rightConeApex_eq_app c_h]; exact hc_final
  obtain ⟨hcTerm⟩ := ((SimplicialMap.isHFinal_iff_isFinal (rightConeApex c_h)).2 hc_final').isTerminal_homotopyCategory
  obtain ⟨eToApex, _⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
    (hcTerm.from (HomotopyCategory.mk t))
  let uVertex : (simplicialUndercategory (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ Hyp)) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv (SSet.const t)).symm
      ⟨(simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm eToApex.edge, by
        rw [← Category.assoc, simplicialJoinStdIso_inl]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const]
        have hδ1 : stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) = stdSimplex.δ (1 : Fin 2) := by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_map, show stdSimplex.δ (1 : Fin 2) = stdSimplex.map (SimplexCategory.δ 1) from rfl,
            SSet.yonedaEquiv_map]
          apply SSet.stdSimplex.ext; intro i; fin_cases i
          change (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌).toOrderHom 0 = (SimplexCategory.δ (1 : Fin 2)).toOrderHom 0
          rw [AugmentedSimplexCategory.inl'_eval]; rfl
        rw [hδ1, ← yonedaEquiv_δ, Equiv.apply_symm_apply]
        exact eToApex.src_eq⟩
  have huProj : (simplicialUndercategoryProjection (SSet.const t)).app (op ⦋0⦌) uVertex =
      rightConeApex c_h := by
    rw [← Equiv.apply_symm_apply SSet.yonedaEquiv uVertex, ← SSet.yonedaEquiv_comp,
      simplicialUndercategoryProjection_homEquiv]
    change SSet.yonedaEquiv (simplicialJoinInr Δ[0] Δ[0] ≫
      (simplicialUndercategoryVertexEquiv (SSet.const t) uVertex).val) = _
    rw [(simplicialUndercategoryVertexEquiv _).apply_symm_apply, ← Category.assoc,
      simplicialJoinStdIso_inr]
    have hδ0 : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) = stdSimplex.δ (0 : Fin 2) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_map, show stdSimplex.δ (0 : Fin 2) = stdSimplex.map (SimplexCategory.δ 0) from rfl,
        SSet.yonedaEquiv_map]
      apply SSet.stdSimplex.ext; intro i; fin_cases i
      change (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌).toOrderHom 0 = (SimplexCategory.δ (0 : Fin 2)).toOrderHom 0
      rw [AugmentedSimplexCategory.inr'_eval]; rfl
    rw [hδ0, ← yonedaEquiv_δ, Equiv.apply_symm_apply]
    exact eToApex.tgt_eq
  let apexPt : (simplicialRightCone K) _⦋0⦌ :=
    (simplicialRightConePoint.app K).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)
  let yCod : (pullback (simplicialUndercategoryProjection (SSet.const t)) c_h) _⦋0⦌ :=
    SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm uVertex) (SSet.yonedaEquiv.symm apexPt) (by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      refine huProj.trans ?_
      exact rightConeApex_eq_app c_h))
  -- Step 2: By surjectivity on `π₀`, extract a 0-simplex of the domain (over some vertex `⟨n⟩` of `K`):
  obtain ⟨cDom, -⟩ := hBij.2 (π₀.mk yCod)
  obtain ⟨xDom, rfl⟩ := π₀.mk_surjective cDom
  let kVert : K _⦋0⦌ :=
    (pullback.snd (pullback.snd (simplicialUndercategoryProjection (SSet.const t)) c_h)
      (simplicialRightConeDiagram.app K)).app (op ⦋0⦌) xDom
  obtain ⟨⟨n⟩, hkVert⟩ := nerveVertex_surjective kVert
  let uVertN : (simplicialUndercategory (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ Hyp)) _⦋0⦌ :=
    (pullback.fst (pullback.snd (simplicialUndercategoryProjection (SSet.const t)) c_h)
        (simplicialRightConeDiagram.app K) ≫
      pullback.fst (simplicialUndercategoryProjection (SSet.const t)) c_h).app (op ⦋0⦌) xDom
  have huVertN_proj : (simplicialUndercategoryProjection (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ Hyp)).app (op ⦋0⦌) uVertN =
      (counterexampleHyperSeq.{u}).app (op ⦋0⦌) (nerveVertex ⟨n⟩) := by
    let pT : (Δ[0] : SSet.{u + 1}) ⟶ Hyp := SSet.const t
    have hcond1 :
        (pullback.fst (pullback.snd (simplicialUndercategoryProjection pT) c_h)
          (simplicialRightConeDiagram.app K) ≫
          pullback.fst (simplicialUndercategoryProjection pT) c_h ≫
          simplicialUndercategoryProjection pT) =
        (pullback.snd (pullback.snd (simplicialUndercategoryProjection pT) c_h)
          (simplicialRightConeDiagram.app K) ≫
          simplicialRightConeDiagram.app K ≫ c_h) := by
      rw [pullback.condition, ← Category.assoc, pullback.condition, Category.assoc]
    have hpt := ConcreteCategory.congr_hom (congr_app hcond1 (op ⦋0⦌)) xDom
    rw [hc_base] at hpt
    exact hpt.trans (congrArg (counterexampleHyperSeq.{u}.app (op ⦋0⦌)) hkVert.symm)
  -- Extract an edge `t ⟶ stageSheaf n` in `Hyp`:
  let mN : simplicialJoin (Δ[0] : SSet.{u + 1}) Δ[0] ⟶ Hyp :=
    (simplicialUndercategoryVertexEquiv (SSet.const t) uVertN).val
  let eTN : Edge t (counterexampleHyperSeq.{u}.app (op ⦋0⦌) (nerveVertex ⟨n⟩)) :=
    Edge.mk (SSet.yonedaEquiv (joinZeroZeroEdge ≫ mN))
      (by
        rw [yonedaEquiv_δ, ← Category.assoc, joinZeroZeroEdge_δ1]
        have hL := (simplicialUndercategoryVertexEquiv (SSet.const t) uVertN).property
        change SSet.yonedaEquiv (simplicialJoinInl Δ[0] Δ[0] ≫ mN) = t
        rw [hL, SSet.yonedaEquiv_const])
      (by
        rw [yonedaEquiv_δ, ← Category.assoc, joinZeroZeroEdge_δ0]
        change SSet.yonedaEquiv (simplicialJoinInr Δ[0] Δ[0] ≫ mN) = _
        have hproj := simplicialUndercategoryProjection_homEquiv (SSet.const t)
          (SSet.yonedaEquiv.symm uVertN)
        have hval : (simplicialUndercategoryHomEquiv (SSet.const t) Δ[0]
            (SSet.yonedaEquiv.symm uVertN)).val = mN := rfl
        rw [← hval, ← hproj, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        exact huVertN_proj)
  -- Push along `t₀_h ⟶ t ⟶ stageSheaf n` and evaluate global sections to contradict `isEmpty_stageStrictPresheaf_top`:
  obtain ⟨t₀, ht₀⟩ := exists_isFinal_sheavesOfSpace (X := X) ⟨_, isFinal_onePointSpace⟩
  let t₀_h : Hyp _⦋0⦌ := ⟨t₀, (mem_hypercompletion_vertex_iff t₀).2 (isLocal_of_isFinal ht₀)⟩
  obtain ⟨htTerm⟩ := ((SimplicialMap.isHFinal_iff_isFinal t).2 ht).isTerminal_homotopyCategory
  obtain ⟨eT0, _⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
    (htTerm.from (HomotopyCategory.mk t₀_h))
  have ht₀Top : IsFinal spaces.{u} (sheafValue t₀ ⊤) := by
    have h := (isFinal_sheavesOfSpace_iff ⟨_, isFinal_onePointSpace⟩ t₀).1 ht₀ ⊤
    rwa [sheafEvaluation_app_vertex] at h
  obtain ⟨ht₀Term⟩ := ((SimplicialMap.isHFinal_iff_isFinal (sheafValue t₀ ⊤)).2 ht₀Top).isTerminal_homotopyCategory
  obtain ⟨ePt, _⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
    (ht₀Term.from (HomotopyCategory.mk (spaces.ofKan onePointSpace.{u})))
  let y₀ : (sheafSections t₀ ⊤) _⦋0⦌ :=
    (spacesHom ePt).hom.app (op ⦋0⦌) PUnit.unit
  have hStageN : (ι ≫ Γ).app (op ⦋0⦌) (counterexampleHyperSeq.{u}.app (op ⦋0⦌) (nerveVertex ⟨n⟩)) =
      spaces.ofKan ⟨(stageStrictPresheaf.{u} n).obj (op ⊤), kanComplex_stageStrictPresheaf n (op ⊤)⟩ := by
    have h1 : ι.app (op ⦋0⦌) (counterexampleHyperSeq.{u}.app (op ⦋0⦌) (nerveVertex ⟨n⟩)) =
        stageSheaf.{u} n := by
      change (counterexampleHyperSeq.{u} ≫ ι).app (op ⦋0⦌) (nerveVertex ⟨n⟩) = _
      rw [counterexampleHyperSeq_comp_inclusion, counterexampleSeq_vertex n]
    have h2 : (ι ≫ Γ).app (op ⦋0⦌) (counterexampleHyperSeq.{u}.app (op ⦋0⦌) (nerveVertex ⟨n⟩)) =
        Γ.app (op ⦋0⦌) (stageSheaf.{u} n) := by
      rw [NatTrans.comp_app, CategoryTheory.types_comp_apply, h1]
    rw [h2, sheafGlobalSections_app_vertex]
    dsimp only [sheafValue, stageSheaf]
    rw [sheafDiagram_sheafOfDiagram, strictPresheafDiagram_vertex]
    have htop : (Homeomorph.ulift.{u + 1, u} (X := CoherentSpaceU.{u})).opensCongr ⊤ = ⊤ := by
      ext x; simp
    rw [htop]
    rfl
  have hEqT0 : (spaces.vertexEquiv (sheafValue t₀ ⊤)).obj =
      (spaces.vertexEquiv ((ι ≫ Γ).app (op ⦋0⦌) t₀_h)).obj :=
    congrArg (fun v ↦ (spaces.vertexEquiv v).obj) (sheafGlobalSections_app_vertex t₀).symm
  let y₁ := (spacesHom (eT0.map (ι ≫ Γ))).hom.app (op ⦋0⦌) ((eqToHom hEqT0).app (op ⦋0⦌) y₀)
  let y₂ := (spacesHom (eTN.map (ι ≫ Γ))).hom.app (op ⦋0⦌) y₁
  let yFinal : ((stageStrictPresheaf.{u} n).obj (op ⊤)) _⦋0⦌ :=
    (eqToHom (congrArg (fun v ↦ (spaces.vertexEquiv v).obj) hStageN)).app (op ⦋0⦌) y₂
  exact (isEmpty_stageStrictPresheaf_top n).false yFinal

end CounterexampleMain

end

end HigherToposTheory.HypercompleteCoherentCounterexample
