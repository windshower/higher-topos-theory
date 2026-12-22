module

public import HigherToposTheory.Chapter7.CoveringDimension
public import HigherToposTheory.Chapter7.CoveringNerveSheafCriterion
public import HigherToposTheory.Chapter7.ParacompactOpenBasis

import HigherToposTheory.Chapter1.GeometricKanLifting
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import Mathlib.Data.Finset.Sort

/-!
# Homotopy Dimension of Paracompact Spaces of Finite Covering Dimension (HTT Theorem 7.2.3.6)

Strict simplicial-presheaf formalization of the core combinatorial/homotopy-theoretic engine of
**HTT Theorem 7.2.3.6** (April 9, 2017,
[PDF pp. 757–758](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=757),
printed pp. 739–740):

If `X` is a paracompact Hausdorff (or more generally, paracompact normal) topological space of
covering dimension `≤ n` (`HasCoveringDimLE X n`), then every projectively fibrant strict
simplicial presheaf `F : Bᵒᵖ ⥤ SSet.{u}` with sieve descent (`IsSimplicialPresheafSheaf`) and
local `n`-connectivity (`IsLocallyConnective`) on `Opens X`, on the Hausdorff open `Fσ` topological
basis `ParacompactOpenBasis X` of HTT Proposition `7.1.1.1`, or on any finite-intersection-closed
family of opens satisfying the weaker refinement record `IsRefinableOpenBasis` admits a global
section `Nonempty ((F.obj (op ⊤)) _⦋0⦌)`.

(Note on scope: bridging from an arbitrary intrinsically `n`-connective object of the ∞-topos
`Shv(X)` to a projectively fibrant strict simplicial presheaf satisfying sieve descent and
`IsLocallyConnective` is a separate comparison step. It is carried out in
`HigherToposTheory.Chapter7.HomotopyDimensionParacompact`, where HTT Theorem `7.2.3.6` is stated
for `Shv(X)` and deduced from the results of this file.
Note also on basis separation: `IsRefinableOpenBasis` records only
closure under `⊥, ⊤, ⊓` and same-index open-cover refinement — which holds for
`ParacompactOpenBasis X` on any paracompact normal space, even non-`T₁` spaces such as the
two-point Sierpiński space where `paracompactOpenBasis = {∅, X}` is NOT a topological basis; when
`[T2Space X] [ParacompactSpace X]`, `ParacompactOpenBasis X` is a genuine topological basis of `X`
by `isTopologicalBasis_paracompactOpenBasis`, recorded explicitly in
`homotopyDim_le_of_hasCoveringDimLE_paracompactHausdorff`.)

## Contents

1. **Open bases and same-index `Fσ` refinements**:
   - `ParacompactOpenBasis X`: the subtype of `Opens X` belonging to `paracompactOpenBasis X`,
     equipped with its `SemilatticeInf` and `BoundedOrder` structure.
   - `exists_paracompactOpenBasis_refinement`: in any paracompact normal space, every open covering
     `{U a}` of `X` has a same-index open `Fσ` refinement `{W a}` (`W a ⊆ U a`), preserving cover
     order `≤ n + 1` and intersection containments.
   - `openCoverCoverage`: the canonical open-covering sieve predicate on any open basis `B`.
2. **Local `n`-connectivity (`IsLocallyConnective`)**:
   - Boundary-filling characterization of local `n`-connectivity of a simplicial presheaf `F` on an
     open basis `B` (used verbatim in HTT Theorem `7.2.3.6` and Corollary `7.2.3.7`).
3. **Covering nerve skeleta (`coveringNerveSkeleton`)**:
   - `coveringNerveSkeleton s m : Bᵒᵖ ⥤ SSet.{u}`: the subpresheaf of `coveringNervePresheaf s`
     consisting of simplices with at most `m` distinct vertices (`m = 0` is the empty
     `(-1)`-skeleton, `m = k + 1` is the `k`-skeleton `N_U^{(k)}`).
   - Functoriality along monotone refinement maps `p : U →o U'` with `s u ≤ s' (p u)`.
   - Combinatorial skeleton extension `extendCoveringNerveSkeleton` from boundary fillers on
     `(m + 1)`-fold intersections.
   - Agreement with `coveringNervePresheaf s` on every nonempty open when `HasCoverOrderLE s n`.
4. **Empty-open contractibility & Theorem 7.2.3.6**:
   - `rlp_monomorphisms_terminalFrom_bot`: for any projectively fibrant simplicial sheaf `F`,
     `F(⊥)` is a weakly contractible Kan complex, so `terminal.from (F.obj (op ⊥))` lifts against
     every monomorphism.
   - `exists_coveringNerve_hom`: a map from the nerve of a cover to a locally `n`-connective
     presheaf, which is the part of the proof before descent.
   - `homotopyDim_le_of_hasCoveringDimLE`: general form on any finite-intersection-closed open
     basis `B` admitting same-index refinements.
   - `homotopyDim_le_of_hasCoveringDimLE_paracompactOpenBasis` and
     `homotopyDim_le_of_hasCoveringDimLE_opens`: direct specializations to the open `Fσ` basis
     `ParacompactOpenBasis X` and to `Opens X`.
-/

public section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MorphismProperty Opposite SSet
open TopologicalSpace Topology
open scoped Simplicial SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Open bases and same-index `Fσ` refinements -/

/-- The open `Fσ` basis of HTT Proposition `7.1.1.1` as a bundled type of opens of `X`, equipped
with its `SemilatticeInf` and `BoundedOrder` structure inherited from `Opens X`. -/
structure ParacompactOpenBasis (X : Type u) [TopologicalSpace X] where
  /-- The underlying open subset of `X`. -/
  toOpen : Opens X
  /-- Membership in the open `Fσ` basis `paracompactOpenBasis X`. -/
  mem_basis : (toOpen : Set X) ∈ paracompactOpenBasis X

namespace ParacompactOpenBasis

variable {X : Type u} [TopologicalSpace X]

@[ext]
theorem ext {U V : ParacompactOpenBasis X} (h : U.toOpen = V.toOpen) : U = V := by
  cases U; cases V; congr

instance : SemilatticeInf (ParacompactOpenBasis X) where
  le U V := U.toOpen ≤ V.toOpen
  lt U V := U.toOpen < V.toOpen
  le_refl _ := le_refl _
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h₁ h₂ := ext (le_antisymm h₁ h₂)
  inf U V := ⟨U.toOpen ⊓ V.toOpen, inter_mem_paracompactOpenBasis U.mem_basis V.mem_basis⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf

instance : BoundedOrder (ParacompactOpenBasis X) where
  top := ⟨⊤, univ_mem_paracompactOpenBasis⟩
  bot := ⟨⊥, empty_mem_paracompactOpenBasis⟩
  le_top U := OrderTop.le_top U.toOpen
  bot_le U := OrderBot.bot_le U.toOpen

@[simp] theorem toOpen_top : ((⊤ : ParacompactOpenBasis X).toOpen : Set X) = Set.univ := rfl
@[simp] theorem toOpen_bot : ((⊥ : ParacompactOpenBasis X).toOpen : Set X) = ∅ := rfl
@[simp] theorem toOpen_inf (U V : ParacompactOpenBasis X) :
    ((U ⊓ V).toOpen : Set X) = (U.toOpen : Set X) ∩ (V.toOpen : Set X) := rfl
@[simp] theorem le_iff (U V : ParacompactOpenBasis X) :
    U ≤ V ↔ (U.toOpen : Set X) ⊆ (V.toOpen : Set X) := Iff.rfl

end ParacompactOpenBasis

/-- In a paracompact normal (in particular paracompact Hausdorff) space `X`, every open covering
`{U a}` of `X` admits a same-index open `Fσ` refinement `{W a}` with `W a ⊆ U a`. -/
theorem exists_paracompactOpenBasis_refinement {X : Type u} [TopologicalSpace X]
    [NormalSpace X] [ParacompactSpace X] {α : Type v} (U : α → Set X)
    (hUo : ∀ a, IsOpen (U a)) (hCover : (⋃ a, U a) = Set.univ) :
    ∃ W : α → Set X, (∀ a, W a ∈ paracompactOpenBasis X) ∧
      (⋃ a, W a) = Set.univ ∧ (∀ a, W a ⊆ U a) := by
  classical
  obtain ⟨U₁, hU₁o, hU₁Cover, hU₁LF, hU₁Sub⟩ := precise_refinement U hUo hCover
  obtain ⟨U', hU'Cover, _, hU'ClSub⟩ :=
    exists_iUnion_eq_closure_subset hU₁o hU₁LF.point_finite hU₁Cover
  choose f hZero hOne hRange using fun a ↦
    exists_continuous_zero_one_of_isClosed (hU₁o a).isClosed_compl isClosed_closure
      (Set.disjoint_compl_left_iff_subset.mpr (hU'ClSub a))
  let W (a : α) : Set X := Set.ofPred fun x : X ↦ 0 < f a x
  have hWMem (a : α) : W a ∈ paracompactOpenBasis X := by
    let g : C(X, Set.Icc (0 : ℝ) 1) :=
      ⟨fun x ↦ ⟨f a x, hRange a x⟩, (f a).continuous.subtype_mk (hRange a)⟩
    exact mem_paracompactOpenBasis_iff_exists_pos.mpr ⟨g, rfl⟩
  have hWSub (a : α) : W a ⊆ U a := fun x hx ↦ by
    apply hU₁Sub a
    by_contra hxNot
    have h0 : f a x = 0 := hZero a hxNot
    change 0 < f a x at hx
    linarith
  have hWCover : (⋃ a, W a) = Set.univ := by
    apply Set.Subset.antisymm (Set.subset_univ _)
    intro x _
    have hx : x ∈ ⋃ a, U' a := by rw [hU'Cover]; trivial
    obtain ⟨a, hxa⟩ := Set.mem_iUnion.mp hx
    refine Set.mem_iUnion.mpr ⟨a, ?_⟩
    change 0 < f a x
    rw [show f a x = 1 from hOne a (subset_closure hxa)]
    exact zero_lt_one
  exact ⟨W, hWMem, hWCover, hWSub⟩

/-- The canonical open-covering sieve predicate on an open basis `B` embedded into `Opens X` via
`toOpen`: a sieve `S : Set B` covers `U : B` iff `U ⊆ ⋃ V ∈ S, V`. -/
@[expose]
def openCoverCoverage {X : Type u} [TopologicalSpace X] {B : Type u}
    (toOpen : B → Opens X) (U : B) (S : Set B) : Prop :=
  (toOpen U : Set X) ⊆ ⋃ V ∈ S, (toOpen V : Set X)

/-- Hypotheses packaging a family of open subsets `B` of `X` (`SemilatticeInf` and `BoundedOrder`
embedded into `Opens X` preserving `⊥`, `⊤`, `⊓`, and `≤`, and admitting same-index refinements of
open covers of `X`). Both `Opens X` and `ParacompactOpenBasis X` (for paracompact normal `X`)
satisfy this weaker refinement record.

Note: `IsRefinableOpenBasis` does NOT by itself assert that `Set.range (fun U : B ↦ (toOpen U : Set X))`
is a topological basis of `X`: for example, on the non-`T₁` two-point Sierpiński space (which is
paracompact and normal), `paracompactOpenBasis` is only `{∅, univ}` and is not a topological basis.
For a genuine topological basis, use `Opens X` or `ParacompactOpenBasis X` under `[T2Space X]`
(where `isTopologicalBasis_paracompactOpenBasis` applies). -/
structure IsRefinableOpenBasis {X : Type u} [TopologicalSpace X]
    (B : Type u) [SemilatticeInf B] [BoundedOrder B] (toOpen : B → Opens X) : Prop where
  le_iff : ∀ U V : B, U ≤ V ↔ (toOpen U : Set X) ⊆ (toOpen V : Set X)
  toOpen_bot : (toOpen ⊥ : Set X) = ∅
  toOpen_top : (toOpen ⊤ : Set X) = Set.univ
  toOpen_inf : ∀ U V : B, (toOpen (U ⊓ V) : Set X) = (toOpen U : Set X) ∩ (toOpen V : Set X)
  refine_cover : ∀ (α : Type u) (U : α → Set X), (∀ a, IsOpen (U a)) → (⋃ a, U a) = Set.univ →
    ∃ W : α → B, (⋃ a, (toOpen (W a) : Set X)) = Set.univ ∧ ∀ a, (toOpen (W a) : Set X) ⊆ U a

theorem isRefinableOpenBasis_opens (X : Type u) [TopologicalSpace X] :
    IsRefinableOpenBasis (Opens X) id where
  le_iff _ _ := Iff.rfl
  toOpen_bot := rfl
  toOpen_top := rfl
  toOpen_inf _ _ := rfl
  refine_cover _ U hUo hCover := ⟨fun a ↦ ⟨U a, hUo a⟩, hCover, fun _ ↦ Set.Subset.rfl⟩

theorem isRefinableOpenBasis_paracompactOpenBasis (X : Type u) [TopologicalSpace X]
    [NormalSpace X] [ParacompactSpace X] :
    IsRefinableOpenBasis (ParacompactOpenBasis X) ParacompactOpenBasis.toOpen where
  le_iff _ _ := Iff.rfl
  toOpen_bot := rfl
  toOpen_top := rfl
  toOpen_inf _ _ := rfl
  refine_cover _ U hUo hCover := by
    obtain ⟨W, hWMem, hWCover, hWSub⟩ := exists_paracompactOpenBasis_refinement U hUo hCover
    exact ⟨fun a ↦ ⟨⟨W a, (hWMem a).1⟩, hWMem a⟩, hWCover, hWSub⟩

/-! ### Section 2: Local `n`-connectivity of simplicial presheaves -/

/-- Local `n`-connectivity of a simplicial presheaf `F : Bᵒᵖ ⥤ SSet.{u}` on an open basis `B`
(HTT Theorem `7.2.3.6` & Corollary `7.2.3.7`): for every `U : B`, every `k ≤ n`, and every
boundary map `g : ∂Δ[k] ⟶ F(U)`, there exists an open covering `{V β}` of `U` in `B` (`V β ≤ U`)
such that each restriction `g ≫ F(V β ≤ U)` extends across `∂Δ[k] ↪ Δ[k]`. -/
@[expose]
def IsLocallyConnective {X : Type u} [TopologicalSpace X]
    {B : Type u} [Preorder B] (toOpen : B → Opens X)
    (F : Bᵒᵖ ⥤ SSet.{u}) (n : ℕ) : Prop :=
  ∀ (U : B) (k : ℕ), k ≤ n → ∀ (g : (∂Δ[k] : SSet.{u}) ⟶ F.obj (op U)),
    ∃ (ι : Type u) (V : ι → B) (hV : ∀ β, V β ≤ U),
      (toOpen U : Set X) ⊆ ⋃ β, (toOpen (V β) : Set X) ∧
      ∀ β, ∃ h : (Δ[k] : SSet.{u}) ⟶ F.obj (op (V β)),
        (SSet.boundary k).ι ≫ h = g ≫ F.map (homOfLE (hV β)).op

theorem IsLocallyConnective.mono {X : Type u} [TopologicalSpace X]
    {B : Type u} [Preorder B] {toOpen : B → Opens X} {F : Bᵒᵖ ⥤ SSet.{u}}
    {m n : ℕ} (hF : IsLocallyConnective toOpen F n) (hmn : m ≤ n) :
    IsLocallyConnective toOpen F m :=
  fun U k hk g ↦ hF U k (hk.trans hmn) g

/-- Set-of-opens characterization of `IsLocallyConnective`, eliminating any choice of index type. -/
theorem isLocallyConnective_iff_set {X : Type u} [TopologicalSpace X]
    {B : Type u} [Preorder B] {toOpen : B → Opens X} {F : Bᵒᵖ ⥤ SSet.{u}} {n : ℕ} :
    IsLocallyConnective toOpen F n ↔
      ∀ (U : B) (k : ℕ), k ≤ n → ∀ (g : (∂Δ[k] : SSet.{u}) ⟶ F.obj (op U)),
        ∃ S : Set B, (∀ V ∈ S, V ≤ U) ∧
          (toOpen U : Set X) ⊆ ⋃ V ∈ S, (toOpen V : Set X) ∧
          ∀ V ∈ S, ∀ (hVU : V ≤ U),
            ∃ h : (Δ[k] : SSet.{u}) ⟶ F.obj (op V),
              (SSet.boundary k).ι ≫ h = g ≫ F.map (homOfLE hVU).op := by
  constructor
  · intro hF U k hk g
    obtain ⟨ι, V, hV, hCov, hFill⟩ := hF U k hk g
    refine ⟨Set.range V, ?_, ?_, ?_⟩
    · rintro _ ⟨β, rfl⟩
      exact hV β
    · intro x hx
      obtain ⟨β, hβ⟩ := Set.mem_iUnion.mp (hCov hx)
      exact Set.mem_iUnion₂.mpr ⟨V β, ⟨β, rfl⟩, hβ⟩
    · rintro _ ⟨β, rfl⟩ _
      exact hFill β
  · intro hF U k hk g
    obtain ⟨S, hSLe, hSCov, hSFill⟩ := hF U k hk g
    refine ⟨S, Subtype.val, fun V ↦ hSLe V.1 V.2, ?_, fun V ↦ hSFill V.1 V.2 (hSLe V.1 V.2)⟩
    intro x hx
    obtain ⟨W, hWS, hxW⟩ := Set.mem_iUnion₂.mp (hSCov hx)
    exact Set.mem_iUnion.mpr ⟨⟨W, hWS⟩, hxW⟩

/-! ### Section 3: Covering nerve skeleta `N_U^{(k)}` and combinatorial extension -/

section Skeleton

variable {B : Type u} [Preorder B]

/-- The finite set of distinct cover indices appearing as vertices of a simplex of
`coveringNervePresheaf s`. -/
@[expose]
def coveringNerveVerts {I : Type u} [LinearOrder I] {s : I → B} {V : Bᵒᵖ} {q : SimplexCategory}
    (σ : ((coveringNervePresheaf s).obj V).obj (op q)) : Finset I :=
  Finset.univ.image fun i : Fin (q.len + 1) ↦ (orderedSimplexEquiv q σ i).1

theorem coveringNerveVerts_map_subset {I : Type u} [LinearOrder I] {s : I → B} {V : Bᵒᵖ}
    {q₁ q₂ : SimplexCategory} (f : q₁ ⟶ q₂)
    (σ : ((coveringNervePresheaf s).obj V).obj (op q₂)) :
    coveringNerveVerts (((coveringNervePresheaf s).obj V).map f.op σ) ⊆ coveringNerveVerts σ := by
  intro a ha
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
  exact Finset.mem_image.mpr ⟨f.toOrderHom i, Finset.mem_univ _, rfl⟩

theorem coveringNerveVerts_restrict {I : Type u} [LinearOrder I] {s : I → B}
    {V₂ V₁ : Bᵒᵖ} (g : V₂ ⟶ V₁) {q : SimplexCategory}
    (σ : ((coveringNervePresheaf s).obj V₂).obj (op q)) :
    coveringNerveVerts (((coveringNervePresheaf s).map g).app (op q) σ) = coveringNerveVerts σ :=
  rfl

/-- **Covering nerve skeleton subpresheaf.** `coveringNerveSkeleton s m : Bᵒᵖ ⥤ SSet.{u}` is the
subpresheaf of `coveringNervePresheaf s` consisting of simplices having at most `m` distinct
vertices: `m = 0` is the empty `(-1)`-skeleton `N_U^{(-1)}`, and `m = k + 1` is the `k`-skeleton
`N_U^{(k)}` (HTT Theorem `7.2.3.6`). -/
@[expose, reducible]
def coveringNerveSkeleton {I : Type u} [LinearOrder I] (s : I → B) (m : ℕ) :
    Bᵒᵖ ⥤ SSet.{u} where
  obj V :=
    { obj q := { σ : ((coveringNervePresheaf s).obj V).obj q //
        (coveringNerveVerts σ).card ≤ m }
      map {q₂ q₁} f := TypeCat.ofHom fun x ↦
        ⟨((coveringNervePresheaf s).obj V).map f x.1,
          (Finset.card_le_card (coveringNerveVerts_map_subset f.unop x.1)).trans x.2⟩
      map_id q := by
        apply ConcreteCategory.hom_ext
        intro x
        apply Subtype.ext
        exact ConcreteCategory.congr_hom (((coveringNervePresheaf s).obj V).map_id q) x.1
      map_comp f g := by
        apply ConcreteCategory.hom_ext
        intro x
        apply Subtype.ext
        exact ConcreteCategory.congr_hom (((coveringNervePresheaf s).obj V).map_comp f g) x.1 }
  map {V₂ V₁} g :=
    { app q := TypeCat.ofHom fun x ↦
        ⟨((coveringNervePresheaf s).map g).app q x.1, x.2⟩
      naturality q₂ q₁ f := by
        apply ConcreteCategory.hom_ext
        intro x
        apply Subtype.ext
        exact ConcreteCategory.congr_hom
          (((coveringNervePresheaf s).map g).naturality f) x.1 }
  map_id _ := by
    apply NatTrans.ext
    funext q
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    rfl
  map_comp _ _ := by
    apply NatTrans.ext
    funext q
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    rfl

/-- Inclusion of `coveringNerveSkeleton s m` into `coveringNervePresheaf s`. -/
@[expose]
def coveringNerveSkeletonInclusion {I : Type u} [LinearOrder I] (s : I → B) (m : ℕ) :
    coveringNerveSkeleton s m ⟶ coveringNervePresheaf s where
  app _ :=
    { app _ := TypeCat.ofHom Subtype.val
      naturality _ _ _ := by
        apply ConcreteCategory.hom_ext
        intro _
        rfl }
  naturality _ _ _ := by
    apply NatTrans.ext
    funext _
    apply ConcreteCategory.hom_ext
    intro _
    rfl

instance mono_coveringNerveSkeletonInclusion_app {I : Type u} [LinearOrder I]
    (s : I → B) (m : ℕ) (V : Bᵒᵖ) :
    Mono ((coveringNerveSkeletonInclusion s m).app V) := by
  rw [NatTrans.mono_iff_mono_app]
  intro q
  rw [mono_iff_injective]
  intro x y hxy
  exact Subtype.ext hxy

/-- Monotonicity inclusion `coveringNerveSkeleton s m₁ ⟶ coveringNerveSkeleton s m₂` for
`m₁ ≤ m₂`. -/
@[expose]
def coveringNerveSkeletonMono {I : Type u} [LinearOrder I] (s : I → B) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    coveringNerveSkeleton s m₁ ⟶ coveringNerveSkeleton s m₂ where
  app _ :=
    { app _ := TypeCat.ofHom fun x ↦ ⟨x.1, x.2.trans h⟩
      naturality _ _ _ := by ext _; rfl }
  naturality _ _ _ := by ext _ _; rfl

/-- The `0`-stage (`(-1)`-skeleton) `coveringNerveSkeleton s 0` is empty at every open and degree,
hence admits a unique morphism to any simplicial presheaf `F`. -/
@[expose]
def coveringNerveSkeletonZeroElim {I : Type u} [LinearOrder I] (s : I → B) (F : Bᵒᵖ ⥤ SSet.{u}) :
    coveringNerveSkeleton s 0 ⟶ F where
  app V :=
    { app q := TypeCat.ofHom fun x ↦ by
        have hPos : 0 < (coveringNerveVerts x.1).card :=
          Finset.card_pos.mpr ⟨_, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
        exact (Nat.not_lt_zero _ (hPos.trans_le x.2)).elim
      naturality _ _ _ := by
        ext x
        have hPos : 0 < (coveringNerveVerts x.1).card :=
          Finset.card_pos.mpr ⟨_, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
        exact (Nat.not_lt_zero _ (hPos.trans_le x.2)).elim }
  naturality _ _ _ := by
    ext _ x
    have hPos : 0 < (coveringNerveVerts x.1).card :=
      Finset.card_pos.mpr ⟨_, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
    exact (Nat.not_lt_zero _ (hPos.trans_le x.2)).elim

/-- Functoriality of `coveringNervePresheaf` along a monotone refinement `p : I →o I'` with
`s i ≤ s' (p i)`. -/
@[expose]
def coveringNervePresheaf_map_of_le {I I' : Type u} [LinearOrder I] [LinearOrder I']
    {s : I → B} {s' : I' → B} (p : I →o I') (hle : ∀ i, s i ≤ s' (p i)) :
    coveringNervePresheaf s ⟶ coveringNervePresheaf s' where
  app V :=
    let g : { i : I // V.unop ≤ s i } →o { j : I' // V.unop ≤ s' j } :=
      ⟨fun x ↦ ⟨p x.1, x.2.trans (hle x.1)⟩, fun _ _ h ↦ p.monotone h⟩
    nerveMap g.monotone.functor
  naturality _ _ _ := by
    ext _ _
    rfl

/-- Functoriality of `coveringNerveSkeleton` along a monotone refinement `p : I →o I'` with
`s i ≤ s' (p i)`. -/
@[expose]
def coveringNerveSkeleton_map_of_le {I I' : Type u} [LinearOrder I] [LinearOrder I']
    {s : I → B} {s' : I' → B} (p : I →o I') (hle : ∀ i, s i ≤ s' (p i)) (m : ℕ) :
    coveringNerveSkeleton s m ⟶ coveringNerveSkeleton s' m where
  app V :=
    { app q := TypeCat.ofHom fun x ↦
        ⟨((coveringNervePresheaf_map_of_le p hle).app V).app q x.1, by
          have hEq : coveringNerveVerts (((coveringNervePresheaf_map_of_le p hle).app V).app q x.1) =
              (coveringNerveVerts x.1).image p := by
            ext b
            simp only [coveringNerveVerts, Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨i, rfl⟩
              exact ⟨(orderedSimplexEquiv q.unop x.1 i).1, ⟨i, rfl⟩, rfl⟩
            · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
              exact ⟨i, rfl⟩
          rw [hEq]
          exact Finset.card_image_le.trans x.2⟩
      naturality q₂ q₁ f := by
        apply ConcreteCategory.hom_ext
        intro x
        apply Subtype.ext
        exact ConcreteCategory.congr_hom
          (((coveringNervePresheaf_map_of_le p hle).app V).naturality f) x.1 }
  naturality V₂ V₁ g := by
    apply NatTrans.ext
    funext q
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    rfl

end Skeleton

section SkeletonExtension

variable {B : Type u} [SemilatticeInf B]

/-- Helper: given a monotone map `α : Fin (q + 1) →o I` whose image has cardinality `m + 1`,
factors `α` as `(im.orderEmbOfFin hCard) ∘ β` for a monotone map `β : Fin (q + 1) →o Fin (m + 1)`. -/
def factorOrderHom {I : Type u} [LinearOrder I] {q m : ℕ}
    (α : Fin (q + 1) →o I) (hCard : (Finset.univ.image α).card = m + 1) :
    Fin (q + 1) →o Fin (m + 1) :=
  let e : Fin (m + 1) ↪o I := (Finset.univ.image α).orderEmbOfFin hCard
  have hMem (i : Fin (q + 1)) : ∃ j : Fin (m + 1), e j = α i := by
    have hIn : α i ∈ (Finset.univ.image α : Set I) :=
      Finset.mem_coe.mpr (Finset.mem_image_of_mem α (Finset.mem_univ i))
    rw [← Finset.range_orderEmbOfFin (Finset.univ.image α) hCard] at hIn
    exact Set.mem_range.mp hIn
  ⟨fun i ↦ (hMem i).choose, fun i₁ i₂ hle ↦ by
    rw [← e.le_iff_le, (hMem i₁).choose_spec, (hMem i₂).choose_spec]
    exact α.monotone hle⟩

private theorem factorOrderHom_comp {I : Type u} [LinearOrder I] {q m : ℕ}
    (α : Fin (q + 1) →o I) (hCard : (Finset.univ.image α).card = m + 1) (i : Fin (q + 1)) :
    ((Finset.univ.image α).orderEmbOfFin hCard) (factorOrderHom α hCard i) = α i := by
  dsimp only [factorOrderHom, OrderHom.coe_mk]
  exact (show ∃ j : Fin (m + 1),
    ((Finset.univ.image α).orderEmbOfFin hCard) j = α i from by
      have hIn : α i ∈ (Finset.univ.image α : Set I) :=
        Finset.mem_coe.mpr (Finset.mem_image_of_mem α (Finset.mem_univ i))
      rw [← Finset.range_orderEmbOfFin (Finset.univ.image α) hCard] at hIn
      exact Set.mem_range.mp hIn).choose_spec

/-- The finite intersection `⋂ i ∈ T, s i` in a `SemilatticeInf B` for a nonempty finite subset
`T : Finset I` of size `m + 1`. -/
@[expose]
def interOfFinset {I : Type u} (s : I → B) (T : { S : Finset I // S.card = m + 1 }) : B :=
  T.1.inf' (Finset.card_pos.mp (by omega)) s

theorem interOfFinset_le {I : Type u} (s : I → B) (T : { S : Finset I // S.card = m + 1 })
    {i : I} (hi : i ∈ T.1) : interOfFinset s T ≤ s i :=
  Finset.inf'_le s hi

theorem le_interOfFinset {I : Type u} (s : I → B) (T : { S : Finset I // S.card = m + 1 })
    {V : B} (hV : ∀ i ∈ T.1, V ≤ s i) : V ≤ interOfFinset s T :=
  Finset.le_inf' _ _ hV

/-- The canonical map `Δ[m] ⟶ N_s(⋂_{i ∈ T} s i)` associated to an `(m + 1)`-element subset `T`
of a linearly ordered index set `I`. -/
@[expose]
def simplexOfFinset {I : Type u} [LinearOrder I] (s : I → B) {m : ℕ}
    (T : { S : Finset I // S.card = m + 1 }) :
    (Δ[m] : SSet.{u}) ⟶ (coveringNervePresheaf s).obj (op (interOfFinset s T)) where
  app q := TypeCat.ofHom fun α ↦
    (orderedSimplexEquiv q.unop).symm
      ⟨fun i ↦
        ⟨(T.1.orderEmbOfFin T.2) (stdSimplex.asOrderHom α i),
          interOfFinset_le s T (Finset.orderEmbOfFin_mem T.1 T.2 _)⟩,
       fun _ _ hle ↦ (T.1.orderEmbOfFin T.2).monotone ((stdSimplex.asOrderHom α).monotone hle)⟩
  naturality q₂ q₁ f := by
    ext α
    apply (orderedSimplexEquiv q₁.unop).injective
    ext i
    rfl

/-- The restriction of `simplexOfFinset s T` to the boundary `∂Δ[m]` lands in the `m`-stage
skeleton `coveringNerveSkeleton s m` (every boundary simplex has at most `m` distinct vertices). -/
@[expose]
def boundaryOfFinset {I : Type u} [LinearOrder I] (s : I → B) {m : ℕ}
    (T : { S : Finset I // S.card = m + 1 }) :
    (∂Δ[m] : SSet.{u}) ⟶ (coveringNerveSkeleton s m).obj (op (interOfFinset s T)) where
  app q := TypeCat.ofHom fun α ↦
    ⟨(simplexOfFinset s T).app q α.1, by
      have hNotSurj : ¬ Function.Surjective (stdSimplex.asOrderHom α.1) := α.2
      rw [Function.Surjective] at hNotSurj
      push Not at hNotSurj
      obtain ⟨j₀, hj₀⟩ := hNotSurj
      have hSub : coveringNerveVerts ((simplexOfFinset s T).app q α.1) ⊆
          T.1.erase ((T.1.orderEmbOfFin T.2) j₀) := by
        intro u hu
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
        refine Finset.mem_erase.mpr ⟨?_, Finset.orderEmbOfFin_mem T.1 T.2 _⟩
        intro hEq
        exact hj₀ i ((T.1.orderEmbOfFin T.2).injective hEq)
      have hCardErase : (T.1.erase ((T.1.orderEmbOfFin T.2) j₀)).card = m := by
        rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem T.1 T.2 j₀), T.2]
        omega
      exact (Finset.card_le_card hSub).trans hCardErase.le⟩
  naturality q₂ q₁ f := by
    apply ConcreteCategory.hom_ext
    intro α
    apply Subtype.ext
    apply (orderedSimplexEquiv q₁.unop).injective
    ext i
    rfl

/-- **Combinatorial skeleton extension lemma.** Given a morphism `η : coveringNerveSkeleton s m ⟶ F`
and, for every `(m + 1)`-element subset `T ⊆ I`, a filler `τ T : Δ[m] ⟶ F(⋂_{i ∈ T} s i)`
extending `boundaryOfFinset s T ≫ η.app (op (interOfFinset s T))`, extends `η` to a morphism
`coveringNerveSkeleton s (m + 1) ⟶ F`. -/
def extendCoveringNerveSkeleton {I : Type u} [LinearOrder I] (s : I → B) {m : ℕ}
    {F : Bᵒᵖ ⥤ SSet.{u}} (η : coveringNerveSkeleton s m ⟶ F)
    (τ : ∀ T : { S : Finset I // S.card = m + 1 }, (Δ[m] : SSet.{u}) ⟶ F.obj (op (interOfFinset s T)))
    (hτ : ∀ T, (SSet.boundary m).ι ≫ τ T = boundaryOfFinset s T ≫ η.app (op (interOfFinset s T))) :
    coveringNerveSkeleton s (m + 1) ⟶ F := by
  classical
  let val (V : Bᵒᵖ) (q : SimplexCategoryᵒᵖ)
      (x : ((coveringNerveSkeleton s (m + 1)).obj V).obj q) : (F.obj V).obj q :=
    if hOld : (coveringNerveVerts x.1).card ≤ m then
      (η.app V).app q ⟨x.1, hOld⟩
    else
      have hCard : (coveringNerveVerts x.1).card = m + 1 := by
        have hx := x.2
        omega
      let T : { S : Finset I // S.card = m + 1 } := ⟨coveringNerveVerts x.1, hCard⟩
      have hVLe : V.unop ≤ interOfFinset s T := le_interOfFinset s T fun u hu ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
        exact (orderedSimplexEquiv q.unop x.1 i).2
      let αOrder : Fin (q.unop.len + 1) →o I :=
        ⟨fun i ↦ (orderedSimplexEquiv q.unop x.1 i).1,
         fun _ _ hle ↦ (orderedSimplexEquiv q.unop x.1).monotone hle⟩
      let β : (Δ[m] : SSet.{u}).obj q := stdSimplex.objMk (factorOrderHom αOrder hCard)
      ((F.map (homOfLE hVLe).op).app q) ((τ T).app q β)
  have hCanonRecover {V : Bᵒᵖ} {q : SimplexCategoryᵒᵖ}
      (x : ((coveringNervePresheaf s).obj V).obj q)
      (hCard : (coveringNerveVerts x).card = m + 1) :
      let T : { S : Finset I // S.card = m + 1 } := ⟨coveringNerveVerts x, hCard⟩
      let hVLe : V.unop ≤ interOfFinset s T := le_interOfFinset s T fun u hu ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
        exact (orderedSimplexEquiv q.unop x i).2
      let αOrder : Fin (q.unop.len + 1) →o I :=
        ⟨fun i ↦ (orderedSimplexEquiv q.unop x i).1,
         fun _ _ hle ↦ (orderedSimplexEquiv q.unop x).monotone hle⟩
      let β : (Δ[m] : SSet.{u}).obj q := stdSimplex.objMk (factorOrderHom αOrder hCard)
      ((coveringNervePresheaf s).map (homOfLE hVLe).op).app q ((simplexOfFinset s T).app q β) = x := by
    intro T hVLe αOrder β
    apply (orderedSimplexEquiv q.unop).injective
    ext i
    change ((T.1.orderEmbOfFin T.2) (factorOrderHom αOrder hCard i)) =
      (orderedSimplexEquiv q.unop x i).1
    exact factorOrderHom_comp αOrder hCard i
  refine
    { app V :=
        { app q := TypeCat.ofHom (val V q)
          naturality q₂ q₁ f := by
            ext x
            let x' := ((coveringNerveSkeleton s (m + 1)).obj V).map f x
            change val V q₁ x' = (F.obj V).map f (val V q₂ x)
            by_cases hOld : (coveringNerveVerts x.1).card ≤ m
            · have hOld' : (coveringNerveVerts x'.1).card ≤ m :=
                (Finset.card_le_card (coveringNerveVerts_map_subset f.unop x.1)).trans hOld
              simp only [val, hOld, hOld', ↓reduceDIte]
              have hNat := ConcreteCategory.congr_hom ((η.app V).naturality f) ⟨x.1, hOld⟩
              simp only [types_comp_apply] at hNat
              exact hNat
            · have hCard : (coveringNerveVerts x.1).card = m + 1 := by
                have hx := x.2
                omega
              let T : { S : Finset I // S.card = m + 1 } := ⟨coveringNerveVerts x.1, hCard⟩
              have hVLe : V.unop ≤ interOfFinset s T := le_interOfFinset s T fun u hu ↦ by
                obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
                exact (orderedSimplexEquiv q₂.unop x.1 i).2
              let αOrder : Fin (q₂.unop.len + 1) →o I :=
                ⟨fun i ↦ (orderedSimplexEquiv q₂.unop x.1 i).1,
                 fun _ _ hle ↦ (orderedSimplexEquiv q₂.unop x.1).monotone hle⟩
              let β : (Δ[m] : SSet.{u}).obj q₂ := stdSimplex.objMk (factorOrderHom αOrder hCard)
              have hRhs : (F.obj V).map f (val V q₂ x) =
                  ((F.map (homOfLE hVLe).op).app q₁)
                    ((τ T).app q₁ ((Δ[m] : SSet.{u}).map f β)) := by
                simp only [val, hOld, ↓reduceDIte]
                have hFNat := ConcreteCategory.congr_hom
                  ((F.map (homOfLE hVLe).op).naturality f) ((τ T).app q₂ β)
                have hτNat := ConcreteCategory.congr_hom ((τ T).naturality f) β
                simp only [types_comp_apply] at hFNat hτNat
                change (F.obj V).map f (((F.map (homOfLE hVLe).op).app q₂) ((τ T).app q₂ β)) = _
                rw [← hFNat, ← hτNat]
              rw [hRhs]
              by_cases hOld' : (coveringNerveVerts x'.1).card ≤ m
              · have hNotSurj :
                    ¬ Function.Surjective (stdSimplex.asOrderHom ((Δ[m] : SSet.{u}).map f β)) := by
                  intro hSurj
                  have hVertsEq : coveringNerveVerts x'.1 = coveringNerveVerts x.1 := by
                    apply Finset.Subset.antisymm (coveringNerveVerts_map_subset f.unop x.1)
                    intro u hu
                    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
                    let j := factorOrderHom αOrder hCard i
                    obtain ⟨i', hi'⟩ := hSurj j
                    refine Finset.mem_image.mpr ⟨i', Finset.mem_univ _, ?_⟩
                    change (orderedSimplexEquiv q₂.unop x.1 (f.unop.toOrderHom i')).1 =
                      (orderedSimplexEquiv q₂.unop x.1 i).1
                    have h1 := factorOrderHom_comp αOrder hCard (f.unop.toOrderHom i')
                    have h2 := factorOrderHom_comp αOrder hCard i
                    have hjEq : factorOrderHom αOrder hCard (f.unop.toOrderHom i') = j := hi'
                    rw [hjEq] at h1
                    exact h1.symm.trans h2
                  exact hOld (hVertsEq ▸ hOld')
                let βBdry : ((SSet.boundary.{u} m : SSet.{u})).obj q₁ :=
                  ⟨(Δ[m] : SSet.{u}).map f β, hNotSurj⟩
                have hFill := ConcreteCategory.congr_hom (NatTrans.congr_app (hτ T) q₁) βBdry
                simp only [NatTrans.comp_app, types_comp_apply] at hFill
                have hNatη := ConcreteCategory.congr_hom
                  (NatTrans.congr_app (η.naturality (homOfLE hVLe).op) q₁)
                  ((boundaryOfFinset s T).app q₁ βBdry)
                simp only [NatTrans.comp_app, types_comp_apply] at hNatη
                have hRec := hCanonRecover x.1 hCard
                have hMapRec := congrArg (((coveringNervePresheaf s).obj V).map f) hRec
                have hNatN := ConcreteCategory.congr_hom
                  (((coveringNervePresheaf s).map (homOfLE hVLe).op).naturality f)
                  ((simplexOfFinset s T).app q₂ β)
                have hNatSimp := ConcreteCategory.congr_hom ((simplexOfFinset s T).naturality f) β
                simp only [types_comp_apply] at hNatN hNatSimp
                have hSimpEq :
                    ((coveringNerveSkeleton s m).map (homOfLE hVLe).op).app q₁
                      ((boundaryOfFinset s T).app q₁ βBdry) = ⟨x'.1, hOld'⟩ := by
                  apply Subtype.ext
                  change ((coveringNervePresheaf s).map (homOfLE hVLe).op).app q₁
                    ((simplexOfFinset s T).app q₁ ((Δ[m] : SSet.{u}).map f β)) = x'.1
                  rw [hNatSimp, hNatN, hMapRec]
                  rfl
                simp only [val, hOld', ↓reduceDIte]
                change (η.app V).app q₁ ⟨x'.1, hOld'⟩ =
                  ((F.map (homOfLE hVLe).op).app q₁)
                    ((τ T).app q₁ ((SSet.boundary m).ι.app q₁ βBdry))
                rw [hFill, ← hNatη, hSimpEq]
              · have hCard' : (coveringNerveVerts x'.1).card = m + 1 := by
                  have hx' := x'.2
                  omega
                have hVertsEq : coveringNerveVerts x'.1 = coveringNerveVerts x.1 :=
                  Finset.eq_of_subset_of_card_le (coveringNerveVerts_map_subset f.unop x.1)
                    (by rw [hCard, hCard'])
                let T' : { S : Finset I // S.card = m + 1 } := ⟨coveringNerveVerts x'.1, hCard'⟩
                have hTEq : T' = T := Subtype.ext hVertsEq
                simp only [val, hOld', ↓reduceDIte]
                have hEmbEq : (T'.1.orderEmbOfFin T'.2) = (T.1.orderEmbOfFin T.2) := by
                  have hAux : ∀ {T₁ T₂ : { S : Finset I // S.card = m + 1 }}, T₁ = T₂ →
                      T₁.1.orderEmbOfFin T₁.2 = T₂.1.orderEmbOfFin T₂.2 := by
                    rintro _ _ rfl; rfl
                  exact hAux hTEq
                have hβEq :
                    stdSimplex.objMk (factorOrderHom
                      (⟨fun i ↦ (orderedSimplexEquiv q₁.unop x'.1 i).1,
                        fun _ _ hle ↦ (orderedSimplexEquiv q₁.unop x'.1).monotone hle⟩ :
                        Fin (q₁.unop.len + 1) →o I) hCard') =
                    (Δ[m] : SSet.{u}).map f β := by
                  apply stdSimplex.objEquiv.injective
                  apply SimplexCategory.Hom.ext
                  apply OrderHom.ext
                  funext i
                  apply (T.1.orderEmbOfFin T.2).injective
                  rw [← hEmbEq]
                  have h1 := factorOrderHom_comp
                    (⟨fun j ↦ (orderedSimplexEquiv q₁.unop x'.1 j).1,
                      fun _ _ hle ↦ (orderedSimplexEquiv q₁.unop x'.1).monotone hle⟩ :
                      Fin (q₁.unop.len + 1) →o I) hCard' i
                  have h2 := factorOrderHom_comp αOrder hCard (f.unop.toOrderHom i)
                  exact h1.trans (by rw [hEmbEq]; exact h2.symm)
                rw [hβEq]
                have hTauCongr : ∀ {T₁ T₂ : { S : Finset I // S.card = m + 1 }}, T₁ = T₂ →
                    ∀ (h₁ : V.unop ≤ interOfFinset s T₁) (h₂ : V.unop ≤ interOfFinset s T₂)
                      (a : (Δ[m] : SSet.{u}).obj q₁),
                    ((F.map (homOfLE h₁).op).app q₁) ((τ T₁).app q₁ a) =
                      ((F.map (homOfLE h₂).op).app q₁) ((τ T₂).app q₁ a) := by
                  rintro _ _ rfl _ _ _; rfl
                exact hTauCongr hTEq _ _ _ }
      naturality V₂ V₁ g := by
        ext q x
        change val V₁ q (((coveringNerveSkeleton s (m + 1)).map g).app q x) =
          (F.map g).app q (val V₂ q x)
        have hVertsEq :
            coveringNerveVerts (((coveringNerveSkeleton s (m + 1)).map g).app q x).1 =
              coveringNerveVerts x.1 :=
          rfl
        by_cases hOld : (coveringNerveVerts x.1).card ≤ m
        · have hOld' :
              (coveringNerveVerts (((coveringNerveSkeleton s (m + 1)).map g).app q x).1).card ≤ m :=
            hOld
          simp only [val, hOld, hOld', ↓reduceDIte]
          have hNat := ConcreteCategory.congr_hom (NatTrans.congr_app (η.naturality g) q) ⟨x.1, hOld⟩
          simp only [NatTrans.comp_app, types_comp_apply] at hNat
          exact hNat
        · have hOld' :
              ¬ (coveringNerveVerts (((coveringNerveSkeleton s (m + 1)).map g).app q x).1).card ≤ m :=
            hOld
          simp only [val, hOld, hOld', ↓reduceDIte]
          have hCard : (coveringNerveVerts x.1).card = m + 1 := by
            have hx := x.2
            omega
          let T : { S : Finset I // S.card = m + 1 } := ⟨coveringNerveVerts x.1, hCard⟩
          have hV₂Le : V₂.unop ≤ interOfFinset s T := le_interOfFinset s T fun u hu ↦ by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
            exact (orderedSimplexEquiv q.unop x.1 i).2
          have hV₁Le : V₁.unop ≤ interOfFinset s T := (leOfHom g.unop).trans hV₂Le
          have hHomEq : (homOfLE hV₁Le).op = (homOfLE hV₂Le).op ≫ g := Subsingleton.elim _ _
          have hMapComp : (F.map (homOfLE hV₁Le).op).app q =
              (F.map (homOfLE hV₂Le).op).app q ≫ (F.map g).app q := by
            rw [hHomEq, F.map_comp, NatTrans.comp_app]
          exact ConcreteCategory.congr_hom hMapComp _ }

end SkeletonExtension

/-! ### Section 4: Empty-open contractibility and full-nerve extension for sheaves -/

section SheafEmpty

attribute [local instance] kanQuillenModelCategory projectiveKanQuillenModelCategory

/-- The empty sieve `∅ : Set B` is a lower set, lies below `⊥`, is generated by `Empty.elim`, and
covers `⊥` under `openCoverCoverage`. -/
private theorem emptySieve_covers_bot {X : Type u} [TopologicalSpace X]
    {B : Type u} [SemilatticeInf B] [BoundedOrder B] {toOpen : B → Opens X}
    (hBot : (toOpen ⊥ : Set X) = ∅) :
    openCoverCoverage toOpen ⊥ (∅ : Set B) := by
  intro x hx
  rw [hBot] at hx
  exact hx.elim

/-- For any projectively fibrant simplicial sheaf `F : Bᵒᵖ ⥤ SSet.{u}` on an open basis `B` with
`(toOpen ⊥ : Set X) = ∅`, the empty-open Kan complex `F(⊥)` is weakly contractible, so
`terminal.from (F.obj (op ⊥))` has the right lifting property against all monomorphisms. -/
theorem rlp_monomorphisms_terminalFrom_bot {X : Type u} [TopologicalSpace X]
    {B : Type u} [SemilatticeInf B] [BoundedOrder B] {toOpen : B → Opens X}
    (hBot : (toOpen ⊥ : Set X) = ∅) (F : Bᵒᵖ ⥤ SSet.{u})
    (hFib : ∀ V : B, (F.obj (op V)).KanComplex)
    (hSheaf : IsSimplicialPresheafSheaf (openCoverCoverage toOpen) F) :
    (monomorphisms SSet.{u}).rlp (terminal.from (F.obj (op ⊥))) := by
  have hFAll : ∀ V : Bᵒᵖ, (F.obj V).KanComplex := fun V ↦ hFib V.unop
  let sEmpty : PEmpty.{u + 1} → B := PEmpty.elim
  have hS : IsLowerSet (∅ : Set B) := fun _ _ _ h ↦ h.elim
  have hU : ∀ V ∈ (∅ : Set B), V ≤ (⊥ : B) := fun _ h ↦ h.elim
  have hGen : GeneratesCoveringSieve sEmpty (∅ : Set B) := fun V ↦
    ⟨fun h ↦ h.elim, fun ⟨i, _⟩ ↦ i.elim⟩
  have hWE : simplicialGeometricWeakEquivalences
      (coveringNerveRestriction F (fun i : PEmpty.{u + 1} ↦ hU (sEmpty i) ((hGen (sEmpty i)).2 ⟨i, le_rfl⟩))) :=
    (isLocalAtCoveringSieve_iff_coveringNerveRestriction F hFAll hS hU hGen).1
      (hSheaf ⊥ ∅ hS hU (emptySieve_covers_bot hBot))
  -- `coveringNerveEval F sEmpty` is terminal because `coveringNervePresheaf sEmpty` is empty:
  have hTermEval : IsTerminal (coveringNerveEval F sEmpty) :=
    IsTerminal.ofUniqueHom
      (fun K ↦
        { app q := TypeCat.ofHom fun _ ↦
            { app V :=
                { app r := TypeCat.ofHom fun p ↦
                    ((orderedSimplexEquiv r.unop p.1 0).1).elim
                  naturality _ _ _ := by
                    ext p; exact ((orderedSimplexEquiv _ p.1 0).1).elim }
              naturality _ _ _ := by
                ext _ p; exact ((orderedSimplexEquiv _ p.1 0).1).elim }
          naturality _ _ _ := by
            ext _
            apply NatTrans.ext; funext V; ext _ p
            exact ((orderedSimplexEquiv _ p.1 0).1).elim })
      (fun K f ↦ by
        ext q x
        apply NatTrans.ext; funext V; ext r p
        exact ((orderedSimplexEquiv r.unop p.1 0).1).elim)
  let eTerm : coveringNerveEval F sEmpty ≅ ⊤_ SSet.{u} :=
    hTermEval.uniqueUpToIso terminalIsTerminal
  have hEqTerm :
      coveringNerveRestriction F
          (fun i : PEmpty.{u + 1} ↦ hU (sEmpty i) ((hGen (sEmpty i)).2 ⟨i, le_rfl⟩)) ≫
        eTerm.hom = terminal.from (F.obj (op ⊥)) :=
    terminal.hom_ext _ _
  have hWETerm : simplicialGeometricWeakEquivalences (terminal.from (F.obj (op ⊥))) := by
    have : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
      rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
      infer_instance
    rw [← hEqTerm]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _ hWE
      (simplicialGeometricWeakEquivalences.of_isIso eTerm.hom)
  have : (F.obj (op ⊥)).KanComplex := hFib ⊥
  have : Fibration (terminal.from (F.obj (op ⊥))) := inferInstance
  exact (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).2 hWETerm

/-- Any map `g : A ⟶ F(⊥)` extends along any monomorphism `i : A ⟶ C` when `F(⊥) → ⊤` lifts
against all monomorphisms. -/
private theorem exists_extension_of_rlp_terminal {K A C : SSet.{u}}
    (hRLP : (monomorphisms SSet.{u}).rlp (terminal.from K))
    (i : A ⟶ C) [Mono i] (g : A ⟶ K) :
    ∃ h : C ⟶ K, i ≫ h = g := by
  have hLift : HasLiftingProperty i (terminal.from K) := hRLP i (monomorphisms.infer_property i)
  have sq : CommSq g i (terminal.from K) (terminal.from C) := ⟨terminal.hom_ext _ _⟩
  obtain ⟨l⟩ := (hLift.sq_hasLift sq).exists_lift
  exact ⟨l.l, l.fac_left⟩

/-- If a cover `s : I → B` has order `≤ n + 1`, then on every nonempty open `V : B` the
`(n + 1)`-stage skeleton `coveringNerveSkeleton s (n + 1)` coincides with `coveringNervePresheaf s`,
and any morphism `η : coveringNerveSkeleton s (n + 1) ⟶ F` extends to a full morphism
`coveringNervePresheaf s ⟶ F` whenever `F(⊥) → ⊤` lifts against all monomorphisms. -/
theorem exists_coveringNerve_hom_of_skeleton_of_orderLE {X : Type u} [TopologicalSpace X]
    {B : Type u} [SemilatticeInf B] [BoundedOrder B] {toOpen : B → Opens X}
    (hBasis : IsRefinableOpenBasis B toOpen)
    {I : Type u} [LinearOrder I] {s : I → B} {n : ℕ}
    (hOrder : HasCoverOrderLE (fun i ↦ (toOpen (s i) : Set X)) n)
    {F : Bᵒᵖ ⥤ SSet.{u}}
    (hBotRLP : (monomorphisms SSet.{u}).rlp (terminal.from (F.obj (op ⊥))))
    (η : coveringNerveSkeleton s (n + 1) ⟶ F) :
    Nonempty (coveringNervePresheaf s ⟶ F) := by
  classical
  -- On every nonempty open `V : B`, every simplex of `N_s(V)` has `≤ n + 1` distinct vertices:
  have hCardNonempty : ∀ (V : B), (toOpen V : Set X).Nonempty → ∀ (q : SimplexCategoryᵒᵖ)
      (σ : ((coveringNervePresheaf s).obj (op V)).obj q),
      (coveringNerveVerts σ).card ≤ n + 1 := by
    intro V ⟨x, hxV⟩ q σ
    by_contra hGt
    have hGe : n + 2 ≤ (coveringNerveVerts σ).card := by omega
    let S := coveringNerveVerts σ
    let e : Fin S.card ↪o I := S.orderEmbOfFin rfl
    let f : Fin (n + 2) → I := fun j ↦ e (Fin.castLE hGe j)
    have hfInj : Function.Injective f := e.injective.comp (Fin.castLE_injective hGe)
    have hxInter : x ∈ ⋂ j : Fin (n + 2), (toOpen (s (f j)) : Set X) := by
      refine Set.mem_iInter.mpr fun j ↦ ?_
      have hMemS : f j ∈ S := Finset.orderEmbOfFin_mem S rfl (Fin.castLE hGe j)
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hMemS
      have hLe : V ≤ s (f j) := hk ▸ (orderedSimplexEquiv q.unop σ k).2
      exact (hBasis.le_iff V (s (f j))).1 hLe hxV
    rw [hOrder f hfInj] at hxInter
    exact hxInter
  -- Extend `η.app (op ⊥)` across the monomorphism `N_s^{(n)}(⊥) ↪ N_s(⊥)` using contractibility of `F(⊥)`:
  obtain ⟨ηBot, hηBot⟩ := exists_extension_of_rlp_terminal hBotRLP
    ((coveringNerveSkeletonInclusion s (n + 1)).app (op ⊥)) (η.app (op ⊥))
  have hEqBotOfEmpty : ∀ V : B, ¬ (toOpen V : Set X).Nonempty → V = ⊥ := by
    intro V hEmpty
    have hVEmpty : (toOpen V : Set X) = ∅ := Set.not_nonempty_iff_eq_empty.mp hEmpty
    exact le_antisymm ((hBasis.le_iff V ⊥).2 (by rw [hVEmpty, hBasis.toOpen_bot])) bot_le
  -- Assemble `tildeη : coveringNervePresheaf s ⟶ F`:
  let appV (V : Bᵒᵖ) : (coveringNervePresheaf s).obj V ⟶ F.obj V :=
    if hNE : (toOpen V.unop : Set X).Nonempty then
      { app q := TypeCat.ofHom fun σ ↦ (η.app V).app q ⟨σ, hCardNonempty V.unop hNE q σ⟩
        naturality q₂ q₁ f := by
          ext σ
          exact ConcreteCategory.congr_hom ((η.app V).naturality f)
            ⟨σ, hCardNonempty V.unop hNE q₂ σ⟩ }
    else
      have hEq : V = Opposite.op (⊥ : B) := congrArg Opposite.op (hEqBotOfEmpty V.unop hNE)
      eqToHom (congrArg (coveringNervePresheaf s).obj hEq) ≫ ηBot ≫
        eqToHom (congrArg F.obj hEq.symm)
  -- Helper: on any simplex already in `coveringNerveSkeleton s (n + 1)`, `appV V` agrees with `η.app V`:
  have hAppV_skel : ∀ (V : Bᵒᵖ) (q : SimplexCategoryᵒᵖ)
      (x : ((coveringNerveSkeleton s (n + 1)).obj V).obj q),
      (appV V).app q x.1 = (η.app V).app q x := by
    intro V q x
    by_cases hNE : (toOpen V.unop : Set X).Nonempty
    · simp only [appV, hNE, ↓reduceDIte]
      rfl
    · have hEq : V = Opposite.op (⊥ : B) := congrArg Opposite.op (hEqBotOfEmpty V.unop hNE)
      simp only [appV, hNE, ↓reduceDIte]
      subst hEq
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hηBot q) x
  refine ⟨⟨appV, ?_⟩⟩
  intro V₂ V₁ g
  ext q σ
  by_cases hNE₂ : (toOpen V₂.unop : Set X).Nonempty
  · have hσSkel : (coveringNerveVerts σ).card ≤ n + 1 := hCardNonempty V₂.unop hNE₂ q σ
    let x : ((coveringNerveSkeleton s (n + 1)).obj V₂).obj q := ⟨σ, hσSkel⟩
    let x₁ : ((coveringNerveSkeleton s (n + 1)).obj V₁).obj q :=
      ((coveringNerveSkeleton s (n + 1)).map g).app q x
    change (appV V₁).app q x₁.1 = (F.map g).app q ((appV V₂).app q x.1)
    rw [hAppV_skel V₁ q x₁, hAppV_skel V₂ q x]
    have hNat := ConcreteCategory.congr_hom (NatTrans.congr_app (η.naturality g) q) x
    simp only [NatTrans.comp_app, types_comp_apply] at hNat
    exact hNat
  · have hEq₂ : V₂ = Opposite.op (⊥ : B) := congrArg Opposite.op (hEqBotOfEmpty V₂.unop hNE₂)
    have hV₁Le : V₁.unop ≤ V₂.unop := leOfHom g.unop
    have hEq₁ : V₁ = Opposite.op (⊥ : B) :=
      congrArg Opposite.op (le_antisymm (by rw [← unop_op (⊥ : B), ← hEq₂]; exact hV₁Le) bot_le)
    subst hEq₂
    subst hEq₁
    have hgId : g = 𝟙 (op (⊥ : B)) := Subsingleton.elim _ _
    rw [hgId, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.comp_id]

end SheafEmpty

/-! ### Section 5: Main induction and HTT Theorem 7.2.3.6 -/

/-- Pull back a linear order on `I` and an auxiliary linear order on `X` along `π : X → I` to obtain
a `LinearOrder` on `X` making `π` monotone (lexicographic order). -/
@[instance_reducible]
private def pullbackLexLinearOrder {I : Type u} [LinearOrder I] {X : Type u}
    (linX : LinearOrder X) (π : X → I) : LinearOrder X :=
  letI := linX
  LinearOrder.lift' (fun x : X ↦ toLex (π x, x)) (fun _ _ h ↦ (Prod.ext_iff.mp (ofLex.injective h)).2)

private theorem monotone_of_pullbackLexLinearOrder {I : Type u} [LinearOrder I] {X : Type u}
    (linX : LinearOrder X) (π : X → I) :
    @Monotone X I (pullbackLexLinearOrder linX π).toPreorder inferInstance π := by
  let := linX
  intro x y hxy
  change toLex (π x, x) ≤ toLex (π y, y) at hxy
  rcases Prod.Lex.le_iff.mp hxy with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

/-- **Inductive skeleton construction for HTT Theorem 7.2.3.6.** For a paracompact normal space `X`,
a refinable open basis `B`, a locally `n`-connective projectively fibrant simplicial sheaf `F` on `B`,
and every `m ≤ n + 1`, there exists a linearly ordered open cover `s : I → B` of `X` and a morphism
`η : coveringNerveSkeleton s m ⟶ F`. -/
theorem exists_coveringNerveSkeleton_hom {X : Type u} [TopologicalSpace X]
    [NormalSpace X] [ParacompactSpace X]
    {B : Type u} [SemilatticeInf B] [BoundedOrder B] {toOpen : B → Opens X}
    (hBasis : IsRefinableOpenBasis B toOpen)
    {F : Bᵒᵖ ⥤ SSet.{u}} {n : ℕ}
    (hBotRLP : (monomorphisms SSet.{u}).rlp (terminal.from (F.obj (op ⊥))))
    (hConn : IsLocallyConnective toOpen F n)
    (m : ℕ) (hm : m ≤ n + 1) :
    ∃ (I : Type u) (_ : LinearOrder I) (s : I → B),
      (⋃ i : I, (toOpen (s i) : Set X)) = Set.univ ∧
      Nonempty (coveringNerveSkeleton s m ⟶ F) := by
  classical
  induction m with
  | zero =>
    refine ⟨PUnit.{u + 1}, inferInstance, fun _ ↦ ⊤, ?_, ⟨coveringNerveSkeletonZeroElim _ F⟩⟩
    ext x
    simp [hBasis.toOpen_top]
  | succ m ih =>
    have hmLe : m ≤ n := by omega
    obtain ⟨I, hLinI, s, hsCover, ⟨η⟩⟩ := ih (by omega)
    let : LinearOrder I := hLinI
    -- For each `(m + 1)`-element subset `A₀ ⊆ I`, use local `n`-connectivity on `U(A₀)` to obtain
    -- an open cover `{V A₀ β}` in `B` on which the boundary `boundaryOfFinset s A₀ ≫ η` fills:
    have hLocalFill (A₀ : { S : Finset I // S.card = m + 1 }) :
        ∃ (ι : Type u) (V : ι → B) (hV : ∀ β, V β ≤ interOfFinset s A₀),
          (toOpen (interOfFinset s A₀) : Set X) ⊆ ⋃ β, (toOpen (V β) : Set X) ∧
          ∀ β, ∃ h : (Δ[m] : SSet.{u}) ⟶ F.obj (op (V β)),
            (SSet.boundary m).ι ≫ h =
              (boundaryOfFinset s A₀ ≫ η.app (op (interOfFinset s A₀))) ≫
                F.map (homOfLE (hV β)).op :=
      hConn (interOfFinset s A₀) m hmLe (boundaryOfFinset s A₀ ≫ η.app (op (interOfFinset s A₀)))
    choose ι V hVLe hVCover hFill using hLocalFill
    -- Check that `(⋂ a ∈ A₀.1, (toOpen (s a) : Set X)) = (toOpen (interOfFinset s A₀) : Set X)`:
    have hInterEq (A₀ : { S : Finset I // S.card = m + 1 }) :
        (⋂ a ∈ A₀.1, (toOpen (s a) : Set X)) = (toOpen (interOfFinset s A₀) : Set X) := by
      have hGen : ∀ (S : Finset I) (hS : S.Nonempty),
          (⋂ a ∈ S, (toOpen (s a) : Set X)) = (toOpen (S.inf' hS s) : Set X) := by
        intro S hS
        induction hS using Finset.Nonempty.cons_induction with
        | singleton a => simp
        | cons a S ha hS ihS =>
          rw [Finset.inf'_cons hS, hBasis.toOpen_inf, ← ihS]
          ext x
          simp
      exact hGen A₀.1 (Finset.card_pos.mp (by omega))
    -- Apply HTT Lemma 7.2.3.5 (`exists_refinement_of_inter_covers`):
    obtain ⟨W₀, π, hW₀o, hW₀Cover, hW₀Sub, hW₀Inter⟩ :=
      exists_refinement_of_inter_covers
        (fun i : I ↦ (toOpen (s i) : Set X))
        (fun i ↦ (toOpen (s i)).isOpen)
        hsCover
        ι
        (fun A₀ β ↦ (toOpen (V A₀ β) : Set X))
        (fun A₀ β ↦ (toOpen (V A₀ β)).isOpen)
        (fun A₀ ↦ (hInterEq A₀).symm ▸ hVCover A₀)
    -- Refine `{W₀ x}` into a same-index cover `W : X → B` in our basis `B`:
    obtain ⟨W, hWCover, hWSub₀⟩ := hBasis.refine_cover X W₀ hW₀o hW₀Cover
    have hWLeS (x : X) : W x ≤ s (π x) :=
      (hBasis.le_iff (W x) (s (π x))).2 ((hWSub₀ x).trans (hW₀Sub x))
    -- Equip `X` with a lexicographic linear order making `π : X →o I` monotone:
    let linAux : LinearOrder X := linearOrderOfSTO WellOrderingRel
    let linX : LinearOrder X := pullbackLexLinearOrder linAux π
    let : LinearOrder X := linX
    let πHom : X →o I := ⟨π, monotone_of_pullbackLexLinearOrder linAux π⟩
    -- Pull `η` back along `πHom` to `η' : coveringNerveSkeleton W m ⟶ F`:
    let η' : coveringNerveSkeleton W m ⟶ F :=
      coveringNerveSkeleton_map_of_le πHom hWLeS m ≫ η
    -- For every `(m + 1)`-element subset `T ⊆ X`, construct a filler `τ T : Δ[m] ⟶ F(W(T))`:
    have hFillerT (T : { S : Finset X // S.card = m + 1 }) :
        ∃ g : (Δ[m] : SSet.{u}) ⟶ F.obj (op (interOfFinset W T)),
          (SSet.boundary m).ι ≫ g = boundaryOfFinset W T ≫ η'.app (op (interOfFinset W T)) := by
      let fEmb : Fin (m + 1) → X := fun j ↦ T.1.orderEmbOfFin T.2 j
      by_cases hInj : Function.Injective (π ∘ fEmb)
      · -- Case 1: `π` is injective on `T`, so Lemma 7.2.3.5 applies:
        have hInterWSub : (toOpen (interOfFinset W T) : Set X) ⊆
            ⋂ j : Fin (m + 1), W₀ (fEmb j) := by
          intro y hy
          refine Set.mem_iInter.mpr fun j ↦ hWSub₀ (fEmb j) ?_
          exact (hBasis.le_iff _ _).1 (interOfFinset_le W T (Finset.orderEmbOfFin_mem T.1 T.2 j)) hy
        let A₀ : { S : Finset I // S.card = m + 1 } :=
          ⟨@Finset.image (Fin (m + 1)) I (fun a b ↦ Classical.propDecidable (a = b))
              (π ∘ fEmb) Finset.univ, by
            rw [@Finset.card_image_of_injective _ _ _ (fun a b ↦ Classical.propDecidable (a = b))
              _ hInj, Finset.card_fin]⟩
        have hStep : (⋂ i : Fin (m + 1), W₀ (fEmb i)) = ∅ ∨
            ∃ β : ι A₀, (⋂ i : Fin (m + 1), W₀ (fEmb i)) ⊆ (toOpen (V A₀ β) : Set X) :=
          hW₀Inter fEmb hInj
        rcases hStep with hEmpty | ⟨β, hSubV⟩
        · -- Subcase 1a: `interOfFinset W T = ⊥`, use contractibility of `F(⊥)`:
          have hWTEmpty : (toOpen (interOfFinset W T) : Set X) = ∅ :=
            Set.subset_empty_iff.mp (hEmpty ▸ hInterWSub)
          have hWTEqBot : interOfFinset W T = ⊥ :=
            le_antisymm ((hBasis.le_iff _ ⊥).2 (by rw [hWTEmpty, hBasis.toOpen_bot])) bot_le
          have hRLP : (monomorphisms SSet.{u}).rlp (terminal.from (F.obj (op (interOfFinset W T)))) := by
            rw [hWTEqBot]
            exact hBotRLP
          exact exists_extension_of_rlp_terminal hRLP (SSet.boundary m).ι
            (boundaryOfFinset W T ≫ η'.app (op (interOfFinset W T)))
        · -- Subcase 1b: `interOfFinset W T ≤ V A₀ β`, restrict the prechosen filler `hFill A₀ β`:
          have hLeV : interOfFinset W T ≤ V A₀ β :=
            (hBasis.le_iff _ _).2 (hInterWSub.trans hSubV)
          obtain ⟨hβ, hhβ⟩ := hFill A₀ β
          refine ⟨hβ ≫ F.map (homOfLE hLeV).op, ?_⟩
          rw [← Category.assoc, hhβ, Category.assoc, Category.assoc, ← F.map_comp]
          have hLeA₀ : interOfFinset W T ≤ interOfFinset s A₀ := hLeV.trans (hVLe A₀ β)
          have hCompEq : (homOfLE (hVLe A₀ β)).op ≫ (homOfLE hLeV).op = (homOfLE hLeA₀).op :=
            Subsingleton.elim _ _
          rw [hCompEq]
          -- Show `boundaryOfFinset W T ≫ η' = boundaryOfFinset s A₀ ≫ η ≫ F(W(T) ≤ U(A₀))`:
          have hNatη := η.naturality (homOfLE hLeA₀).op
          -- `boundaryOfFinset W T ≫ (coveringNerveSkeleton_map_of_le πHom hWLeS m).app (op (interOfFinset W T))`
          -- equals `boundaryOfFinset s A₀ ≫ (coveringNerveSkeleton s m).map (homOfLE hLeA₀).op`:
          have hBdryComm :
              boundaryOfFinset W T ≫
                  (coveringNerveSkeleton_map_of_le πHom hWLeS m).app (op (interOfFinset W T)) =
                boundaryOfFinset s A₀ ≫
                  (coveringNerveSkeleton s m).map (homOfLE hLeA₀).op := by
            apply NatTrans.ext
            funext q
            apply ConcreteCategory.hom_ext
            intro α
            apply Subtype.ext
            apply (orderedSimplexEquiv q.unop).injective
            ext k
            have hStrict : StrictMono (π ∘ fEmb) :=
              (πHom.monotone.comp (T.1.orderEmbOfFin T.2).monotone).strictMono_of_injective hInj
            have hEmbEq : (A₀.1.orderEmbOfFin A₀.2 : Fin (m + 1) → I) = π ∘ fEmb := by
              have hEmb' : A₀.1.orderEmbOfFin A₀.2 =
                  OrderEmbedding.ofStrictMono (π ∘ fEmb) hStrict :=
                (Finset.orderEmbOfFin_unique' A₀.2
                  (f := OrderEmbedding.ofStrictMono (π ∘ fEmb) hStrict)
                  (fun j ↦ (@Finset.mem_image _ _ (fun a b ↦ Classical.propDecidable (a = b))
                    _ _ _).mpr ⟨j, Finset.mem_univ _, rfl⟩)).symm
              exact congrArg DFunLike.coe hEmb'
            change (π ∘ fEmb) (stdSimplex.asOrderHom α.1 k) =
              (A₀.1.orderEmbOfFin A₀.2) (stdSimplex.asOrderHom α.1 k)
            exact congrFun hEmbEq.symm (stdSimplex.asOrderHom α.1 k)
          change (boundaryOfFinset s A₀ ≫ η.app (op (interOfFinset s A₀))) ≫
              F.map (homOfLE hLeA₀).op =
            boundaryOfFinset W T ≫
              ((coveringNerveSkeleton_map_of_le πHom hWLeS m).app (op (interOfFinset W T)) ≫
                η.app (op (interOfFinset W T)))
          rw [Category.assoc, ← hNatη, ← Category.assoc, ← hBdryComm, Category.assoc]
      · -- Case 2: `π` is NOT injective on `T`, so `π ∘ fEmb` already lands in `coveringNerveSkeleton s m`:
        have hCardDrop : (Finset.univ.image (π ∘ fEmb)).card ≤ m := by
          have hLt : (Finset.univ.image (π ∘ fEmb)).card < (Finset.univ : Finset (Fin (m + 1))).card := by
            by_contra hNotLt
            have hGe : (Finset.univ : Finset (Fin (m + 1))).card ≤
                (Finset.univ.image (π ∘ fEmb)).card := Nat.le_of_not_lt hNotLt
            have hEq : (Finset.univ.image (π ∘ fEmb)).card = (Finset.univ : Finset (Fin (m + 1))).card :=
              le_antisymm Finset.card_image_le hGe
            have hInjOn := Finset.injOn_of_card_image_eq hEq
            exact hInj fun i j hij ↦ hInjOn (Finset.mem_univ i) (Finset.mem_univ j) hij
          rw [Finset.card_fin] at hLt
          omega
        let mapToSkel : (Δ[m] : SSet.{u}) ⟶
            (coveringNerveSkeleton s m).obj (op (interOfFinset W T)) :=
          { app q := TypeCat.ofHom fun α ↦
              ⟨((coveringNervePresheaf_map_of_le πHom hWLeS).app (op (interOfFinset W T))).app q
                  ((simplexOfFinset W T).app q α), by
                have hSub : coveringNerveVerts
                    (((coveringNervePresheaf_map_of_le πHom hWLeS).app (op (interOfFinset W T))).app q
                      ((simplexOfFinset W T).app q α)) ⊆
                    Finset.univ.image (π ∘ fEmb) := by
                  intro a ha
                  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
                  exact Finset.mem_image.mpr ⟨stdSimplex.asOrderHom α k, Finset.mem_univ _, rfl⟩
                exact (Finset.card_le_card hSub).trans hCardDrop⟩
            naturality q₂ q₁ f := by
              apply ConcreteCategory.hom_ext
              intro α
              apply Subtype.ext
              apply (orderedSimplexEquiv q₁.unop).injective
              ext k
              rfl }
        refine ⟨mapToSkel ≫ η.app (op (interOfFinset W T)), ?_⟩
        apply NatTrans.ext
        funext q
        apply ConcreteCategory.hom_ext
        intro α
        change (η.app (op (interOfFinset W T))).app q _ =
          (η.app (op (interOfFinset W T))).app q _
        congr 1
    choose τ hτ using hFillerT
    exact ⟨X, linX, W, hWCover, ⟨extendCoveringNerveSkeleton W η' τ hτ⟩⟩

/-- **Maps from the nerve of a cover.** Let `X` be a paracompact normal space of covering dimension
`≤ n` and let `B` be a refinable open basis of `X`. Let `F` be a locally `n`-connective simplicial
presheaf on `B`, not necessarily a sheaf, such that all maps to `F(⊥)` extend along monomorphisms.
Then there is a cover `W : I → B` of `X` with a map from its covering nerve to `F`. This is the part
of the proof of HTT Theorem 7.2.3.6 which does not use descent. -/
theorem exists_coveringNerve_hom {X : Type u} [TopologicalSpace X]
    [NormalSpace X] [ParacompactSpace X] {n : ℕ} (hDim : HasCoveringDimLE X n)
    {B : Type u} [SemilatticeInf B] [BoundedOrder B] {toOpen : B → Opens X}
    (hBasis : IsRefinableOpenBasis B toOpen) {F : Bᵒᵖ ⥤ SSet.{u}}
    (hBotRLP : (monomorphisms SSet.{u}).rlp (terminal.from (F.obj (op ⊥))))
    (hConn : IsLocallyConnective toOpen F n) :
    ∃ (I : Type u) (_ : LinearOrder I) (W : I → B),
      (⋃ i, (toOpen (W i) : Set X)) = Set.univ ∧ Nonempty (coveringNervePresheaf W ⟶ F) := by
  classical
  -- Step 1: By induction up to `m = n + 1`, get a cover `s : I → B` and `η : N_s^{(n)} ⟶ F`:
  obtain ⟨I, hLinI, s, hsCover, ⟨η⟩⟩ :=
    exists_coveringNerveSkeleton_hom hBasis hBotRLP hConn (n + 1) (le_refl _)
  let : LinearOrder I := hLinI
  -- Step 2: Refine `s` using `HasCoveringDimLE X n` to a same-index open cover `V₀` of order `≤ n + 1`:
  obtain ⟨V₀, hV₀o, hV₀Cover, hV₀Sub, hV₀Order⟩ :=
    hDim I (fun i ↦ (toOpen (s i) : Set X)) (fun i ↦ (toOpen (s i)).isOpen) hsCover
  -- Step 3: Refine `V₀` to a same-index cover `W : I → B` in our basis `B` (preserving order `≤ n + 1`):
  obtain ⟨W, hWCover, hWSub₀⟩ := hBasis.refine_cover I V₀ hV₀o hV₀Cover
  have hWLeS (i : I) : W i ≤ s i :=
    (hBasis.le_iff (W i) (s i)).2 ((hWSub₀ i).trans (hV₀Sub i))
  have hWOrder : HasCoverOrderLE (fun i ↦ (toOpen (W i) : Set X)) n :=
    hV₀Order.subset hWSub₀
  -- Step 4: Pull `η` back along `id : I →o I` to `N_W^{(n)} ⟶ F`, then extend to `N_W ⟶ F`:
  let ηW : coveringNerveSkeleton W (n + 1) ⟶ F :=
    coveringNerveSkeleton_map_of_le OrderHom.id hWLeS (n + 1) ≫ η
  exact ⟨I, hLinI, W, hWCover,
    exists_coveringNerve_hom_of_skeleton_of_orderLE hBasis hWOrder hBotRLP ηW⟩

/-- **Toward HTT Theorem 7.2.3.6 (general refinable-basis form).** Let `X` be a paracompact normal
(in particular paracompact Hausdorff) topological space of covering dimension `≤ n`
(`HasCoveringDimLE X n`), and let `B` be a finite-intersection-closed open basis of `X` admitting
same-index open-cover refinements (`IsRefinableOpenBasis B toOpen`). Then every projectively fibrant
simplicial sheaf `F : Bᵒᵖ ⥤ SSet.{u}` that is locally `n`-connective admits a global section:
`Nonempty ((F.obj (op ⊤)) _⦋0⦌)`. -/
theorem homotopyDim_le_of_hasCoveringDimLE {X : Type u} [TopologicalSpace X]
    [NormalSpace X] [ParacompactSpace X] {n : ℕ} (hDim : HasCoveringDimLE X n)
    {B : Type u} [SemilatticeInf B] [BoundedOrder B] {toOpen : B → Opens X}
    (hBasis : IsRefinableOpenBasis B toOpen)
    (F : Bᵒᵖ ⥤ SSet.{u})
    (hFib : ∀ V : B, (F.obj (op V)).KanComplex)
    (hSheaf : IsSimplicialPresheafSheaf (openCoverCoverage toOpen) F)
    (hConn : IsLocallyConnective toOpen F n) :
    Nonempty ((F.obj (op ⊤)) _⦋0⦌) := by
  -- Steps 1–4: a cover `W : I → B` with a map `ηFull : N_W ⟶ F`:
  obtain ⟨I, hLinI, W, hWCover, ⟨ηFull⟩⟩ := exists_coveringNerve_hom hDim hBasis
    (rlp_monomorphisms_terminalFrom_bot hBasis.toOpen_bot F hFib hSheaf) hConn
  let : LinearOrder I := hLinI
  -- Step 5: `ηFull : N_W ⟶ F` gives a vertex of `coveringNerveEval F W`:
  let vEval : (coveringNerveEval F W) _⦋0⦌ :=
    { app V :=
        { app q := TypeCat.ofHom fun p ↦ (ηFull.app V).app q p.1
          naturality q₂ q₁ f := by
            ext p
            exact ConcreteCategory.congr_hom ((ηFull.app V).naturality f) p.1 }
      naturality V₂ V₁ g := by
        ext q p
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (ηFull.naturality g) q) p.1 }
  -- Step 6: Since `F` is a sheaf, `coveringNerveRestriction F (fun _ ↦ le_top)` is a geometric weak
  -- equivalence, hence a bijection on `π₀`; since `coveringNerveEval F W` has a vertex, so does `F(⊤)`:
  let S : Set B := Set.ofPred fun V : B ↦ ∃ i : I, V ≤ W i
  have hS : IsLowerSet S := fun _ _ hle ⟨i, hi⟩ ↦ ⟨i, hle.trans hi⟩
  have hU : ∀ V ∈ S, V ≤ (⊤ : B) := fun _ _ ↦ le_top
  have hGen : GeneratesCoveringSieve W S := fun _ ↦ Iff.rfl
  have hCov : openCoverCoverage toOpen ⊤ S := by
    intro x _
    have hx : x ∈ ⋃ i, (toOpen (W i) : Set X) := by rw [hWCover]; trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨W i, Set.mem_iUnion.mpr ⟨⟨i, le_rfl⟩, hi⟩⟩
  have hFAll : ∀ V : Bᵒᵖ, (F.obj V).KanComplex := fun V ↦ hFib V.unop
  have hWE : simplicialGeometricWeakEquivalences
      (coveringNerveRestriction F (fun i ↦ hU (W i) ((hGen (W i)).2 ⟨i, le_rfl⟩))) :=
    (isLocalAtCoveringSieve_iff_coveringNerveRestriction F hFAll hS hU hGen).1
      (hSheaf ⊤ S hS hU hCov)
  have hBij : Function.Bijective
      (mapπ₀ (coveringNerveRestriction F (fun i ↦ hU (W i) ((hGen (W i)).2 ⟨i, le_rfl⟩)))) :=
    (isIso_iff_bijective _).1 (simplicialGeometricWeakEquivalences_invertedBy_components _ hWE)
  obtain ⟨c, _⟩ := hBij.2 (π₀.mk vEval)
  obtain ⟨v, _⟩ := π₀.mk_surjective c
  exact ⟨v⟩

/-- **Toward HTT Theorem 7.2.3.6 (strict simplicial-presheaf engine on `ParacompactOpenBasis X` for
paracompact normal spaces).** Uses the weaker refinement record `IsRefinableOpenBasis` (which does
not require `T1Space`/`T2Space`; see `homotopyDim_le_of_hasCoveringDimLE_paracompactHausdorff` for
the paracompact Hausdorff case where `ParacompactOpenBasis X` is a genuine topological basis). -/
theorem homotopyDim_le_of_hasCoveringDimLE_paracompactOpenBasis {X : Type u} [TopologicalSpace X]
    [NormalSpace X] [ParacompactSpace X] {n : ℕ} (hDim : HasCoveringDimLE X n)
    (F : (ParacompactOpenBasis X)ᵒᵖ ⥤ SSet.{u})
    (hFib : ∀ V : ParacompactOpenBasis X, (F.obj (op V)).KanComplex)
    (hSheaf : IsSimplicialPresheafSheaf (openCoverCoverage ParacompactOpenBasis.toOpen) F)
    (hConn : IsLocallyConnective ParacompactOpenBasis.toOpen F n) :
    Nonempty ((F.obj (op ⊤)) _⦋0⦌) :=
  homotopyDim_le_of_hasCoveringDimLE hDim (isRefinableOpenBasis_paracompactOpenBasis X)
    F hFib hSheaf hConn

/-- **Toward HTT Theorem 7.2.3.6 (strict simplicial-presheaf engine on the Hausdorff topological
basis `ParacompactOpenBasis X` of HTT Proposition 7.1.1.1).** Under
`[T2Space X] [ParacompactSpace X]`, `paracompactOpenBasis X` is a genuine topological basis
(`isTopologicalBasis_paracompactOpenBasis`) and every locally `n`-connective projectively fibrant
simplicial sheaf on `ParacompactOpenBasis X` admits a global section
`Nonempty ((F.obj (op ⊤)) _⦋0⦌)`. -/
theorem homotopyDim_le_of_hasCoveringDimLE_paracompactHausdorff {X : Type u} [TopologicalSpace X]
    [T2Space X] [ParacompactSpace X] {n : ℕ} (hDim : HasCoveringDimLE X n)
    (F : (ParacompactOpenBasis X)ᵒᵖ ⥤ SSet.{u})
    (hFib : ∀ V : ParacompactOpenBasis X, (F.obj (op V)).KanComplex)
    (hSheaf : IsSimplicialPresheafSheaf (openCoverCoverage ParacompactOpenBasis.toOpen) F)
    (hConn : IsLocallyConnective ParacompactOpenBasis.toOpen F n) :
    IsTopologicalBasis (paracompactOpenBasis X) ∧ Nonempty ((F.obj (op ⊤)) _⦋0⦌) :=
  ⟨isTopologicalBasis_paracompactOpenBasis,
   homotopyDim_le_of_hasCoveringDimLE_paracompactOpenBasis hDim F hFib hSheaf hConn⟩

/-- **Toward HTT Theorem 7.2.3.6 (empty space, homotopy dimension `≤ -1`).** On an empty space `X`,
`⊤ = ⊥` in any refinable open basis `B`, so every projectively fibrant simplicial sheaf `F` has
weakly contractible (in particular nonempty) global sections `F(⊤)` without any connectivity
hypothesis. -/
theorem homotopyDim_empty {X : Type u} [TopologicalSpace X] [IsEmpty X]
    {B : Type u} [SemilatticeInf B] [BoundedOrder B] {toOpen : B → Opens X}
    (hBasis : IsRefinableOpenBasis B toOpen)
    (F : Bᵒᵖ ⥤ SSet.{u})
    (hFib : ∀ V : B, (F.obj (op V)).KanComplex)
    (hSheaf : IsSimplicialPresheafSheaf (openCoverCoverage toOpen) F) :
    (monomorphisms SSet.{u}).rlp (terminal.from (F.obj (op ⊤))) ∧
      Nonempty ((F.obj (op ⊤)) _⦋0⦌) := by
  have hTopBot : (⊤ : B) = ⊥ := by
    apply le_antisymm _ bot_le
    rw [hBasis.le_iff, hBasis.toOpen_top, hBasis.toOpen_bot]
    intro x _
    exact (IsEmpty.false x).elim
  have hRLP : (monomorphisms SSet.{u}).rlp (terminal.from (F.obj (op ⊤))) := by
    rw [hTopBot]
    exact rlp_monomorphisms_terminalFrom_bot hBasis.toOpen_bot F hFib hSheaf
  refine ⟨hRLP, ?_⟩
  let emptyToTop : (∂Δ[0] : SSet.{u}) ⟶ F.obj (op ⊤) :=
    { app _ := TypeCat.ofHom fun α ↦
        (α.2 fun j ↦ ⟨0, Fin.ext ((Nat.lt_one_iff.mp (Fin.isLt _)).trans
          (Nat.lt_one_iff.mp (Fin.isLt _)).symm)⟩).elim
      naturality _ _ _ := by
        apply ConcreteCategory.hom_ext
        intro α
        exact (α.2 fun j ↦ ⟨0, Fin.ext ((Nat.lt_one_iff.mp (Fin.isLt _)).trans
          (Nat.lt_one_iff.mp (Fin.isLt _)).symm)⟩).elim }
  obtain ⟨h, _⟩ := exists_extension_of_rlp_terminal hRLP (SSet.boundary 0).ι emptyToTop
  exact ⟨SSet.yonedaEquiv h⟩

/-- **Toward HTT Theorem 7.2.3.6 (on `Opens X`).** For any paracompact Hausdorff (more generally
paracompact normal) topological space `X` of covering dimension `≤ n`, every locally `n`-connective
projectively fibrant simplicial sheaf on `Opens X` has a global section
`Nonempty ((F.obj (op ⊤)) _⦋0⦌)`. -/
theorem homotopyDim_le_of_hasCoveringDimLE_opens {X : Type u} [TopologicalSpace X]
    [NormalSpace X] [ParacompactSpace X] {n : ℕ} (hDim : HasCoveringDimLE X n)
    (F : (Opens X)ᵒᵖ ⥤ SSet.{u})
    (hFib : ∀ V : Opens X, (F.obj (op V)).KanComplex)
    (hSheaf : IsSimplicialPresheafSheaf (openCoverCoverage id) F)
    (hConn : IsLocallyConnective id F n) :
    Nonempty ((F.obj (op ⊤)) _⦋0⦌) :=
  homotopyDim_le_of_hasCoveringDimLE hDim (isRefinableOpenBasis_opens X)
    F hFib hSheaf hConn

end

end HigherToposTheory
