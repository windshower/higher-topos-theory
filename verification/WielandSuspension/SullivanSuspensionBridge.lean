import TorsionBatchAssembly
import HigherToposTheory.Chapter1.CubeBoundarySphere
import HigherToposTheory.Chapter1.DiskBoundaryQuotient
import HigherToposTheory.Chapter1.HomotopyGroupBasepointPaths
import HigherToposTheory.Chapter1.CompactlyGeneratedProducts
import HigherToposTheory.Chapter1.RealizationCompactlyGenerated
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Analysis.Convex.Contractible

/-!
# Pointed Suspension and Sphere-Smash Bridge for the HTT Warning 7.2.2.31 Sullivan Premise

Bridges the ordinary based nullhomotopy tests on `|B(ℤ/p)|` and its iterated reduced suspensions
`Σ^m |B(ℤ/p)|` (and equivalently the Euclidean sphere smash products `S^m ∧ |B(ℤ/p)|` at any
sphere basepoint, or the relative cube-boundary smash pairs `(I^m × |B(ℤ/p)|, ∂I^m × |B(ℤ/p)| ∪ I^m × {b₀})`)
to the literal weak contractibility premise `hS` on the actual based compact-open mapping space
`basedMaps (realizedVertex (B p) (b p)) (basepoint p)` consumed by
`WielandCoefficientIntegration.obstruction` and `TorsionBatchAssembly.obstruction_of_sullivan`.

## Main verified components

1. **Compact-Hausdorff × compactly-generated compact-open adjunction** (`compactOpenAdjEquiv`,
   `basedMapsAdjEquiv`, `basedMapsHomotopyRelEquiv`): works directly for the ordinary compact-open
   topology on `C(X, Y)` and ordinary product topology `K × X` whenever `K` is compact Hausdorff
   and `X` is `UCompactlyGeneratedSpace` (such as any simplicial realization `|B|`, including
   `|B(ℤ/p)|`, which is NOT locally compact).
2. **Ordinary vs. compactly generated mapping topology comparison** (`cgBasedMaps`, `cgBasedMapsCG`,
   `cgBasedMapsToBasedMaps_isWeakHomotopyEquivalence`): shows that refining the compact-open
   subspace topology to the compactly generated function-space topology (or compactly generating the
   based subspace) induces an isomorphism on singular complexes and a weak homotopy equivalence.
3. **Collapse quotients, iterated reduced suspensions, and Euclidean sphere smashes**
   (`iteratedReducedSuspHomeoCubeSmash`, `cubeSmashHomeoSphereSmash`,
   `iteratedReducedSuspHomeoSphereSmash`): canonical pointed homeomorphisms for all `m : ℕ`, all
   pointed spaces `P`, and all sphere basepoints `o : EuclideanSphere m`, proved via
   `IsQuotientMap.continuous_lift_prod_right` and `IsProperMap.prodMap`.
4. **Full all-degree bridge with basepoint transport** (`basedMaps_weakContractible_iff_iteratedReducedSusp`,
   `basedMaps_weakContractible_iff_sphereSmash`, `pointedMappingFiber_weaklyContractible_tfae`,
   `hS_iff_iteratedReducedSusp_nullity`, `hS_iff_sphereSmash_nullity`): handles both `π₀` and all
   higher homotopy groups `π_{n+1}` at every basepoint (transported to `constBased x₀ y₀` via
   `homotopyGroupEquivOfPath`), and plugs directly into `TorsionBatchAssembly.obstruction_of_sullivan`.
5. **Real test consumers & variance/necessity witnesses**:
   - Unconditional positive consumer on actual `|B(ℤ/p)|` into a convex target (`ℝ³`).
   - Unconditional necessity of higher degrees `m ≥ 1` on the literal `coefficient p` (for `X = S¹`,
     `m = 0` holds by simple connectivity while `m = 1` fails via `bottomClass p ≠ 1`).
   - Unconditional necessity of the basepoint constraint on actual `|B(ℤ/p)| → coefficient p`
     (the unbased compact-open mapping space `C(|B(ℤ/p)|, coefficient p)` is NOT weakly contractible).
   - Unconditional falsifiability of the `m = 0` nullity test on actual `|B(ℤ/2)|` into `|K(ℤ/2, 2)|`
     via the carry 2-cocycle.
   - Contravariant source and covariant target functoriality of the suspension/smash nullity tests.

## Scope boundary

This module does **not** prove the Sullivan conjecture (`hS`) for `WielandPowerAttachment.space p`.
It proves the exact topological/homotopical equivalence between the literal Book premise `hS` and
the standard iterated-reduced-suspension / sphere-smash based nullity tests, and feeds those tests
directly into `TorsionBatchAssembly.obstruction_of_sullivan`.
-/

open CategoryTheory Limits MonoidalCategory Opposite SSet Topology Metric Set
open SSet.HomotopyCategory (homMk)
open HigherToposTheory HigherToposTheory.PointedCompactOpen
open HigherToposTheory.WielandProfiniteSite HigherToposTheory.SphereAttachment
open HigherToposTheory.CubeBoundarySphere HigherToposTheory.DiskBoundaryQuotient
open HigherToposTheory.SimplicialEilenbergMacLane
open LeanFormalizations.Quasicategories (IsFinal)
open WielandCoefficientIntegration
open scoped Simplicial Topology unitInterval RealInnerProductSpace

namespace SullivanSuspensionBridge

noncomputable section

universe u v w

/-! ## Section 1: Compact-Hausdorff × Compactly-Generated Compact-Open Adjunction -/

section CompactOpenAdjunction

variable {K : Type 0} [TopologicalSpace K] [CompactSpace K] [T2Space K]
variable {X : Type u} [TopologicalSpace X] [UCompactlyGeneratedSpace.{u} X]
variable {Y : Type u} [TopologicalSpace Y]

/-- If `K` is compact Hausdorff (`Type 0`) and `X` is compactly generated (`Type u`),
then the ordinary product `K × X` is compactly generated. -/
theorem uCompactlyGeneratedSpace_prod_of_compactHausdorff :
    UCompactlyGeneratedSpace.{u} (K × X) := by
  let e : (ULift.{u} K × X) ≃ₜ (K × X) :=
    Homeomorph.ulift.prodCongr (Homeomorph.refl X)
  have hU : UCompactlyGeneratedSpace.{u} (ULift.{u} K × X) :=
    compactlyGenerated_prod_of_compactHausdorff (ULift.{u} K) X
  apply uCompactlyGeneratedSpace_of_continuous_maps
  intro Z _ g hg
  have hcomp : Continuous (g ∘ e) := by
    apply continuous_from_uCompactlyGeneratedSpace
    intro L p
    exact hg L ((⟨e, e.continuous⟩ : C(_, _)).comp p)
  have heq : g = (g ∘ e) ∘ e.symm := by
    funext z
    simp
  rw [heq]
  exact hcomp.comp e.symm.continuous

/-- Uncurrying a continuous map `K → C(X, Y)` (ordinary compact-open topology) gives a
continuous map on the ordinary product `K × X` whenever `K` is compact Hausdorff and `X` is
compactly generated, without requiring `X` to be locally compact. -/
def compactOpenUncurry (g : C(K, C(X, Y))) : C(K × X, Y) where
  toFun p := g p.1 p.2
  continuous_toFun := by
    let : UCompactlyGeneratedSpace.{u} (K × X) := uCompactlyGeneratedSpace_prod_of_compactHausdorff
    apply continuous_from_uCompactlyGeneratedSpace
    intro L p
    let pK : C(L, K) := ⟨fun l => (p l).1, continuous_fst.comp p.continuous⟩
    let pX : C(L, X) := ⟨fun l => (p l).2, continuous_snd.comp p.continuous⟩
    have hpre : Continuous (fun l : L => (g (pK l)).comp pX) :=
      (ContinuousMap.continuous_precomp pX).comp (g.continuous.comp pK.continuous)
    have heval : Continuous (fun l : L => ((g (pK l)).comp pX) l) :=
      hpre.eval continuous_id
    exact heval

@[simp]
theorem compactOpenUncurry_apply (g : C(K, C(X, Y))) (p : K × X) :
    compactOpenUncurry g p = g p.1 p.2 := rfl

/-- Exact exponential bijection `C(K, C(X, Y)) ≃ C(K × X, Y)` for compact Hausdorff `K`
and compactly generated `X`, using the literal ordinary compact-open and product topologies. -/
def compactOpenAdjEquiv : C(K, C(X, Y)) ≃ C(K × X, Y) where
  toFun := compactOpenUncurry
  invFun := ContinuousMap.curry
  left_inv g := by
    ext k x
    rfl
  right_inv F := by
    ext p
    rfl

@[simp]
theorem compactOpenAdjEquiv_apply (g : C(K, C(X, Y))) (p : K × X) :
    compactOpenAdjEquiv g p = g p.1 p.2 := rfl

@[simp]
theorem compactOpenAdjEquiv_symm_apply (F : C(K × X, Y)) (k : K) (x : X) :
    compactOpenAdjEquiv.symm F k x = F (k, x) := rfl

/-- The constant based map `x ↦ y₀` as an element of `basedMaps x₀ y₀`. -/
def constBased {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (x₀ : X) (y₀ : Y) :
    basedMaps (X := TopCat.of X) (Y := TopCat.of Y) x₀ y₀ :=
  ⟨ContinuousMap.const X y₀, rfl⟩

@[simp]
theorem constBased_val_apply {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (x₀ : X) (y₀ : Y) (x : X) :
    (constBased x₀ y₀).val x = y₀ := rfl

/-- The smash-boundary subset `(A × X) ∪ (K × {x₀})` inside `K × X`. -/
def smashBoundary {K : Type v} {X : Type u} (A : Set K) (x₀ : X) : Set (K × X) :=
  { p | p.1 ∈ A ∨ p.2 = x₀ }

/-- Exact bijection between continuous families `K → basedMaps x₀ y₀` and continuous maps
`K × X → Y` sending `K × {x₀}` to `y₀`. -/
def basedMapsAdjEquiv (x₀ : X) (y₀ : Y) :
    C(K, basedMaps (X := TopCat.of X) (Y := TopCat.of Y) x₀ y₀) ≃
      { F : C(K × X, Y) // ∀ k : K, F (k, x₀) = y₀ } where
  toFun g :=
    let valMap : C(basedMaps (X := TopCat.of X) (Y := TopCat.of Y) x₀ y₀, C(X, Y)) :=
      ⟨Subtype.val, continuous_subtype_val⟩
    ⟨compactOpenAdjEquiv (valMap.comp g), fun k => (g k).property⟩
  invFun F :=
    ⟨fun k => ⟨compactOpenAdjEquiv.symm F.val k, F.property k⟩,
      (compactOpenAdjEquiv.symm F.val).continuous.subtype_mk F.property⟩
  left_inv g := by
    apply ContinuousMap.ext
    intro k
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    rfl
  right_inv F := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro p
    rfl

@[simp]
theorem basedMapsAdjEquiv_val_apply (x₀ : X) (y₀ : Y)
    (g : C(K, basedMaps (X := TopCat.of X) (Y := TopCat.of Y) x₀ y₀)) (p : K × X) :
    (basedMapsAdjEquiv x₀ y₀ g).val p = (g p.1).val p.2 := rfl

@[simp]
theorem basedMapsAdjEquiv_symm_apply (x₀ : X) (y₀ : Y)
    (F : { F : C(K × X, Y) // ∀ k : K, F (k, x₀) = y₀ }) (k : K) (x : X) :
    ((basedMapsAdjEquiv x₀ y₀).symm F k).val x = F.val (k, x) := rfl

/-- Relative boundary restriction: maps `K → basedMaps x₀ y₀` sending `A ⊆ K` to `constBased x₀ y₀`
correspond bijectively to maps `K × X → Y` sending `(A × X) ∪ (K × {x₀})` to `y₀`. -/
def basedMapsRelAdjEquiv (A : Set K) (x₀ : X) (y₀ : Y) :
    { g : C(K, basedMaps (X := TopCat.of X) (Y := TopCat.of Y) x₀ y₀) //
        ∀ k ∈ A, g k = constBased x₀ y₀ } ≃
      { F : C(K × X, Y) // ∀ p ∈ smashBoundary A x₀, F p = y₀ } where
  toFun g :=
    ⟨(basedMapsAdjEquiv x₀ y₀ g.val).val, by
      rintro ⟨k, x⟩ (hk | hx)
      · exact congrArg (fun h : basedMaps (X := TopCat.of X) (Y := TopCat.of Y) x₀ y₀ => h.val x)
          (g.property k hk)
      · dsimp at hx
        subst hx
        exact (g.val k).property⟩
  invFun F :=
    ⟨(basedMapsAdjEquiv x₀ y₀).symm ⟨F.val, fun k => F.property (k, x₀) (Or.inr rfl)⟩,
      fun k hk => Subtype.ext (ContinuousMap.ext fun x => F.property (k, x) (Or.inl hk))⟩
  left_inv g := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro k
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    rfl
  right_inv F := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro p
    rfl

/-- Exact relative homotopy bijection: homotopies rel `A` between `g₀, g₁ : C(K, basedMaps x₀ y₀)`
correspond bijectively to homotopies rel `(A × X) ∪ (K × {x₀})` between their uncurried maps. -/
def basedMapsHomotopyRelEquiv (A : Set K) (x₀ : X) (y₀ : Y)
    (g₀ g₁ : C(K, basedMaps (X := TopCat.of X) (Y := TopCat.of Y) x₀ y₀)) :
    g₀.HomotopyRel g₁ A ≃
      (basedMapsAdjEquiv x₀ y₀ g₀).val.HomotopyRel (basedMapsAdjEquiv x₀ y₀ g₁).val
        (smashBoundary A x₀) where
  toFun H :=
    let H' : C((I × K) × X, Y) :=
      (basedMapsAdjEquiv (K := I × K) x₀ y₀ H.toContinuousMap).val
    let reassoc : C(I × (K × X), (I × K) × X) :=
      ⟨fun z => ((z.1, z.2.1), z.2.2),
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
          (continuous_snd.comp continuous_snd)⟩
    { toContinuousMap := H'.comp reassoc
      map_zero_left := fun p => by
        change (H (0, p.1)).val p.2 = (g₀ p.1).val p.2
        exact congrArg (fun h : basedMaps (X := TopCat.of X) (Y := TopCat.of Y) x₀ y₀ => h.val p.2)
          (H.map_zero_left p.1)
      map_one_left := fun p => by
        change (H (1, p.1)).val p.2 = (g₁ p.1).val p.2
        exact congrArg (fun h : basedMaps (X := TopCat.of X) (Y := TopCat.of Y) x₀ y₀ => h.val p.2)
          (H.map_one_left p.1)
      prop' := fun t p hp => by
        rcases hp with hk | hx
        · change (H (t, p.1)).val p.2 = (g₀ p.1).val p.2
          exact congrArg
            (fun h : basedMaps (X := TopCat.of X) (Y := TopCat.of Y) x₀ y₀ => h.val p.2)
            (H.prop' t p.1 hk)
        · rcases p with ⟨k, x⟩
          dsimp at hx
          subst hx
          change (H (t, k)).val x = (g₀ k).val x
          exact (H (t, k)).property.trans (g₀ k).property.symm }
  invFun H :=
    let reassoc : C((I × K) × X, I × (K × X)) :=
      ⟨fun z => (z.1.1, (z.1.2, z.2)),
        (continuous_fst.comp continuous_fst).prodMk
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd)⟩
    let H' : C((I × K) × X, Y) := H.toContinuousMap.comp reassoc
    have hH' : ∀ p : I × K, H' (p, x₀) = y₀ := fun p => by
      change H (p.1, (p.2, x₀)) = y₀
      exact (H.prop' p.1 (p.2, x₀) (Or.inr rfl)).trans (g₀ p.2).property
    let G := (basedMapsAdjEquiv (K := I × K) x₀ y₀).symm ⟨H', hH'⟩
    { toContinuousMap := G
      map_zero_left := fun k => Subtype.ext (ContinuousMap.ext fun x => H.map_zero_left (k, x))
      map_one_left := fun k => Subtype.ext (ContinuousMap.ext fun x => H.map_one_left (k, x))
      prop' := fun t k hk =>
        Subtype.ext (ContinuousMap.ext fun x => H.prop' t (k, x) (Or.inl hk)) }
  left_inv H := by
    apply DFunLike.ext
    intro p
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    rfl
  right_inv H := by
    apply DFunLike.ext
    intro p
    rfl

theorem basedMaps_homotopicRel_iff (A : Set K) (x₀ : X) (y₀ : Y)
    (g₀ g₁ : C(K, basedMaps (X := TopCat.of X) (Y := TopCat.of Y) x₀ y₀)) :
    g₀.HomotopicRel g₁ A ↔
      (basedMapsAdjEquiv x₀ y₀ g₀).val.HomotopicRel (basedMapsAdjEquiv x₀ y₀ g₁).val
        (smashBoundary A x₀) :=
  ⟨fun ⟨H⟩ => ⟨basedMapsHomotopyRelEquiv A x₀ y₀ g₀ g₁ H⟩,
    fun ⟨H⟩ => ⟨(basedMapsHomotopyRelEquiv A x₀ y₀ g₀ g₁).symm H⟩⟩

end CompactOpenAdjunction

section CompactOpenPaths

variable {X : Type u} [TopologicalSpace X] [UCompactlyGeneratedSpace.{u} X]
variable {Y : Type u} [TopologicalSpace Y]

/-- Paths in `basedMaps x₀ y₀` correspond bijectively to based continuous homotopies rel `{x₀}`. -/
def basedMapsPathEquiv (x₀ : X) (y₀ : Y)
    (f g : basedMaps (X := TopCat.of X) (Y := TopCat.of Y) x₀ y₀) :
    Path f g ≃ f.val.HomotopyRel g.val {x₀} where
  toFun γ :=
    { toContinuousMap := (basedMapsAdjEquiv (K := I) x₀ y₀ γ.toContinuousMap).val
      map_zero_left := fun x =>
        congrArg (fun h : basedMaps (X := TopCat.of X) (Y := TopCat.of Y) x₀ y₀ => h.val x)
          γ.source
      map_one_left := fun x =>
        congrArg (fun h : basedMaps (X := TopCat.of X) (Y := TopCat.of Y) x₀ y₀ => h.val x)
          γ.target
      prop' := fun t x hx => by
        rw [Set.mem_singleton_iff.mp hx]
        exact (γ t).property.trans f.property.symm }
  invFun H :=
    have hH : ∀ t : I, H.toContinuousMap (t, x₀) = y₀ := fun t =>
      (H.prop' t x₀ (Set.mem_singleton x₀)).trans f.property
    let γ := (basedMapsAdjEquiv (K := I) x₀ y₀).symm ⟨H.toContinuousMap, hH⟩
    { toContinuousMap := γ
      source' := Subtype.ext (ContinuousMap.ext H.map_zero_left)
      target' := Subtype.ext (ContinuousMap.ext H.map_one_left) }
  left_inv γ := by
    ext t
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    rfl
  right_inv H := by
    apply DFunLike.ext
    intro p
    rfl

theorem basedMaps_joined_iff (x₀ : X) (y₀ : Y)
    (f g : basedMaps (X := TopCat.of X) (Y := TopCat.of Y) x₀ y₀) :
    Joined f g ↔ f.val.HomotopicRel g.val {x₀} :=
  ⟨fun ⟨γ⟩ => ⟨basedMapsPathEquiv x₀ y₀ f g γ⟩,
    fun ⟨H⟩ => ⟨(basedMapsPathEquiv x₀ y₀ f g).symm H⟩⟩

end CompactOpenPaths

/-! ## Section 2: Ordinary vs. Compactly Generated Mapping Space Topologies -/

section CGMappingTopology

variable (X Y : CompactlyGeneratedWeakHausdorff.{u})

/-- Based maps with the subspace topology inherited from the Book's CGWH function space
`cgFunctionSpace X Y = (ihom X).obj Y`. -/
def cgBasedMaps (x₀ : cgForgetToTop.obj X) (y₀ : cgForgetToTop.obj Y) : TopCat.{u} :=
  TopCat.of { f : (cgFunctionSpace X Y).obj // cgFunction X Y f x₀ = y₀ }

/-- Based maps with the compact generation of the ordinary compact-open subspace topology. -/
def cgBasedMapsCG (x₀ : cgForgetToTop.obj X) (y₀ : cgForgetToTop.obj Y) : TopCat.{u} :=
  @TopCat.of { f : C(X.obj, Y.obj) // f x₀ = y₀ }
    (TopologicalSpace.compactlyGenerated.{u} { f : C(X.obj, Y.obj) // f x₀ = y₀ })

/-- Continuous identity map from `cgBasedMaps` to the ordinary compact-open `basedMaps`. -/
def cgBasedMapsToBasedMaps (x₀ : cgForgetToTop.obj X) (y₀ : cgForgetToTop.obj Y) :
    cgBasedMaps X Y x₀ y₀ ⟶ basedMaps (X := cgForgetToTop.obj X) (Y := cgForgetToTop.obj Y) x₀ y₀ :=
  TopCat.ofHom
    ⟨fun f => ⟨cgFunction X Y f.val, f.property⟩,
      ((cgFunctionToCompactOpen X Y).hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- Continuous identity map from `cgBasedMapsCG` to the ordinary compact-open `basedMaps`. -/
def cgBasedMapsCGToBasedMaps (x₀ : cgForgetToTop.obj X) (y₀ : cgForgetToTop.obj Y) :
    cgBasedMapsCG X Y x₀ y₀ ⟶
      basedMaps (X := cgForgetToTop.obj X) (Y := cgForgetToTop.obj Y) x₀ y₀ :=
  @TopCat.ofHom (cgBasedMapsCG X Y x₀ y₀)
    (basedMaps (X := cgForgetToTop.obj X) (Y := cgForgetToTop.obj Y) x₀ y₀)
    (cgBasedMapsCG X Y x₀ y₀).str
    (basedMaps (X := cgForgetToTop.obj X) (Y := cgForgetToTop.obj Y) x₀ y₀).str
    (@ContinuousMap.mk _ _ (cgBasedMapsCG X Y x₀ y₀).str
      (basedMaps (X := cgForgetToTop.obj X) (Y := cgForgetToTop.obj Y) x₀ y₀).str id
      (@continuous_le_dom _ _ id
        (basedMaps (X := cgForgetToTop.obj X) (Y := cgForgetToTop.obj Y) x₀ y₀).str
        (cgBasedMapsCG X Y x₀ y₀).str
        (basedMaps (X := cgForgetToTop.obj X) (Y := cgForgetToTop.obj Y) x₀ y₀).str
        (@compactGeneration_refines { f : C(X.obj, Y.obj) // f x₀ = y₀ } _)
        (@continuous_id _
          (basedMaps (X := cgForgetToTop.obj X) (Y := cgForgetToTop.obj Y) x₀ y₀).str)))

/-- Every continuous map from a compact Hausdorff space `K : Type 0` into `basedMaps` lifts
continuously to `cgBasedMaps`. -/
def liftCompactToCGBasedMaps {K : Type 0} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (x₀ : cgForgetToTop.obj X) (y₀ : cgForgetToTop.obj Y)
    (g : C(K, basedMaps (X := cgForgetToTop.obj X) (Y := cgForgetToTop.obj Y) x₀ y₀)) :
    C(K, cgBasedMaps X Y x₀ y₀) := by
  let g0 : C(K, C(X.obj, Y.obj)) := (PointedCompactOpen.inclusion x₀ y₀).hom.comp g
  let g' : C(ULift.{u} K, C(X.obj, Y.obj)) := g0.comp ⟨ULift.down, continuous_uliftDown⟩
  have hg' : Continuous[inferInstance, (cgFunctionSpace X Y).obj.toTop.str] g' :=
    continuous_into_compactGeneration g'
  have hcomp : Continuous[inferInstance, (cgFunctionSpace X Y).obj.toTop.str] g0 :=
    @Continuous.comp K (ULift.{u} K) (cgFunctionSpace X Y).obj _ _
      (cgFunctionSpace X Y).obj.toTop.str ULift.up g' hg' continuous_uliftUp
  exact ⟨fun k => ⟨g0 k, (g k).property⟩, continuous_induced_rng.mpr hcomp⟩

/-- Every continuous map from a compact Hausdorff space `K : Type 0` into `basedMaps` lifts
continuously to `cgBasedMapsCG`. -/
def liftCompactToCGBasedMapsCG {K : Type 0} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (x₀ : cgForgetToTop.obj X) (y₀ : cgForgetToTop.obj Y)
    (g : C(K, basedMaps (X := cgForgetToTop.obj X) (Y := cgForgetToTop.obj Y) x₀ y₀)) :
    C(K, cgBasedMapsCG X Y x₀ y₀) :=
  let g' : C(ULift.{u} K, basedMaps (X := cgForgetToTop.obj X) (Y := cgForgetToTop.obj Y) x₀ y₀) :=
    g.comp ⟨ULift.down, continuous_uliftDown⟩
  have hg' : Continuous[inferInstance, (cgBasedMapsCG X Y x₀ y₀).str] g' :=
    @continuous_into_compactGeneration _ _ _
      (basedMaps (X := cgForgetToTop.obj X) (Y := cgForgetToTop.obj Y) x₀ y₀).str _ g'
  @ContinuousMap.mk K (cgBasedMapsCG X Y x₀ y₀) _ (cgBasedMapsCG X Y x₀ y₀).str g
    (@Continuous.comp K (ULift.{u} K) (cgBasedMapsCG X Y x₀ y₀) _ _
      (cgBasedMapsCG X Y x₀ y₀).str ULift.up g' hg' continuous_uliftUp)

/-- Refining the ordinary compact-open subspace topology to the CGWH function-space subspace
topology does not change the singular complex. -/
theorem cgBasedMapsToBasedMaps_singular_isIso
    (x₀ : cgForgetToTop.obj X) (y₀ : cgForgetToTop.obj Y) :
    IsIso (TopCat.toSSet.map (cgBasedMapsToBasedMaps X Y x₀ y₀)) := by
  suffices ∀ k, IsIso ((TopCat.toSSet.map (cgBasedMapsToBasedMaps X Y x₀ y₀)).app k) by
    let _ := this
    exact NatIso.isIso_of_isIso_app _
  intro k
  rcases k with ⟨⟨k⟩⟩
  apply (isIso_iff_bijective _).2
  let T := Convexity.StdSimplex ℝ (Fin (k + 1))
  let : T2Space T := (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  let : CompactSpace T := inferInstance
  let M := basedMaps (X := cgForgetToTop.obj X) (Y := cgForgetToTop.obj Y) x₀ y₀
  let N := cgBasedMaps X Y x₀ y₀
  constructor
  · intro a b hab
    apply (N.toSSetObjEquiv _).injective
    apply ContinuousMap.ext
    intro t
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    exact congrArg (fun z => ((M.toSSetObjEquiv (op ⦋k⦌) z t).val x)) hab
  · intro a
    let f : C(T, M) := M.toSSetObjEquiv _ a
    let g : C(T, N) := liftCompactToCGBasedMaps X Y x₀ y₀ f
    refine ⟨(N.toSSetObjEquiv _).symm g, ?_⟩
    apply (M.toSSetObjEquiv _).injective
    apply ContinuousMap.ext
    intro t
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    change cgFunction X Y ((N.toSSetObjEquiv _ ((N.toSSetObjEquiv _).symm g)) t).val x = (f t).val x
    rw [Equiv.apply_symm_apply]
    rfl

/-- Compactly generating the ordinary based subspace topology also leaves the singular complex
isomorphic. -/
theorem cgBasedMapsCGToBasedMaps_singular_isIso
    (x₀ : cgForgetToTop.obj X) (y₀ : cgForgetToTop.obj Y) :
    IsIso (TopCat.toSSet.map (cgBasedMapsCGToBasedMaps X Y x₀ y₀)) := by
  suffices ∀ k, IsIso ((TopCat.toSSet.map (cgBasedMapsCGToBasedMaps X Y x₀ y₀)).app k) by
    let _ := this
    exact NatIso.isIso_of_isIso_app _
  intro k
  rcases k with ⟨⟨k⟩⟩
  apply (isIso_iff_bijective _).2
  let T := Convexity.StdSimplex ℝ (Fin (k + 1))
  let : T2Space T := (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  let : CompactSpace T := inferInstance
  let M := basedMaps (X := cgForgetToTop.obj X) (Y := cgForgetToTop.obj Y) x₀ y₀
  let N := cgBasedMapsCG X Y x₀ y₀
  constructor
  · intro a b hab
    apply (N.toSSetObjEquiv _).injective
    apply ContinuousMap.ext
    intro t
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    exact congrArg (fun z => ((M.toSSetObjEquiv (op ⦋k⦌) z t).val x)) hab
  · intro a
    let f : C(T, M) := M.toSSetObjEquiv _ a
    let g : C(T, N) := liftCompactToCGBasedMapsCG X Y x₀ y₀ f
    refine ⟨(N.toSSetObjEquiv _).symm g, ?_⟩
    apply (M.toSSetObjEquiv _).injective
    apply ContinuousMap.ext
    intro t
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    change ((N.toSSetObjEquiv _ ((N.toSSetObjEquiv _).symm g)) t).val x = (f t).val x
    rw [Equiv.apply_symm_apply]
    rfl

/-- `cgBasedMaps X Y x₀ y₀ ⟶ basedMaps x₀ y₀` is a weak homotopy equivalence. -/
theorem cgBasedMapsToBasedMaps_isWeakHomotopyEquivalence
    (x₀ : cgForgetToTop.obj X) (y₀ : cgForgetToTop.obj Y) :
    IsWeakHomotopyEquivalence (cgBasedMapsToBasedMaps X Y x₀ y₀).hom := by
  have := cgBasedMapsToBasedMaps_singular_isIso X Y x₀ y₀
  exact (singular_map_weakEquivalence_iff (cgBasedMapsToBasedMaps X Y x₀ y₀)).1
    (simplicialGeometricWeakEquivalences.of_isIso _)

/-- `cgBasedMapsCG X Y x₀ y₀ ⟶ basedMaps x₀ y₀` is a weak homotopy equivalence. -/
theorem cgBasedMapsCGToBasedMaps_isWeakHomotopyEquivalence
    (x₀ : cgForgetToTop.obj X) (y₀ : cgForgetToTop.obj Y) :
    IsWeakHomotopyEquivalence (cgBasedMapsCGToBasedMaps X Y x₀ y₀).hom := by
  have := cgBasedMapsCGToBasedMaps_singular_isIso X Y x₀ y₀
  exact (singular_map_weakEquivalence_iff (cgBasedMapsCGToBasedMaps X Y x₀ y₀)).1
    (simplicialGeometricWeakEquivalences.of_isIso _)

/-- Weak contractibility of `cgBasedMaps` is equivalent to weak contractibility of `basedMaps`. -/
theorem cgBasedMaps_weakContractible_iff_basedMaps
    (x₀ : cgForgetToTop.obj X) (y₀ : cgForgetToTop.obj Y) :
    IsWeakHomotopyEquivalence
      (TopCat.const (X := cgBasedMaps X Y x₀ y₀) (Y := TopCat.of PUnit.{u + 1}) PUnit.unit).hom ↔
    IsWeakHomotopyEquivalence
      (TopCat.const (X := basedMaps (X := cgForgetToTop.obj X) (Y := cgForgetToTop.obj Y) x₀ y₀)
        (Y := TopCat.of PUnit.{u + 1}) PUnit.unit).hom := by
  have hwe := cgBasedMapsToBasedMaps_isWeakHomotopyEquivalence X Y x₀ y₀
  have hcomp :
      (TopCat.const (X := basedMaps (X := cgForgetToTop.obj X) (Y := cgForgetToTop.obj Y) x₀ y₀)
        (Y := TopCat.of PUnit.{u + 1}) PUnit.unit).hom.comp (cgBasedMapsToBasedMaps X Y x₀ y₀).hom =
      (TopCat.const (X := cgBasedMaps X Y x₀ y₀) (Y := TopCat.of PUnit.{u + 1}) PUnit.unit).hom :=
    ContinuousMap.ext fun _ => rfl
  rw [← hcomp]
  exact hwe.comp_right_iff _

/-- Weak contractibility of `cgBasedMapsCG` is equivalent to weak contractibility of `basedMaps`. -/
theorem cgBasedMapsCG_weakContractible_iff_basedMaps
    (x₀ : cgForgetToTop.obj X) (y₀ : cgForgetToTop.obj Y) :
    IsWeakHomotopyEquivalence
      (TopCat.const (X := cgBasedMapsCG X Y x₀ y₀) (Y := TopCat.of PUnit.{u + 1}) PUnit.unit).hom ↔
    IsWeakHomotopyEquivalence
      (TopCat.const (X := basedMaps (X := cgForgetToTop.obj X) (Y := cgForgetToTop.obj Y) x₀ y₀)
        (Y := TopCat.of PUnit.{u + 1}) PUnit.unit).hom := by
  have hwe := cgBasedMapsCGToBasedMaps_isWeakHomotopyEquivalence X Y x₀ y₀
  have hcomp :
      (TopCat.const (X := basedMaps (X := cgForgetToTop.obj X) (Y := cgForgetToTop.obj Y) x₀ y₀)
        (Y := TopCat.of PUnit.{u + 1}) PUnit.unit).hom.comp (cgBasedMapsCGToBasedMaps X Y x₀ y₀).hom =
      (TopCat.const (X := cgBasedMapsCG X Y x₀ y₀) (Y := TopCat.of PUnit.{u + 1}) PUnit.unit).hom :=
    ContinuousMap.ext fun _ => rfl
  rw [← hcomp]
  exact hwe.comp_right_iff _

end CGMappingTopology

/-! ## Section 3: Pointed Spaces, Collapse Quotients, Reduced Suspensions, and Sphere Smashes -/

/-- A pointed topological space in universe `u`. -/
structure PointedTop where
  carrier : Type u
  [top : TopologicalSpace carrier]
  pt : carrier

attribute [instance] PointedTop.top

/-- A pointed homeomorphism between pointed topological spaces. -/
structure PointedHomeo (P Q : PointedTop.{u}) where
  toHomeomorph : P.carrier ≃ₜ Q.carrier
  map_pt : toHomeomorph P.pt = Q.pt

namespace PointedHomeo

def refl (P : PointedTop.{u}) : PointedHomeo P P :=
  ⟨Homeomorph.refl P.carrier, rfl⟩

def symm {P Q : PointedTop.{u}} (e : PointedHomeo P Q) : PointedHomeo Q P :=
  ⟨e.toHomeomorph.symm, by
    apply e.toHomeomorph.injective
    rw [Homeomorph.apply_symm_apply, e.map_pt]⟩

def trans {P Q R : PointedTop.{u}} (e₁ : PointedHomeo P Q) (e₂ : PointedHomeo Q R) :
    PointedHomeo P R :=
  ⟨e₁.toHomeomorph.trans e₂.toHomeomorph, by
    change e₂.toHomeomorph (e₁.toHomeomorph P.pt) = R.pt
    rw [e₁.map_pt, e₂.map_pt]⟩

end PointedHomeo

/-- The setoid on `E` collapsing a subset `S ⊆ E` to a single point. -/
def collapseSetoid {E : Type u} (S : Set E) : Setoid E where
  r a b := a = b ∨ (a ∈ S ∧ b ∈ S)
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun h => h.elim (fun h => Or.inl h.symm) (fun ⟨ha, hb⟩ => Or.inr ⟨hb, ha⟩)
      trans := fun h₁ h₂ => by
        rcases h₁ with rfl | ⟨ha, hb⟩
        · exact h₂
        · rcases h₂ with rfl | ⟨_, hc⟩
          · exact Or.inr ⟨ha, hb⟩
          · exact Or.inr ⟨ha, hc⟩ }

/-- The quotient space `E / S` collapsing `S` to a single point. -/
def CollapseSpace (E : Type u) [TopologicalSpace E] (S : Set E) : Type u :=
  Quotient (collapseSetoid S)

instance instTopologicalSpaceCollapseSpace (E : Type u) [TopologicalSpace E] (S : Set E) :
    TopologicalSpace (CollapseSpace E S) :=
  inferInstanceAs (TopologicalSpace (Quotient (collapseSetoid S)))

/-- The quotient projection `E → E / S`. -/
def collapseMk {E : Type u} [TopologicalSpace E] (S : Set E) : C(E, CollapseSpace E S) :=
  ⟨Quotient.mk (collapseSetoid S), continuous_quotient_mk'⟩

theorem isQuotientMap_collapseMk {E : Type u} [TopologicalSpace E] (S : Set E) :
    Topology.IsQuotientMap (collapseMk S) :=
  isQuotientMap_quotient_mk'

theorem collapseMk_eq_iff {E : Type u} [TopologicalSpace E] {S : Set E} {a b : E} :
    collapseMk S a = collapseMk S b ↔ a = b ∨ (a ∈ S ∧ b ∈ S) :=
  Quotient.eq (r := collapseSetoid S)

/-- Pointed quotient space `E / S` when `s₀ ∈ S` witnesses nonemptiness of `S`. -/
def collapsePointed {E : Type u} [TopologicalSpace E] (S : Set E) {s₀ : E} (_hs₀ : s₀ ∈ S) :
    PointedTop.{u} where
  carrier := CollapseSpace E S
  pt := collapseMk S s₀

theorem collapseMk_eq_pt_of_mem {E : Type u} [TopologicalSpace E] {S : Set E}
    {s₀ : E} (hs₀ : s₀ ∈ S) {e : E} (he : e ∈ S) :
    collapseMk S e = (collapsePointed S hs₀).pt :=
  collapseMk_eq_iff.mpr (Or.inr ⟨he, hs₀⟩)

theorem mem_of_collapseMk_eq_pt {E : Type u} [TopologicalSpace E] {S : Set E}
    {s₀ : E} (hs₀ : s₀ ∈ S) {e : E} (he : collapseMk S e = (collapsePointed S hs₀).pt) :
    e ∈ S := by
  rcases collapseMk_eq_iff.mp he with rfl | ⟨h, _⟩
  · exact hs₀
  · exact h

/-- Helper: view a homeomorphism as a continuous map. -/
private abbrev homeoCM {A : Type v} {B : Type w} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) : C(A, B) := ⟨e, e.continuous⟩

/-- Helper: pointwise evaluation of `Topology.IsQuotientMap.lift`. -/
private theorem isQuotientMap_lift_apply {A : Type v} {B : Type w} {Z : Type u}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Z]
    {q : C(A, B)} (hq : Topology.IsQuotientMap q) (f : C(A, Z))
    (hf : Function.FactorsThrough f q) (a : A) :
    hq.lift f hf (q a) = f a :=
  DFunLike.congr_fun (hq.lift_comp f hf) a

/-- Product of `id` on a locally compact space with a quotient map is a quotient map. -/
theorem isQuotientMap_prodMap_id_right {L : Type v} [TopologicalSpace L] [LocallyCompactSpace L]
    {E : Type u} {Q : Type w} [TopologicalSpace E] [TopologicalSpace Q]
    {q : E → Q} (hq : Topology.IsQuotientMap q) :
    Topology.IsQuotientMap (Prod.map (id : L → L) q) := by
  refine ⟨⟨?_⟩, Function.surjective_id.prodMap hq.surjective⟩
  apply le_antisymm
  · rw [← continuous_id_iff_le]
    let τ := TopologicalSpace.coinduced (Prod.map (id : L → L) q) inferInstance
    exact @Topology.IsQuotientMap.continuous_lift_prod_right E Q L (L × Q) _ _ _ τ _ q hq id
      (@continuous_coinduced_rng (L × E) (L × Q) (Prod.map id q) _)
  · exact (continuous_id.prodMap hq.continuous).coinduced_le

/-- Two quotient maps out of the same space with identical fibers induce a canonical homeomorphism. -/
def homeoOfQuotientMaps {E : Type u} {Q₁ Q₂ : Type w}
    [TopologicalSpace E] [TopologicalSpace Q₁] [TopologicalSpace Q₂]
    {q₁ : E → Q₁} {q₂ : E → Q₂}
    (hq₁ : Topology.IsQuotientMap q₁) (hq₂ : Topology.IsQuotientMap q₂)
    (hfib : ∀ a b : E, q₁ a = q₁ b ↔ q₂ a = q₂ b) : Q₁ ≃ₜ Q₂ :=
  let f : Q₁ → Q₂ := fun x => q₂ (hq₁.surjective x).choose
  let g : Q₂ → Q₁ := fun y => q₁ (hq₂.surjective y).choose
  have hf_comp : f ∘ q₁ = q₂ := by
    funext e
    exact (hfib _ _).mp (hq₁.surjective (q₁ e)).choose_spec
  have hg_comp : g ∘ q₂ = q₁ := by
    funext e
    exact (hfib _ _).mpr (hq₂.surjective (q₂ e)).choose_spec
  { toFun := f
    invFun := g
    left_inv := fun x => by
      obtain ⟨e, rfl⟩ := hq₁.surjective x
      rw [show f (q₁ e) = q₂ e from congrFun hf_comp e]
      exact congrFun hg_comp e
    right_inv := fun y => by
      obtain ⟨e, rfl⟩ := hq₂.surjective y
      rw [show g (q₂ e) = q₁ e from congrFun hg_comp e]
      exact congrFun hf_comp e
    continuous_toFun := hq₁.continuous_iff.mpr (hf_comp.symm ▸ hq₂.continuous)
    continuous_invFun := hq₂.continuous_iff.mpr (hg_comp.symm ▸ hq₁.continuous) }

theorem homeoOfQuotientMaps_apply {E : Type u} {Q₁ Q₂ : Type w}
    [TopologicalSpace E] [TopologicalSpace Q₁] [TopologicalSpace Q₂]
    {q₁ : E → Q₁} {q₂ : E → Q₂}
    (hq₁ : Topology.IsQuotientMap q₁) (hq₂ : Topology.IsQuotientMap q₂)
    (hfib : ∀ a b : E, q₁ a = q₁ b ↔ q₂ a = q₂ b) (e : E) :
    homeoOfQuotientMaps hq₁ hq₂ hfib (q₁ e) = q₂ e :=
  (hfib _ _).mp (hq₁.surjective (q₁ e)).choose_spec

/-- Universal property of `CollapseSpace E S` for based maps. -/
def collapseMapEquiv {E : Type u} [TopologicalSpace E] (S : Set E)
    {s₀ : E} (hs₀ : s₀ ∈ S) {Y : Type w} [TopologicalSpace Y] (y₀ : Y) :
    { f : C(CollapseSpace E S, Y) // f (collapsePointed S hs₀).pt = y₀ } ≃
      { F : C(E, Y) // ∀ e ∈ S, F e = y₀ } :=
  let hfact (F : { F : C(E, Y) // ∀ e ∈ S, F e = y₀ }) :
      Function.FactorsThrough F.val (collapseMk S) := fun a b hab => by
    rcases collapseMk_eq_iff.mp hab with rfl | ⟨ha, hb⟩
    · rfl
    · exact (F.property a ha).trans (F.property b hb).symm
  { toFun := fun f =>
      ⟨f.val.comp (collapseMk S), fun e he => by
        change f.val (collapseMk S e) = y₀
        rw [collapseMk_eq_pt_of_mem hs₀ he, f.property]⟩
    invFun := fun F =>
      ⟨(isQuotientMap_collapseMk S).lift F.val (hfact F),
        (isQuotientMap_lift_apply (isQuotientMap_collapseMk S) F.val (hfact F) s₀).trans
          (F.property s₀ hs₀)⟩
    left_inv := fun f => by
      apply Subtype.ext
      apply ContinuousMap.ext
      intro x
      obtain ⟨e, rfl⟩ := (isQuotientMap_collapseMk S).surjective x
      exact isQuotientMap_lift_apply (isQuotientMap_collapseMk S) _ _ e
    right_inv := fun F => by
      apply Subtype.ext
      apply ContinuousMap.ext
      intro e
      exact isQuotientMap_lift_apply (isQuotientMap_collapseMk S) F.val (hfact F) e }

/-- Universal property of `CollapseSpace E S` for based relative homotopies (using `I` locally compact). -/
def collapseHomotopyRelEquiv {E : Type u} [TopologicalSpace E] (S : Set E)
    {s₀ : E} (hs₀ : s₀ ∈ S) {Y : Type w} [TopologicalSpace Y] (y₀ : Y)
    (f₀ f₁ : { f : C(CollapseSpace E S, Y) // f (collapsePointed S hs₀).pt = y₀ }) :
    f₀.val.HomotopyRel f₁.val {(collapsePointed S hs₀).pt} ≃
      (collapseMapEquiv S hs₀ y₀ f₀).val.HomotopyRel (collapseMapEquiv S hs₀ y₀ f₁).val S :=
  let qI : C(I × E, I × CollapseSpace E S) := (ContinuousMap.id I).prodMap (collapseMk S)
  have hqI : Topology.IsQuotientMap qI :=
    isQuotientMap_prodMap_id_right (isQuotientMap_collapseMk S)
  let hfact (H : (collapseMapEquiv S hs₀ y₀ f₀).val.HomotopyRel (collapseMapEquiv S hs₀ y₀ f₁).val S) :
      Function.FactorsThrough H.toContinuousMap qI := by
    rintro ⟨t₁, e₁⟩ ⟨t₂, e₂⟩ h
    have ht : t₁ = t₂ := congrArg Prod.fst h
    have he : collapseMk S e₁ = collapseMk S e₂ := congrArg Prod.snd h
    subst ht
    rcases collapseMk_eq_iff.mp he with rfl | ⟨h₁, h₂⟩
    · rfl
    · exact (H.prop' t₁ e₁ h₁).trans
        (((collapseMapEquiv S hs₀ y₀ f₀).property e₁ h₁).trans
          (((collapseMapEquiv S hs₀ y₀ f₀).property e₂ h₂).symm.trans
            (H.prop' t₁ e₂ h₂).symm))
  { toFun := fun H =>
      { toContinuousMap := H.toContinuousMap.comp qI
        map_zero_left := fun e => H.map_zero_left (collapseMk S e)
        map_one_left := fun e => H.map_one_left (collapseMk S e)
        prop' := fun t e he => by
          change H (t, collapseMk S e) = f₀.val (collapseMk S e)
          rw [collapseMk_eq_pt_of_mem hs₀ he]
          exact H.prop' t (collapsePointed S hs₀).pt (Set.mem_singleton _) }
    invFun := fun H =>
      { toContinuousMap := hqI.lift H.toContinuousMap (hfact H)
        map_zero_left := fun x => by
          obtain ⟨e, rfl⟩ := (isQuotientMap_collapseMk S).surjective x
          exact (isQuotientMap_lift_apply hqI H.toContinuousMap (hfact H) (0, e)).trans
            (H.map_zero_left e)
        map_one_left := fun x => by
          obtain ⟨e, rfl⟩ := (isQuotientMap_collapseMk S).surjective x
          exact (isQuotientMap_lift_apply hqI H.toContinuousMap (hfact H) (1, e)).trans
            (H.map_one_left e)
        prop' := fun t x hx => by
          rw [Set.mem_singleton_iff.mp hx]
          exact (isQuotientMap_lift_apply hqI H.toContinuousMap (hfact H) (t, s₀)).trans
            (H.prop' t s₀ hs₀) }
    left_inv := fun H => by
      apply DFunLike.ext
      rintro ⟨t, x⟩
      obtain ⟨e, rfl⟩ := (isQuotientMap_collapseMk S).surjective x
      exact isQuotientMap_lift_apply hqI _ _ (t, e)
    right_inv := fun H => by
      apply DFunLike.ext
      rintro ⟨t, e⟩
      exact isQuotientMap_lift_apply hqI H.toContinuousMap (hfact H) (t, e) }

theorem collapse_homotopicRel_iff {E : Type u} [TopologicalSpace E] (S : Set E)
    {s₀ : E} (hs₀ : s₀ ∈ S) {Y : Type w} [TopologicalSpace Y] (y₀ : Y)
    (f₀ f₁ : { f : C(CollapseSpace E S, Y) // f (collapsePointed S hs₀).pt = y₀ }) :
    f₀.val.HomotopicRel f₁.val {(collapsePointed S hs₀).pt} ↔
      (collapseMapEquiv S hs₀ y₀ f₀).val.HomotopicRel (collapseMapEquiv S hs₀ y₀ f₁).val S :=
  ⟨fun ⟨H⟩ => ⟨collapseHomotopyRelEquiv S hs₀ y₀ f₀ f₁ H⟩,
    fun ⟨H⟩ => ⟨(collapseHomotopyRelEquiv S hs₀ y₀ f₀ f₁).symm H⟩⟩

/-! ### Based homotopy classes and based nullity predicate -/

/-- Based continuous maps `P →* Q`. -/
abbrev BasedMap (P : PointedTop.{u}) (Q : PointedTop.{w}) :=
  { f : C(P.carrier, Q.carrier) // f P.pt = Q.pt }

/-- The constant based map `P →* Q`. -/
def basedConst (P : PointedTop.{u}) (Q : PointedTop.{w}) : BasedMap P Q :=
  ⟨ContinuousMap.const P.carrier Q.pt, rfl⟩

/-- Setoid of based homotopy (`HomotopicRel` at `{P.pt}`) on `BasedMap P Q`. -/
def basedHomotopySetoid (P : PointedTop.{u}) (Q : PointedTop.{w}) : Setoid (BasedMap P Q) where
  r f g := f.val.HomotopicRel g.val {P.pt}
  iseqv :=
    { refl := fun f => ContinuousMap.HomotopicRel.refl f.val
      symm := fun h => h.symm
      trans := fun h₁ h₂ => h₁.trans h₂ }

/-- Pointed homotopy classes `[P, Q]_*`. -/
abbrev BasedHomotopyClasses (P : PointedTop.{u}) (Q : PointedTop.{w}) :=
  Quotient (basedHomotopySetoid P Q)

/-- The basepoint class `[const] ∈ [P, Q]_*`. -/
def basedConstClass (P : PointedTop.{u}) (Q : PointedTop.{w}) : BasedHomotopyClasses P Q :=
  Quotient.mk (basedHomotopySetoid P Q) (basedConst P Q)

/-- Ordinary based nullity predicate: every based continuous map `P →* Q` is homotopic to
the constant map relative to `{P.pt}`. -/
def BasedNullhomotopicAll (P : PointedTop.{u}) (Q : PointedTop.{w}) : Prop :=
  ∀ f : C(P.carrier, Q.carrier), f P.pt = Q.pt →
    f.HomotopicRel (ContinuousMap.const P.carrier Q.pt) {P.pt}

theorem basedNullhomotopicAll_iff_subsingleton (P : PointedTop.{u}) (Q : PointedTop.{w}) :
    BasedNullhomotopicAll P Q ↔ Subsingleton (BasedHomotopyClasses P Q) := by
  constructor
  · intro h
    refine ⟨fun a b => ?_⟩
    refine Quotient.inductionOn₂ a b fun f g => ?_
    exact Quotient.sound ((h f.val f.property).trans (h g.val g.property).symm)
  · intro h f hf
    exact Quotient.exact (h.elim (Quotient.mk (basedHomotopySetoid P Q) ⟨f, hf⟩)
      (basedConstClass P Q))

/-- A pointed homeomorphism of domains induces a bijection on based homotopy classes `[P, Q]_*`
preserving the constant class. -/
def basedHomotopyClassesCongrLeft {P₁ P₂ : PointedTop.{u}} (e : PointedHomeo P₁ P₂)
    (Q : PointedTop.{w}) : BasedHomotopyClasses P₁ Q ≃ BasedHomotopyClasses P₂ Q := by
  let mapF : BasedMap P₁ Q → BasedMap P₂ Q := fun f =>
    ⟨f.val.comp (homeoCM e.symm.toHomeomorph), by
      change f.val (e.symm.toHomeomorph P₂.pt) = Q.pt
      rw [e.symm.map_pt, f.property]⟩
  let invF : BasedMap P₂ Q → BasedMap P₁ Q := fun f =>
    ⟨f.val.comp (homeoCM e.toHomeomorph), by
      change f.val (e.toHomeomorph P₁.pt) = Q.pt
      rw [e.map_pt, f.property]⟩
  have hresp₁ : ∀ a b : BasedMap P₁ Q,
      a.val.HomotopicRel b.val {P₁.pt} → (mapF a).val.HomotopicRel (mapF b).val {P₂.pt} := by
    rintro a b ⟨H⟩
    refine ⟨{
      toContinuousMap := H.toContinuousMap.comp
        ((ContinuousMap.id I).prodMap (homeoCM e.symm.toHomeomorph))
      map_zero_left := fun x => H.map_zero_left (e.symm.toHomeomorph x)
      map_one_left := fun x => H.map_one_left (e.symm.toHomeomorph x)
      prop' := fun t x hx => by
        rw [Set.mem_singleton_iff.mp hx]
        change H (t, e.symm.toHomeomorph P₂.pt) = a.val (e.symm.toHomeomorph P₂.pt)
        rw [e.symm.map_pt]
        exact H.prop' t P₁.pt (Set.mem_singleton _) }⟩
  have hresp₂ : ∀ a b : BasedMap P₂ Q,
      a.val.HomotopicRel b.val {P₂.pt} → (invF a).val.HomotopicRel (invF b).val {P₁.pt} := by
    rintro a b ⟨H⟩
    refine ⟨{
      toContinuousMap := H.toContinuousMap.comp
        ((ContinuousMap.id I).prodMap (homeoCM e.toHomeomorph))
      map_zero_left := fun x => H.map_zero_left (e.toHomeomorph x)
      map_one_left := fun x => H.map_one_left (e.toHomeomorph x)
      prop' := fun t x hx => by
        rw [Set.mem_singleton_iff.mp hx]
        change H (t, e.toHomeomorph P₁.pt) = a.val (e.toHomeomorph P₁.pt)
        rw [e.map_pt]
        exact H.prop' t P₂.pt (Set.mem_singleton _) }⟩
  exact
    { toFun := Quotient.map mapF hresp₁
      invFun := Quotient.map invF hresp₂
      left_inv := fun q => Quotient.inductionOn q fun f => by
        apply congrArg (Quotient.mk _)
        apply Subtype.ext
        ext x
        exact congrArg f.val (e.toHomeomorph.symm_apply_apply x)
      right_inv := fun q => Quotient.inductionOn q fun f => by
        apply congrArg (Quotient.mk _)
        apply Subtype.ext
        ext x
        exact congrArg f.val (e.toHomeomorph.apply_symm_apply x) }

theorem basedHomotopyClassesCongrLeft_const {P₁ P₂ : PointedTop.{u}} (e : PointedHomeo P₁ P₂)
    (Q : PointedTop.{w}) :
    basedHomotopyClassesCongrLeft e Q (basedConstClass P₁ Q) = basedConstClass P₂ Q := by
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  ext x
  rfl

theorem basedNullhomotopicAll_congrLeft {P₁ P₂ : PointedTop.{u}} (e : PointedHomeo P₁ P₂)
    (Q : PointedTop.{w}) :
    BasedNullhomotopicAll P₁ Q ↔ BasedNullhomotopicAll P₂ Q := by
  rw [basedNullhomotopicAll_iff_subsingleton, basedNullhomotopicAll_iff_subsingleton]
  exact (basedHomotopyClassesCongrLeft e Q).subsingleton_congr

/-! ### Reduced suspension, iterated reduced suspension, cube smash, and sphere smash -/

/-- The 1-fold reduced suspension `Σ(P) = (I × P) / (({0, 1} × P) ∪ (I × {pt}))`. -/
def reducedSusp (P : PointedTop.{u}) : PointedTop.{u} :=
  collapsePointed (smashBoundary ({(0 : I), (1 : I)} : Set I) P.pt)
    (s₀ := ((0 : I), P.pt)) (Or.inl (Set.mem_insert _ _))

/-- The `m`-fold iterated reduced suspension `Σ^m(P)`. -/
def iteratedReducedSusp (m : ℕ) (P : PointedTop.{u}) : PointedTop.{u} :=
  match m with
  | 0 => P
  | m + 1 => reducedSusp (iteratedReducedSusp m P)

/-- Functorial action of `reducedSusp` on pointed homeomorphisms. -/
def reducedSuspHomeo {P₁ P₂ : PointedTop.{u}} (e : PointedHomeo P₁ P₂) :
    PointedHomeo (reducedSusp P₁) (reducedSusp P₂) := by
  let S₁ := smashBoundary ({(0 : I), (1 : I)} : Set I) P₁.pt
  let S₂ := smashBoundary ({(0 : I), (1 : I)} : Set I) P₂.pt
  let prodE : (I × P₁.carrier) ≃ₜ (I × P₂.carrier) :=
    (Homeomorph.refl I).prodCongr e.toHomeomorph
  have hmem : ∀ p : I × P₁.carrier, p ∈ S₁ ↔ prodE p ∈ S₂ := fun ⟨t, x⟩ => by
    change (t ∈ ({(0 : I), (1 : I)} : Set I) ∨ x = P₁.pt) ↔
      (t ∈ ({(0 : I), (1 : I)} : Set I) ∨ e.toHomeomorph x = P₂.pt)
    constructor
    · rintro (ht | rfl)
      · exact Or.inl ht
      · exact Or.inr e.map_pt
    · rintro (ht | hx)
      · exact Or.inl ht
      · exact Or.inr (e.toHomeomorph.injective (hx.trans e.map_pt.symm))
  let q₁ := collapseMk S₁
  let q₂ := (collapseMk S₂).comp (homeoCM prodE)
  have hq₁ : Topology.IsQuotientMap q₁ := isQuotientMap_collapseMk S₁
  have hq₂ : Topology.IsQuotientMap q₂ :=
    (isQuotientMap_collapseMk S₂).comp prodE.isQuotientMap
  have hfib : ∀ a b : I × P₁.carrier, q₁ a = q₁ b ↔ q₂ a = q₂ b := fun a b => by
    change collapseMk S₁ a = collapseMk S₁ b ↔ collapseMk S₂ (prodE a) = collapseMk S₂ (prodE b)
    rw [collapseMk_eq_iff, collapseMk_eq_iff, prodE.injective.eq_iff, hmem a, hmem b]
  refine ⟨homeoOfQuotientMaps hq₁ hq₂ hfib, ?_⟩
  change homeoOfQuotientMaps hq₁ hq₂ hfib (q₁ (0, P₁.pt)) = collapseMk S₂ (0, P₂.pt)
  rw [homeoOfQuotientMaps_apply]
  change collapseMk S₂ (0, e.toHomeomorph P₁.pt) = collapseMk S₂ (0, P₂.pt)
  rw [e.map_pt]

/-- The `m`-cube boundary smash `(I^(Fin m) × P) / ((∂I^(Fin m) × P) ∪ (I^(Fin m) × {pt}))`. -/
def cubeSmash (m : ℕ) (P : PointedTop.{u}) : PointedTop.{u} :=
  collapsePointed (smashBoundary (Cube.boundary (Fin m)) P.pt)
    (s₀ := ((fun _ : Fin m => (0 : I)), P.pt)) (Or.inr rfl)

/-- Canonical pointed homeomorphism `P ≃ₜ* cubeSmash 0 P`. -/
def pointedHomeoCubeSmashZero (P : PointedTop.{u}) : PointedHomeo P (cubeSmash 0 P) := by
  let S := smashBoundary (Cube.boundary (Fin 0)) P.pt
  let e : P.carrier ≃ₜ ((Fin 0 → I) × P.carrier) :=
    { toFun := fun x => (Fin.elim0, x)
      invFun := Prod.snd
      left_inv := fun _ => rfl
      right_inv := fun ⟨f, x⟩ => Prod.ext (funext fun i => i.elim0) rfl
      continuous_toFun := continuous_const.prodMk continuous_id
      continuous_invFun := continuous_snd }
  have hS : ∀ p : (Fin 0 → I) × P.carrier, p ∈ S ↔ p = (Fin.elim0, P.pt) := fun ⟨f, x⟩ => by
    constructor
    · rintro (⟨i, _⟩ | hx)
      · exact i.elim0
      · dsimp at hx
        exact Prod.ext (funext fun i => i.elim0) hx
    · intro h
      exact Or.inr (congrArg Prod.snd h)
  let q₁ : P.carrier → P.carrier := id
  let q₂ : P.carrier → (cubeSmash 0 P).carrier := fun x => collapseMk S (e x)
  have hq₁ : Topology.IsQuotientMap q₁ := Topology.IsQuotientMap.id
  have hq₂ : Topology.IsQuotientMap q₂ := (isQuotientMap_collapseMk S).comp e.isQuotientMap
  have hfib : ∀ a b : P.carrier, q₁ a = q₁ b ↔ q₂ a = q₂ b := fun a b => by
    change a = b ↔ collapseMk S (e a) = collapseMk S (e b)
    rw [collapseMk_eq_iff, e.injective.eq_iff, hS, hS]
    constructor
    · exact Or.inl
    · rintro (rfl | ⟨ha, hb⟩)
      · rfl
      · exact (congrArg Prod.snd ha).trans (congrArg Prod.snd hb).symm
  refine ⟨homeoOfQuotientMaps hq₁ hq₂ hfib, ?_⟩
  change homeoOfQuotientMaps hq₁ hq₂ hfib (q₁ P.pt) = collapseMk S (fun _ => 0, P.pt)
  rw [homeoOfQuotientMaps_apply]
  exact congrArg (collapseMk S) (Prod.ext (funext fun i => i.elim0) rfl)

/-- Inductive step: `reducedSusp (cubeSmash m P) ≃ₜ* cubeSmash (m + 1) P`. -/
def reducedSuspCubeSmashHomeo (m : ℕ) (P : PointedTop.{u}) :
    PointedHomeo (reducedSusp (cubeSmash m P)) (cubeSmash (m + 1) P) := by
  let Sm := smashBoundary (Cube.boundary (Fin m)) P.pt
  let S1 := smashBoundary ({(0 : I), (1 : I)} : Set I) (cubeSmash m P).pt
  let Ssucc := smashBoundary (Cube.boundary (Fin (m + 1))) P.pt
  -- Homeomorphism `I × ((Fin m → I) × P) ≃ₜ (Fin (m + 1) → I) × P`
  let cubeEquiv : (I × (Fin m → I)) ≃ₜ (Fin (m + 1) → I) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun f => (f 0, fun i => f i.succ)
      left_inv := fun ⟨t, f⟩ => Prod.ext rfl (funext fun i => rfl)
      right_inv := fun f => funext fun i => Fin.cases rfl (fun _ => rfl) i
      continuous_toFun := continuous_pi fun i =>
        Fin.cases continuous_fst (fun j => (continuous_apply j).comp continuous_snd) i
      continuous_invFun := (continuous_apply 0).prodMk
        (continuous_pi fun j => continuous_apply j.succ) }
  let assocE : (I × ((Fin m → I) × P.carrier)) ≃ₜ ((Fin (m + 1) → I) × P.carrier) :=
    { toFun := fun z => (cubeEquiv (z.1, z.2.1), z.2.2)
      invFun := fun p => ((cubeEquiv.symm p.1).1, ((cubeEquiv.symm p.1).2, p.2))
      left_inv := fun ⟨t, f, x⟩ => by simp
      right_inv := fun ⟨g, x⟩ => by simp
      continuous_toFun :=
        (cubeEquiv.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          (continuous_snd.comp continuous_snd)
      continuous_invFun :=
        (continuous_fst.comp (cubeEquiv.symm.continuous.comp continuous_fst)).prodMk
          ((continuous_snd.comp (cubeEquiv.symm.continuous.comp continuous_fst)).prodMk
            continuous_snd) }
  let q₁ : I × ((Fin m → I) × P.carrier) → (reducedSusp (cubeSmash m P)).carrier :=
    fun z => collapseMk S1 (z.1, (collapseMk Sm z.2 : (cubeSmash m P).carrier))
  let q₂ : I × ((Fin m → I) × P.carrier) → (cubeSmash (m + 1) P).carrier :=
    fun z => collapseMk Ssucc (assocE z)
  have hq₁ : Topology.IsQuotientMap q₁ :=
    (isQuotientMap_collapseMk S1).comp (isQuotientMap_prodMap_id_right (isQuotientMap_collapseMk Sm))
  have hq₂ : Topology.IsQuotientMap q₂ :=
    (isQuotientMap_collapseMk Ssucc).comp assocE.isQuotientMap
  have hmem : ∀ z : I × ((Fin m → I) × P.carrier),
      ((z.1, (collapseMk Sm z.2 : (cubeSmash m P).carrier)) ∈ S1) ↔ assocE z ∈ Ssucc :=
    fun ⟨t, f, x⟩ => by
      change (t ∈ ({(0 : I), (1 : I)} : Set I) ∨ collapseMk Sm (f, x) = (cubeSmash m P).pt) ↔
        (Fin.cons t f ∈ Cube.boundary (Fin (m + 1)) ∨ x = P.pt)
      constructor
      · rintro (ht | hpt)
        · rcases ht with rfl | rfl
          · exact Or.inl ⟨0, Or.inl rfl⟩
          · exact Or.inl ⟨0, Or.inr rfl⟩
        · have hmemSm := mem_of_collapseMk_eq_pt (s₀ := ((fun _ => (0 : I)), P.pt)) (Or.inr rfl) hpt
          rcases hmemSm with ⟨j, hj⟩ | hx
          · exact Or.inl ⟨j.succ, hj⟩
          · exact Or.inr hx
      · rintro (⟨i, hi⟩ | hx)
        · refine Fin.cases ?_ (fun j hj => ?_) i hi
          · intro h0
            exact Or.inl (by simpa using h0)
          · exact Or.inr (collapseMk_eq_pt_of_mem (Or.inr rfl) (Or.inl ⟨j, hj⟩))
        · exact Or.inr (collapseMk_eq_pt_of_mem (Or.inr rfl) (Or.inr hx))
  have hfib : ∀ a b : I × ((Fin m → I) × P.carrier), q₁ a = q₁ b ↔ q₂ a = q₂ b := fun a b => by
    change collapseMk S1 (a.1, (collapseMk Sm a.2 : (cubeSmash m P).carrier)) =
        collapseMk S1 (b.1, (collapseMk Sm b.2 : (cubeSmash m P).carrier)) ↔
      collapseMk Ssucc (assocE a) = collapseMk Ssucc (assocE b)
    rw [collapseMk_eq_iff, collapseMk_eq_iff, assocE.injective.eq_iff]
    constructor
    · rintro (heq | ⟨ha, hb⟩)
      · have ht : a.1 = b.1 :=
          congrArg (Prod.fst : I × (cubeSmash m P).carrier → I) heq
        have h2 : collapseMk Sm a.2 = collapseMk Sm b.2 :=
          congrArg (Prod.snd : I × (cubeSmash m P).carrier → (cubeSmash m P).carrier) heq
        rcases collapseMk_eq_iff.mp h2 with h2eq | ⟨ha2, hb2⟩
        · exact Or.inl (Prod.ext ht h2eq)
        · exact Or.inr ⟨(hmem a).mp (Or.inr (collapseMk_eq_pt_of_mem (Or.inr rfl) ha2)),
            (hmem b).mp (Or.inr (collapseMk_eq_pt_of_mem (Or.inr rfl) hb2))⟩
      · exact Or.inr ⟨(hmem a).mp ha, (hmem b).mp hb⟩
    · rintro (rfl | ⟨ha, hb⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨(hmem a).mpr ha, (hmem b).mpr hb⟩
  refine ⟨homeoOfQuotientMaps hq₁ hq₂ hfib, ?_⟩
  change homeoOfQuotientMaps hq₁ hq₂ hfib (q₁ (0, (fun _ => 0, P.pt))) =
    collapseMk Ssucc (fun _ => 0, P.pt)
  rw [homeoOfQuotientMaps_apply]
  exact collapseMk_eq_pt_of_mem (Or.inr rfl) (Or.inr rfl)

/-- **Canonical pointed homeomorphism `Σ^m(P) ≃ₜ* cubeSmash m P` for every `m : ℕ` and every
pointed space `P` (no local compactness assumption on `P`).** -/
def iteratedReducedSuspHomeoCubeSmash (m : ℕ) (P : PointedTop.{u}) :
    PointedHomeo (iteratedReducedSusp m P) (cubeSmash m P) :=
  match m with
  | 0 => pointedHomeoCubeSmashZero P
  | m + 1 =>
    (reducedSuspHomeo (iteratedReducedSuspHomeoCubeSmash m P)).trans
      (reducedSuspCubeSmashHomeo m P)

/-! ### Smash product and exact Euclidean sphere smashes `S^m ∧ P` -/

/-- The wedge subset `({a₀} × X) ∪ (A × {x₀})` inside `A × X`. -/
def wedgeSubset {A : Type v} {X : Type u} (a₀ : A) (x₀ : X) : Set (A × X) :=
  smashBoundary {a₀} x₀

/-- The smash product `(A, a₀) ∧ (X, x₀) = (A × X) / (({a₀} × X) ∪ (A × {x₀}))`. -/
def smash (P : PointedTop.{0}) (Q : PointedTop.{u}) : PointedTop.{u} :=
  collapsePointed (wedgeSubset P.pt Q.pt) (s₀ := (P.pt, Q.pt)) (Or.inr rfl)

/-- The canonical Euclidean sphere smash `(S^m, o) ∧ P` at any chosen sphere basepoint `o`. -/
def sphereSmash (m : ℕ) (o : EuclideanSphere m) (P : PointedTop.{u}) : PointedTop.{u} :=
  smash ⟨EuclideanSphere m, o⟩ P

/-- Standard basepoint `e₀ = (1, 0, ..., 0)` on `EuclideanSphere m`. -/
def standardSpherePt (m : ℕ) : EuclideanSphere m :=
  ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩

/-- Orthogonal reflection homeomorphism of `EuclideanSphere m` sending `o₁` to `o₂`, valid for all
`m : ℕ` (including `m = 0`). -/
def spherePointHomeo {m : ℕ} (o₁ o₂ : EuclideanSphere m) :
    EuclideanSphere m ≃ₜ EuclideanSphere m := by
  classical
  by_cases h : o₁ = o₂
  · subst h
    exact Homeomorph.refl _
  · let u : EuclideanSpace ℝ (Fin (m + 1)) := o₁.val - o₂.val
    have hu : u ≠ 0 := sub_ne_zero.mpr (fun heq => h (Subtype.ext heq))
    have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
    let R : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) :=
      fun v => v - ((2 * ⟪v, u⟫) / ‖u‖ ^ 2) • u
    have hR_cont : Continuous R := by
      dsimp only [R]
      have hinner : Continuous (fun v : EuclideanSpace ℝ (Fin (m + 1)) => @inner ℝ _ _ v u) :=
        continuous_id.inner continuous_const
      exact continuous_id.sub
        (((continuous_const.mul hinner).div_const (‖u‖ ^ 2)).smul continuous_const)
    have hR_norm : ∀ v, ‖R v‖ = ‖v‖ := fun v => by
      have hsq : ‖R v‖ ^ 2 = ‖v‖ ^ 2 := by
        dsimp only [R]
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          inner_smul_right, real_inner_comm u v]
        field_simp [hu2]
        ring
      have h0 : 0 ≤ ‖R v‖ := norm_nonneg _
      have h1 : 0 ≤ ‖v‖ := norm_nonneg _
      nlinarith
    have hR_invol : ∀ v, R (R v) = v := fun v => by
      dsimp only [R]
      have hinner : ⟪v - ((2 * ⟪v, u⟫) / ‖u‖ ^ 2) • u, u⟫ = -⟪v, u⟫ := by
        rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]
        simp only [conj_trivial]
        field_simp [hu2]
        ring
      rw [hinner]
      have hneg : 2 * -⟪v, u⟫ / ‖u‖ ^ 2 = -((2 * ⟪v, u⟫) / ‖u‖ ^ 2) := by ring
      rw [hneg, neg_smul, sub_neg_eq_add, sub_add_cancel]
    exact
      { toFun := fun x => ⟨R x.val, mem_sphere_zero_iff_norm.mpr
          ((hR_norm x.val).trans (mem_sphere_zero_iff_norm.mp x.property))⟩
        invFun := fun x => ⟨R x.val, mem_sphere_zero_iff_norm.mpr
          ((hR_norm x.val).trans (mem_sphere_zero_iff_norm.mp x.property))⟩
        left_inv := fun x => Subtype.ext (hR_invol x.val)
        right_inv := fun x => Subtype.ext (hR_invol x.val)
        continuous_toFun := (hR_cont.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (hR_cont.comp continuous_subtype_val).subtype_mk _ }

theorem spherePointHomeo_apply {m : ℕ} (o₁ o₂ : EuclideanSphere m) :
    spherePointHomeo o₁ o₂ o₁ = o₂ := by
  classical
  unfold spherePointHomeo
  split_ifs with h
  · exact h
  · apply Subtype.ext
    dsimp only
    have ho₁ : ‖o₁.val‖ = 1 := mem_sphere_zero_iff_norm.mp o₁.property
    have ho₂ : ‖o₂.val‖ = 1 := mem_sphere_zero_iff_norm.mp o₂.property
    have hu : o₁.val - o₂.val ≠ 0 := sub_ne_zero.mpr (fun heq => h (Subtype.ext heq))
    have hu2 : ‖o₁.val - o₂.val‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
    have hcoeff : 2 * ⟪o₁.val, o₁.val - o₂.val⟫ = ‖o₁.val - o₂.val‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, ho₁, ho₂]
      ring
    change o₁.val - ((2 * ⟪o₁.val, o₁.val - o₂.val⟫) / ‖o₁.val - o₂.val‖ ^ 2) • (o₁.val - o₂.val) =
      o₂.val
    rw [hcoeff, div_self hu2, one_smul, sub_sub_cancel]

/-- Collapse map `I^(Fin (n + 1)) → S^(n + 1)` sending `∂I^(Fin (n + 1))` to any chosen pole `o`
and bijective on the cube interior. -/
def cubeToSphere (n : ℕ) (o : EuclideanSphere (n + 1)) :
    C(Fin (n + 1) → I, EuclideanSphere (n + 1)) :=
  let o₀ : EuclideanSphere (n + 1) :=
    DiskBoundaryQuotient.collapse n (CubeBoundarySphere.cubeToBall n (fun _ => 0))
  ((homeoCM (spherePointHomeo o₀ o)).comp (DiskBoundaryQuotient.collapse n)).comp
    (homeoCM (CubeBoundarySphere.cubeToBall n))

theorem cubeToSphere_surjective (n : ℕ) (o : EuclideanSphere (n + 1)) :
    Function.Surjective (cubeToSphere n o) :=
  (spherePointHomeo _ o).surjective.comp
    ((DiskBoundaryQuotient.isQuotientMap_collapse n).surjective.comp
      (CubeBoundarySphere.cubeToBall n).surjective)

theorem cubeToSphere_boundary (n : ℕ) (o : EuclideanSphere (n + 1))
    {t : Fin (n + 1) → I} (ht : t ∈ Cube.boundary (Fin (n + 1))) :
    cubeToSphere n o t = o := by
  let t₀ : Fin (n + 1) → I := fun _ => 0
  have ht₀ : t₀ ∈ Cube.boundary (Fin (n + 1)) := ⟨0, Or.inl rfl⟩
  have hcol : DiskBoundaryQuotient.collapse n (CubeBoundarySphere.cubeToBall n t) =
      DiskBoundaryQuotient.collapse n (CubeBoundarySphere.cubeToBall n t₀) :=
    (DiskBoundaryQuotient.collapse_eq_iff n _ _).mpr
      (Or.inr ⟨(CubeBoundarySphere.cubeToBall_mem_sphere_iff n t).mpr ht,
        (CubeBoundarySphere.cubeToBall_mem_sphere_iff n t₀).mpr ht₀⟩)
  change spherePointHomeo _ o
    (DiskBoundaryQuotient.collapse n (CubeBoundarySphere.cubeToBall n t)) = o
  rw [hcol]
  exact spherePointHomeo_apply _ o

theorem cubeToSphere_eq_iff (n : ℕ) (o : EuclideanSphere (n + 1))
    (s t : Fin (n + 1) → I) :
    cubeToSphere n o s = cubeToSphere n o t ↔
      s = t ∨ (s ∈ Cube.boundary (Fin (n + 1)) ∧ t ∈ Cube.boundary (Fin (n + 1))) := by
  change spherePointHomeo _ o (DiskBoundaryQuotient.collapse n (CubeBoundarySphere.cubeToBall n s)) =
    spherePointHomeo _ o (DiskBoundaryQuotient.collapse n (CubeBoundarySphere.cubeToBall n t)) ↔ _
  rw [(spherePointHomeo _ o).injective.eq_iff, DiskBoundaryQuotient.collapse_eq_iff,
    (CubeBoundarySphere.cubeToBall n).injective.eq_iff,
    CubeBoundarySphere.cubeToBall_mem_sphere_iff, CubeBoundarySphere.cubeToBall_mem_sphere_iff]

theorem isProperMap_cubeToSphere (n : ℕ) (o : EuclideanSphere (n + 1)) :
    IsProperMap (cubeToSphere n o) := by
  rw [isProperMap_iff_ultrafilter_of_t2]
  refine ⟨(cubeToSphere n o).continuous, fun 𝒰 _ _ => ?_⟩
  obtain ⟨x, _, hx⟩ := isCompact_univ.ultrafilter_le_nhds 𝒰 (by simp)
  exact ⟨x, hx⟩

/-- Pointed homeomorphism `P ≃ₜ* sphereSmash 0 o P` for any `o : EuclideanSphere 0`. -/
def pointedHomeoSphereSmashZero (o : EuclideanSphere 0) (P : PointedTop.{u}) :
    PointedHomeo P (sphereSmash 0 o P) := by
  let o' : EuclideanSphere 0 := ⟨-o.val, mem_sphere_zero_iff_norm.mpr
    (by rw [norm_neg]; exact mem_sphere_zero_iff_norm.mp o.property)⟩
  have hne : o' ≠ o := by
    intro h
    have hv : -o.val = o.val := congrArg Subtype.val h
    have h0 : o.val = 0 := by
      have h2 : (2 : ℝ) • o.val = 0 := by
        rw [two_smul]
        calc o.val + o.val = -o.val + o.val := by rw [hv]
          _ = 0 := neg_add_cancel _
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    have hnorm := mem_sphere_zero_iff_norm.mp o.property
    simp [h0] at hnorm
  have hcases : ∀ s : EuclideanSphere 0, s = o ∨ s = o' := fun s => by
    have hs : s.val 0 = 1 ∨ s.val 0 = -1 := by
      have hn := mem_sphere_zero_iff_norm.mp s.property
      rw [PiLp.norm_eq_of_L2] at hn
      simpa [Real.norm_eq_abs] using hn
    have ho : o.val 0 = 1 ∨ o.val 0 = -1 := by
      have hn := mem_sphere_zero_iff_norm.mp o.property
      rw [PiLp.norm_eq_of_L2] at hn
      simpa [Real.norm_eq_abs] using hn
    have hfin : ∀ i : Fin (0 + 1), i = 0 := fun i => by
      fin_cases i; rfl
    rcases hs with hs1 | hs1 <;> rcases ho with ho1 | ho1
    · left; apply Subtype.ext; ext i; rw [hfin i, hs1, ho1]
    · right; apply Subtype.ext; ext i; rw [hfin i]; change s.val 0 = -(o.val 0); linarith
    · right; apply Subtype.ext; ext i; rw [hfin i]; change s.val 0 = -(o.val 0); linarith
    · left; apply Subtype.ext; ext i; rw [hfin i, hs1, ho1]
  let W := wedgeSubset o P.pt
  let proj : EuclideanSphere 0 × P.carrier → P.carrier := fun p =>
    if p.1 = o then P.pt else p.2
  have hproj_cont : Continuous proj := by
    have : DiscreteTopology (EuclideanSphere 0) := by
      have : Finite (EuclideanSphere 0) :=
        Finite.of_injective (fun s : EuclideanSphere 0 => decide (s = o)) fun s₁ s₂ h => by
          rcases hcases s₁ with rfl | rfl <;> rcases hcases s₂ with rfl | rfl <;>
            simp [hne] at h ⊢
      infer_instance
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : p.1 = o
    · have hopen : IsOpen ({o} ×ˢ (Set.univ : Set P.carrier)) :=
        (isOpen_discrete {o}).prod isOpen_univ
      have hmem : p ∈ {o} ×ˢ (Set.univ : Set P.carrier) := ⟨hp, trivial⟩
      have heq : Set.EqOn proj (fun _ => P.pt) ({o} ×ˢ Set.univ) := fun q hq => by
        have hqo : q.1 = o := Set.mem_singleton_iff.mp hq.1
        simp [proj, hqo]
      exact (continuous_const.continuousAt).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hopen.mem_nhds hmem) heq)
    · have hopen : IsOpen ({o'} ×ˢ (Set.univ : Set P.carrier)) :=
        (isOpen_discrete {o'}).prod isOpen_univ
      have hpo' : p.1 = o' := (hcases p.1).resolve_left hp
      have hmem : p ∈ {o'} ×ˢ (Set.univ : Set P.carrier) := ⟨hpo', trivial⟩
      have heq : Set.EqOn proj Prod.snd ({o'} ×ˢ Set.univ) := fun q hq => by
        have hq' : q.1 ≠ o := fun h => hne ((Set.mem_singleton_iff.mp hq.1).symm.trans h)
        simp [proj, hq']
      exact (continuous_snd.continuousAt).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hopen.mem_nhds hmem) heq)
  have hproj_quot : Topology.IsQuotientMap proj := by
    let sec : P.carrier → EuclideanSphere 0 × P.carrier := fun x => (o', x)
    have hsec : Continuous sec := continuous_const.prodMk continuous_id
    have hlr : proj ∘ sec = id := funext fun x => by simp [proj, sec, hne]
    refine ⟨⟨?_⟩, Function.RightInverse.surjective (congrFun hlr)⟩
    apply le_antisymm
    · rw [← continuous_id_iff_le]
      have hcomp : Continuous[P.top, TopologicalSpace.coinduced proj instTopologicalSpaceProd]
          (proj ∘ sec) :=
        @Continuous.comp P.carrier (EuclideanSphere 0 × P.carrier) P.carrier P.top
          instTopologicalSpaceProd (TopologicalSpace.coinduced proj instTopologicalSpaceProd)
          sec proj (@continuous_coinduced_rng _ _ proj instTopologicalSpaceProd) hsec
      simpa [hlr] using hcomp
    · exact hproj_cont.coinduced_le
  have hfib : ∀ a b : EuclideanSphere 0 × P.carrier,
      proj a = proj b ↔ collapseMk W a = collapseMk W b := fun ⟨s₁, x₁⟩ ⟨s₂, x₂⟩ => by
    rw [collapseMk_eq_iff]
    simp only [proj, W, wedgeSubset, smashBoundary, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    rcases hcases s₁ with rfl | rfl <;> rcases hcases s₂ with rfl | rfl
    · simp
    · simp [hne, hne.symm, eq_comm]
    · simp [hne]
    · simp [hne]
      rintro rfl rfl
      rfl
  refine ⟨homeoOfQuotientMaps hproj_quot (isQuotientMap_collapseMk W) hfib, ?_⟩
  have hp : proj (o, P.pt) = P.pt := by simp [proj]
  rw [← hp]
  exact homeoOfQuotientMaps_apply hproj_quot (isQuotientMap_collapseMk W) hfib (o, P.pt)

/-- Pointed homeomorphism `cubeSmash (n + 1) P ≃ₜ* sphereSmash (n + 1) o P` via properness of
`cubeToSphere n o` (`IsProperMap.prodMap` → closed surjection → quotient map, valid for ALL `P`). -/
def cubeSmashHomeoSphereSmashSucc (n : ℕ) (o : EuclideanSphere (n + 1)) (P : PointedTop.{u}) :
    PointedHomeo (cubeSmash (n + 1) P) (sphereSmash (n + 1) o P) := by
  let S := smashBoundary (Cube.boundary (Fin (n + 1))) P.pt
  let W := wedgeSubset o P.pt
  let c := cubeToSphere n o
  have hprop : IsProperMap (Prod.map c (id : P.carrier → P.carrier)) :=
    (isProperMap_cubeToSphere n o).prodMap isProperMap_id
  have hquotProd : Topology.IsQuotientMap (Prod.map c (id : P.carrier → P.carrier)) :=
    hprop.isClosedMap.isQuotientMap hprop.continuous
      ((cubeToSphere_surjective n o).prodMap Function.surjective_id)
  let q₁ := collapseMk S
  let q₂ : (Fin (n + 1) → I) × P.carrier → (sphereSmash (n + 1) o P).carrier :=
    fun p => collapseMk W (c p.1, p.2)
  have hq₁ : Topology.IsQuotientMap q₁ := isQuotientMap_collapseMk S
  have hq₂ : Topology.IsQuotientMap q₂ := (isQuotientMap_collapseMk W).comp hquotProd
  have hmem : ∀ p : (Fin (n + 1) → I) × P.carrier, p ∈ S ↔ (c p.1, p.2) ∈ W := fun ⟨t, x⟩ => by
    simp only [S, W, wedgeSubset, smashBoundary, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro (ht | hx)
      · exact Or.inl (cubeToSphere_boundary n o ht)
      · exact Or.inr hx
    · rintro (hc | hx)
      · let t₀ : Fin (n + 1) → I := fun _ => 0
        have ht₀ : t₀ ∈ Cube.boundary (Fin (n + 1)) := ⟨0, Or.inl rfl⟩
        have heq : c t = c t₀ := hc.trans (cubeToSphere_boundary n o ht₀).symm
        rcases (cubeToSphere_eq_iff n o t t₀).mp heq with rfl | ⟨ht, _⟩
        · exact Or.inl ht₀
        · exact Or.inl ht
      · exact Or.inr hx
  have hfib : ∀ a b : (Fin (n + 1) → I) × P.carrier, q₁ a = q₁ b ↔ q₂ a = q₂ b := fun a b => by
    change collapseMk S a = collapseMk S b ↔
      collapseMk W (c a.1, a.2) = collapseMk W (c b.1, b.2)
    rw [collapseMk_eq_iff, collapseMk_eq_iff, hmem a, hmem b]
    constructor
    · rintro (rfl | ⟨ha, hb⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨ha, hb⟩
    · rintro (heq | ⟨ha, hb⟩)
      · have h1 : c a.1 = c b.1 :=
          congrArg (Prod.fst : EuclideanSphere (n + 1) × P.carrier → EuclideanSphere (n + 1)) heq
        have h2 : a.2 = b.2 :=
          congrArg (Prod.snd : EuclideanSphere (n + 1) × P.carrier → P.carrier) heq
        rcases (cubeToSphere_eq_iff n o a.1 b.1).mp h1 with h1eq | ⟨ha1, hb1⟩
        · exact Or.inl (Prod.ext h1eq h2)
        · exact Or.inr ⟨(hmem a).mp (Or.inl ha1), (hmem b).mp (Or.inl hb1)⟩
      · exact Or.inr ⟨ha, hb⟩
  refine ⟨homeoOfQuotientMaps hq₁ hq₂ hfib, ?_⟩
  change homeoOfQuotientMaps hq₁ hq₂ hfib (q₁ (fun _ => 0, P.pt)) = collapseMk W (o, P.pt)
  rw [homeoOfQuotientMaps_apply]
  exact collapseMk_eq_pt_of_mem (Or.inr rfl) (Or.inr rfl)

/-- **Canonical pointed homeomorphism `cubeSmash m P ≃ₜ* sphereSmash m o P` for EVERY `m : ℕ`,
EVERY sphere basepoint `o : EuclideanSphere m`, and EVERY pointed space `P`.** -/
def cubeSmashHomeoSphereSmash (m : ℕ) (o : EuclideanSphere m) (P : PointedTop.{u}) :
    PointedHomeo (cubeSmash m P) (sphereSmash m o P) :=
  match m with
  | 0 => (pointedHomeoCubeSmashZero P).symm.trans (pointedHomeoSphereSmashZero o P)
  | n + 1 => cubeSmashHomeoSphereSmashSucc n o P

/-- **Canonical pointed homeomorphism `Σ^m(P) ≃ₜ* S^m ∧ P` for EVERY `m : ℕ`, EVERY sphere
basepoint `o : EuclideanSphere m`, and EVERY pointed space `P`.** -/
def iteratedReducedSuspHomeoSphereSmash (m : ℕ) (o : EuclideanSphere m) (P : PointedTop.{u}) :
    PointedHomeo (iteratedReducedSusp m P) (sphereSmash m o P) :=
  (iteratedReducedSuspHomeoCubeSmash m P).trans (cubeSmashHomeoSphereSmash m o P)

/-! ## Section 4: Full All-Degree Weak Contractibility Bridge with Basepoint Transport -/

section WeakContractibilityBridge

variable {X : Type u} [TopologicalSpace X] [UCompactlyGeneratedSpace.{u} X]
variable {Y : Type u} [TopologicalSpace Y]

/-- **Degree 0 (`π₀`) exact bridge**: `basedMaps x₀ y₀` has trivial `ZerothHomotopy` if and only if
every based continuous map `(X, x₀) → (Y, y₀)` is based-nullhomotopic rel `{x₀}`. -/
theorem basedMaps_zerothHomotopy_bijective_iff (x₀ : X) (y₀ : Y) :
    Function.Bijective
      (zerothHomotopyMap
        (TopCat.const (X := basedMaps (X := TopCat.of X) (Y := TopCat.of Y) x₀ y₀)
          (Y := TopCat.of PUnit.{u + 1}) PUnit.unit).hom) ↔
    BasedNullhomotopicAll ⟨X, x₀⟩ ⟨Y, y₀⟩ := by
  let c := constBased x₀ y₀
  constructor
  · intro hbij f hf
    let bf : basedMaps (X := TopCat.of X) (Y := TopCat.of Y) x₀ y₀ := ⟨f, hf⟩
    have heq : ZerothHomotopy.mk bf = ZerothHomotopy.mk c :=
      hbij.injective (Subsingleton.elim _ _)
    have hjoin : Joined bf c := Quotient.exact heq
    exact (basedMaps_joined_iff x₀ y₀ bf c).mp hjoin
  · intro hnull
    refine ⟨?_, ?_⟩
    · intro a b _
      induction a using Quotient.inductionOn with
      | h f =>
        induction b using Quotient.inductionOn with
        | h g =>
          have hf : Joined f c := (basedMaps_joined_iff x₀ y₀ f c).mpr (hnull f.val f.property)
          have hg : Joined g c := (basedMaps_joined_iff x₀ y₀ g c).mpr (hnull g.val g.property)
          exact Quotient.sound (hf.trans hg.symm)
    · intro y
      refine ⟨ZerothHomotopy.mk c, ?_⟩
      induction y using Quotient.inductionOn with
      | h u => cases u; rfl

/-- Exact bijection between `GenLoop (Fin m) (basedMaps x₀ y₀) (constBased x₀ y₀)` and based maps
out of `cubeSmash m ⟨X, x₀⟩`. -/
def genLoopBasedMapsEquivCubeSmash (m : ℕ) (x₀ : X) (y₀ : Y) :
    GenLoop (Fin m) (basedMaps (X := TopCat.of X) (Y := TopCat.of Y) x₀ y₀) (constBased x₀ y₀) ≃
      BasedMap (cubeSmash m ⟨X, x₀⟩) ⟨Y, y₀⟩ :=
  (basedMapsRelAdjEquiv (K := Fin m → I) (Cube.boundary (Fin m)) x₀ y₀).trans
    (collapseMapEquiv (smashBoundary (Cube.boundary (Fin m)) x₀) (Or.inr rfl) y₀).symm

theorem genLoopBasedMaps_homotopic_iff_cubeSmash (m : ℕ) (x₀ : X) (y₀ : Y)
    (p q : GenLoop (Fin m) (basedMaps (X := TopCat.of X) (Y := TopCat.of Y) x₀ y₀)
      (constBased x₀ y₀)) :
    GenLoop.Homotopic p q ↔
      (genLoopBasedMapsEquivCubeSmash m x₀ y₀ p).val.HomotopicRel
        (genLoopBasedMapsEquivCubeSmash m x₀ y₀ q).val {(cubeSmash m ⟨X, x₀⟩).pt} := by
  let S := smashBoundary (Cube.boundary (Fin m)) x₀
  have hcol := collapse_homotopicRel_iff S (s₀ := ((fun _ : Fin m => (0 : I)), x₀)) (Or.inr rfl) y₀
    (genLoopBasedMapsEquivCubeSmash m x₀ y₀ p) (genLoopBasedMapsEquivCubeSmash m x₀ y₀ q)
  refine Iff.trans ?_ hcol.symm
  change p.val.HomotopicRel q.val (Cube.boundary (Fin m)) ↔ _
  rw [basedMaps_homotopicRel_iff (Cube.boundary (Fin m)) x₀ y₀ p.val q.val]
  have hp : (collapseMapEquiv S (s₀ := ((fun _ : Fin m => (0 : I)), x₀)) (Or.inr rfl) y₀
      (genLoopBasedMapsEquivCubeSmash m x₀ y₀ p)).val = (basedMapsAdjEquiv x₀ y₀ p.val).val :=
    congrArg Subtype.val
      ((collapseMapEquiv S (s₀ := ((fun _ : Fin m => (0 : I)), x₀)) (Or.inr rfl) y₀).apply_symm_apply
        (basedMapsRelAdjEquiv (Cube.boundary (Fin m)) x₀ y₀ p))
  have hq : (collapseMapEquiv S (s₀ := ((fun _ : Fin m => (0 : I)), x₀)) (Or.inr rfl) y₀
      (genLoopBasedMapsEquivCubeSmash m x₀ y₀ q)).val = (basedMapsAdjEquiv x₀ y₀ q.val).val :=
    congrArg Subtype.val
      ((collapseMapEquiv S (s₀ := ((fun _ : Fin m => (0 : I)), x₀)) (Or.inr rfl) y₀).apply_symm_apply
        (basedMapsRelAdjEquiv (Cube.boundary (Fin m)) x₀ y₀ q))
  rw [hp, hq]

/-- **Higher-degree bijection at the constant basepoint (`cubeSmash` model)**:
`π_m(basedMaps x₀ y₀, constBased x₀ y₀) ≃ [cubeSmash m (X, x₀), (Y, y₀)]_*` for all `m : ℕ`. -/
def piBasedMapsConstEquivCubeSmash (m : ℕ) (x₀ : X) (y₀ : Y) :
    π_ m (basedMaps (X := TopCat.of X) (Y := TopCat.of Y) x₀ y₀) (constBased x₀ y₀) ≃
      BasedHomotopyClasses (cubeSmash m ⟨X, x₀⟩) ⟨Y, y₀⟩ :=
  Quotient.congr (genLoopBasedMapsEquivCubeSmash m x₀ y₀) fun p q =>
    genLoopBasedMaps_homotopic_iff_cubeSmash m x₀ y₀ p q

theorem piBasedMapsConstEquivCubeSmash_const (m : ℕ) (x₀ : X) (y₀ : Y) :
    piBasedMapsConstEquivCubeSmash m x₀ y₀ ⟦GenLoop.const⟧ =
      basedConstClass (cubeSmash m ⟨X, x₀⟩) ⟨Y, y₀⟩ := by
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  apply ContinuousMap.ext
  intro z
  obtain ⟨e, rfl⟩ := (isQuotientMap_collapseMk _).surjective z
  exact isQuotientMap_lift_apply (isQuotientMap_collapseMk _) _ _ e

/-- **Higher-degree bijection at the constant basepoint (`iteratedReducedSusp` model)**:
`π_m(basedMaps x₀ y₀, constBased x₀ y₀) ≃ [Σ^m(X, x₀), (Y, y₀)]_*` for all `m : ℕ`. -/
def piBasedMapsConstEquivIteratedReducedSusp (m : ℕ) (x₀ : X) (y₀ : Y) :
    π_ m (basedMaps (X := TopCat.of X) (Y := TopCat.of Y) x₀ y₀) (constBased x₀ y₀) ≃
      BasedHomotopyClasses (iteratedReducedSusp m ⟨X, x₀⟩) ⟨Y, y₀⟩ :=
  (piBasedMapsConstEquivCubeSmash m x₀ y₀).trans
    (basedHomotopyClassesCongrLeft (iteratedReducedSuspHomeoCubeSmash m ⟨X, x₀⟩).symm ⟨Y, y₀⟩)

theorem piBasedMapsConstEquivIteratedReducedSusp_const (m : ℕ) (x₀ : X) (y₀ : Y) :
    piBasedMapsConstEquivIteratedReducedSusp m x₀ y₀ ⟦GenLoop.const⟧ =
      basedConstClass (iteratedReducedSusp m ⟨X, x₀⟩) ⟨Y, y₀⟩ :=
  (congrArg (basedHomotopyClassesCongrLeft (iteratedReducedSuspHomeoCubeSmash m ⟨X, x₀⟩).symm ⟨Y, y₀⟩)
    (piBasedMapsConstEquivCubeSmash_const m x₀ y₀)).trans
    (basedHomotopyClassesCongrLeft_const _ _)

/-- **Higher-degree bijection at the constant basepoint (`sphereSmash` model)**:
`π_m(basedMaps x₀ y₀, constBased x₀ y₀) ≃ [S^m ∧ (X, x₀), (Y, y₀)]_*` for all `m : ℕ` and any
sphere basepoint `o : EuclideanSphere m`. -/
def piBasedMapsConstEquivSphereSmash (m : ℕ) (o : EuclideanSphere m) (x₀ : X) (y₀ : Y) :
    π_ m (basedMaps (X := TopCat.of X) (Y := TopCat.of Y) x₀ y₀) (constBased x₀ y₀) ≃
      BasedHomotopyClasses (sphereSmash m o ⟨X, x₀⟩) ⟨Y, y₀⟩ :=
  (piBasedMapsConstEquivCubeSmash m x₀ y₀).trans
    (basedHomotopyClassesCongrLeft (cubeSmashHomeoSphereSmash m o ⟨X, x₀⟩) ⟨Y, y₀⟩)

theorem piBasedMapsConstEquivSphereSmash_const (m : ℕ) (o : EuclideanSphere m) (x₀ : X) (y₀ : Y) :
    piBasedMapsConstEquivSphereSmash m o x₀ y₀ ⟦GenLoop.const⟧ =
      basedConstClass (sphereSmash m o ⟨X, x₀⟩) ⟨Y, y₀⟩ :=
  (congrArg (basedHomotopyClassesCongrLeft (cubeSmashHomeoSphereSmash m o ⟨X, x₀⟩) ⟨Y, y₀⟩)
    (piBasedMapsConstEquivCubeSmash_const m x₀ y₀)).trans
    (basedHomotopyClassesCongrLeft_const _ _)

/-- Triviality of `π_(n+1)(basedMaps x₀ y₀, constBased x₀ y₀)` is equivalent to based nullity
of all maps `Σ^(n+1)(X, x₀) →* (Y, y₀)`. -/
theorem subsingleton_pi_basedMaps_const_iff_iteratedReducedSusp (n : ℕ) (x₀ : X) (y₀ : Y) :
    Subsingleton (π_ (n + 1) (basedMaps (X := TopCat.of X) (Y := TopCat.of Y) x₀ y₀)
      (constBased x₀ y₀)) ↔
    BasedNullhomotopicAll (iteratedReducedSusp (n + 1) ⟨X, x₀⟩) ⟨Y, y₀⟩ := by
  rw [basedNullhomotopicAll_iff_subsingleton]
  exact (piBasedMapsConstEquivIteratedReducedSusp (n + 1) x₀ y₀).subsingleton_congr

/-- Triviality of `π_(n+1)(basedMaps x₀ y₀, constBased x₀ y₀)` is equivalent to based nullity
of all maps `(S^(n+1), o) ∧ (X, x₀) →* (Y, y₀)`. -/
theorem subsingleton_pi_basedMaps_const_iff_sphereSmash (n : ℕ)
    (o : EuclideanSphere (n + 1)) (x₀ : X) (y₀ : Y) :
    Subsingleton (π_ (n + 1) (basedMaps (X := TopCat.of X) (Y := TopCat.of Y) x₀ y₀)
      (constBased x₀ y₀)) ↔
    BasedNullhomotopicAll (sphereSmash (n + 1) o ⟨X, x₀⟩) ⟨Y, y₀⟩ := by
  rw [basedNullhomotopicAll_iff_subsingleton]
  exact (piBasedMapsConstEquivSphereSmash (n + 1) o x₀ y₀).subsingleton_congr

/-- Subsingleton lemma for `π_(n+1) PUnit`. -/
private theorem subsingleton_pi_punit (n : ℕ) :
    Subsingleton (π_ (n + 1) (TopCat.of PUnit.{u + 1}) PUnit.unit) := by
  refine ⟨fun a b => ?_⟩
  refine Quotient.inductionOn₂ a b fun p q => ?_
  apply congrArg (Quotient.mk _)
  apply GenLoop.ext
  intro t
  exact Subsingleton.elim _ _

/-- Bijectivity of `homotopyGroupMap` into `PUnit` is equivalent to `Subsingleton` of the source
homotopy group. -/
private theorem bijective_homotopyGroupMap_const_punit_iff {Z : Type u} [TopologicalSpace Z]
    (z : Z) (n : ℕ) :
    Function.Bijective
      (homotopyGroupMap
        (TopCat.const (X := TopCat.of Z) (Y := TopCat.of PUnit.{u + 1}) PUnit.unit).hom z n) ↔
    Subsingleton (π_ (n + 1) Z z) := by
  have : Subsingleton (π_ (n + 1) (TopCat.of PUnit.{u + 1}) PUnit.unit) :=
    subsingleton_pi_punit n
  constructor
  · intro hbij
    exact hbij.injective.subsingleton
  · intro hsub
    refine ⟨fun a b _ => hsub.elim a b, fun y => ⟨1, Subsingleton.elim _ y⟩⟩

/-- **Basepoint transport in `basedMaps x₀ y₀`**: if `f` is based-nullhomotopic (hence joined by
a path to `constBased x₀ y₀`), then `π_(n+1)(basedMaps x₀ y₀, f)` is trivial if and only if
`π_(n+1)(basedMaps x₀ y₀, constBased x₀ y₀)` is trivial. -/
theorem subsingleton_pi_basedMaps_iff_const_of_basedNullhomotopic
    (x₀ : X) (y₀ : Y) (f : basedMaps (X := TopCat.of X) (Y := TopCat.of Y) x₀ y₀)
    (hf : f.val.HomotopicRel (ContinuousMap.const X y₀) {x₀}) (n : ℕ) :
    Subsingleton (π_ (n + 1) (basedMaps (X := TopCat.of X) (Y := TopCat.of Y) x₀ y₀) f) ↔
    Subsingleton (π_ (n + 1) (basedMaps (X := TopCat.of X) (Y := TopCat.of Y) x₀ y₀)
      (constBased x₀ y₀)) := by
  have hjoin : Joined f (constBased x₀ y₀) := (basedMaps_joined_iff x₀ y₀ f (constBased x₀ y₀)).mpr hf
  exact (homotopyGroupEquivOfPath hjoin.somePath).subsingleton_congr

/-- **MAIN BRIDGE (Iterated Reduced Suspension Form)**:
For any compactly generated `X`, any topological space `Y`, and basepoints `x₀ : X`, `y₀ : Y`,
the actual based compact-open mapping space `basedMaps x₀ y₀` is weakly contractible
if and only if every based continuous map out of every iterated reduced suspension
`Σ^m(X, x₀)` (`m = 0, 1, 2, ...`) into `(Y, y₀)` is based-nullhomotopic. -/
theorem basedMaps_weakContractible_iff_iteratedReducedSusp (x₀ : X) (y₀ : Y) :
    IsWeakHomotopyEquivalence
      (TopCat.const (X := basedMaps (X := TopCat.of X) (Y := TopCat.of Y) x₀ y₀)
        (Y := TopCat.of PUnit.{u + 1}) PUnit.unit).hom ↔
    ∀ m : ℕ, BasedNullhomotopicAll (iteratedReducedSusp m ⟨X, x₀⟩) ⟨Y, y₀⟩ := by
  unfold IsWeakHomotopyEquivalence
  rw [basedMaps_zerothHomotopy_bijective_iff x₀ y₀]
  constructor
  · rintro ⟨h0, hpos⟩ m
    cases m with
    | zero => exact h0
    | succ n =>
      exact (subsingleton_pi_basedMaps_const_iff_iteratedReducedSusp n x₀ y₀).mp
        ((bijective_homotopyGroupMap_const_punit_iff (constBased x₀ y₀) n).mp
          (hpos (constBased x₀ y₀) n))
  · intro hall
    refine ⟨hall 0, fun f n => ?_⟩
    rw [bijective_homotopyGroupMap_const_punit_iff f n,
      subsingleton_pi_basedMaps_iff_const_of_basedNullhomotopic x₀ y₀ f (hall 0 f.val f.property) n,
      subsingleton_pi_basedMaps_const_iff_iteratedReducedSusp n x₀ y₀]
    exact hall (n + 1)

/-- **MAIN BRIDGE (Euclidean Sphere-Smash Form)**:
For any compactly generated `X`, any `Y`, basepoints `x₀ : X`, `y₀ : Y`, and ANY family of
sphere basepoints `o : ∀ m, EuclideanSphere m`, `basedMaps x₀ y₀` is weakly contractible if and
only if every based continuous map `(S^m, o m) ∧ (X, x₀) →* (Y, y₀)` (`m = 0, 1, 2, ...`) is
based-nullhomotopic. -/
theorem basedMaps_weakContractible_iff_sphereSmash (o : ∀ m, EuclideanSphere m) (x₀ : X) (y₀ : Y) :
    IsWeakHomotopyEquivalence
      (TopCat.const (X := basedMaps (X := TopCat.of X) (Y := TopCat.of Y) x₀ y₀)
        (Y := TopCat.of PUnit.{u + 1}) PUnit.unit).hom ↔
    ∀ m : ℕ, BasedNullhomotopicAll (sphereSmash m (o m) ⟨X, x₀⟩) ⟨Y, y₀⟩ := by
  rw [basedMaps_weakContractible_iff_iteratedReducedSusp x₀ y₀]
  exact forall_congr' fun m =>
    basedNullhomotopicAll_congrLeft (iteratedReducedSuspHomeoSphereSmash m (o m) ⟨X, x₀⟩) ⟨Y, y₀⟩

/-- **MAIN BRIDGE (Direct Relative Cube-Boundary Family Form)**:
`basedMaps x₀ y₀` is weakly contractible if and only if:
(0) every based map `X →* Y` is nullhomotopic rel `{x₀}`, and
(n+1) for every `n : ℕ`, every map `I^(Fin (n+1)) × X → Y` sending
`(∂I^(Fin (n+1)) × X) ∪ (I^(Fin (n+1)) × {x₀})` to `y₀` is nullhomotopic relative to that subset. -/
theorem basedMaps_weakContractible_iff_cubeRelative (x₀ : X) (y₀ : Y) :
    IsWeakHomotopyEquivalence
      (TopCat.const (X := basedMaps (X := TopCat.of X) (Y := TopCat.of Y) x₀ y₀)
        (Y := TopCat.of PUnit.{u + 1}) PUnit.unit).hom ↔
    BasedNullhomotopicAll ⟨X, x₀⟩ ⟨Y, y₀⟩ ∧
      ∀ n : ℕ, ∀ F : C((Fin (n + 1) → I) × X, Y),
        (∀ p ∈ smashBoundary (Cube.boundary (Fin (n + 1))) x₀, F p = y₀) →
        F.HomotopicRel (ContinuousMap.const _ y₀)
          (smashBoundary (Cube.boundary (Fin (n + 1))) x₀) := by
  rw [basedMaps_weakContractible_iff_iteratedReducedSusp x₀ y₀]
  have hstep : ∀ n : ℕ,
      BasedNullhomotopicAll (iteratedReducedSusp (n + 1) ⟨X, x₀⟩) ⟨Y, y₀⟩ ↔
        ∀ F : C((Fin (n + 1) → I) × X, Y),
          (∀ p ∈ smashBoundary (Cube.boundary (Fin (n + 1))) x₀, F p = y₀) →
          F.HomotopicRel (ContinuousMap.const _ y₀)
            (smashBoundary (Cube.boundary (Fin (n + 1))) x₀) := fun n => by
    rw [basedNullhomotopicAll_congrLeft (iteratedReducedSuspHomeoCubeSmash (n + 1) ⟨X, x₀⟩)]
    let S := smashBoundary (Cube.boundary (Fin (n + 1))) x₀
    let s₀ : (Fin (n + 1) → I) × X := (fun _ => 0, x₀)
    have hs₀ : s₀ ∈ S := Or.inr rfl
    constructor
    · intro h F hF
      let f := (collapseMapEquiv S hs₀ y₀).symm ⟨F, hF⟩
      have hf : f.val.HomotopicRel (ContinuousMap.const _ y₀) {(cubeSmash (n + 1) ⟨X, x₀⟩).pt} :=
        h f.val f.property
      have hrel := (collapse_homotopicRel_iff S hs₀ y₀ f ⟨ContinuousMap.const _ y₀, rfl⟩).mp hf
      have heq : (collapseMapEquiv S hs₀ y₀ f).val = F :=
        congrArg Subtype.val ((collapseMapEquiv S hs₀ y₀).apply_symm_apply ⟨F, hF⟩)
      have hconst : (collapseMapEquiv S hs₀ y₀ ⟨ContinuousMap.const _ y₀, rfl⟩).val =
          ContinuousMap.const _ y₀ := ContinuousMap.ext fun _ => rfl
      rw [heq, hconst] at hrel
      exact hrel
    · intro h f hf
      have hF : ∀ p ∈ S, (collapseMapEquiv S hs₀ y₀ ⟨f, hf⟩).val p = y₀ :=
        (collapseMapEquiv S hs₀ y₀ ⟨f, hf⟩).property
      have hrel := h _ hF
      exact (collapse_homotopicRel_iff S hs₀ y₀ ⟨f, hf⟩ ⟨ContinuousMap.const _ y₀, rfl⟩).mpr hrel
  constructor
  · intro hall
    exact ⟨hall 0, fun n => (hstep n).mp (hall (n + 1))⟩
  · rintro ⟨h0, hpos⟩ m
    cases m with
    | zero => exact h0
    | succ n => exact (hstep n).mpr (hpos n)

end WeakContractibilityBridge

/-! ### Simplicial Realization & Strict Simplicial Pointed Mapping Fiber Bridge -/

section SimplicialRealizationBridge

variable (B : SSet.{u}) (K : CompactlyGeneratedWeakHausdorff.{u})

/-- Realized pointed space `(|B|, realizedVertex B b)`. -/
def realizedPointed (b : B _⦋0⦌) : PointedTop.{u} where
  carrier := toTop.obj B
  pt := PointedCompactOpen.realizedVertex B b

/-- **Complete 5-way equivalence for any realized simplicial source `|B|` and CGWH target `K`**:
the Book's strict simplicial `pointedMappingFiber`, the ordinary compact-open `basedMaps`,
the CGWH function-space `cgBasedMaps`, the iterated reduced suspension nullity tests
`Σ^m |B| →* K`, and the sphere-smash nullity tests `S^m ∧ |B| →* K` are all equivalent. -/
theorem pointedMappingFiber_weaklyContractible_tfae (b : B _⦋0⦌) (y₀ : cgForgetToTop.obj K)
    (o : ∀ m, EuclideanSphere m) :
    (IsWeaklyContractible (pointedMappingFiber B K b y₀) ↔
      IsWeakHomotopyEquivalence
        (TopCat.const (X := basedMaps (PointedCompactOpen.realizedVertex B b) y₀)
          (Y := TopCat.of PUnit.{u + 1}) PUnit.unit).hom) ∧
    (IsWeakHomotopyEquivalence
        (TopCat.const (X := basedMaps (PointedCompactOpen.realizedVertex B b) y₀)
          (Y := TopCat.of PUnit.{u + 1}) PUnit.unit).hom ↔
      IsWeakHomotopyEquivalence
        (TopCat.const
          (X := cgBasedMaps (cgGeometricRealization.obj B) K
            (PointedCompactOpen.realizedVertex B b) y₀)
          (Y := TopCat.of PUnit.{u + 1}) PUnit.unit).hom) ∧
    (IsWeakHomotopyEquivalence
        (TopCat.const (X := basedMaps (PointedCompactOpen.realizedVertex B b) y₀)
          (Y := TopCat.of PUnit.{u + 1}) PUnit.unit).hom ↔
      ∀ m : ℕ, BasedNullhomotopicAll (iteratedReducedSusp m (realizedPointed B b))
        ⟨cgForgetToTop.obj K, y₀⟩) ∧
    (IsWeakHomotopyEquivalence
        (TopCat.const (X := basedMaps (PointedCompactOpen.realizedVertex B b) y₀)
          (Y := TopCat.of PUnit.{u + 1}) PUnit.unit).hom ↔
      ∀ m : ℕ, BasedNullhomotopicAll (sphereSmash m (o m) (realizedPointed B b))
        ⟨cgForgetToTop.obj K, y₀⟩) := by
  let : UCompactlyGeneratedSpace.{u} (toTop.obj B) := compactlyGenerated_realization B
  exact ⟨pointedMappingFiber_weaklyContractible_iff B K b y₀,
    (cgBasedMaps_weakContractible_iff_basedMaps (cgGeometricRealization.obj B) K
      (PointedCompactOpen.realizedVertex B b) y₀).symm,
    basedMaps_weakContractible_iff_iteratedReducedSusp (PointedCompactOpen.realizedVertex B b) y₀,
    basedMaps_weakContractible_iff_sphereSmash o (PointedCompactOpen.realizedVertex B b) y₀⟩

end SimplicialRealizationBridge

/-! ## Section 5: Direct Specialization to the Exact HTT Warning 7.2.2.31 Premise `hS` -/

/-- The classifying simplicial set `B(ℤ/p) = N(B(ℤ/p))`. -/
abbrev BZp (p : ℕ) : SSet.{0} := nerve (SingleObj (Multiplicative (ZMod p)))

/-- The unique vertex of `B(ℤ/p)`. -/
abbrev bZp (p : ℕ) : (BZp p) _⦋0⦌ := nerveVertex (SingleObj.star (Multiplicative (ZMod p)))

/-- The literal pointed classifying space `(|B(ℤ/p)|, b_p)` for HTT Warning 7.2.2.31. -/
def classifyingPointed (p : ℕ) : PointedTop.{0} :=
  realizedPointed (BZp p) (bZp p)

/-- The literal pointed geometric coefficient `(WielandPowerAttachment.space p, basepoint p)`. -/
def coefficientPointed (p : ℕ) : PointedTop.{0} where
  carrier := cgForgetToTop.obj (coefficient p)
  pt := basepoint p

/-- **Exact equivalence between the literal `hS` in `Integration.lean` / `TorsionBatchAssembly.lean`
and ordinary based nullhomotopy on all iterated reduced suspensions `Σ^m |B(ℤ/p)|` (`m ≥ 0`).** -/
theorem hS_iff_iteratedReducedSusp_nullity (p : ℕ) :
    IsWeakHomotopyEquivalence
      (TopCat.const (X := basedMaps (PointedCompactOpen.realizedVertex (BZp p) (bZp p)) (basepoint p))
        (Y := TopCat.of PUnit.{1}) PUnit.unit).hom ↔
    ∀ m : ℕ, BasedNullhomotopicAll (iteratedReducedSusp m (classifyingPointed p))
      (coefficientPointed p) :=
  (pointedMappingFiber_weaklyContractible_tfae (BZp p) (coefficient p) (bZp p) (basepoint p)
    standardSpherePt).2.2.1

/-- **Exact equivalence between the literal `hS` and ordinary based nullhomotopy on all Euclidean
sphere smashes `(S^m, o m) ∧ |B(ℤ/p)|` (`m ≥ 0`), for ANY sphere basepoints `o`.** -/
theorem hS_iff_sphereSmash_nullity (p : ℕ) (o : ∀ m, EuclideanSphere m) :
    IsWeakHomotopyEquivalence
      (TopCat.const (X := basedMaps (PointedCompactOpen.realizedVertex (BZp p) (bZp p)) (basepoint p))
        (Y := TopCat.of PUnit.{1}) PUnit.unit).hom ↔
    ∀ m : ℕ, BasedNullhomotopicAll (sphereSmash m (o m) (classifyingPointed p))
      (coefficientPointed p) :=
  (pointedMappingFiber_weaklyContractible_tfae (BZp p) (coefficient p) (bZp p) (basepoint p) o).2.2.2

/-- **Exact equivalence with `ConstantDeckDiagonals p (cgForgetToTop.obj (coefficient p))`**:
combines `hS_iff_iteratedReducedSusp_nullity` with `WielandReview.pointed_iff`. -/
theorem constantDeckDiagonals_iff_iteratedReducedSusp_nullity (p : ℕ) [Fact p.Prime] :
    ConstantDeckDiagonals p (cgForgetToTop.obj (coefficient p)) ↔
    ∀ m : ℕ, BasedNullhomotopicAll (iteratedReducedSusp m (classifyingPointed p))
      (coefficientPointed p) :=
  (WielandReview.pointed_iff p (coefficient p) (basepoint p)).symm.trans
    (hS_iff_iteratedReducedSusp_nullity p)

/-- Apply the coefficient obstruction theorem using based nullity for all iterated reduced suspensions of the realized cyclic classifying space. The full Warning also involves separate site and cohomological-dimension identifications. -/
theorem obstruction_of_iteratedReducedSusp_nullity (p : ℕ) [Fact p.Prime]
    (hSusp : ∀ m : ℕ, BasedNullhomotopicAll (iteratedReducedSusp m (classifyingPointed p))
      (coefficientPointed p)) :
    let K := coefficient p
    let YK := cgForgetToTop.obj K
    let C := (wielandInfinitySheaves p : SSet.{1})
    let hS := (hS_iff_iteratedReducedSusp_nullity p).mpr hSusp
    let hd : ConstantDeckDiagonals p YK := (WielandReview.pointed_iff p K (basepoint p)).1 hS
    let e := circleLoopConstantSheafEdge p K hd
    IsIso (homMk (e.map (spaceStalk p))) ∧ IsNConnective ⊤ e ∧ ¬ IsIso (homMk e) ∧
      (∀ U, ¬ simplicialGeometricWeakEquivalences ((circleLoopConstantSingular p YK).app U)) ∧
      hypercompletion C ≠ ⊤ ∧ (∀ n, ¬ IsLocallyOfHomotopyDimensionLE.{0} C n) ∧
      (∃ t : C _⦋0⦌, IsFinal C t ∧ ∀ n : WithBot ℕ, ¬ HasHomotopyDimensionLE C t n) ∧
      ∀ t : C _⦋0⦌, IsFinal C t → ∀ n : WithBot ℕ,
        ∃ (U : C _⦋0⦌) (f : Edge U t),
          IsNConnective (n.map (fun k : ℕ ↦ (k : WithTop ℕ))) f ∧ ¬ Nonempty (Edge t U) :=
  TorsionBatchAssembly.obstruction_of_sullivan p
    ((hS_iff_iteratedReducedSusp_nullity p).mpr hSusp)

/-- Apply the coefficient obstruction theorem using sphere-smash nullity at the specified sphere basepoints. -/
theorem obstruction_of_sphereSmash_nullity (p : ℕ) [Fact p.Prime]
    (o : ∀ m, EuclideanSphere m)
    (hSmash : ∀ m : ℕ, BasedNullhomotopicAll (sphereSmash m (o m) (classifyingPointed p))
      (coefficientPointed p)) :
    let K := coefficient p
    let YK := cgForgetToTop.obj K
    let C := (wielandInfinitySheaves p : SSet.{1})
    let hS := (hS_iff_sphereSmash_nullity p o).mpr hSmash
    let hd : ConstantDeckDiagonals p YK := (WielandReview.pointed_iff p K (basepoint p)).1 hS
    let e := circleLoopConstantSheafEdge p K hd
    IsIso (homMk (e.map (spaceStalk p))) ∧ IsNConnective ⊤ e ∧ ¬ IsIso (homMk e) ∧
      (∀ U, ¬ simplicialGeometricWeakEquivalences ((circleLoopConstantSingular p YK).app U)) ∧
      hypercompletion C ≠ ⊤ ∧ (∀ n, ¬ IsLocallyOfHomotopyDimensionLE.{0} C n) ∧
      (∃ t : C _⦋0⦌, IsFinal C t ∧ ∀ n : WithBot ℕ, ¬ HasHomotopyDimensionLE C t n) ∧
      ∀ t : C _⦋0⦌, IsFinal C t → ∀ n : WithBot ℕ,
        ∃ (U : C _⦋0⦌) (f : Edge U t),
          IsNConnective (n.map (fun k : ℕ ↦ (k : WithTop ℕ))) f ∧ ¬ Nonempty (Edge t U) :=
  TorsionBatchAssembly.obstruction_of_sullivan p
    ((hS_iff_sphereSmash_nullity p o).mpr hSmash)

/-- The prime-two coefficient obstruction under the iterated reduced suspension nullity tests. -/
theorem obstruction_two_of_iteratedReducedSusp_nullity
    (hSusp : ∀ m : ℕ, BasedNullhomotopicAll (iteratedReducedSusp m (classifyingPointed 2))
      (coefficientPointed 2)) :
    let K := coefficient 2
    let YK := cgForgetToTop.obj K
    let C := (wielandInfinitySheaves 2 : SSet.{1})
    let hS := (hS_iff_iteratedReducedSusp_nullity 2).mpr hSusp
    let hd : ConstantDeckDiagonals 2 YK := (WielandReview.pointed_iff 2 K (basepoint 2)).1 hS
    let e := circleLoopConstantSheafEdge 2 K hd
    IsIso (homMk (e.map (spaceStalk 2))) ∧ IsNConnective ⊤ e ∧ ¬ IsIso (homMk e) ∧
      (∀ U, ¬ simplicialGeometricWeakEquivalences ((circleLoopConstantSingular 2 YK).app U)) ∧
      hypercompletion C ≠ ⊤ ∧ (∀ n, ¬ IsLocallyOfHomotopyDimensionLE.{0} C n) ∧
      (∃ t : C _⦋0⦌, IsFinal C t ∧ ∀ n : WithBot ℕ, ¬ HasHomotopyDimensionLE C t n) ∧
      ∀ t : C _⦋0⦌, IsFinal C t → ∀ n : WithBot ℕ,
        ∃ (U : C _⦋0⦌) (f : Edge U t),
          IsNConnective (n.map (fun k : ℕ ↦ (k : WithTop ℕ))) f ∧ ¬ Nonempty (Edge t U) :=
  obstruction_of_iteratedReducedSusp_nullity 2 hSusp

/-! ## Section 6: Variance, Functoriality, and Real Test Consumers / Counterexamples -/

section FunctorialityAndVariance

/-- **Covariant target functoriality**: a pointed continuous map `h : Q₁ →* Q₂` transports
based nullhomotopies. -/
theorem basedNullhomotopic_postcomp {P : PointedTop.{u}} {Q₁ Q₂ : PointedTop.{w}}
    (h : BasedMap Q₁ Q₂) {f : C(P.carrier, Q₁.carrier)}
    (hf : f.HomotopicRel (ContinuousMap.const P.carrier Q₁.pt) {P.pt}) :
    (h.val.comp f).HomotopicRel (ContinuousMap.const P.carrier Q₂.pt) {P.pt} := by
  obtain ⟨H⟩ := hf
  refine ⟨{
    toContinuousMap := h.val.comp H.toContinuousMap
    map_zero_left := fun x => congrArg h.val (H.map_zero_left x)
    map_one_left := fun x => (congrArg h.val (H.map_one_left x)).trans h.property
    prop' := fun t x hx => congrArg h.val (H.prop' t x hx) }⟩

/-- **Contravariant source functoriality on `cubeSmash`**: a pointed map `g : P₁ →* P₂` induces
a pointed map `cubeSmash m P₁ →* cubeSmash m P₂`. -/
def cubeSmashMap (m : ℕ) {P₁ P₂ : PointedTop.{u}} (g : BasedMap P₁ P₂) :
    BasedMap (cubeSmash m P₁) (cubeSmash m P₂) :=
  let S₁ := smashBoundary (Cube.boundary (Fin m)) P₁.pt
  let S₂ := smashBoundary (Cube.boundary (Fin m)) P₂.pt
  let F : C((Fin m → I) × P₁.carrier, (cubeSmash m P₂).carrier) :=
    (collapseMk S₂).comp ((ContinuousMap.id _).prodMap g.val)
  have hF : ∀ p ∈ S₁, F p = (cubeSmash m P₂).pt := fun ⟨t, x⟩ hp => by
    rcases hp with ht | rfl
    · exact collapseMk_eq_pt_of_mem (Or.inr rfl) (Or.inl ht)
    · change collapseMk S₂ (t, g.val P₁.pt) = (cubeSmash m P₂).pt
      rw [g.property]
      exact collapseMk_eq_pt_of_mem (Or.inr rfl) (Or.inr rfl)
  (collapseMapEquiv S₁ (Or.inr rfl) (cubeSmash m P₂).pt).symm ⟨F, hF⟩

/-- **Contravariant source functoriality on `iteratedReducedSusp`**: a pointed map `g : P₁ →* P₂`
induces a pointed map `Σ^m(P₁) →* Σ^m(P₂)`. -/
def iteratedReducedSuspMap (m : ℕ) {P₁ P₂ : PointedTop.{u}} (g : BasedMap P₁ P₂) :
    BasedMap (iteratedReducedSusp m P₁) (iteratedReducedSusp m P₂) :=
  let e₁ := iteratedReducedSuspHomeoCubeSmash m P₁
  let e₂ := iteratedReducedSuspHomeoCubeSmash m P₂
  ⟨(homeoCM e₂.symm.toHomeomorph).comp
      ((cubeSmashMap m g).val.comp (homeoCM e₁.toHomeomorph)), by
    change e₂.symm.toHomeomorph ((cubeSmashMap m g).val (e₁.toHomeomorph _)) = _
    rw [e₁.map_pt, (cubeSmashMap m g).property, e₂.symm.map_pt]⟩

/-- Transport a based nullhomotopy test at a single suspension level along a pointed homotopy retraction. -/
theorem basedNullhomotopicAll_of_retract {P₁ P₂ : PointedTop.{u}} {Q : PointedTop.{w}}
    (g : BasedMap P₁ P₂) (r : BasedMap P₂ P₁)
    (hretract : (r.val.comp g.val).HomotopicRel (ContinuousMap.id P₁.carrier) {P₁.pt})
    (h₂ : BasedNullhomotopicAll P₂ Q) :
    BasedNullhomotopicAll P₁ Q := by
  intro f hf
  have hfg : (f.comp (r.val.comp g.val)).HomotopicRel f {P₁.pt} := by
    obtain ⟨H⟩ := hretract
    refine ⟨{
      toContinuousMap := f.comp H.toContinuousMap
      map_zero_left := fun x => congrArg f (H.map_zero_left x)
      map_one_left := fun x => congrArg f (H.map_one_left x)
      prop' := fun t x hx => congrArg f (H.prop' t x hx) }⟩
  have hfr_pt : (f.comp r.val) P₂.pt = Q.pt := by
    change f (r.val P₂.pt) = Q.pt
    rw [r.property, hf]
  have hfr_null : (f.comp r.val).HomotopicRel (ContinuousMap.const P₂.carrier Q.pt) {P₂.pt} :=
    h₂ (f.comp r.val) hfr_pt
  have hcomp_null :
      ((f.comp r.val).comp g.val).HomotopicRel (ContinuousMap.const P₁.carrier Q.pt) {P₁.pt} := by
    obtain ⟨H⟩ := hfr_null
    refine ⟨{
      toContinuousMap := H.toContinuousMap.comp ((ContinuousMap.id I).prodMap g.val)
      map_zero_left := fun x => H.map_zero_left (g.val x)
      map_one_left := fun x => H.map_one_left (g.val x)
      prop' := fun t x hx => by
        rw [Set.mem_singleton_iff.mp hx]
        change H (t, g.val P₁.pt) = (f.comp r.val) (g.val P₁.pt)
        rw [g.property]
        exact H.prop' t P₂.pt (Set.mem_singleton _) }⟩
  exact hfg.symm.trans hcomp_null

end FunctorialityAndVariance

/-! ### Consumer 1 (Positive, Unconditional on Actual `|B(ℤ/p)|`): Convex / Euclidean Ball Target -/

section PositiveConsumer

/-- A small CGWH Euclidean space `ℝ³` as a concrete target. -/
abbrev euclidean3CG : CompactlyGeneratedWeakHausdorff.{0} :=
  ⟨CompactlyGenerated.of (EuclideanSpace ℝ (Fin 3)), isWeakHausdorff_of_t2 _⟩

/-- Origin in `euclidean3CG`. -/
abbrev euclidean3Zero : cgForgetToTop.obj euclidean3CG :=
  (0 : EuclideanSpace ℝ (Fin 3))

/-- Every based continuous map from ANY pointed space `P` into `(ℝ³, 0)` is strictly
based-nullhomotopic via linear contraction `(1 - t) • f(x)`. -/
theorem basedNullhomotopicAll_euclidean3 (P : PointedTop.{0}) :
    BasedNullhomotopicAll P ⟨cgForgetToTop.obj euclidean3CG, euclidean3Zero⟩ := by
  intro f hf
  let g : C(P.carrier, EuclideanSpace ℝ (Fin 3)) := f
  refine ⟨{
    toFun := fun p => ((1 : ℝ) - (p.1 : ℝ)) • g p.2
    continuous_toFun :=
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (g.continuous.comp continuous_snd)
    map_zero_left := fun x => by
      change ((1 : ℝ) - (0 : ℝ)) • g x = g x
      simp
    map_one_left := fun x => by
      change ((1 : ℝ) - (1 : ℝ)) • g x = 0
      simp
    prop' := fun t x hx => by
      rw [Set.mem_singleton_iff.mp hx]
      have hgx : g P.pt = 0 := hf
      change ((1 : ℝ) - (t : ℝ)) • g P.pt = g P.pt
      rw [hgx, smul_zero] }⟩

/-- **Unconditional positive end-to-end test on the actual `|B(ℤ/p)|`**:
proves all iterated-suspension and sphere-smash nullity tests into `(ℝ³, 0)` and concludes
weak contractibility of `basedMaps`, `cgBasedMaps`, and strict simplicial `pointedMappingFiber`. -/
theorem consumer_positive_classifying_to_euclidean3 (p : ℕ) :
    (∀ m : ℕ, BasedNullhomotopicAll (iteratedReducedSusp m (classifyingPointed p))
      ⟨cgForgetToTop.obj euclidean3CG, euclidean3Zero⟩) ∧
    IsWeakHomotopyEquivalence
      (TopCat.const
        (X := basedMaps (PointedCompactOpen.realizedVertex (BZp p) (bZp p)) euclidean3Zero)
        (Y := TopCat.of PUnit.{1}) PUnit.unit).hom ∧
    IsWeakHomotopyEquivalence
      (TopCat.const
        (X := cgBasedMaps (cgGeometricRealization.obj (BZp p)) euclidean3CG
          (PointedCompactOpen.realizedVertex (BZp p) (bZp p)) euclidean3Zero)
        (Y := TopCat.of PUnit.{1}) PUnit.unit).hom ∧
    IsWeaklyContractible
      (pointedMappingFiber (BZp p) euclidean3CG (bZp p) euclidean3Zero) := by
  have hall : ∀ m : ℕ, BasedNullhomotopicAll (iteratedReducedSusp m (classifyingPointed p))
      ⟨cgForgetToTop.obj euclidean3CG, euclidean3Zero⟩ := fun m =>
    basedNullhomotopicAll_euclidean3 (iteratedReducedSusp m (classifyingPointed p))
  have htfae := pointedMappingFiber_weaklyContractible_tfae (BZp p) euclidean3CG (bZp p)
    euclidean3Zero standardSpherePt
  have hbased := htfae.2.2.1.mpr hall
  exact ⟨hall, hbased, htfae.2.1.mp hbased, htfae.1.mpr hbased⟩

end PositiveConsumer

/-! ### Consumer 2 (Discriminating Variance): Higher Degrees `m ≥ 1` Are Strictly Necessary on `coefficient p` -/

section HigherDegreeNecessity

/-- Pointed circle `(S¹, e₀)`. -/
def circlePointed : PointedTop.{0} where
  carrier := EuclideanSphere 1
  pt := standardSpherePt 1

/-- Canonical pointed homeomorphism `cubeSmash 1 (S¹, e₀) ≃ₜ* (S², WielandPowerAttachment.pole)`. -/
def cubeSmash1CircleHomeoS2 :
    PointedHomeo (cubeSmash 1 circlePointed)
      ⟨EuclideanSphere 2, WielandPowerAttachment.pole⟩ := by
  let S := smashBoundary (Cube.boundary (Fin 1)) (standardSpherePt 1)
  let c1 := cubeToSphere 0 (standardSpherePt 1)
  let c2 := cubeToSphere 1 WielandPowerAttachment.pole
  let cube2Equiv : ((Fin 1 → I) × (Fin 1 → I)) ≃ₜ (Fin 2 → I) :=
    { toFun := fun p => Fin.cons (p.1 0) (fun _ => p.2 0)
      invFun := fun f => (fun _ => f 0, fun _ => f 1)
      left_inv := fun ⟨a, b⟩ => Prod.ext (funext fun i => by rw [Subsingleton.elim i 0]; rfl)
        (funext fun i => by rw [Subsingleton.elim i 0]; rfl)
      right_inv := fun f => funext fun i => Fin.cases rfl (fun j => by rw [Subsingleton.elim j 0]; rfl) i
      continuous_toFun := continuous_pi fun i => by
        fin_cases i
        · change Continuous (fun p : (Fin 1 → I) × (Fin 1 → I) => p.1 0)
          exact (continuous_apply 0).comp continuous_fst
        · change Continuous (fun p : (Fin 1 → I) × (Fin 1 → I) => p.2 0)
          exact (continuous_apply 0).comp continuous_snd
      continuous_invFun :=
        (continuous_pi fun _ => continuous_apply 0).prodMk
          (continuous_pi fun _ => continuous_apply 1) }
  have hprop1 : IsProperMap (Prod.map (id : (Fin 1 → I) → (Fin 1 → I)) c1) :=
    isProperMap_id.prodMap (isProperMap_cubeToSphere 0 (standardSpherePt 1))
  have hquotProd1 : Topology.IsQuotientMap (Prod.map (id : (Fin 1 → I) → (Fin 1 → I)) c1) :=
    hprop1.isClosedMap.isQuotientMap hprop1.continuous
      (Function.surjective_id.prodMap (cubeToSphere_surjective 0 (standardSpherePt 1)))
  let q₁ : (Fin 1 → I) × (Fin 1 → I) → (cubeSmash 1 circlePointed).carrier :=
    fun p => collapseMk S (p.1, c1 p.2)
  let q₂ : (Fin 1 → I) × (Fin 1 → I) → EuclideanSphere 2 :=
    fun p => c2 (cube2Equiv p)
  have hq₁ : Topology.IsQuotientMap q₁ := (isQuotientMap_collapseMk S).comp hquotProd1
  have hq₂ : Topology.IsQuotientMap q₂ :=
    ((isProperMap_cubeToSphere 1 WielandPowerAttachment.pole).isClosedMap.isQuotientMap
      c2.continuous (cubeToSphere_surjective 1 WielandPowerAttachment.pole)).comp
      cube2Equiv.isQuotientMap
  have hmem : ∀ p : (Fin 1 → I) × (Fin 1 → I),
      (p.1, c1 p.2) ∈ S ↔ cube2Equiv p ∈ Cube.boundary (Fin 2) := fun ⟨a, b⟩ => by
    simp only [S, smashBoundary, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨i, hi⟩ | hc)
      · rw [Subsingleton.elim i 0] at hi
        exact ⟨0, hi⟩
      · let t₀ : Fin 1 → I := fun _ => 0
        have ht₀ : t₀ ∈ Cube.boundary (Fin 1) := ⟨0, Or.inl rfl⟩
        have heq : c1 b = c1 t₀ := hc.trans (cubeToSphere_boundary 0 (standardSpherePt 1) ht₀).symm
        rcases (cubeToSphere_eq_iff 0 (standardSpherePt 1) b t₀).mp heq with rfl | ⟨hb, _⟩
        · exact ⟨1, Or.inl rfl⟩
        · rcases hb with ⟨j, hj⟩
          fin_cases j
          exact ⟨1, hj⟩
    · rintro ⟨i, hi⟩
      refine Fin.cases (fun h0 => Or.inl ⟨0, h0⟩) (fun j hj => ?_) i hi
      exact Or.inr (cubeToSphere_boundary 0 (standardSpherePt 1) ⟨0, hj⟩)
  have hfib : ∀ a b : (Fin 1 → I) × (Fin 1 → I), q₁ a = q₁ b ↔ q₂ a = q₂ b := fun a b => by
    change collapseMk S (a.1, c1 a.2) = collapseMk S (b.1, c1 b.2) ↔
      c2 (cube2Equiv a) = c2 (cube2Equiv b)
    rw [collapseMk_eq_iff, cubeToSphere_eq_iff, cube2Equiv.injective.eq_iff, hmem a, hmem b]
    constructor
    · rintro (heq | ⟨ha, hb⟩)
      · have h1 : a.1 = b.1 :=
          congrArg (Prod.fst : (Fin 1 → I) × EuclideanSphere 1 → Fin 1 → I) heq
        have h2 : c1 a.2 = c1 b.2 :=
          congrArg (Prod.snd : (Fin 1 → I) × EuclideanSphere 1 → EuclideanSphere 1) heq
        rcases (cubeToSphere_eq_iff 0 (standardSpherePt 1) a.2 b.2).mp h2 with h2eq | ⟨ha2, hb2⟩
        · exact Or.inl (Prod.ext h1 h2eq)
        · exact Or.inr ⟨(hmem a).mp (Or.inr (cubeToSphere_boundary 0 _ ha2)),
            (hmem b).mp (Or.inr (cubeToSphere_boundary 0 _ hb2))⟩
      · exact Or.inr ⟨ha, hb⟩
    · rintro (rfl | ⟨ha, hb⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨ha, hb⟩
  refine ⟨homeoOfQuotientMaps hq₁ hq₂ hfib, ?_⟩
  have h0 : q₁ (fun _ => 0, fun _ => 0) = (cubeSmash 1 circlePointed).pt :=
    collapseMk_eq_pt_of_mem (Or.inr rfl) (Or.inl ⟨0, Or.inl rfl⟩)
  rw [← h0, homeoOfQuotientMaps_apply]
  exact cubeToSphere_boundary 1 WielandPowerAttachment.pole ⟨0, Or.inl rfl⟩

/-- **Unconditional discriminating consumer on the literal `coefficient p`**:
for source `S¹` and target `coefficient p` (any prime `p`):
1. The `m = 0` based nullity test **PASSES** (because `coefficient p` is simply connected), so
   `basedMaps` IS path-connected (`Bijective (zerothHomotopyMap const)`).
2. Yet the `m = 1` iterated-reduced-suspension nullity test (`Σ¹(S¹) ≃ S² →* coefficient p`)
   **FAILS** (witnessed by `WielandPowerAttachment.bottom p` with `bottomClass p ≠ 1`).
3. Consequently `basedMaps` from `S¹` to `coefficient p` is **NOT** weakly contractible,
   proving that higher degrees `m ≥ 1` are strictly necessary in the bridge. -/
theorem consumer_higher_degrees_necessary_on_coefficient (p : ℕ) [Fact p.Prime] :
    BasedNullhomotopicAll (iteratedReducedSusp 0 circlePointed) (coefficientPointed p) ∧
    Function.Bijective
      (zerothHomotopyMap
        (TopCat.const
          (X := basedMaps (X := TopCat.of (EuclideanSphere 1))
            (Y := cgForgetToTop.obj (coefficient p)) (standardSpherePt 1) (basepoint p))
          (Y := TopCat.of PUnit.{1}) PUnit.unit).hom) ∧
    (¬ BasedNullhomotopicAll (iteratedReducedSusp 1 circlePointed) (coefficientPointed p)) ∧
    ¬ IsWeakHomotopyEquivalence
      (TopCat.const
        (X := basedMaps (X := TopCat.of (EuclideanSphere 1))
          (Y := cgForgetToTop.obj (coefficient p)) (standardSpherePt 1) (basepoint p))
        (Y := TopCat.of PUnit.{1}) PUnit.unit).hom := by
  have h0 : BasedNullhomotopicAll circlePointed (coefficientPointed p) := by
    intro f hf
    have heq : SpherePower.classAt (standardSpherePt 1) f hf =
        SpherePower.classAt (standardSpherePt 1)
          (ContinuousMap.const (EuclideanSphere 1) (basepoint p)) rfl :=
      (WielandCoefficientIntegration.subsingleton_pi1_coefficient p).elim _ _
    exact (SpherePower.classAt_eq_iff_homotopicRel (standardSpherePt 1) f
      (ContinuousMap.const (EuclideanSphere 1) (basepoint p)) hf rfl).mp heq
  have hpi0 := (basedMaps_zerothHomotopy_bijective_iff (standardSpherePt 1) (basepoint p)).mpr h0
  have hnot1 : ¬ BasedNullhomotopicAll (iteratedReducedSusp 1 circlePointed) (coefficientPointed p) := by
    intro h1
    have hS2 : BasedNullhomotopicAll
        ⟨EuclideanSphere 2, WielandPowerAttachment.pole⟩ (coefficientPointed p) :=
      (basedNullhomotopicAll_congrLeft
        ((iteratedReducedSuspHomeoCubeSmash 1 circlePointed).trans cubeSmash1CircleHomeoS2)
        (coefficientPointed p)).mp h1
    have hbotNull : (WielandPowerAttachment.bottom p).HomotopicRel
        (ContinuousMap.const (EuclideanSphere 2) (basepoint p)) {WielandPowerAttachment.pole} :=
      hS2 (WielandPowerAttachment.bottom p) rfl
    have hbotEq : bottomClass p =
        SpherePower.classAt WielandPowerAttachment.pole
          (ContinuousMap.const (EuclideanSphere 2) (basepoint p)) rfl :=
      (SpherePower.classAt_eq_iff_homotopicRel WielandPowerAttachment.pole
        (WielandPowerAttachment.bottom p)
        (ContinuousMap.const (EuclideanSphere 2) (basepoint p)) rfl rfl).mpr hbotNull
    exact WielandCoefficientIntegration.bottomClass_ne_one p hbotEq
  have hnotWC : ¬ IsWeakHomotopyEquivalence
      (TopCat.const
        (X := basedMaps (X := TopCat.of (EuclideanSphere 1))
          (Y := cgForgetToTop.obj (coefficient p)) (standardSpherePt 1) (basepoint p))
        (Y := TopCat.of PUnit.{1}) PUnit.unit).hom := by
    intro hwc
    exact hnot1 ((basedMaps_weakContractible_iff_iteratedReducedSusp
      (standardSpherePt 1) (basepoint p)).mp hwc 1)
  exact ⟨h0, hpi0, hnot1, hnotWC⟩

end HigherDegreeNecessity

/-! ### Consumer 3 (Discriminating Variance): Basepoint Constraint Is Strictly Necessary on `|B(ℤ/p)| → coefficient p` -/

section BasepointNecessity

/-- **Unconditional discriminating consumer on the actual `|B(ℤ/p)|` and literal `coefficient p`**:
the **unbased** compact-open mapping space `C(|B(ℤ/p)|, coefficient p)` is **NEVER** weakly
contractible (its `π₂` at the constant map retracts onto `π₂(coefficient p, basepoint p)`, which
contains `bottomClass p ≠ 1`). Thus the basepoint constraint in `basedMaps` is strictly indispensable. -/
theorem consumer_unbased_compactOpen_not_weaklyContractible (p : ℕ) [Fact p.Prime] :
    ¬ IsWeakHomotopyEquivalence
      (TopCat.const
        (X := TopCat.of C(toTop.obj (BZp p), cgForgetToTop.obj (coefficient p)))
        (Y := TopCat.of PUnit.{1}) PUnit.unit).hom := by
  intro hwc
  let x₀ := PointedCompactOpen.realizedVertex (BZp p) (bZp p)
  let c : C(toTop.obj (BZp p), cgForgetToTop.obj (coefficient p)) :=
    ContinuousMap.const _ (basepoint p)
  have hsub : Subsingleton (π_ 2 (TopCat.of C(toTop.obj (BZp p), cgForgetToTop.obj (coefficient p))) c) :=
    (bijective_homotopyGroupMap_const_punit_iff c 1).mp (hwc.2 c 1)
  let ev : C(C(toTop.obj (BZp p), cgForgetToTop.obj (coefficient p)),
      cgForgetToTop.obj (coefficient p)) :=
    (PointedCompactOpen.evaluate x₀).hom
  let ins : C(cgForgetToTop.obj (coefficient p),
      C(toTop.obj (BZp p), cgForgetToTop.obj (coefficient p))) :=
    ContinuousMap.const'
  have htriv : homotopyGroupMap ins (basepoint p) 1 (bottomClass p) = 1 :=
    hsub.elim _ 1
  have hbot : homotopyGroupMap (ev.comp ins) (basepoint p) 1 (bottomClass p) = 1 := by
    rw [homotopyGroupMap_comp, MonoidHom.comp_apply, htriv, map_one]
  have hid : homotopyGroupMap (ev.comp ins) (basepoint p) 1 (bottomClass p) = bottomClass p := by
    have hev_ins : ev.comp ins = ContinuousMap.id _ := ContinuousMap.ext fun _ => rfl
    change homotopyGroupMap (ev.comp ins) (basepoint p) 1 (bottomClass p) =
      homotopyGroupMap (ContinuousMap.id _) (basepoint p) 1 (bottomClass p)
    congr 1
  exact WielandCoefficientIntegration.bottomClass_ne_one p (hid.symm.trans hbot)

end BasepointNecessity

/-! ### Consumer 4 (Discriminating Witness on Actual `|B(ℤ/2)|`): `m = 0` Nullity Fails for `|K(ℤ/2, 2)|` -/

section CarryCocycleCounterexample

/-- Helper: extract the `ZMod 2` arrow between vertices `i ≤ j` of an `n`-simplex of `B(ℤ/2)`. -/
private def b2Arrow {n : SimplexCategory} (sx : (BZp 2).obj (op n))
    {i j : Fin (n.len + 1)} (h : i ≤ j) : ZMod 2 :=
  Multiplicative.toAdd (sx.map (homOfLE h))

private lemma b2Arrow_eq_zero_of_eq {n : SimplexCategory} (sx : (BZp 2).obj (op n))
    {i j : Fin (n.len + 1)} (h : i ≤ j) (heq : i = j) :
    b2Arrow sx h = 0 := by
  subst heq
  change Multiplicative.toAdd (sx.map (𝟙 i)) = 0
  rw [sx.map_id]
  rfl

private lemma b2Arrow_comp {n : SimplexCategory} (sx : (BZp 2).obj (op n))
    {i j k : Fin (n.len + 1)} (hij : i ≤ j) (hjk : j ≤ k) :
    b2Arrow sx (le_trans hij hjk) = b2Arrow sx hij + b2Arrow sx hjk := by
  unfold b2Arrow
  have hcomp : (homOfLE (le_trans hij hjk) : i ⟶ k) = homOfLE hij ≫ homOfLE hjk := rfl
  rw [hcomp, sx.map_comp]
  let a : Multiplicative (ZMod 2) := sx.map (homOfLE hij)
  let b : Multiplicative (ZMod 2) := sx.map (homOfLE hjk)
  change Multiplicative.toAdd (b * a) = Multiplicative.toAdd a + Multiplicative.toAdd b
  rw [toAdd_mul, add_comm]

/-- The carry 2-cocycle on `B(ℤ/2)`: sends a 2-simplex `(a, b)` to `1 ∈ ZMod 2` iff `a = 1 ∧ b = 1`. -/
private def carry2Fun (sx : (BZp 2) _⦋2⦌) : ZMod 2 :=
  if b2Arrow sx (by decide : (0 : Fin 3) ≤ 1) = 1 ∧
      b2Arrow sx (by decide : (1 : Fin 3) ≤ 2) = 1 then 1 else 0

private lemma carry2Fun_eq_zero_of_not_mono {n : SimplexCategory} (sx : (BZp 2).obj (op n))
    (α : ⦋2⦌ ⟶ n) (hα : ¬ Mono α) :
    carry2Fun ((BZp 2).map α.op sx) = 0 := by
  rw [SimplexCategory.mono_iff_injective] at hα
  have hconsec : α.toOrderHom 0 = α.toOrderHom 1 ∨ α.toOrderHom 1 = α.toOrderHom 2 := by
    by_contra h
    push Not at h
    apply hα
    have h01 : α.toOrderHom 0 < α.toOrderHom 1 :=
      lt_of_le_of_ne (α.toOrderHom.monotone (by decide : (0 : Fin 3) ≤ 1)) h.1
    have h12 : α.toOrderHom 1 < α.toOrderHom 2 :=
      lt_of_le_of_ne (α.toOrderHom.monotone (by decide : (1 : Fin 3) ≤ 2)) h.2
    have h02 : α.toOrderHom 0 < α.toOrderHom 2 := lt_trans h01 h12
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (ne_of_lt h01 hij)
    · exact False.elim (ne_of_lt h02 hij)
    · exact False.elim (ne_of_gt h01 hij)
    · rfl
    · exact False.elim (ne_of_lt h12 hij)
    · exact False.elim (ne_of_gt h02 hij)
    · exact False.elim (ne_of_gt h12 hij)
    · rfl
  unfold carry2Fun
  rcases hconsec with h01 | h12
  · have h0 : b2Arrow ((BZp 2).map α.op sx) (by decide : (0 : Fin 3) ≤ 1) = 0 :=
      b2Arrow_eq_zero_of_eq sx (α.toOrderHom.monotone (by decide : (0 : Fin 3) ≤ 1)) h01
    simp [h0]
  · have h0 : b2Arrow ((BZp 2).map α.op sx) (by decide : (1 : Fin 3) ≤ 2) = 0 :=
      b2Arrow_eq_zero_of_eq sx (α.toOrderHom.monotone (by decide : (1 : Fin 3) ≤ 2)) h12
    simp [h0]

private lemma carry2_cocycle_eq (a b c : ZMod 2) :
    (if b = 1 ∧ c = 1 then (1 : ZMod 2) else 0) +
    (if a + b = 1 ∧ c = 1 then (1 : ZMod 2) else 0) +
    (if a = 1 ∧ b + c = 1 then (1 : ZMod 2) else 0) +
    (if a = 1 ∧ b = 1 then (1 : ZMod 2) else 0) = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private lemma zmod2_neg_one_pow_smul (k : ℕ) (x : ZMod 2) :
    ((-1 : ℤ) ^ k) • x = x := by
  have h1 : (-1 : ZMod 2) = 1 := by decide
  rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, h1, one_pow, one_mul]

private lemma carry2Fun_cobdry_eq_zero {n : SimplexCategory} (sx : (BZp 2).obj (op n)) :
    SimplicialEilenbergMacLane.cobdry (fun α : ⦋2⦌ ⟶ n => carry2Fun ((BZp 2).map α.op sx)) = 0 := by
  funext β
  change ∑ i : Fin 4, ((-1 : ℤ) ^ (i : ℕ)) •
    carry2Fun ((BZp 2).map (SimplexCategory.δ i ≫ β).op sx) = 0
  let τ : (BZp 2) _⦋3⦌ := (BZp 2).map β.op sx
  have hface (i : Fin 4) :
      (BZp 2).map (SimplexCategory.δ i ≫ β).op sx = (BZp 2).map (SimplexCategory.δ i).op τ := by
    rw [op_comp, Functor.map_comp_apply]
  simp_rw [zmod2_neg_one_pow_smul, hface, Fin.sum_univ_four]
  let a : ZMod 2 := b2Arrow τ (by decide : (0 : Fin 4) ≤ 1)
  let b : ZMod 2 := b2Arrow τ (by decide : (1 : Fin 4) ≤ 2)
  let c : ZMod 2 := b2Arrow τ (by decide : (2 : Fin 4) ≤ 3)
  have hab : b2Arrow τ (by decide : (0 : Fin 4) ≤ 2) = a + b :=
    b2Arrow_comp τ (by decide : (0 : Fin 4) ≤ 1) (by decide : (1 : Fin 4) ≤ 2)
  have hbc : b2Arrow τ (by decide : (1 : Fin 4) ≤ 3) = b + c :=
    b2Arrow_comp τ (by decide : (1 : Fin 4) ≤ 2) (by decide : (2 : Fin 4) ≤ 3)
  have h0 : carry2Fun ((BZp 2).map (SimplexCategory.δ (0 : Fin 4)).op τ) =
      if b = 1 ∧ c = 1 then 1 else 0 := rfl
  have h1 : carry2Fun ((BZp 2).map (SimplexCategory.δ (1 : Fin 4)).op τ) =
      if a + b = 1 ∧ c = 1 then 1 else 0 := by
    unfold carry2Fun
    change (if b2Arrow τ (by decide : (0 : Fin 4) ≤ 2) = 1 ∧ c = 1 then 1 else 0) = _
    rw [hab]
  have h2 : carry2Fun ((BZp 2).map (SimplexCategory.δ (2 : Fin 4)).op τ) =
      if a = 1 ∧ b + c = 1 then 1 else 0 := by
    unfold carry2Fun
    change (if a = 1 ∧ b2Arrow τ (by decide : (1 : Fin 4) ≤ 3) = 1 then 1 else 0) = _
    rw [hbc]
  have h3 : carry2Fun ((BZp 2).map (SimplexCategory.δ (3 : Fin 4)).op τ) =
      if a = 1 ∧ b = 1 then 1 else 0 := rfl
  rw [h0, h1, h2, h3]
  exact carry2_cocycle_eq a b c

/-- Explicit simplicial map `B(ℤ/2) ⟶ K(ℤ/2, 2)` given by the carry 2-cocycle. -/
def carryCocycleMap : BZp 2 ⟶ (cocycles (ZMod 2) 2 : SSet.{0}) where
  app n := TypeCat.ofHom fun sx =>
    ⟨⟨fun α => carry2Fun ((BZp 2).map α.op sx), fun α hα => carry2Fun_eq_zero_of_not_mono sx α hα⟩,
      carry2Fun_cobdry_eq_zero sx⟩
  naturality n n' θ := by
    apply ConcreteCategory.hom_ext
    intro sx
    apply Subtype.ext
    apply Subtype.ext
    funext α
    change carry2Fun ((BZp 2).map α.op ((BZp 2).map θ sx)) =
      carry2Fun ((BZp 2).map (α ≫ θ.unop).op sx)
    rw [op_comp, Functor.map_comp_apply, Quiver.Hom.op_unop]

/-- Helper: construct a 2-simplex of `B(ℤ/2)` from a pair `(a, b) : ZMod 2 × ZMod 2`. -/
private def b2Simplex2 (a b : ZMod 2) : (BZp 2) _⦋2⦌ :=
  @ComposableArrows.mk₂ (SingleObj (Multiplicative (ZMod 2))) _
    (SingleObj.star _) (SingleObj.star _) (SingleObj.star _)
    (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)

/-- Prism coboundary formula in `ZMod 2`: any simplicial homotopy `H : SSet.Homotopy f g` between
maps `B(ℤ/2) ⟶ K(ℤ/2, 2)` witnesses `f + g = δu` on 2-simplices. -/
private lemma exists_coboundary_of_homotopy_zmod2
    {f g : BZp 2 ⟶ (cocycles (ZMod 2) 2 : SSet.{0})} (H : SSet.Homotopy f g) :
    ∃ u : (BZp 2) _⦋1⦌ → ZMod 2, ∀ sx : (BZp 2) _⦋2⦌,
      ((f.app (op ⦋2⦌) sx).1.1 (𝟙 ⦋2⦌)) + ((g.app (op ⦋2⦌) sx).1.1 (𝟙 ⦋2⦌)) =
        u ((BZp 2).map (SimplexCategory.δ (0 : Fin 3)).op sx) +
        u ((BZp 2).map (SimplexCategory.δ (1 : Fin 3)).op sx) +
        u ((BZp 2).map (SimplexCategory.δ (2 : Fin 3)).op sx) := by
  let sh (k : Fin 3) : (Δ[1] : SSet.{0}) _⦋3⦌ :=
    stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk ⟨fun i : Fin 4 => if (i : ℕ) ≤ (k : ℕ) then 0 else 1,
        fun i j hij => by
          change (if (i : ℕ) ≤ (k : ℕ) then (0 : Fin 2) else 1) ≤
            if (j : ℕ) ≤ (k : ℕ) then 0 else 1
          by_cases h1 : (i : ℕ) ≤ (k : ℕ) <;> by_cases h2 : (j : ℕ) ≤ (k : ℕ)
          · simp [h1, h2]
          · simp [h1, h2]
          · exact False.elim (h1 (le_trans hij h2))
          · simp [h1, h2]⟩)
  let eval2 (p : ((BZp 2) ⊗ (Δ[1] : SSet.{0})) _⦋2⦌) : ZMod 2 :=
    ((H.h.app (op ⦋2⦌) p).1.1) (𝟙 ⦋2⦌)
  have hface_eval (q : ((BZp 2) ⊗ (Δ[1] : SSet.{0})) _⦋3⦌) (i : Fin 4) :
      ((H.h.app (op ⦋3⦌) q).1.1) (SimplexCategory.δ i) =
        eval2 (((BZp 2) ⊗ (Δ[1] : SSet.{0})).map (SimplexCategory.δ i).op q) := by
    have hnat := ConcreteCategory.congr_hom (H.h.naturality (SimplexCategory.δ i).op) q
    have hval := congrArg (fun c : (cocycles (ZMod 2) 2 : SSet.{0}) _⦋2⦌ => c.1.1 (𝟙 ⦋2⦌)) hnat
    have hlhs : ((H.h.app (op ⦋3⦌) q).1.1) (SimplexCategory.δ i) =
        ((H.h.app (op ⦋3⦌) q).1.1) (𝟙 ⦋2⦌ ≫ SimplexCategory.δ i) := by
      rw [Category.id_comp]
    exact hlhs.trans hval.symm
  have hcocycle (q : ((BZp 2) ⊗ (Δ[1] : SSet.{0})) _⦋3⦌) :
      eval2 (((BZp 2) ⊗ (Δ[1] : SSet.{0})).map (SimplexCategory.δ (0 : Fin 4)).op q) +
      eval2 (((BZp 2) ⊗ (Δ[1] : SSet.{0})).map (SimplexCategory.δ (1 : Fin 4)).op q) +
      eval2 (((BZp 2) ⊗ (Δ[1] : SSet.{0})).map (SimplexCategory.δ (2 : Fin 4)).op q) +
      eval2 (((BZp 2) ⊗ (Δ[1] : SSet.{0})).map (SimplexCategory.δ (3 : Fin 4)).op q) = 0 := by
    have h0 := congrFun (H.h.app (op ⦋3⦌) q).2 (𝟙 ⦋3⦌)
    simp only [SimplicialEilenbergMacLane.cobdry, Category.comp_id, Pi.zero_apply,
      zmod2_neg_one_pow_smul] at h0
    rw [Fin.sum_univ_four] at h0
    simp_rw [← hface_eval]
    exact h0
  let const0 : (Δ[1] : SSet.{0}) _⦋2⦌ :=
    stdSimplex.objEquiv.symm (SimplexCategory.const ⦋2⦌ ⦋1⦌ 0)
  let const1 : (Δ[1] : SSet.{0}) _⦋2⦌ :=
    stdSimplex.objEquiv.symm (SimplexCategory.const ⦋2⦌ ⦋1⦌ 1)
  have heval_bot (sx : (BZp 2) _⦋2⦌) : eval2 (sx, const0) = (f.app (op ⦋2⦌) sx).1.1 (𝟙 ⦋2⦌) := by
    have h0 := ConcreteCategory.congr_hom (congr_app H.h₀ (op ⦋2⦌)) sx
    have hval := congrArg (fun c : (cocycles (ZMod 2) 2 : SSet.{0}) _⦋2⦌ => c.1.1 (𝟙 ⦋2⦌)) h0
    have hpair : (SSet.ι₀.app (op ⦋2⦌) sx : ((BZp 2) ⊗ (Δ[1] : SSet.{0})) _⦋2⦌) = (sx, const0) := by
      apply Prod.ext rfl
      apply stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext
      apply OrderHom.ext
      funext i
      rfl
    change eval2 (sx, const0) = _
    rw [← hpair]
    exact hval
  have heval_top (sx : (BZp 2) _⦋2⦌) : eval2 (sx, const1) = (g.app (op ⦋2⦌) sx).1.1 (𝟙 ⦋2⦌) := by
    have h1 := ConcreteCategory.congr_hom (congr_app H.h₁ (op ⦋2⦌)) sx
    have hval := congrArg (fun c : (cocycles (ZMod 2) 2 : SSet.{0}) _⦋2⦌ => c.1.1 (𝟙 ⦋2⦌)) h1
    have hpair : (SSet.ι₁.app (op ⦋2⦌) sx : ((BZp 2) ⊗ (Δ[1] : SSet.{0})) _⦋2⦌) = (sx, const1) := by
      apply Prod.ext rfl
      apply stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext
      apply OrderHom.ext
      funext i
      rfl
    change eval2 (sx, const1) = _
    rw [← hpair]
    exact hval
  let s011 : (Δ[1] : SSet.{0}) _⦋2⦌ :=
    stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk ⟨fun i : Fin 3 => if (i : ℕ) = 0 then 0 else 1,
        fun i j hij => by
          change (if (i : ℕ) = 0 then (0 : Fin 2) else 1) ≤ if (j : ℕ) = 0 then 0 else 1
          by_cases h1 : (i : ℕ) = 0 <;> by_cases h2 : (j : ℕ) = 0
          · simp [h1, h2]
          · simp [h1, h2]
          · exact False.elim (h1 (le_antisymm (h2 ▸ hij) (Nat.zero_le _)))
          · simp [h1, h2]⟩)
  let s001 : (Δ[1] : SSet.{0}) _⦋2⦌ :=
    stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk ⟨fun i : Fin 3 => if (i : ℕ) ≤ 1 then 0 else 1,
        fun i j hij => by
          change (if (i : ℕ) ≤ 1 then (0 : Fin 2) else 1) ≤ if (j : ℕ) ≤ 1 then 0 else 1
          by_cases h1 : (i : ℕ) ≤ 1 <;> by_cases h2 : (j : ℕ) ≤ 1
          · simp [h1, h2]
          · simp [h1, h2]
          · exact False.elim (h1 (le_trans hij h2))
          · simp [h1, h2]⟩)
  let u (e : (BZp 2) _⦋1⦌) : ZMod 2 :=
    eval2 ((BZp 2).map (SimplexCategory.σ (0 : Fin 2)).op e, s011) +
    eval2 ((BZp 2).map (SimplexCategory.σ (1 : Fin 2)).op e, s001)
  refine ⟨u, fun sx => ?_⟩
  let P0 : ((BZp 2) ⊗ (Δ[1] : SSet.{0})) _⦋3⦌ := ((BZp 2).map (SimplexCategory.σ (0 : Fin 3)).op sx, sh 0)
  let P1 : ((BZp 2) ⊗ (Δ[1] : SSet.{0})) _⦋3⦌ := ((BZp 2).map (SimplexCategory.σ (1 : Fin 3)).op sx, sh 1)
  let P2 : ((BZp 2) ⊗ (Δ[1] : SSet.{0})) _⦋3⦌ := ((BZp 2).map (SimplexCategory.σ (2 : Fin 3)).op sx, sh 2)
  have hP0 := hcocycle P0
  have hP1 := hcocycle P1
  have hP2 := hcocycle P2
  have hsh_eq (k : Fin 3) (i : Fin 4) (t : (Δ[1] : SSet.{0}) _⦋2⦌)
      (ht : ∀ j : Fin 3, ((SimplexCategory.δ i ≫ stdSimplex.objEquiv (sh k)).toOrderHom j) =
        (stdSimplex.objEquiv t).toOrderHom j) :
      (Δ[1] : SSet.{0}).map (SimplexCategory.δ i).op (sh k) = t := by
    apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext j
    exact ht j
  have hδσ_id (i : Fin 4) (j : Fin 3)
      (hm : SimplexCategory.δ i ≫ SimplexCategory.σ j = 𝟙 ⦋2⦌) :
      (BZp 2).map (SimplexCategory.δ i).op ((BZp 2).map (SimplexCategory.σ j).op sx) = sx := by
    rw [← Functor.map_comp_apply, ← op_comp, hm]
    exact ConcreteCategory.congr_hom ((BZp 2).map_id _) sx
  have hδσ_eq (i : Fin 4) (j : Fin 3) (k : Fin 2) (l : Fin 3)
      (hm : SimplexCategory.δ i ≫ SimplexCategory.σ j = SimplexCategory.σ k ≫ SimplexCategory.δ l) :
      (BZp 2).map (SimplexCategory.δ i).op ((BZp 2).map (SimplexCategory.σ j).op sx) =
        (BZp 2).map (SimplexCategory.σ k).op ((BZp 2).map (SimplexCategory.δ l).op sx) := by
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, hm]
  have hP0_0 : ((BZp 2) ⊗ (Δ[1] : SSet.{0})).map (SimplexCategory.δ (0 : Fin 4)).op P0 = (sx, const1) :=
    Prod.ext (hδσ_id 0 0 (by apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; fin_cases j <;> rfl))
      (hsh_eq 0 0 const1 (fun j => by fin_cases j <;> rfl))
  have hP0_1 : ((BZp 2) ⊗ (Δ[1] : SSet.{0})).map (SimplexCategory.δ (1 : Fin 4)).op P0 = (sx, s011) :=
    Prod.ext (hδσ_id 1 0 (by apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; fin_cases j <;> rfl))
      (hsh_eq 0 1 s011 (fun j => by fin_cases j <;> rfl))
  have hP0_2 : ((BZp 2) ⊗ (Δ[1] : SSet.{0})).map (SimplexCategory.δ (2 : Fin 4)).op P0 =
      ((BZp 2).map (SimplexCategory.σ (0 : Fin 2)).op ((BZp 2).map (SimplexCategory.δ (1 : Fin 3)).op sx), s011) :=
    Prod.ext (hδσ_eq 2 0 0 1 (by apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; fin_cases j <;> rfl))
      (hsh_eq 0 2 s011 (fun j => by fin_cases j <;> rfl))
  have hP0_3 : ((BZp 2) ⊗ (Δ[1] : SSet.{0})).map (SimplexCategory.δ (3 : Fin 4)).op P0 =
      ((BZp 2).map (SimplexCategory.σ (0 : Fin 2)).op ((BZp 2).map (SimplexCategory.δ (2 : Fin 3)).op sx), s011) :=
    Prod.ext (hδσ_eq 3 0 0 2 (by apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; fin_cases j <;> rfl))
      (hsh_eq 0 3 s011 (fun j => by fin_cases j <;> rfl))
  have hP1_0 : ((BZp 2) ⊗ (Δ[1] : SSet.{0})).map (SimplexCategory.δ (0 : Fin 4)).op P1 =
      ((BZp 2).map (SimplexCategory.σ (0 : Fin 2)).op ((BZp 2).map (SimplexCategory.δ (0 : Fin 3)).op sx), s011) :=
    Prod.ext (hδσ_eq 0 1 0 0 (by apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; fin_cases j <;> rfl))
      (hsh_eq 1 0 s011 (fun j => by fin_cases j <;> rfl))
  have hP1_1 : ((BZp 2) ⊗ (Δ[1] : SSet.{0})).map (SimplexCategory.δ (1 : Fin 4)).op P1 = (sx, s011) :=
    Prod.ext (hδσ_id 1 1 (by apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; fin_cases j <;> rfl))
      (hsh_eq 1 1 s011 (fun j => by fin_cases j <;> rfl))
  have hP1_2 : ((BZp 2) ⊗ (Δ[1] : SSet.{0})).map (SimplexCategory.δ (2 : Fin 4)).op P1 = (sx, s001) :=
    Prod.ext (hδσ_id 2 1 (by apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; fin_cases j <;> rfl))
      (hsh_eq 1 2 s001 (fun j => by fin_cases j <;> rfl))
  have hP1_3 : ((BZp 2) ⊗ (Δ[1] : SSet.{0})).map (SimplexCategory.δ (3 : Fin 4)).op P1 =
      ((BZp 2).map (SimplexCategory.σ (1 : Fin 2)).op ((BZp 2).map (SimplexCategory.δ (2 : Fin 3)).op sx), s001) :=
    Prod.ext (hδσ_eq 3 1 1 2 (by apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; fin_cases j <;> rfl))
      (hsh_eq 1 3 s001 (fun j => by fin_cases j <;> rfl))
  have hP2_0 : ((BZp 2) ⊗ (Δ[1] : SSet.{0})).map (SimplexCategory.δ (0 : Fin 4)).op P2 =
      ((BZp 2).map (SimplexCategory.σ (1 : Fin 2)).op ((BZp 2).map (SimplexCategory.δ (0 : Fin 3)).op sx), s001) :=
    Prod.ext (hδσ_eq 0 2 1 0 (by apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; fin_cases j <;> rfl))
      (hsh_eq 2 0 s001 (fun j => by fin_cases j <;> rfl))
  have hP2_1 : ((BZp 2) ⊗ (Δ[1] : SSet.{0})).map (SimplexCategory.δ (1 : Fin 4)).op P2 =
      ((BZp 2).map (SimplexCategory.σ (1 : Fin 2)).op ((BZp 2).map (SimplexCategory.δ (1 : Fin 3)).op sx), s001) :=
    Prod.ext (hδσ_eq 1 2 1 1 (by apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; fin_cases j <;> rfl))
      (hsh_eq 2 1 s001 (fun j => by fin_cases j <;> rfl))
  have hP2_2 : ((BZp 2) ⊗ (Δ[1] : SSet.{0})).map (SimplexCategory.δ (2 : Fin 4)).op P2 = (sx, s001) :=
    Prod.ext (hδσ_id 2 2 (by apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; fin_cases j <;> rfl))
      (hsh_eq 2 2 s001 (fun j => by fin_cases j <;> rfl))
  have hP2_3 : ((BZp 2) ⊗ (Δ[1] : SSet.{0})).map (SimplexCategory.δ (3 : Fin 4)).op P2 = (sx, const0) :=
    Prod.ext (hδσ_id 3 2 (by apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; fin_cases j <;> rfl))
      (hsh_eq 2 3 const0 (fun j => by fin_cases j <;> rfl))
  rw [hP0_0, hP0_1, hP0_2, hP0_3, heval_top] at hP0
  rw [hP1_0, hP1_1, hP1_2, hP1_3] at hP1
  rw [hP2_0, hP2_1, hP2_2, hP2_3, heval_bot] at hP2
  have hsum :
      (((g.app (op ⦋2⦌) sx).1.1 (𝟙 ⦋2⦌)) + eval2 (sx, s011) +
        eval2 ((BZp 2).map (SimplexCategory.σ (0 : Fin 2)).op ((BZp 2).map (SimplexCategory.δ (1 : Fin 3)).op sx), s011) +
        eval2 ((BZp 2).map (SimplexCategory.σ (0 : Fin 2)).op ((BZp 2).map (SimplexCategory.δ (2 : Fin 3)).op sx), s011)) +
      (eval2 ((BZp 2).map (SimplexCategory.σ (0 : Fin 2)).op ((BZp 2).map (SimplexCategory.δ (0 : Fin 3)).op sx), s011) +
        eval2 (sx, s011) + eval2 (sx, s001) +
        eval2 ((BZp 2).map (SimplexCategory.σ (1 : Fin 2)).op ((BZp 2).map (SimplexCategory.δ (2 : Fin 3)).op sx), s001)) +
      (eval2 ((BZp 2).map (SimplexCategory.σ (1 : Fin 2)).op ((BZp 2).map (SimplexCategory.δ (0 : Fin 3)).op sx), s001) +
        eval2 ((BZp 2).map (SimplexCategory.σ (1 : Fin 2)).op ((BZp 2).map (SimplexCategory.δ (1 : Fin 3)).op sx), s001) +
        eval2 (sx, s001) + ((f.app (op ⦋2⦌) sx).1.1 (𝟙 ⦋2⦌))) = 0 := by
    rw [hP0, hP1, hP2]; simp
  have hchar2 : ∀ x : ZMod 2, x + x = 0 := fun x => by fin_cases x <;> decide
  have hadd_eq : ∀ x y : ZMod 2, x + y = 0 → x = y := fun x y h => by
    calc x = x + (y + y) := by rw [hchar2 y, add_zero]
      _ = (x + y) + y := by rw [add_assoc]
      _ = y := by rw [h, zero_add]
  apply hadd_eq
  have hrearr :
      (((f.app (op ⦋2⦌) sx).1.1 (𝟙 ⦋2⦌)) + ((g.app (op ⦋2⦌) sx).1.1 (𝟙 ⦋2⦌))) +
        (u ((BZp 2).map (SimplexCategory.δ (0 : Fin 3)).op sx) +
          u ((BZp 2).map (SimplexCategory.δ (1 : Fin 3)).op sx) +
          u ((BZp 2).map (SimplexCategory.δ (2 : Fin 3)).op sx)) =
      ((((g.app (op ⦋2⦌) sx).1.1 (𝟙 ⦋2⦌)) + eval2 (sx, s011) +
        eval2 ((BZp 2).map (SimplexCategory.σ (0 : Fin 2)).op ((BZp 2).map (SimplexCategory.δ (1 : Fin 3)).op sx), s011) +
        eval2 ((BZp 2).map (SimplexCategory.σ (0 : Fin 2)).op ((BZp 2).map (SimplexCategory.δ (2 : Fin 3)).op sx), s011)) +
      (eval2 ((BZp 2).map (SimplexCategory.σ (0 : Fin 2)).op ((BZp 2).map (SimplexCategory.δ (0 : Fin 3)).op sx), s011) +
        eval2 (sx, s011) + eval2 (sx, s001) +
        eval2 ((BZp 2).map (SimplexCategory.σ (1 : Fin 2)).op ((BZp 2).map (SimplexCategory.δ (2 : Fin 3)).op sx), s001)) +
      (eval2 ((BZp 2).map (SimplexCategory.σ (1 : Fin 2)).op ((BZp 2).map (SimplexCategory.δ (0 : Fin 3)).op sx), s001) +
        eval2 ((BZp 2).map (SimplexCategory.σ (1 : Fin 2)).op ((BZp 2).map (SimplexCategory.δ (1 : Fin 3)).op sx), s001) +
        eval2 (sx, s001) + ((f.app (op ⦋2⦌) sx).1.1 (𝟙 ⦋2⦌)))) -
      ((eval2 (sx, s011) + eval2 (sx, s011)) + (eval2 (sx, s001) + eval2 (sx, s001))) := by
    dsimp only [u]; ring
  rw [hrearr, hsum, hchar2, hchar2]
  ring

/-- Helper: two 1-simplices of `B(ℤ/2)` are equal iff their arrow values in `ZMod 2` agree. -/
private lemma b2_1_eq {e₁ e₂ : (BZp 2) _⦋1⦌}
    (h : b2Arrow e₁ (by decide : (0 : Fin 2) ≤ 1) = b2Arrow e₂ (by decide : (0 : Fin 2) ≤ 1)) :
    e₁ = e₂ := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j hij => ?_
  have hle : i ≤ j := leOfHom hij
  have heq_hom : hij = homOfLE hle := Subsingleton.elim _ _
  rw [heq_hom]
  fin_cases i <;> fin_cases j
  · simp [e₁.map_id, e₂.map_id]
  · have hmul : e₁.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) =
        e₂.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) :=
      Multiplicative.toAdd.injective h
    simpa using hmul
  · exact False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) hle)
  · simp [e₁.map_id, e₂.map_id]

/-- The carry 2-cocycle `carry2Fun` is NOT a `ZMod 2` coboundary on `B(ℤ/2)`. -/
private lemma carry2Fun_not_coboundary (u : (BZp 2) _⦋1⦌ → ZMod 2)
    (hu : ∀ sx : (BZp 2) _⦋2⦌,
      carry2Fun sx =
        u ((BZp 2).map (SimplexCategory.δ (0 : Fin 3)).op sx) +
        u ((BZp 2).map (SimplexCategory.δ (1 : Fin 3)).op sx) +
        u ((BZp 2).map (SimplexCategory.δ (2 : Fin 3)).op sx)) : False := by
  let e0 : (BZp 2) _⦋1⦌ := @ComposableArrows.mk₁ (SingleObj (Multiplicative (ZMod 2))) _
    (SingleObj.star _) (SingleObj.star _) (Multiplicative.ofAdd (0 : ZMod 2))
  let e1 : (BZp 2) _⦋1⦌ := @ComposableArrows.mk₁ (SingleObj (Multiplicative (ZMod 2))) _
    (SingleObj.star _) (SingleObj.star _) (Multiplicative.ofAdd (1 : ZMod 2))
  have h11 := hu (b2Simplex2 1 1)
  have h00 := hu (b2Simplex2 0 0)
  have he11_0 : (BZp 2).map (SimplexCategory.δ (0 : Fin 3)).op (b2Simplex2 1 1) = e1 :=
    b2_1_eq rfl
  have he11_2 : (BZp 2).map (SimplexCategory.δ (2 : Fin 3)).op (b2Simplex2 1 1) = e1 :=
    b2_1_eq rfl
  have he11_1 : (BZp 2).map (SimplexCategory.δ (1 : Fin 3)).op (b2Simplex2 1 1) = e0 := by
    apply b2_1_eq
    have hcomp := b2Arrow_comp (b2Simplex2 1 1) (by decide : (0 : Fin 3) ≤ 1)
      (by decide : (1 : Fin 3) ≤ 2)
    change b2Arrow (b2Simplex2 1 1) (by decide : (0 : Fin 3) ≤ 2) = 0
    rw [hcomp]
    decide
  have he00_0 : (BZp 2).map (SimplexCategory.δ (0 : Fin 3)).op (b2Simplex2 0 0) = e0 :=
    b2_1_eq rfl
  have he00_1 : (BZp 2).map (SimplexCategory.δ (1 : Fin 3)).op (b2Simplex2 0 0) = e0 := by
    apply b2_1_eq
    have hcomp := b2Arrow_comp (b2Simplex2 0 0) (by decide : (0 : Fin 3) ≤ 1)
      (by decide : (1 : Fin 3) ≤ 2)
    change b2Arrow (b2Simplex2 0 0) (by decide : (0 : Fin 3) ≤ 2) = 0
    rw [hcomp]
    decide
  have he00_2 : (BZp 2).map (SimplexCategory.δ (2 : Fin 3)).op (b2Simplex2 0 0) = e0 :=
    b2_1_eq rfl
  rw [he11_0, he11_1, he11_2] at h11
  rw [he00_0, he00_1, he00_2] at h00
  have hc11 : carry2Fun (b2Simplex2 1 1) = 1 := rfl
  have hc00 : carry2Fun (b2Simplex2 0 0) = 0 := by decide
  rw [hc11] at h11
  rw [hc00] at h00
  have hchar2 : ∀ x : ZMod 2, x + x = 0 := fun x => by fin_cases x <;> decide
  have hx0_1 : u e0 = 1 := by
    calc u e0 = (u e1 + u e1) + u e0 := by rw [hchar2, zero_add]
      _ = u e1 + u e0 + u e1 := by ring
      _ = 1 := h11.symm
  have hx0_0 : u e0 = 0 := by
    calc u e0 = (u e0 + u e0) + u e0 := by rw [hchar2, zero_add]
      _ = 0 := h00.symm
  exact (by decide : (1 : ZMod 2) ≠ 0) (hx0_1.symm.trans hx0_0)

/-- The carry 2-cocycle `B(ℤ/2) ⟶ K(ℤ/2, 2)` is NOT simplicially nullhomotopic. -/
theorem not_nonempty_homotopy_carryCocycleMap :
    ¬ Nonempty (SSet.Homotopy carryCocycleMap (SSet.const (zeroVertex (ZMod 2) 2))) := by
  rintro ⟨H⟩
  obtain ⟨u, hu⟩ := exists_coboundary_of_homotopy_zmod2 H
  refine carry2Fun_not_coboundary u fun sx => ?_
  have h := hu sx
  have hf : (carryCocycleMap.app (op ⦋2⦌) sx).1.1 (𝟙 ⦋2⦌) = carry2Fun sx := by
    change carry2Fun ((BZp 2).map (𝟙 ⦋2⦌).op sx) = carry2Fun sx
    rw [op_id, (BZp 2).map_id]
    rfl
  have hg : ((SSet.const (zeroVertex (ZMod 2) 2) : BZp 2 ⟶ _).app (op ⦋2⦌) sx).1.1 (𝟙 ⦋2⦌) = 0 := rfl
  rw [hf, hg, add_zero] at h
  exact h

/-- **Unconditional falsifiability on the actual `|B(ℤ/2)|`**:
for `Y = |K(ℤ/2, 2)|` (the realized 2nd Postnikov stage), the literal `m = 0` based nullity test
on `|B(ℤ/2)|` **FAILS** (witnessed by `toTop.map carryCocycleMap`), and therefore `basedMaps`
from `|B(ℤ/2)|` to `|K(ℤ/2, 2)|` is NOT weakly contractible. -/
theorem consumer_classifying_two_to_K2_not_basedNullhomotopic :
    let K : SSet.{0} := (cocycles (ZMod 2) 2 : SSet.{0})
    let KCG : CompactlyGeneratedWeakHausdorff.{0} := cgGeometricRealization.obj K
    let y₀ : cgForgetToTop.obj KCG := PointedCompactOpen.realizedVertex K (zeroVertex (ZMod 2) 2)
    (¬ BasedNullhomotopicAll (classifyingPointed 2) ⟨cgForgetToTop.obj KCG, y₀⟩) ∧
    ¬ IsWeakHomotopyEquivalence
      (TopCat.const
        (X := basedMaps (PointedCompactOpen.realizedVertex (BZp 2) (bZp 2)) y₀)
        (Y := TopCat.of PUnit.{1}) PUnit.unit).hom := by
  intro K KCG y₀
  have hnot0 : ¬ BasedNullhomotopicAll (classifyingPointed 2) ⟨cgForgetToTop.obj KCG, y₀⟩ := by
    intro h0
    let f : C(toTop.obj (BZp 2), cgForgetToTop.obj KCG) := (toTop.map carryCocycleMap).hom
    have hf_pt : f (PointedCompactOpen.realizedVertex (BZp 2) (bZp 2)) = y₀ := by
      have hv : carryCocycleMap.app (op ⦋0⦌) (bZp 2) = zeroVertex (ZMod 2) 2 :=
        (subsingleton_cocycles_obj (A := ZMod 2) (by decide : 0 < 2)).elim _ _
      change toTop.map carryCocycleMap (toTop.map (SSet.yonedaEquiv.symm (bZp 2)) default) =
        toTop.map (SSet.yonedaEquiv.symm (zeroVertex (ZMod 2) 2)) default
      rw [← toTop.map_comp_apply, SSet.yonedaEquiv_symm_comp, hv]
    have hnull : f.HomotopicRel (ContinuousMap.const _ y₀)
        {PointedCompactOpen.realizedVertex (BZp 2) (bZp 2)} := h0 f hf_pt
    let η : K ⟶ cgSingular.obj KCG := cgGeometricRealizationAdjunction.unit.app K
    have hadj : singularAdjoint (carryCocycleMap ≫ η) = f := by
      unfold singularAdjoint η
      rw [cgGeometricRealizationAdjunction.homEquiv_naturality_left_symm]
      have hunit : (cgGeometricRealizationAdjunction.homEquiv K KCG).symm
          (cgGeometricRealizationAdjunction.unit.app K) = 𝟙 KCG := by
        rw [Adjunction.homEquiv_symm_unit]
      rw [hunit, Category.comp_id]
      rfl
    have hfree : (singularAdjoint (carryCocycleMap ≫ η)).Nullhomotopic := by
      rw [hadj]
      obtain ⟨H⟩ := hnull
      exact ⟨y₀, ⟨H.toHomotopy⟩⟩
    obtain ⟨v, ⟨Hη⟩⟩ := (singularAdjoint_nullhomotopic_iff (carryCocycleMap ≫ η)).mp hfree
    have hη_we : simplicialGeometricWeakEquivalences η :=
      cgGeometricRealization_unit_weakEquivalence K
    let : (cgSingular.obj KCG).KanComplex :=
      CWSpacesModelEquivalence.cgSingular_kanComplex KCG
    have hiso : IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map η) :=
      isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences η hη_we
    obtain ⟨r, hr, _⟩ :=
      (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan η).1 hiso
    -- `carryCocycleMap ≫ η ≫ r` is homotopic to `const 0` (`H1`) and to `carryCocycleMap` (`H2`).
    have H1 : SSet.Homotopy (carryCocycleMap ≫ η ≫ r) (SSet.const (zeroVertex (ZMod 2) 2)) := by
      have hv0 : r.app (op ⦋0⦌) v = zeroVertex (ZMod 2) 2 :=
        (subsingleton_cocycles_obj (A := ZMod 2) (by decide : 0 < 2)).elim _ _
      exact LeanFormalizations.Quasicategories.simplicialHomotopyOfCylinder
        (Hη.h ≫ r)
        (by rw [← Category.assoc, Hη.h₀, Category.assoc])
        (by rw [← Category.assoc, Hη.h₁, SSet.const_comp, hv0])
    obtain ⟨Hr⟩ := hr
    have H2 : SSet.Homotopy (carryCocycleMap ≫ η ≫ r) carryCocycleMap :=
      LeanFormalizations.Quasicategories.simplicialHomotopyOfCylinder
        ((carryCocycleMap ⊗ₘ 𝟙 (Δ[1] : SSet.{0})) ≫ Hr.h)
        (by
          rw [← Category.assoc]
          have hi0 : SSet.ι₀ ≫ (carryCocycleMap ⊗ₘ 𝟙 (Δ[1] : SSet.{0})) =
              carryCocycleMap ≫ SSet.ι₀ := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]
          rw [hi0, Category.assoc, Hr.h₀])
        (by
          rw [← Category.assoc]
          have hi1 : SSet.ι₁ ≫ (carryCocycleMap ⊗ₘ 𝟙 (Δ[1] : SSet.{0})) =
              carryCocycleMap ≫ SSet.ι₁ := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]
          rw [hi1, Category.assoc, Hr.h₁, Category.comp_id])
    obtain ⟨u₁, hu₁⟩ := exists_coboundary_of_homotopy_zmod2 H1
    obtain ⟨u₂, hu₂⟩ := exists_coboundary_of_homotopy_zmod2 H2
    refine carry2Fun_not_coboundary (fun e => u₁ e + u₂ e) fun sx => ?_
    have h1 := hu₁ sx
    have h2 := hu₂ sx
    have hconst : ((SSet.const (zeroVertex (ZMod 2) 2) : BZp 2 ⟶ _).app (op ⦋2⦌) sx).1.1 (𝟙 ⦋2⦌) = 0 := rfl
    have hcarry : (carryCocycleMap.app (op ⦋2⦌) sx).1.1 (𝟙 ⦋2⦌) = carry2Fun sx := by
      change carry2Fun ((BZp 2).map (𝟙 ⦋2⦌).op sx) = carry2Fun sx
      rw [op_id, (BZp 2).map_id]
      rfl
    rw [hconst, add_zero] at h1
    rw [hcarry, h1] at h2
    have hchar2 : ∀ x : ZMod 2, x + x = 0 := fun x => by fin_cases x <;> decide
    have hsum :
        ((u₁ ((BZp 2).map (SimplexCategory.δ (0 : Fin 3)).op sx) +
          u₁ ((BZp 2).map (SimplexCategory.δ (1 : Fin 3)).op sx) +
          u₁ ((BZp 2).map (SimplexCategory.δ (2 : Fin 3)).op sx)) +
        (u₁ ((BZp 2).map (SimplexCategory.δ (0 : Fin 3)).op sx) +
          u₁ ((BZp 2).map (SimplexCategory.δ (1 : Fin 3)).op sx) +
          u₁ ((BZp 2).map (SimplexCategory.δ (2 : Fin 3)).op sx))) + carry2Fun sx =
        (u₁ ((BZp 2).map (SimplexCategory.δ (0 : Fin 3)).op sx) +
          u₂ ((BZp 2).map (SimplexCategory.δ (0 : Fin 3)).op sx)) +
        (u₁ ((BZp 2).map (SimplexCategory.δ (1 : Fin 3)).op sx) +
          u₂ ((BZp 2).map (SimplexCategory.δ (1 : Fin 3)).op sx)) +
        (u₁ ((BZp 2).map (SimplexCategory.δ (2 : Fin 3)).op sx) +
          u₂ ((BZp 2).map (SimplexCategory.δ (2 : Fin 3)).op sx)) := by
      calc _ = (u₁ ((BZp 2).map (SimplexCategory.δ (0 : Fin 3)).op sx) +
              u₁ ((BZp 2).map (SimplexCategory.δ (1 : Fin 3)).op sx) +
              u₁ ((BZp 2).map (SimplexCategory.δ (2 : Fin 3)).op sx)) +
            ((u₁ ((BZp 2).map (SimplexCategory.δ (0 : Fin 3)).op sx) +
              u₁ ((BZp 2).map (SimplexCategory.δ (1 : Fin 3)).op sx) +
              u₁ ((BZp 2).map (SimplexCategory.δ (2 : Fin 3)).op sx)) + carry2Fun sx) := by ring
        _ = (u₁ ((BZp 2).map (SimplexCategory.δ (0 : Fin 3)).op sx) +
              u₁ ((BZp 2).map (SimplexCategory.δ (1 : Fin 3)).op sx) +
              u₁ ((BZp 2).map (SimplexCategory.δ (2 : Fin 3)).op sx)) +
            (u₂ ((BZp 2).map (SimplexCategory.δ (0 : Fin 3)).op sx) +
              u₂ ((BZp 2).map (SimplexCategory.δ (1 : Fin 3)).op sx) +
              u₂ ((BZp 2).map (SimplexCategory.δ (2 : Fin 3)).op sx)) := by rw [h2]
        _ = _ := by ring
    rw [hchar2, zero_add] at hsum
    exact hsum
  have hnotWC : ¬ IsWeakHomotopyEquivalence
      (TopCat.const
        (X := basedMaps (PointedCompactOpen.realizedVertex (BZp 2) (bZp 2)) y₀)
        (Y := TopCat.of PUnit.{1}) PUnit.unit).hom := by
    intro hwc
    exact hnot0 ((pointedMappingFiber_weaklyContractible_tfae (BZp 2) KCG (bZp 2) y₀
      standardSpherePt).2.2.1.mp hwc 0)
  exact ⟨hnot0, hnotWC⟩

end CarryCocycleCounterexample

end
end SullivanSuspensionBridge
