module

public import HigherToposTheory.Chapter1.KanRealizationHomotopyGroupComparison
public import HigherToposTheory.Chapter7.WielandLoopTorsion
public import HigherToposTheory.Chapter7.WielandPowerAttachment
public import HigherToposTheory.Chapter7.ClassicalSheafCohomologyComplete
public import HigherToposTheory.Chapter6.KanSuspensionDelooping
public import HigherToposTheory.Foundations.EilenbergMacLaneComparison
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
import all HigherToposTheory.Chapter1.KanRealizationHomotopyGroupComparison
import all HigherToposTheory.Chapter6.KanSuspensionDelooping

/-!
# Multiplicative comparison between `SimplicialHomotopyGroup` and Mathlib's `π_ (n + 2)`

Using the packaged pointed-set comparison from `#4776`
(`HigherToposTheory.Chapter1.SingularHomotopyGroupComparison` and
`HigherToposTheory.Chapter1.KanRealizationHomotopyGroupComparison`), this probe proves that
for every degree `n + 2 ≥ 2`, every `Y : CompactlyGeneratedWeakHausdorff.{u}`, and every
singular vertex `y : (cgSingular.obj Y) _⦋0⦌`, the pointed-set equivalence
`singularHomotopyGroupEquiv (n + 1) Y y` is **actually a group isomorphism (`MulEquiv`)**:
`singularHomotopyGroupMulEquiv n Y y : SimplicialHomotopyGroup (cgSingular.obj Y) (n + 2) y ≃* π_ (n + 2) Y.obj (TopologicalCategory.singularVertexEquiv Y y)`.

## Proof strategy (purely categorical + Eckmann–Hilton, zero cubical/simplicial geometry)
1. **H-spaces via Eckmann–Hilton (all degrees `n + 1 ≥ 1`):**
   If `K : SSet.{u}` is a Kan complex with a strict unital multiplication `μ : K ⊗ K ⟶ K`,
   then `cgGeometricRealization_preservesFiniteProducts` equips `Y = cgGeometricRealization.obj K`
   with a strict H-space structure `m : Y ⊗ Y ⟶ Y`. Since `singularHomotopyGroupEquiv` is natural
   in `Y` and `cgSingular` preserves binary products on homotopy groups, the pointwise `m`-product
   agrees with both the simplicial and topological group laws by Eckmann–Hilton. Hence
   `kanRealizationHomotopyGroupEquiv K n e` is a `MulEquiv`.
2. **`(n + 1)`-reduced Kan complexes (all degrees `n + 2 ≥ 2`):**
   For any `(n + 1)`-reduced Kan complex `E`, `EilenbergMacLaneComparison.classMap` maps `E` into
   the simplicial abelian group `cocycles (Additive π_{n+2}(E)) (n + 2)` injectively on `π_{n+2}`.
   Naturality of `kanRealizationHomotopyGroupEquiv` pulls back multiplicativity from Step 1 to `E`.
3. **Arbitrary `Y : CompactlyGeneratedWeakHausdorff.{u}` (all degrees `n + 2 ≥ 2`, zero
   connectivity hypothesis on `Y`):**
   Take `E := eilenbergSubcomplex (n + 2) (cgSingular.obj Y) y`. By `KanSuspensionDelooping`,
   `E` is an `(n + 1)`-reduced Kan complex for EVERY Kan complex `cgSingular.obj Y`, and
   `E.ι : E ⟶ cgSingular.obj Y` is surjective on `π_{n+2}` (every pointed `(n + 2)`-simplex has
   constant `(n + 1)`-skeleton). Transposing `E.ι` via `cgGeometricRealizationAdjunction` yields
   `k : cgGeometricRealization.obj E ⟶ Y`, and naturality along `k` pushes forward multiplicativity
   from `E` to `Y`.

## Discriminating consumers
1. **Layer B (`whitehead-feasibility/result.md` + `WielandLoopTorsion.lean`):**
   Exact iff transfer of elementwise `p`-power torsion between `SimplicialHomotopyGroup` and
   Mathlib's `π_ (n + 2)` (and all degrees `π_ (j + 1)` when `π_1` is trivial), plugged directly
   into `WielandProfiniteSite.fundamentalGroup_genLoop_pPowerTorsion`.
2. **Simplicial power compatibility (upgrading `#4776`'s `powerPullback`):**
   For `n ≥ 0`, pulling back `f : ∂Δ[n + 3] ⟶ cgSingular.obj Y` along `SpherePower.powerMap o₀ k`
   produces a simplicial sphere representing literally `(sphereClass f hf) ^ k`.
3. **Composite order `k = 4` (and all `k ≥ 1`) on `WielandPowerAttachment`:**
   `emRealizationPi2MulEquiv k : Multiplicative (ZMod k) ≃* π_ 2 |K(ZMod k, 2)| (realizedVertex 0)`
   gives `orderOf (SpherePower.classAt WielandPowerAttachment.pole (WielandPowerAttachment.bottom k) rfl) = k`
   for EVERY `k ≥ 1`, concretely resolving `k = 4`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial SSet Opposite
open LeanFormalizations.Quasicategories (boundaryLastVertex)
open scoped Topology Topology.Homotopy unitInterval

universe u

namespace HigherToposTheory.PowerCompatibilityProbe

noncomputable section

/-! ### Helper: basepoint-transport equivalences for `π_ (n + 1)` and simplicial functoriality -/

/-- Basepoint-transport group isomorphism along an equality of basepoints. -/
def piCastMulEquiv {n : ℕ} {X : Type*} [TopologicalSpace X] {p q : X} (h : p = q) :
    π_ (n + 1) X p ≃* π_ (n + 1) X q := by
  subst h
  exact MulEquiv.refl _

private theorem piCastMulEquiv_apply {n : ℕ} {X : Type*} [TopologicalSpace X] {p q : X}
    (h : p = q) (a : π_ (n + 1) X p) :
    piCastMulEquiv h a = Eq.ndrec (motive := fun z => π_ (n + 1) X z) a h := by
  subst h
  rfl

private theorem equivCast_pi_mul {n : ℕ} {X : Type*} [TopologicalSpace X] {p q : X}
    (h : p = q) (u v : π_ (n + 1) X p) :
    Equiv.cast (congrArg (fun z => π_ (n + 1) X z) h) (u * v) =
      Equiv.cast (congrArg (fun z => π_ (n + 1) X z) h) u *
      Equiv.cast (congrArg (fun z => π_ (n + 1) X z) h) v := by
  subst h
  rfl

private theorem equivCast_pi_natural {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : C(X, Y)) {p₁ p₂ : X} {q₁ q₂ : Y} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (hf₁ : φ p₁ = q₁) (hf₂ : φ p₂ = q₂) (u : π_ (n + 1) X p₁) :
    Equiv.cast (congrArg (fun z => π_ (n + 1) Y z) hq)
      (piCastMulEquiv (n := n) hf₁ (homotopyGroupMap φ p₁ n u)) =
    piCastMulEquiv (n := n) hf₂
      (homotopyGroupMap φ p₂ n (Equiv.cast (congrArg (fun z => π_ (n + 1) X z) hp) u)) := by
  subst hp
  subst hq
  rfl

private theorem piCast_homotopyGroupMap_equivCast {n : ℕ} {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (φ : C(X, Y))
    {p₁ p₂ : X} {q : Y} (hp : p₁ = p₂) (hf₁ : φ p₁ = q) (hf₂ : φ p₂ = q)
    (u : π_ (n + 1) X p₁) :
    piCastMulEquiv (n := n) hf₁ (homotopyGroupMap φ p₁ n u) =
    piCastMulEquiv (n := n) hf₂
      (homotopyGroupMap φ p₂ n (Equiv.cast (congrArg (fun z => π_ (n + 1) X z) hp) u)) := by
  subst hp
  rfl

private theorem piCastMulEquiv_classAt {n : ℕ} {X : Type*} [TopologicalSpace X] {p q : X}
    (o : EuclideanSphere (n + 1)) (f : C(EuclideanSphere (n + 1), X))
    (hp : f o = p) (hq : f o = q) (h : p = q) :
    piCastMulEquiv h (SpherePower.classAt o f hp) = SpherePower.classAt o f hq := by
  subst h
  rfl

private theorem sphereClass_eq_of_eq {X : SSet.{u}} [X.KanComplex] {n : ℕ} {x : X _⦋0⦌}
    {f g : (∂Δ[n + 1] : SSet.{u}) ⟶ X} (h : f = g)
    (hf : f.app (op ⦋0⦌) (boundaryLastVertex n) = x)
    (hg : g.app (op ⦋0⦌) (boundaryLastVertex n) = x) :
    SimplicialHomotopyGroup.sphereClass f hf = SimplicialHomotopyGroup.sphereClass g hg := by
  subst h
  rfl

private theorem simpMap_comp_eq {A B C : SSet.{u}} [A.KanComplex] [B.KanComplex] [C.KanComplex]
    {n : ℕ} {x : A _⦋0⦌} {y : B _⦋0⦌} {z : C _⦋0⦌}
    (f : A ⟶ B) (g : B ⟶ C) (h : A ⟶ C)
    (hcomp : f ≫ g = h)
    (hf : f.app (op ⦋0⦌) x = y) (hg : g.app (op ⦋0⦌) y = z) (hh : h.app (op ⦋0⦌) x = z)
    (a : SimplicialHomotopyGroup A (n + 1) x) :
    SimplicialHomotopyGroup.map g z hg (SimplicialHomotopyGroup.map f y hf a) =
      SimplicialHomotopyGroup.map h z hh a := by
  subst hcomp
  exact (SimplicialHomotopyGroup.map_comp f y hf g z hg a).symm

private theorem singularHomotopyGroupEquiv_natural_mulEquiv (n : ℕ)
    {Y Z : CompactlyGeneratedWeakHausdorff.{u}}
    [(cgSingular.obj Y).KanComplex] [(cgSingular.obj Z).KanComplex]
    (k : Y ⟶ Z) (y : (cgSingular.obj Y) _⦋0⦌)
    (z : (cgSingular.obj Z) _⦋0⦌) (hyz : (cgSingular.map k).app (op ⦋0⦌) y = z)
    (a : SimplicialHomotopyGroup (cgSingular.obj Y) (n + 1) y) :
    singularHomotopyGroupEquiv n Z z (SimplicialHomotopyGroup.map (cgSingular.map k) z hyz a) =
      piCastMulEquiv (n := n) (X := Z.obj)
        (show cgContinuousMap k (TopologicalCategory.singularVertexEquiv Y y) =
            TopologicalCategory.singularVertexEquiv Z z from
          (singularVertexEquiv_map k y).symm.trans
            (congrArg (TopologicalCategory.singularVertexEquiv Z) hyz))
        (homotopyGroupMap (cgContinuousMap k) (TopologicalCategory.singularVertexEquiv Y y) n
          (singularHomotopyGroupEquiv n Y y a)) :=
  (singularHomotopyGroupEquiv_natural n k y z hyz a).trans
    (piCastMulEquiv_apply (n := n) (X := Z.obj) _ _).symm

/-- Naturality of `kanRealizationHomotopyGroupEquiv` with respect to morphisms of Kan complexes. -/
theorem kanRealizationHomotopyGroupEquiv_natural {K L : SSet.{u}} [K.KanComplex] [L.KanComplex]
    (n : ℕ) (f : K ⟶ L) (x : K _⦋0⦌) (y : L _⦋0⦌) (hxy : f.app (op ⦋0⦌) x = y)
    (a : SimplicialHomotopyGroup K (n + 1) x) :
    kanRealizationHomotopyGroupEquiv L n y (SimplicialHomotopyGroup.map f y hxy a) =
      piCastMulEquiv (n := n)
        (show (toTop.map f).hom (realizedVertex x) = realizedVertex y by
          rw [realizedVertex_naturality, hxy])
        (homotopyGroupMap (toTop.map f).hom (realizedVertex x) n
          (kanRealizationHomotopyGroupEquiv K n x a)) := by
  subst hxy
  let : (cgSingular.obj (cgGeometricRealization.obj K)).KanComplex :=
    kanComplex_cgSingular (cgGeometricRealization.obj K)
  let : (cgSingular.obj (cgGeometricRealization.obj L)).KanComplex :=
    kanComplex_cgSingular (cgGeometricRealization.obj L)
  let ηK : K ⟶ cgSingular.obj (cgGeometricRealization.obj K) :=
    cgGeometricRealizationAdjunction.unit.app K
  let ηL : L ⟶ cgSingular.obj (cgGeometricRealization.obj L) :=
    cgGeometricRealizationAdjunction.unit.app L
  let fk : cgGeometricRealization.obj K ⟶ cgGeometricRealization.obj L :=
    cgGeometricRealization.map f
  have hnat : f ≫ ηL = ηK ≫ cgSingular.map fk :=
    cgGeometricRealizationAdjunction.unit.naturality f
  have hv : (cgSingular.map fk).app (op ⦋0⦌) (ηK.app (op ⦋0⦌) x) =
      ηL.app (op ⦋0⦌) (f.app (op ⦋0⦌) x) :=
    congrArg (fun m => m.app (op ⦋0⦌) x) hnat.symm
  have hmap : SimplicialHomotopyGroup.map ηL (ηL.app (op ⦋0⦌) (f.app (op ⦋0⦌) x)) rfl
      (SimplicialHomotopyGroup.map f (f.app (op ⦋0⦌) x) rfl a) =
      SimplicialHomotopyGroup.map (cgSingular.map fk) _ hv
        (SimplicialHomotopyGroup.map ηK (ηK.app (op ⦋0⦌) x) rfl a) :=
    (simpMap_comp_eq f ηL (f ≫ ηL) rfl rfl rfl rfl a).trans
      (simpMap_comp_eq ηK (cgSingular.map fk) (f ≫ ηL) hnat.symm rfl hv rfl a).symm
  change Equiv.cast (congrArg (fun z : |L| => π_ (n + 1) |L| z)
      (singularVertexEquiv_cgUnit L (f.app (op ⦋0⦌) x)))
    (singularHomotopyGroupEquiv n (cgGeometricRealization.obj L) _
      (SimplicialHomotopyGroup.map ηL _ rfl (SimplicialHomotopyGroup.map f _ rfl a))) = _
  rw [hmap, singularHomotopyGroupEquiv_natural_mulEquiv n fk (ηK.app (op ⦋0⦌) x) _ hv]
  exact equivCast_pi_natural (n := n) (toTop.map f).hom
    (singularVertexEquiv_cgUnit K x)
    (singularVertexEquiv_cgUnit L (f.app (op ⦋0⦌) x))
    _ _ _

/-! ### Section 1: Eckmann–Hilton multiplicativity for H-spaces in `CGWH` (all `n + 1 ≥ 1`) -/

section HSpaceEckmannHilton

private theorem eckmannHilton_eq {α : Type*} (m₁ m₂ : α → α → α) (e : α)
    (hl₁ : ∀ x, m₁ e x = x) (hr₁ : ∀ x, m₁ x e = x)
    (hl₂ : ∀ x, m₂ e x = x) (hr₂ : ∀ x, m₂ x e = x)
    (hdist : ∀ a b c d, m₁ (m₂ a b) (m₂ c d) = m₂ (m₁ a c) (m₁ b d)) (x y : α) :
    m₂ x y = m₁ x y := by
  calc
    m₂ x y = m₂ (m₁ x e) (m₁ e y) := by rw [hr₁, hl₁]
    _ = m₁ (m₂ x e) (m₂ e y) := (hdist x e e y).symm
    _ = m₁ x y := by rw [hr₂, hl₂]

/-- Binary product decomposition of `SimplicialHomotopyGroup (cgSingular.obj (Y ⊗ Y)) (n + 1)`
via the `cgGeometricRealization ⊣ cgSingular` adjunction. -/
private theorem singularProdPair_bijective (n : ℕ) (Y : CompactlyGeneratedWeakHausdorff.{u})
    [(cgSingular.obj Y).KanComplex] [(cgSingular.obj (Y ⊗ Y)).KanComplex]
    (y : (cgSingular.obj Y) _⦋0⦌) (y₂ : (cgSingular.obj (Y ⊗ Y)) _⦋0⦌)
    (h1 : (cgSingular.map (fst Y Y)).app (op ⦋0⦌) y₂ = y)
    (h2 : (cgSingular.map (snd Y Y)).app (op ⦋0⦌) y₂ = y) :
    Function.Bijective
      (fun z : SimplicialHomotopyGroup (cgSingular.obj (Y ⊗ Y)) (n + 1) y₂ =>
        (SimplicialHomotopyGroup.map (cgSingular.map (fst Y Y)) y h1 z,
         SimplicialHomotopyGroup.map (cgSingular.map (snd Y Y)) y h2 z)) := by
  let adj := cgGeometricRealizationAdjunction.{u}
  have hpair_comp (X : SSet.{u}) (f₁ f₂ : X ⟶ cgSingular.obj Y) :
      let f := adj.homEquiv X (Y ⊗ Y)
        (CartesianMonoidalCategory.lift ((adj.homEquiv X Y).symm f₁) ((adj.homEquiv X Y).symm f₂))
      f ≫ cgSingular.map (fst Y Y) = f₁ ∧ f ≫ cgSingular.map (snd Y Y) = f₂ := by
    intro f
    constructor
    · rw [← adj.homEquiv_naturality_right, lift_fst, Equiv.apply_symm_apply]
    · rw [← adj.homEquiv_naturality_right, lift_snd, Equiv.apply_symm_apply]
  have hpair_ext {X : SSet.{u}} {f g : X ⟶ cgSingular.obj (Y ⊗ Y)}
      (hf₁ : f ≫ cgSingular.map (fst Y Y) = g ≫ cgSingular.map (fst Y Y))
      (hf₂ : f ≫ cgSingular.map (snd Y Y) = g ≫ cgSingular.map (snd Y Y)) : f = g := by
    apply (adj.homEquiv X (Y ⊗ Y)).symm.injective
    apply CartesianMonoidalCategory.hom_ext
    · rw [← adj.homEquiv_naturality_right_symm, ← adj.homEquiv_naturality_right_symm, hf₁]
    · rw [← adj.homEquiv_naturality_right_symm, ← adj.homEquiv_naturality_right_symm, hf₂]
  have hv_ext {v w : (cgSingular.obj (Y ⊗ Y)) _⦋0⦌}
      (hv₁ : (cgSingular.map (fst Y Y)).app (op ⦋0⦌) v = (cgSingular.map (fst Y Y)).app (op ⦋0⦌) w)
      (hv₂ : (cgSingular.map (snd Y Y)).app (op ⦋0⦌) v = (cgSingular.map (snd Y Y)).app (op ⦋0⦌) w) :
      v = w := by
    have hconst : (SSet.const v : (Δ[0] : SSet.{u}) ⟶ cgSingular.obj (Y ⊗ Y)) = SSet.const w := by
      apply hpair_ext
      · rw [SSet.const_comp, SSet.const_comp, hv₁]
      · rw [SSet.const_comp, SSet.const_comp, hv₂]
    have hy := congrArg SSet.yonedaEquiv hconst
    rwa [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hy
  constructor
  · intro a b hab
    obtain ⟨f, hf, rfl⟩ := SimplicialHomotopyGroup.exists_sphereClass_eq a
    obtain ⟨g, hg, rfl⟩ := SimplicialHomotopyGroup.exists_sphereClass_eq b
    have hab₁ := congrArg Prod.fst hab
    have hab₂ := congrArg Prod.snd hab
    simp only [SimplicialHomotopyGroup.map_sphereClass] at hab₁ hab₂
    obtain ⟨H₁, hH₁⟩ := (sphereClass_eq_iff_exists_pointedHomotopy _ _).mp hab₁
    obtain ⟨H₂, hH₂⟩ := (sphereClass_eq_iff_exists_pointedHomotopy _ _).mp hab₂
    let K := adj.homEquiv ((∂Δ[n + 2] : SSet.{u}) ⊗ Δ[1]) (Y ⊗ Y)
      (CartesianMonoidalCategory.lift ((adj.homEquiv _ Y).symm H₁.h) ((adj.homEquiv _ Y).symm H₂.h))
    obtain ⟨hK₁, hK₂⟩ := hpair_comp ((∂Δ[n + 2] : SSet.{u}) ⊗ Δ[1]) H₁.h H₂.h
    have h₀ : SSet.ι₀ ≫ K = f := hpair_ext
      (by rw [Category.assoc, hK₁, H₁.h₀]) (by rw [Category.assoc, hK₂, H₂.h₀])
    have h₁ : SSet.ι₁ ≫ K = g := hpair_ext
      (by rw [Category.assoc, hK₁, H₁.h₁]) (by rw [Category.assoc, hK₂, H₂.h₁])
    have htrack : CartesianMonoidalCategory.lift (SSet.const (boundaryLastVertex (n + 1)))
        (𝟙 (Δ[1] : SSet.{u})) ≫ K = SSet.const y₂ := hpair_ext
      (by rw [Category.assoc, hK₁, hH₁, SSet.const_comp, h1])
      (by rw [Category.assoc, hK₂, hH₂, SSet.const_comp, h2])
    let H : SSet.Homotopy f g :=
      { h := K
        h₀ := h₀
        h₁ := h₁
        rel := by
          apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext
          rintro ⟨x, _⟩; exact x.property.elim }
    exact sphereClass_eq_of_pointedHomotopy hf hg H htrack
  · rintro ⟨a, b⟩
    obtain ⟨f₁, hf₁, rfl⟩ := SimplicialHomotopyGroup.exists_sphereClass_eq a
    obtain ⟨f₂, hf₂, rfl⟩ := SimplicialHomotopyGroup.exists_sphereClass_eq b
    let f := adj.homEquiv (∂Δ[n + 2] : SSet.{u}) (Y ⊗ Y)
      (CartesianMonoidalCategory.lift ((adj.homEquiv _ Y).symm f₁) ((adj.homEquiv _ Y).symm f₂))
    obtain ⟨hf₁', hf₂'⟩ := hpair_comp (∂Δ[n + 2] : SSet.{u}) f₁ f₂
    have hf : f.app (op ⦋0⦌) (boundaryLastVertex (n + 1)) = y₂ := by
      apply hv_ext
      · change (f ≫ cgSingular.map (fst Y Y)).app (op ⦋0⦌) (boundaryLastVertex (n + 1)) = _
        rw [hf₁', hf₁, h1]
      · change (f ≫ cgSingular.map (snd Y Y)).app (op ⦋0⦌) (boundaryLastVertex (n + 1)) = _
        rw [hf₂', hf₂, h2]
    refine ⟨SimplicialHomotopyGroup.sphereClass f hf, ?_⟩
    simp only [SimplicialHomotopyGroup.map_sphereClass]
    exact Prod.ext (sphereClass_eq_of_eq hf₁' _ hf₁) (sphereClass_eq_of_eq hf₂' _ hf₂)

/-- **Eckmann–Hilton multiplicativity on any strict H-space `Y` in `CGWH` (all degrees `n + 1 ≥ 1`).**
Given a multiplication `m : Y ⊗ Y ⟶ Y` and inclusions `i₁, i₂ : Y ⟶ Y ⊗ Y` satisfying the strict
unit laws `i₁ ≫ m = 𝟙 Y`, `i₂ ≫ m = 𝟙 Y`, `i₁ ≫ fst = 𝟙 Y`, `i₂ ≫ snd = 𝟙 Y`, and with
`i₁ ≫ snd` and `i₂ ≫ fst` constant at `y`, `singularHomotopyGroupEquiv n Y y` is a group
homomorphism on the nose (no sign ambiguity). -/
theorem singularHomotopyGroupEquiv_mul_of_hspace (n : ℕ)
    (Y : CompactlyGeneratedWeakHausdorff.{u})
    [(cgSingular.obj Y).KanComplex] [(cgSingular.obj (Y ⊗ Y)).KanComplex]
    (y : (cgSingular.obj Y) _⦋0⦌) (y₂ : (cgSingular.obj (Y ⊗ Y)) _⦋0⦌)
    (m : Y ⊗ Y ⟶ Y) (i₁ i₂ : Y ⟶ Y ⊗ Y)
    (hp₁ : (cgSingular.map (fst Y Y)).app (op ⦋0⦌) y₂ = y)
    (hp₂ : (cgSingular.map (snd Y Y)).app (op ⦋0⦌) y₂ = y)
    (hm : (cgSingular.map m).app (op ⦋0⦌) y₂ = y)
    (hi₁v : (cgSingular.map i₁).app (op ⦋0⦌) y = y₂)
    (hi₂v : (cgSingular.map i₂).app (op ⦋0⦌) y = y₂)
    (hi₁m : i₁ ≫ m = 𝟙 Y) (hi₂m : i₂ ≫ m = 𝟙 Y)
    (hi₁p₁ : i₁ ≫ fst Y Y = 𝟙 Y) (hi₂p₂ : i₂ ≫ snd Y Y = 𝟙 Y)
    (hi₁p₂ : cgSingular.map (i₁ ≫ snd Y Y) = SSet.const y)
    (hi₂p₁ : cgSingular.map (i₂ ≫ fst Y Y) = SSet.const y)
    (a b : SimplicialHomotopyGroup (cgSingular.obj Y) (n + 1) y) :
    singularHomotopyGroupEquiv n Y y (a * b) =
      singularHomotopyGroupEquiv n Y y a * singularHomotopyGroupEquiv n Y y b := by
  let G := SimplicialHomotopyGroup (cgSingular.obj Y) (n + 1) y
  let G₂ := SimplicialHomotopyGroup (cgSingular.obj (Y ⊗ Y)) (n + 1) y₂
  let H := π_ (n + 1) Y.obj (TopologicalCategory.singularVertexEquiv Y y)
  let H₂ := π_ (n + 1) (Y ⊗ Y).obj (TopologicalCategory.singularVertexEquiv (Y ⊗ Y) y₂)
  let Φ : G ≃ H := singularHomotopyGroupEquiv n Y y
  let Φ₂ : G₂ ≃ H₂ := singularHomotopyGroupEquiv n (Y ⊗ Y) y₂
  -- Simplicial projections, multiplication, and inclusions as MonoidHoms
  let p₁s : G₂ →* G := SimplicialHomotopyGroup.mapMonoidHom (cgSingular.map (fst Y Y)) y hp₁
  let p₂s : G₂ →* G := SimplicialHomotopyGroup.mapMonoidHom (cgSingular.map (snd Y Y)) y hp₂
  let ms : G₂ →* G := SimplicialHomotopyGroup.mapMonoidHom (cgSingular.map m) y hm
  let i₁s : G →* G₂ := SimplicialHomotopyGroup.mapMonoidHom (cgSingular.map i₁) y₂ hi₁v
  let i₂s : G →* G₂ := SimplicialHomotopyGroup.mapMonoidHom (cgSingular.map i₂) y₂ hi₂v
  let pairS : G₂ ≃* G × G :=
    MulEquiv.ofBijective (p₁s.prod p₂s) (singularProdPair_bijective n Y y y₂ hp₁ hp₂)
  -- Topological projections and multiplication as MonoidHoms (with basepoint transport)
  let p₁t : H₂ →* H :=
    (piCastMulEquiv (n := n) (X := Y.obj)
      (show cgContinuousMap (fst Y Y) (TopologicalCategory.singularVertexEquiv (Y ⊗ Y) y₂) =
          TopologicalCategory.singularVertexEquiv Y y from
        (singularVertexEquiv_map (fst Y Y) y₂).symm.trans
          (congrArg (TopologicalCategory.singularVertexEquiv Y) hp₁))).toMonoidHom.comp
      (homotopyGroupMap (cgContinuousMap (fst Y Y))
        (TopologicalCategory.singularVertexEquiv (Y ⊗ Y) y₂) n)
  let p₂t : H₂ →* H :=
    (piCastMulEquiv (n := n) (X := Y.obj)
      (show cgContinuousMap (snd Y Y) (TopologicalCategory.singularVertexEquiv (Y ⊗ Y) y₂) =
          TopologicalCategory.singularVertexEquiv Y y from
        (singularVertexEquiv_map (snd Y Y) y₂).symm.trans
          (congrArg (TopologicalCategory.singularVertexEquiv Y) hp₂))).toMonoidHom.comp
      (homotopyGroupMap (cgContinuousMap (snd Y Y))
        (TopologicalCategory.singularVertexEquiv (Y ⊗ Y) y₂) n)
  let mt : H₂ →* H :=
    (piCastMulEquiv (n := n) (X := Y.obj)
      (show cgContinuousMap m (TopologicalCategory.singularVertexEquiv (Y ⊗ Y) y₂) =
          TopologicalCategory.singularVertexEquiv Y y from
        (singularVertexEquiv_map m y₂).symm.trans
          (congrArg (TopologicalCategory.singularVertexEquiv Y) hm))).toMonoidHom.comp
      (homotopyGroupMap (cgContinuousMap m)
        (TopologicalCategory.singularVertexEquiv (Y ⊗ Y) y₂) n)
  -- Naturality equations for p₁, p₂, m
  have hnp₁ (z : G₂) : Φ (p₁s z) = p₁t (Φ₂ z) :=
    singularHomotopyGroupEquiv_natural_mulEquiv n (fst Y Y) y₂ y hp₁ z
  have hnp₂ (z : G₂) : Φ (p₂s z) = p₂t (Φ₂ z) :=
    singularHomotopyGroupEquiv_natural_mulEquiv n (snd Y Y) y₂ y hp₂ z
  have hnm (z : G₂) : Φ (ms z) = mt (Φ₂ z) :=
    singularHomotopyGroupEquiv_natural_mulEquiv n m y₂ y hm z
  -- Transport topological pairing bijection from pairS via Φ₂ and Φ
  have hpairT_bij : Function.Bijective (p₁t.prod p₂t) := by
    have hcomp : (⇑(p₁t.prod p₂t)) ∘ Φ₂ = (Equiv.prodCongr Φ Φ) ∘ ⇑pairS := by
      funext z
      exact Prod.ext (hnp₁ z).symm (hnp₂ z).symm
    have hbij : Function.Bijective ((⇑(p₁t.prod p₂t)) ∘ Φ₂) := by
      rw [hcomp]
      exact (Equiv.prodCongr Φ Φ).bijective.comp pairS.bijective
    exact (Φ₂.bijective.of_comp_iff (⇑(p₁t.prod p₂t))).mp hbij
  let pairT : H₂ ≃* H × H := MulEquiv.ofBijective (p₁t.prod p₂t) hpairT_bij
  -- Intertwining of pairS.symm and pairT.symm by Φ and Φ₂
  have hpair_symm (u v : G) : Φ₂ (pairS.symm (u, v)) = pairT.symm (Φ u, Φ v) := by
    apply pairT.injective
    rw [MulEquiv.apply_symm_apply]
    change (p₁t (Φ₂ (pairS.symm (u, v))), p₂t (Φ₂ (pairS.symm (u, v)))) = (Φ u, Φ v)
    rw [← hnp₁, ← hnp₂]
    have h := pairS.apply_symm_apply (u, v)
    exact Prod.ext (congrArg (Φ ∘ Prod.fst) h) (congrArg (Φ ∘ Prod.snd) h)
  -- Define H-space operations on G and H
  let opS (u v : G) : G := ms (pairS.symm (u, v))
  let opT (u v : H) : H := mt (pairT.symm (u, v))
  have hop_intertwine (u v : G) : Φ (opS u v) = opT (Φ u) (Φ v) := by
    dsimp only [opS, opT]
    rw [hnm, hpair_symm]
  -- Helper for constant map on SimplicialHomotopyGroup
  have hconst_triv (k : Y ⟶ Y) (hk : cgSingular.map k = SSet.const y)
      (hkv : (cgSingular.map k).app (op ⦋0⦌) y = y) (u : G) :
      SimplicialHomotopyGroup.map (cgSingular.map k) y hkv u = 1 := by
    obtain ⟨f, hf, rfl⟩ := SimplicialHomotopyGroup.exists_sphereClass_eq u
    rw [SimplicialHomotopyGroup.map_sphereClass]
    have hfc : f ≫ cgSingular.map k = SSet.const y := by rw [hk, SSet.comp_const]
    exact (sphereClass_eq_of_eq hfc _ (by simp)).trans SimplicialHomotopyGroup.sphereClass_const
  -- Check unit laws for opS (and hence opT via hop_intertwine + Φ 1 = 1!)
  have hi₁_pair (u : G) : pairS (i₁s u) = (u, 1) := by
    apply Prod.ext
    · change SimplicialHomotopyGroup.map (cgSingular.map (fst Y Y)) y hp₁
        (SimplicialHomotopyGroup.map (cgSingular.map i₁) y₂ hi₁v u) = u
      rw [simpMap_comp_eq (cgSingular.map i₁) (cgSingular.map (fst Y Y)) (𝟙 _)
        (by rw [← cgSingular.map_comp, hi₁p₁, cgSingular.map_id]) hi₁v hp₁ rfl u]
      exact SimplicialHomotopyGroup.map_id u
    · change SimplicialHomotopyGroup.map (cgSingular.map (snd Y Y)) y hp₂
        (SimplicialHomotopyGroup.map (cgSingular.map i₁) y₂ hi₁v u) = 1
      have hkv : (cgSingular.map (i₁ ≫ snd Y Y)).app (op ⦋0⦌) y = y := by rw [hi₁p₂]; simp
      rw [simpMap_comp_eq (cgSingular.map i₁) (cgSingular.map (snd Y Y))
        (cgSingular.map (i₁ ≫ snd Y Y)) (cgSingular.map_comp _ _).symm hi₁v hp₂ hkv u]
      exact hconst_triv (i₁ ≫ snd Y Y) hi₁p₂ hkv u
  have hi₂_pair (v : G) : pairS (i₂s v) = (1, v) := by
    apply Prod.ext
    · change SimplicialHomotopyGroup.map (cgSingular.map (fst Y Y)) y hp₁
        (SimplicialHomotopyGroup.map (cgSingular.map i₂) y₂ hi₂v v) = 1
      have hkv : (cgSingular.map (i₂ ≫ fst Y Y)).app (op ⦋0⦌) y = y := by rw [hi₂p₁]; simp
      rw [simpMap_comp_eq (cgSingular.map i₂) (cgSingular.map (fst Y Y))
        (cgSingular.map (i₂ ≫ fst Y Y)) (cgSingular.map_comp _ _).symm hi₂v hp₁ hkv v]
      exact hconst_triv (i₂ ≫ fst Y Y) hi₂p₁ hkv v
    · change SimplicialHomotopyGroup.map (cgSingular.map (snd Y Y)) y hp₂
        (SimplicialHomotopyGroup.map (cgSingular.map i₂) y₂ hi₂v v) = v
      rw [simpMap_comp_eq (cgSingular.map i₂) (cgSingular.map (snd Y Y)) (𝟙 _)
        (by rw [← cgSingular.map_comp, hi₂p₂, cgSingular.map_id]) hi₂v hp₂ rfl v]
      exact SimplicialHomotopyGroup.map_id v
  have hopS_one_right (u : G) : opS u 1 = u := by
    dsimp only [opS]
    rw [← hi₁_pair u, MulEquiv.symm_apply_apply]
    change SimplicialHomotopyGroup.map (cgSingular.map m) y hm
      (SimplicialHomotopyGroup.map (cgSingular.map i₁) y₂ hi₁v u) = u
    rw [simpMap_comp_eq (cgSingular.map i₁) (cgSingular.map m) (𝟙 _)
      (by rw [← cgSingular.map_comp, hi₁m, cgSingular.map_id]) hi₁v hm rfl u]
    exact SimplicialHomotopyGroup.map_id u
  have hopS_one_left (v : G) : opS 1 v = v := by
    dsimp only [opS]
    rw [← hi₂_pair v, MulEquiv.symm_apply_apply]
    change SimplicialHomotopyGroup.map (cgSingular.map m) y hm
      (SimplicialHomotopyGroup.map (cgSingular.map i₂) y₂ hi₂v v) = v
    rw [simpMap_comp_eq (cgSingular.map i₂) (cgSingular.map m) (𝟙 _)
      (by rw [← cgSingular.map_comp, hi₂m, cgSingular.map_id]) hi₂v hm rfl v]
    exact SimplicialHomotopyGroup.map_id v
  have hΦ1 : Φ 1 = 1 := singularHomotopyGroupEquiv_one n Y y
  have hopT_one_right (u : H) : opT u 1 = u := by
    obtain ⟨u', rfl⟩ := Φ.surjective u
    rw [← hΦ1, ← hop_intertwine, hopS_one_right]
  have hopT_one_left (v : H) : opT 1 v = v := by
    obtain ⟨v', rfl⟩ := Φ.surjective v
    rw [← hΦ1, ← hop_intertwine, hopS_one_left]
  -- Eckmann–Hilton on G: a * b = opS a b
  have hehS : a * b = opS a b :=
    eckmannHilton_eq opS (· * ·) 1 hopS_one_left hopS_one_right one_mul mul_one
      (fun x₁ x₂ y₁ y₂ => by
        dsimp only [opS]
        rw [← map_mul ms, ← map_mul pairS.symm]
        rfl) a b
  -- Eckmann–Hilton on H: Φ a * Φ b = opT (Φ a) (Φ b)
  have hehT : Φ a * Φ b = opT (Φ a) (Φ b) :=
    eckmannHilton_eq opT (· * ·) 1 hopT_one_left hopT_one_right one_mul mul_one
      (fun x₁ x₂ y₁ y₂ => by
        dsimp only [opT]
        rw [← map_mul mt, ← map_mul pairT.symm]
        rfl) (Φ a) (Φ b)
  change Φ (a * b) = Φ a * Φ b
  rw [hehS, hehT]
  exact hop_intertwine a b

/-- **Eckmann–Hilton multiplicativity for any Kan complex `K` with a strict simplicial H-space
structure `μ : K ⊗ K ⟶ K` (all degrees `n + 1 ≥ 1`).** -/
theorem kanRealizationHomotopyGroupEquiv_mul_of_simplicialHSpace
    (K : SSet.{u}) [K.KanComplex] (n : ℕ) (e : K _⦋0⦌)
    (μ : K ⊗ K ⟶ K)
    (hleft : CartesianMonoidalCategory.lift (SSet.const e) (𝟙 K) ≫ μ = 𝟙 K)
    (hright : CartesianMonoidalCategory.lift (𝟙 K) (SSet.const e) ≫ μ = 𝟙 K)
    (a b : SimplicialHomotopyGroup K (n + 1) e) :
    kanRealizationHomotopyGroupEquiv K n e (a * b) =
      kanRealizationHomotopyGroupEquiv K n e a * kanRealizationHomotopyGroupEquiv K n e b := by
  let Y := cgGeometricRealization.obj K
  let : (cgSingular.obj Y).KanComplex := kanComplex_cgSingular Y
  let : (cgSingular.obj (Y ⊗ Y)).KanComplex := kanComplex_cgSingular (Y ⊗ Y)
  let c : cgGeometricRealization.obj (K ⊗ K) ⟶ Y ⊗ Y :=
    CartesianMonoidalCategory.prodComparison cgGeometricRealization K K
  have : IsIso c := inferInstance
  let m : Y ⊗ Y ⟶ Y := inv c ≫ cgGeometricRealization.map μ
  let i₁ : Y ⟶ Y ⊗ Y := cgGeometricRealization.map
    (CartesianMonoidalCategory.lift (𝟙 K) (SSet.const e)) ≫ c
  let i₂ : Y ⟶ Y ⊗ Y := cgGeometricRealization.map
    (CartesianMonoidalCategory.lift (SSet.const e) (𝟙 K)) ≫ c
  have hi₁m : i₁ ≫ m = 𝟙 Y := by
    dsimp only [i₁, m]
    rw [Category.assoc, IsIso.hom_inv_id_assoc, ← cgGeometricRealization.map_comp, hright,
      cgGeometricRealization.map_id]
  have hi₂m : i₂ ≫ m = 𝟙 Y := by
    dsimp only [i₂, m]
    rw [Category.assoc, IsIso.hom_inv_id_assoc, ← cgGeometricRealization.map_comp, hleft,
      cgGeometricRealization.map_id]
  have hi₁p₁ : i₁ ≫ fst Y Y = 𝟙 Y := by
    dsimp only [i₁, c]
    rw [Category.assoc, CartesianMonoidalCategory.prodComparison_fst,
      ← cgGeometricRealization.map_comp, lift_fst, cgGeometricRealization.map_id]
  have hi₂p₂ : i₂ ≫ snd Y Y = 𝟙 Y := by
    dsimp only [i₂, c]
    rw [Category.assoc, CartesianMonoidalCategory.prodComparison_snd,
      ← cgGeometricRealization.map_comp, lift_snd, cgGeometricRealization.map_id]
  have hi₁p₂_cg : i₁ ≫ snd Y Y = cgGeometricRealization.map (SSet.const e) := by
    dsimp only [i₁, c]
    rw [Category.assoc, CartesianMonoidalCategory.prodComparison_snd,
      ← cgGeometricRealization.map_comp, lift_snd]
  have hi₂p₁_cg : i₂ ≫ fst Y Y = cgGeometricRealization.map (SSet.const e) := by
    dsimp only [i₂, c]
    rw [Category.assoc, CartesianMonoidalCategory.prodComparison_fst,
      ← cgGeometricRealization.map_comp, lift_fst]
  let η : K ⟶ cgSingular.obj Y := cgGeometricRealizationAdjunction.unit.app K
  let y : (cgSingular.obj Y) _⦋0⦌ := η.app (op ⦋0⦌) e
  let y₂ : (cgSingular.obj (Y ⊗ Y)) _⦋0⦌ := (cgSingular.map i₁).app (op ⦋0⦌) y
  have hconst_map : cgSingular.map (cgGeometricRealization.map (SSet.const e : K ⟶ K)) =
      SSet.const y := by
    apply (cgGeometricRealizationAdjunction.homEquiv (cgSingular.obj Y) Y).symm.injective
    apply cgForgetToTopFullyFaithful.map_injective
    apply TopCat.ext
    intro z
    have h1 := congrArg (fun φ => φ z) (singularAdjoint_postcomp (𝟙 (cgSingular.obj Y))
      (cgGeometricRealization.map (SSet.const e : K ⟶ K)))
    have h2 := congrArg (fun φ => φ z) (singularAdjoint_const (X := cgSingular.obj Y) y)
    rw [Category.id_comp] at h1
    change singularAdjoint (cgSingular.map (cgGeometricRealization.map (SSet.const e : K ⟶ K))) z =
      singularAdjoint (SSet.const y : cgSingular.obj Y ⟶ cgSingular.obj Y) z
    rw [h1, h2, singularVertexEquiv_cgUnit]
    change (toTop.map (SSet.const e : K ⟶ K)) _ = realizedVertex e
    exact toTop_const_apply e _
  have hi₁p₂ : cgSingular.map (i₁ ≫ snd Y Y) = SSet.const y := by rw [hi₁p₂_cg, hconst_map]
  have hi₂p₁ : cgSingular.map (i₂ ≫ fst Y Y) = SSet.const y := by rw [hi₂p₁_cg, hconst_map]
  have hp₁ : (cgSingular.map (fst Y Y)).app (op ⦋0⦌) y₂ = y := by
    change (cgSingular.map i₁ ≫ cgSingular.map (fst Y Y)).app (op ⦋0⦌) y = y
    rw [← cgSingular.map_comp, hi₁p₁, cgSingular.map_id]
    rfl
  have hp₂ : (cgSingular.map (snd Y Y)).app (op ⦋0⦌) y₂ = y := by
    change (cgSingular.map i₁ ≫ cgSingular.map (snd Y Y)).app (op ⦋0⦌) y = y
    rw [← cgSingular.map_comp, hi₁p₂]
    simp
  have hm : (cgSingular.map m).app (op ⦋0⦌) y₂ = y := by
    change (cgSingular.map i₁ ≫ cgSingular.map m).app (op ⦋0⦌) y = y
    rw [← cgSingular.map_comp, hi₁m, cgSingular.map_id]
    rfl
  have hi₂v : (cgSingular.map i₂).app (op ⦋0⦌) y = y₂ := by
    have hconst_eq : (SSet.const ((cgSingular.map i₂).app (op ⦋0⦌) y) :
        (Δ[0] : SSet.{u}) ⟶ cgSingular.obj (Y ⊗ Y)) = SSet.const y₂ := by
      apply (cgGeometricRealizationAdjunction.homEquiv (Δ[0] : SSet.{u}) (Y ⊗ Y)).symm.injective
      apply CartesianMonoidalCategory.hom_ext
      · rw [← cgGeometricRealizationAdjunction.homEquiv_naturality_right_symm,
          ← cgGeometricRealizationAdjunction.homEquiv_naturality_right_symm,
          SSet.const_comp, SSet.const_comp, hp₁]
        have h : (cgSingular.map (fst Y Y)).app (op ⦋0⦌) ((cgSingular.map i₂).app (op ⦋0⦌) y) = y := by
          change (cgSingular.map i₂ ≫ cgSingular.map (fst Y Y)).app (op ⦋0⦌) y = y
          rw [← cgSingular.map_comp, hi₂p₁]
          simp
        rw [h]
      · rw [← cgGeometricRealizationAdjunction.homEquiv_naturality_right_symm,
          ← cgGeometricRealizationAdjunction.homEquiv_naturality_right_symm,
          SSet.const_comp, SSet.const_comp, hp₂]
        have h : (cgSingular.map (snd Y Y)).app (op ⦋0⦌) ((cgSingular.map i₂).app (op ⦋0⦌) y) = y := by
          change (cgSingular.map i₂ ≫ cgSingular.map (snd Y Y)).app (op ⦋0⦌) y = y
          rw [← cgSingular.map_comp, hi₂p₂, cgSingular.map_id]
          rfl
        rw [h]
    have hy := congrArg SSet.yonedaEquiv hconst_eq
    rwa [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hy
  have hmul := singularHomotopyGroupEquiv_mul_of_hspace n Y y y₂ m i₁ i₂ hp₁ hp₂ hm rfl hi₂v
    hi₁m hi₂m hi₁p₁ hi₂p₂ hi₁p₂ hi₂p₁
    (kanRealizationUnitMulEquiv K n e a) (kanRealizationUnitMulEquiv K n e b)
  change Equiv.cast (congrArg (fun z : |K| => π_ (n + 1) |K| z) (singularVertexEquiv_cgUnit K e))
    (singularHomotopyGroupEquiv n Y y (kanRealizationUnitMulEquiv K n e (a * b))) =
    Equiv.cast (congrArg (fun z : |K| => π_ (n + 1) |K| z) (singularVertexEquiv_cgUnit K e))
      (singularHomotopyGroupEquiv n Y y (kanRealizationUnitMulEquiv K n e a)) *
    Equiv.cast (congrArg (fun z : |K| => π_ (n + 1) |K| z) (singularVertexEquiv_cgUnit K e))
      (singularHomotopyGroupEquiv n Y y (kanRealizationUnitMulEquiv K n e b))
  rw [map_mul (kanRealizationUnitMulEquiv K n e), hmul]
  exact equivCast_pi_mul (n := n) (X := |K|) (singularVertexEquiv_cgUnit K e) _ _

/-- Pointwise addition on `SimplicialEilenbergMacLane.cocycles A m`. -/
def cocyclesAdd (A : Type u) [AddCommGroup A] (m : ℕ) :
    (SimplicialEilenbergMacLane.cocycles A m : SSet.{u}) ⊗
      (SimplicialEilenbergMacLane.cocycles A m : SSet.{u}) ⟶
      (SimplicialEilenbergMacLane.cocycles A m : SSet.{u}) where
  app k := TypeCat.ofHom fun p =>
    let p₁ : (SimplicialEilenbergMacLane.cocycles A m : SSet.{u}).obj k := p.1
    let p₂ : (SimplicialEilenbergMacLane.cocycles A m : SSet.{u}).obj k := p.2
    ⟨⟨p₁.1.1 + p₂.1.1, fun α hα => by simp [p₁.1.2 α hα, p₂.1.2 α hα]⟩, by
      change SimplicialEilenbergMacLane.cobdry (p₁.1.1 + p₂.1.1) = 0
      rw [SimplicialEilenbergMacLane.cobdry_add, p₁.2, p₂.2, add_zero]⟩
  naturality k k' θ := by
    apply ConcreteCategory.hom_ext
    rintro ⟨c₁, c₂⟩
    apply Subtype.ext; apply Subtype.ext; funext α
    rfl

theorem cocyclesAdd_left_unit (A : Type u) [AddCommGroup A] (m : ℕ) :
    CartesianMonoidalCategory.lift (SSet.const (SimplicialEilenbergMacLane.zeroVertex A m))
      (𝟙 (SimplicialEilenbergMacLane.cocycles A m : SSet.{u})) ≫ cocyclesAdd A m = 𝟙 _ := by
  apply NatTrans.ext; funext k; apply ConcreteCategory.hom_ext; intro c
  apply Subtype.ext; apply Subtype.ext; funext α
  change ((SimplicialEilenbergMacLane.cocycles A m : SSet.{u}).map _
    (SimplicialEilenbergMacLane.zeroVertex A m)).1.1 α + c.1.1 α = c.1.1 α
  rw [SimplicialEilenbergMacLane.map_zeroVertex_val, Pi.zero_apply, zero_add]

theorem cocyclesAdd_right_unit (A : Type u) [AddCommGroup A] (m : ℕ) :
    CartesianMonoidalCategory.lift (𝟙 (SimplicialEilenbergMacLane.cocycles A m : SSet.{u}))
      (SSet.const (SimplicialEilenbergMacLane.zeroVertex A m)) ≫ cocyclesAdd A m = 𝟙 _ := by
  apply NatTrans.ext; funext k; apply ConcreteCategory.hom_ext; intro c
  apply Subtype.ext; apply Subtype.ext; funext α
  change c.1.1 α + ((SimplicialEilenbergMacLane.cocycles A m : SSet.{u}).map _
    (SimplicialEilenbergMacLane.zeroVertex A m)).1.1 α = c.1.1 α
  rw [SimplicialEilenbergMacLane.map_zeroVertex_val, Pi.zero_apply, add_zero]

/-- **Multiplicativity on every simplicial Eilenberg–MacLane complex `cocycles A m` (`n + 1 ≥ 1`).** -/
theorem kanRealizationHomotopyGroupEquiv_cocycles_mul (A : Type u) [AddCommGroup A]
    (m n : ℕ)
    (a b : SimplicialHomotopyGroup (SimplicialEilenbergMacLane.cocycles A m : SSet.{u}) (n + 1)
      (SimplicialEilenbergMacLane.zeroVertex A m)) :
    kanRealizationHomotopyGroupEquiv (SimplicialEilenbergMacLane.cocycles A m : SSet.{u}) n
        (SimplicialEilenbergMacLane.zeroVertex A m) (a * b) =
      kanRealizationHomotopyGroupEquiv (SimplicialEilenbergMacLane.cocycles A m : SSet.{u}) n
        (SimplicialEilenbergMacLane.zeroVertex A m) a *
      kanRealizationHomotopyGroupEquiv (SimplicialEilenbergMacLane.cocycles A m : SSet.{u}) n
        (SimplicialEilenbergMacLane.zeroVertex A m) b :=
  kanRealizationHomotopyGroupEquiv_mul_of_simplicialHSpace
    (SimplicialEilenbergMacLane.cocycles A m : SSet.{u}) n
    (SimplicialEilenbergMacLane.zeroVertex A m) (cocyclesAdd A m)
    (cocyclesAdd_left_unit A m) (cocyclesAdd_right_unit A m) a b

end HSpaceEckmannHilton

/-! ### Section 2: Multiplicativity on `(n + 1)`-reduced Kan complexes via `classMap` -/

section ReducedKan

/-- For any `(n + 1)`-reduced Kan complex `E`, `EilenbergMacLaneComparison.classMap` is injective
on `π_{n+2}(E, e₀)` (one-simplex cocycle computation, no truncation hypothesis needed). -/
theorem map_classMap_injective {E : SSet.{u}} [E.KanComplex] {n : ℕ} (e₀ : E _⦋0⦌)
    (hE : ∀ d, d < n + 2 → Subsingleton (E _⦋d⦌))
    (hψ : (EilenbergMacLaneComparison.classMap e₀ hE).app (op ⦋0⦌) e₀ =
      SimplicialEilenbergMacLane.zeroVertex (Additive (SimplicialHomotopyGroup E (n + 2) e₀)) (n + 2)) :
    Function.Injective (SimplicialHomotopyGroup.map (n := n + 2)
      (EilenbergMacLaneComparison.classMap e₀ hE)
      (SimplicialEilenbergMacLane.zeroVertex (Additive (SimplicialHomotopyGroup E (n + 2) e₀)) (n + 2))
      hψ) := by
  let A := Additive (SimplicialHomotopyGroup E (n + 2) e₀)
  let ψ := EilenbergMacLaneComparison.classMap e₀ hE
  refine (injective_iff_map_eq_one
    (SimplicialHomotopyGroup.mapMonoidHom (n := n + 1) ψ _ hψ)).2 fun a ha => ?_
  obtain ⟨p, rfl⟩ := SimplicialHomotopyGroup.mk_surjective a
  change SimplicialHomotopyGroup.mk (p.pushforward' ψ _ hψ) = SimplicialHomotopyGroup.mk .const at ha
  obtain ⟨r⟩ := (SimplicialHomotopyGroup.nonempty_relStruct_last_iff
    (p.pushforward' ψ _ hψ) .const).2 ((SimplicialHomotopyGroup.mk_eq_mk_iff _ _).1 ha)
  let τ : (SimplicialEilenbergMacLane.cocycles A (n + 2) : SSet.{u}) _⦋n + 3⦌ :=
    SSet.yonedaEquiv r.map
  have hcob : SimplicialEilenbergMacLane.cobdry τ.1.1 (𝟙 ⦋n + 3⦌) = 0 := congrFun τ.2 (𝟙 ⦋n + 3⦌)
  have hface_val (j : Fin (n + 4)) :
      τ.1.1 (SimplexCategory.δ j) =
        (SSet.yonedaEquiv (stdSimplex.δ j ≫ r.map)).1.1 (𝟙 ⦋n + 2⦌) := by
    rw [stdSimplex.yonedaEquiv_δ_comp]
    change τ.1.1 (SimplexCategory.δ j) =
      ((SimplicialEilenbergMacLane.cocycles A (n + 2) : SSet.{u}).map (SimplexCategory.δ j).op τ).1.1
        (𝟙 ⦋n + 2⦌)
    change τ.1.1 (SimplexCategory.δ j) = τ.1.1 (𝟙 ⦋n + 2⦌ ≫ SimplexCategory.δ j)
    rw [Category.id_comp]
  have hzero (j : Fin (n + 4)) (hj : j ≠ (Fin.last (n + 2)).castSucc) :
      τ.1.1 (SimplexCategory.δ j) = 0 := by
    rw [hface_val j]
    have hconst : stdSimplex.δ j ≫ r.map =
        SSet.const (SimplicialEilenbergMacLane.zeroVertex A (n + 2)) := by
      rcases lt_or_gt_of_ne hj with hlt | hgt
      · exact r.δ_map_of_lt j hlt
      · have hsucc : j = (Fin.last (n + 2)).succ := by
          ext; have := j.isLt; simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_last] at hgt
          simp only [Fin.val_succ, Fin.val_last]; omega
        rw [hsucc, r.δ_succ_map]
        rfl
    rw [hconst]
    exact congrFun (SimplicialEilenbergMacLane.map_zeroVertex_val _) (𝟙 ⦋n + 2⦌)
  have hlast : τ.1.1 (SimplexCategory.δ (Fin.last (n + 2)).castSucc) =
      Additive.ofMul (SimplicialHomotopyGroup.mk p) := by
    rw [hface_val, r.δ_castSucc_map]
    change (SSet.yonedaEquiv (p.map ≫ ψ)).1.1 (𝟙 ⦋n + 2⦌) = _
    rw [SSet.yonedaEquiv_comp, EilenbergMacLaneComparison.classMap_app_val]
    simp only [op_id, E.map_id, ConcreteCategory.id_apply,
      EilenbergMacLaneComparison.classCochain, EilenbergMacLaneComparison.ptSimplexOf_yonedaEquiv]
  unfold SimplicialEilenbergMacLane.cobdry at hcob
  simp only [Category.comp_id] at hcob
  rw [Finset.sum_eq_single (Fin.last (n + 2)).castSucc
    (fun j _ hj => by rw [hzero j hj, zsmul_zero])
    (fun h => (h (Finset.mem_univ _)).elim)] at hcob
  rw [hlast] at hcob
  have hunit : IsUnit ((-1 : ℤ) ^ ((Fin.last (n + 2)).castSucc : ℕ)) :=
    (isUnit_one.neg).pow _
  obtain ⟨u, hu⟩ := hunit
  have h0 : Additive.ofMul (SimplicialHomotopyGroup.mk p) = 0 := by
    have := congrArg (fun z : A => (u⁻¹ : ℤˣ) • z) hcob
    simp only [smul_zero, ← hu, ← Units.smul_def, inv_smul_smul] at this
    exact this
  exact Additive.ofMul.injective h0

/-- **Multiplicativity of `kanRealizationHomotopyGroupEquiv` on every `(n + 1)`-reduced Kan
complex `E` (`n + 2 ≥ 2`).** -/
theorem kanRealizationHomotopyGroupEquiv_mul_of_reduced {E : SSet.{u}} [E.KanComplex]
    {n : ℕ} (e₀ : E _⦋0⦌) (hE : ∀ d, d < n + 2 → Subsingleton (E _⦋d⦌))
    (a b : SimplicialHomotopyGroup E (n + 2) e₀) :
    kanRealizationHomotopyGroupEquiv E (n + 1) e₀ (a * b) =
      kanRealizationHomotopyGroupEquiv E (n + 1) e₀ a *
      kanRealizationHomotopyGroupEquiv E (n + 1) e₀ b := by
  let A := Additive (SimplicialHomotopyGroup E (n + 2) e₀)
  let K : SSet.{u} := (SimplicialEilenbergMacLane.cocycles A (n + 2) : SSet.{u})
  let k₀ : K _⦋0⦌ := SimplicialEilenbergMacLane.zeroVertex A (n + 2)
  let ψ : E ⟶ K := EilenbergMacLaneComparison.classMap e₀ hE
  let : Subsingleton (K _⦋0⦌) := SimplicialEilenbergMacLane.subsingleton_cocycles_obj (by omega)
  have hψ : ψ.app (op ⦋0⦌) e₀ = k₀ := Subsingleton.elim _ _
  let ΦE := kanRealizationHomotopyGroupEquiv E (n + 1) e₀
  let ΦK := kanRealizationHomotopyGroupEquiv K (n + 1) k₀
  have hcast : (toTop.map ψ).hom (realizedVertex e₀) = realizedVertex k₀ := by
    rw [realizedVertex_naturality, hψ]
  let ψtop : π_ (n + 2) |E| (realizedVertex e₀) →* π_ (n + 2) |K| (realizedVertex k₀) :=
    (piCastMulEquiv (n := n + 1) hcast).toMonoidHom.comp
      (homotopyGroupMap (toTop.map ψ).hom (realizedVertex e₀) (n + 1))
  have hnat (z : SimplicialHomotopyGroup E (n + 2) e₀) :
      ψtop (ΦE z) = ΦK (SimplicialHomotopyGroup.map ψ k₀ hψ z) :=
    (kanRealizationHomotopyGroupEquiv_natural (n + 1) ψ e₀ k₀ hψ z).symm
  have hψtop_inj : Function.Injective ψtop := by
    intro u v huv
    obtain ⟨u', rfl⟩ := ΦE.surjective u
    obtain ⟨v', rfl⟩ := ΦE.surjective v
    rw [hnat u', hnat v'] at huv
    exact congrArg ΦE (map_classMap_injective e₀ hE hψ (ΦK.injective huv))
  apply hψtop_inj
  rw [map_mul ψtop, hnat (a * b), hnat a, hnat b,
    SimplicialHomotopyGroup.map_mul, kanRealizationHomotopyGroupEquiv_cocycles_mul]

end ReducedKan

/-! ### Section 3: Full `MulEquiv` for EVERY `Y : CompactlyGeneratedWeakHausdorff` (`n + 2 ≥ 2`) -/

section GeneralMulEquiv

/-- The inclusion of `eilenbergSubcomplex k F x₀` sends `eilenbergBasepoint k F x₀` to `x₀`. -/
theorem eilenbergSubcomplex_ι_basepoint (k : ℕ) (F : SSet.{u}) (x₀ : F _⦋0⦌) :
    (eilenbergSubcomplex k F x₀).ι.app (op ⦋0⦌) (eilenbergBasepoint k F x₀) = x₀ := by
  rfl

/-- For ANY Kan complex `F`, vertex `x₀`, and degree `n + 2 ≥ 2`, the inclusion of the
`(n + 2)`-th Eilenberg subcomplex `eilenbergSubcomplex (n + 2) F x₀ ↪ F` is **surjective** on
`π_{n+2}(-, x₀)`. (No connectivity hypothesis on `F`!) -/
theorem map_eilenbergSubcomplex_ι_surjective (F : SSet.{u}) [F.KanComplex]
    (n : ℕ) (x₀ : F _⦋0⦌) :
    Function.Surjective
      (SimplicialHomotopyGroup.map (n := n + 2) (x := eilenbergBasepoint (n + 2) F x₀)
        (eilenbergSubcomplex (n + 2) F x₀).ι x₀
        (eilenbergSubcomplex_ι_basepoint (n + 2) F x₀)) := by
  intro a
  obtain ⟨p, rfl⟩ := SimplicialHomotopyGroup.mk_surjective a
  have hmem : SSet.yonedaEquiv p.map ∈ (eilenbergSubcomplex (n + 2) F x₀).obj (op ⦋n + 2⦌) := by
    intro d hd α
    have hmem_bd : stdSimplex.objEquiv.symm α ∈ (SSet.boundary (n + 2)).obj (op d) := by
      rw [SSet.boundary_obj_eq_univ d.len (n + 2) hd]
      trivial
    have h1 : F.map α.op (SSet.yonedaEquiv p.map) =
        SSet.yonedaEquiv (SSet.stdSimplex.map α ≫ p.map) := by
      rw [SSet.yonedaEquiv_comp]
      change F.map α.op (p.map.app (op ⦋n + 2⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋n + 2⦌))) =
        p.map.app (op d) (SSet.yonedaEquiv (SSet.stdSimplex.map α))
      rw [← ConcreteCategory.comp_apply, ← p.map.naturality, ConcreteCategory.comp_apply]
      congr 1
    rw [h1]
    have hfac : SSet.stdSimplex.map α =
        (SSet.yonedaEquiv.symm (⟨stdSimplex.objEquiv.symm α, hmem_bd⟩ :
          (SSet.boundary.{u} (n + 2) : SSet.{u}).obj (op d))) ≫ (SSet.boundary (n + 2)).ι := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      change stdSimplex.objEquiv.symm (𝟙 d ≫ α) = stdSimplex.objEquiv.symm α
      rw [Category.id_comp]
    have hcomm : (SSet.boundary (n + 2)).ι ≫ p.map = SSet.const x₀ := by
      rw [p.comm, SSet.const_comp]
      rfl
    rw [hfac, Category.assoc, hcomm, SSet.comp_const]
    rfl
  let pSubMap : (Δ[n + 2] : SSet.{u}) ⟶ (eilenbergSubcomplex (n + 2) F x₀ : SSet.{u}) :=
    SSet.yonedaEquiv.symm ⟨SSet.yonedaEquiv p.map, hmem⟩
  have hpSub_ι : pSubMap ≫ (eilenbergSubcomplex (n + 2) F x₀).ι = p.map := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  let pSub : (eilenbergSubcomplex (n + 2) F x₀ : SSet.{u}).PtSimplex (n + 2)
      (eilenbergBasepoint (n + 2) F x₀) :=
    EilenbergMacLaneComparison.ptSimplexOf
      (fun _ hd => subsingleton_eilenbergSubcomplex_obj (n + 2) F x₀ hd)
      ⟨SSet.yonedaEquiv p.map, hmem⟩
  refine ⟨SimplicialHomotopyGroup.mk pSub, ?_⟩
  rw [SimplicialHomotopyGroup.map_mk]
  congr 1
  ext : 1
  exact hpSub_ι

/-- **Main Theorem (unconditional multiplicativity for all `Y : CGWH` and all degrees `n + 2 ≥ 2`):**
The `#4776` pointed-set equivalence `singularHomotopyGroupEquiv (n + 1) Y y` preserves
multiplication on the nose, with zero connectivity or H-space hypotheses on `Y`. -/
theorem singularHomotopyGroupEquiv_mul (n : ℕ) (Y : CompactlyGeneratedWeakHausdorff.{u})
    [(cgSingular.obj Y).KanComplex] (y : (cgSingular.obj Y) _⦋0⦌)
    (a b : SimplicialHomotopyGroup (cgSingular.obj Y) (n + 2) y) :
    singularHomotopyGroupEquiv (n + 1) Y y (a * b) =
      singularHomotopyGroupEquiv (n + 1) Y y a * singularHomotopyGroupEquiv (n + 1) Y y b := by
  let E : SSet.{u} := (eilenbergSubcomplex (n + 2) (cgSingular.obj Y) y : SSet.{u})
  let e₀ : E _⦋0⦌ := eilenbergBasepoint (n + 2) (cgSingular.obj Y) y
  let i : E ⟶ cgSingular.obj Y := (eilenbergSubcomplex (n + 2) (cgSingular.obj Y) y).ι
  have hi₀ : i.app (op ⦋0⦌) e₀ = y :=
    eilenbergSubcomplex_ι_basepoint (n + 2) (cgSingular.obj Y) y
  have hE : ∀ d, d < n + 2 → Subsingleton (E _⦋d⦌) :=
    fun d hd => subsingleton_eilenbergSubcomplex_obj (n + 2) (cgSingular.obj Y) y hd
  -- Transpose `i : E ⟶ cgSingular.obj Y` to `k : cgGeometricRealization.obj E ⟶ Y`
  let k : cgGeometricRealization.obj E ⟶ Y :=
    (cgGeometricRealizationAdjunction.homEquiv E Y).symm i
  let ηE : E ⟶ cgSingular.obj (cgGeometricRealization.obj E) :=
    cgGeometricRealizationAdjunction.unit.app E
  have htri : ηE ≫ cgSingular.map k = i := by
    dsimp only [ηE, k]
    rw [← Adjunction.homEquiv_unit, Equiv.apply_symm_apply]
  have hkv : (cgSingular.map k).app (op ⦋0⦌) (ηE.app (op ⦋0⦌) e₀) = y :=
    (congrArg (fun m => m.app (op ⦋0⦌) e₀) htri).trans hi₀
  let : (cgSingular.obj (cgGeometricRealization.obj E)).KanComplex :=
    kanComplex_cgSingular (cgGeometricRealization.obj E)
  let kCont : C(|E|, Y.obj) := cgContinuousMap k
  have hk0 : kCont (realizedVertex e₀) = TopologicalCategory.singularVertexEquiv Y y := by
    rw [← singularVertexEquiv_cgUnit E e₀]
    exact (singularVertexEquiv_map k (ηE.app (op ⦋0⦌) e₀)).symm.trans
      (congrArg (TopologicalCategory.singularVertexEquiv Y) hkv)
  let kHom : π_ (n + 2) |E| (realizedVertex e₀) →*
      π_ (n + 2) Y.obj (TopologicalCategory.singularVertexEquiv Y y) :=
    (piCastMulEquiv (n := n + 1) (X := Y.obj) hk0).toMonoidHom.comp
      (homotopyGroupMap kCont (realizedVertex e₀) (n + 1))
  -- Express `singularHomotopyGroupEquiv (i_* u)` via `kHom` applied to `Φ_E u`
  have hfactor (u : SimplicialHomotopyGroup E (n + 2) e₀) :
      singularHomotopyGroupEquiv (n + 1) Y y (SimplicialHomotopyGroup.map i y hi₀ u) =
        kHom (kanRealizationHomotopyGroupEquiv E (n + 1) e₀ u) := by
    have hmap : SimplicialHomotopyGroup.map i y hi₀ u =
        SimplicialHomotopyGroup.map (cgSingular.map k) y hkv
          (SimplicialHomotopyGroup.map ηE (ηE.app (op ⦋0⦌) e₀) rfl u) :=
      (simpMap_comp_eq ηE (cgSingular.map k) i htri rfl hkv hi₀ u).symm
    rw [hmap, singularHomotopyGroupEquiv_natural_mulEquiv (n + 1) k (ηE.app (op ⦋0⦌) e₀) y hkv]
    exact piCast_homotopyGroupMap_equivCast (n := n + 1) (X := |E|) (Y := Y.obj)
      kCont (singularVertexEquiv_cgUnit E e₀) _ hk0 _
  -- Pull back `a, b` along the surjection `i_*` and push forward multiplicativity from `E`!
  obtain ⟨u, rfl⟩ := map_eilenbergSubcomplex_ι_surjective (cgSingular.obj Y) n y a
  obtain ⟨v, rfl⟩ := map_eilenbergSubcomplex_ι_surjective (cgSingular.obj Y) n y b
  rw [← SimplicialHomotopyGroup.map_mul, hfactor (u * v), hfactor u, hfactor v,
    kanRealizationHomotopyGroupEquiv_mul_of_reduced e₀ hE u v, map_mul kHom]

/-- **Packaged group isomorphism (`MulEquiv`) for `cgSingular.obj Y` in all degrees `n + 2 ≥ 2`.**
Its underlying equivalence is literally `#4776`'s `singularHomotopyGroupEquiv (n + 1) Y y`. -/
def singularHomotopyGroupMulEquiv (n : ℕ) (Y : CompactlyGeneratedWeakHausdorff.{u})
    [(cgSingular.obj Y).KanComplex] (y : (cgSingular.obj Y) _⦋0⦌) :
    SimplicialHomotopyGroup (cgSingular.obj Y) (n + 2) y ≃*
      π_ (n + 2) Y.obj (TopologicalCategory.singularVertexEquiv Y y) where
  toEquiv := singularHomotopyGroupEquiv (n + 1) Y y
  map_mul' := singularHomotopyGroupEquiv_mul n Y y

/-- **Packaged group isomorphism (`MulEquiv`) for any realized Kan complex `K` in all degrees
`n + 2 ≥ 2`.** Its underlying equivalence is literally `#4776`'s
`kanRealizationHomotopyGroupEquiv K (n + 1) x`. -/
def kanRealizationHomotopyGroupMulEquiv (K : SSet.{u}) [K.KanComplex] (n : ℕ) (x : K _⦋0⦌) :
    SimplicialHomotopyGroup K (n + 2) x ≃* π_ (n + 2) |K| (realizedVertex x) where
  toEquiv := kanRealizationHomotopyGroupEquiv K (n + 1) x
  map_mul' a b := by
    let : (cgSingular.obj (cgGeometricRealization.obj K)).KanComplex :=
      kanComplex_cgSingular (cgGeometricRealization.obj K)
    change Equiv.cast (congrArg (fun z : |K| => π_ (n + 2) |K| z) (singularVertexEquiv_cgUnit K x))
      (singularHomotopyGroupEquiv (n + 1) (cgGeometricRealization.obj K) _
        (kanRealizationUnitMulEquiv K (n + 1) x (a * b))) =
      Equiv.cast (congrArg (fun z : |K| => π_ (n + 2) |K| z) (singularVertexEquiv_cgUnit K x))
        (singularHomotopyGroupEquiv (n + 1) (cgGeometricRealization.obj K) _
          (kanRealizationUnitMulEquiv K (n + 1) x a)) *
      Equiv.cast (congrArg (fun z : |K| => π_ (n + 2) |K| z) (singularVertexEquiv_cgUnit K x))
        (singularHomotopyGroupEquiv (n + 1) (cgGeometricRealization.obj K) _
          (kanRealizationUnitMulEquiv K (n + 1) x b))
    rw [map_mul (kanRealizationUnitMulEquiv K (n + 1) x),
      singularHomotopyGroupEquiv_mul n (cgGeometricRealization.obj K)]
    exact equivCast_pi_mul (n := n + 1) (X := |K|) (singularVertexEquiv_cgUnit K x) _ _

end GeneralMulEquiv

/-! ### Section 4: Discriminating consumers (Layer B torsion, simplicial power pullback, `k = 4`) -/

section Consumers

/-- **Layer B consumer (`whitehead-feasibility/result.md`):** exact equivalence of elementwise
`p`-power torsion between `SimplicialHomotopyGroup (cgSingular.obj Y) (n + 2) y` and Mathlib's
topological `π_ (n + 2) Y.obj (TopologicalCategory.singularVertexEquiv Y y)` for all `n, p : ℕ`. -/
theorem pPowerTorsion_top_iff_simplicial (n p : ℕ) (Y : CompactlyGeneratedWeakHausdorff.{u})
    [(cgSingular.obj Y).KanComplex] (y : (cgSingular.obj Y) _⦋0⦌) :
    (∀ γ : π_ (n + 2) Y.obj (TopologicalCategory.singularVertexEquiv Y y),
      ∃ k : ℕ, γ ^ (p ^ k) = 1) ↔
    (∀ a : SimplicialHomotopyGroup (cgSingular.obj Y) (n + 2) y,
      ∃ k : ℕ, a ^ (p ^ k) = 1) := by
  let e := singularHomotopyGroupMulEquiv n Y y
  constructor
  · intro h a
    obtain ⟨k, hk⟩ := h (e a)
    exact ⟨k, e.injective (by rw [map_pow, hk, map_one])⟩
  · intro h γ
    obtain ⟨a, rfl⟩ := e.surjective γ
    obtain ⟨k, hk⟩ := h a
    exact ⟨k, by rw [← map_pow, hk, map_one]⟩

/-- **Direct plug-in to `WielandLoopTorsion.lean` (all degrees `j : ℕ`, simply-connected `Y`):**
transfers simplicial `p`-power torsion in degrees `≥ 2` (plus trivial `π_1`) directly to
`WielandProfiniteSite.fundamentalGroup_genLoop_pPowerTorsion` for EVERY `j : ℕ`. -/
theorem fundamentalGroup_genLoop_pPowerTorsion_of_simplicial (p : ℕ)
    (Y : CompactlyGeneratedWeakHausdorff.{u}) [(cgSingular.obj Y).KanComplex]
    (y : (cgSingular.obj Y) _⦋0⦌)
    (h1 : Subsingleton (SimplicialHomotopyGroup (cgSingular.obj Y) 1 y))
    (ht : ∀ (n : ℕ) (a : SimplicialHomotopyGroup (cgSingular.obj Y) (n + 2) y),
      ∃ k : ℕ, a ^ (p ^ k) = 1)
    (j : ℕ) :
    ∀ γ : FundamentalGroup (GenLoop (Fin j) Y.obj (TopologicalCategory.singularVertexEquiv Y y))
      GenLoop.const, ∃ k : ℕ, γ ^ (p ^ k) = 1 := by
  apply WielandProfiniteSite.fundamentalGroup_genLoop_pPowerTorsion
  cases j with
  | zero =>
    have : Subsingleton (π_ 1 Y.obj (TopologicalCategory.singularVertexEquiv Y y)) :=
      (singularHomotopyGroupEquiv 0 Y y).symm.subsingleton
    intro γ
    exact ⟨0, Subsingleton.elim _ _⟩
  | succ n =>
    exact (pPowerTorsion_top_iff_simplicial n p Y y).mpr (ht n)

/-- **Upgrade of `#4776`'s `powerPullback` to actual simplicial group power equality (`n + 2 ≥ 2`):**
pulling back `f : ∂Δ[n + 3] ⟶ cgSingular.obj Y` along `SpherePower.powerMap o₀ k` yields a
simplicial sphere representing literally `(SimplicialHomotopyGroup.sphereClass f hf) ^ k`. -/
theorem sphereClass_powerPullback_eq_pow (n k : ℕ)
    (Y : CompactlyGeneratedWeakHausdorff.{u}) [(cgSingular.obj Y).KanComplex]
    (y : (cgSingular.obj Y) _⦋0⦌) (f : (∂Δ[n + 3] : SSet.{u}) ⟶ cgSingular.obj Y)
    (hf : f.app (op ⦋0⦌) (boundaryLastVertex (n + 2)) = y) :
    let o₀ := boundaryLastVertexSpherePoint.{u} (n + 2)
    let fk : (∂Δ[n + 3] : SSet.{u}) ⟶ cgSingular.obj Y :=
      (SingularSphereComparison.singularSphereMapEquiv (n + 2) Y).symm
        ((SingularSphereComparison.singularSphereMapEquiv (n + 2) Y f).comp
          (SpherePower.powerMap o₀ k))
    ∃ hfk : fk.app (op ⦋0⦌) (boundaryLastVertex (n + 2)) = y,
      SimplicialHomotopyGroup.sphereClass fk hfk =
        (SimplicialHomotopyGroup.sphereClass f hf) ^ k := by
  intro o₀ fk
  obtain ⟨hfk, htop⟩ := singularHomotopyGroupEquiv_powerPullback (n + 1) k Y y f hf
  refine ⟨hfk, (singularHomotopyGroupMulEquiv n Y y).injective ?_⟩
  rw [map_pow]
  exact htop

/-- **Multiplicative `K(ZMod k, 2)` receiver:** `Multiplicative (ZMod k) ≃* π_ 2 |K(ZMod k, 2)|`. -/
def emRealizationPi2MulEquiv (k : ℕ) :
    Multiplicative (ZMod k) ≃*
      π_ 2 |(ClassicalSheafCohomologyComplete.emKanSpace
        (AddCommGrpCat.of (ZMod k)) 2).obj|
        (realizedVertex (0 : (ClassicalSheafCohomologyComplete.emKanSpace
          (AddCommGrpCat.of (ZMod k)) 2).obj _⦋0⦌)) := by
  letI : (ClassicalSheafCohomologyComplete.doldKanSSet
      (ClassicalSheafCohomologyComplete.singleChainObj
        (AddCommGrpCat.of (ZMod k)) 2)).KanComplex :=
    ClassicalSheafCohomologyComplete.kanComplex_doldKanSSet _
  exact (ClassicalSheafCohomologyComplete.emKanSpaceHomotopyGroupMulEquiv
    (AddCommGrpCat.of (ZMod k)) 1).symm.trans
      (kanRealizationHomotopyGroupMulEquiv _ 0 0)

/-- **Discriminating composite-order consumer:** exact order `k` of the literal bottom class in
`WielandPowerAttachment.space k` for EVERY `k : ℕ` (resolving composite `k` such as `k = 4`,
which cannot be obtained from any pointed-set equivalence). -/
theorem wielandBottomClass_orderOf (k : ℕ) :
    orderOf (SpherePower.classAt WielandPowerAttachment.pole
      (WielandPowerAttachment.bottom k) rfl) = k := by
  let e := emRealizationPi2MulEquiv k
  let a := e (Multiplicative.ofAdd (1 : ZMod k))
  have ha_ord : orderOf a = k := (e.orderOf_eq _).trans (ZMod.addOrderOf_one k)
  have ha_pow : a ^ k = 1 := by
    have hpow := pow_orderOf_eq_one a
    rwa [ha_ord] at hpow
  obtain ⟨F, hF, hclass⟩ := (WielandPowerAttachment.exists_restriction_iff k a).mpr ha_pow
  let b := SpherePower.classAt WielandPowerAttachment.pole (WielandPowerAttachment.bottom k) rfl
  have hbot_pow : b ^ k = 1 := WielandPowerAttachment.bottomClass_pow k
  let φ : π_ 2 (WielandPowerAttachment.space k)
      (WielandPowerAttachment.bottom k WielandPowerAttachment.pole) →*
      π_ 2 |(ClassicalSheafCohomologyComplete.emKanSpace (AddCommGrpCat.of (ZMod k)) 2).obj|
        (realizedVertex (0 : (ClassicalSheafCohomologyComplete.emKanSpace
          (AddCommGrpCat.of (ZMod k)) 2).obj _⦋0⦌)) :=
    (piCastMulEquiv (n := 1) hF).toMonoidHom.comp
      (homotopyGroupMap F (WielandPowerAttachment.bottom k WielandPowerAttachment.pole) 1)
  have hmap_b : φ b = a := by
    change piCastMulEquiv (n := 1) hF
      (homotopyGroupMap F (WielandPowerAttachment.bottom k WielandPowerAttachment.pole) 1 b) = a
    rw [SpherePower.homotopyGroupMap_classAt,
      piCastMulEquiv_classAt WielandPowerAttachment.pole (F.comp (WielandPowerAttachment.bottom k))
        rfl hF hF, hclass]
  have hdvd₁ : orderOf b ∣ k := orderOf_dvd_of_pow_eq_one hbot_pow
  have hdvd₂ : orderOf a ∣ orderOf b := by
    rw [← hmap_b]
    exact orderOf_dvd_of_pow_eq_one (by rw [← map_pow φ, pow_orderOf_eq_one, map_one])
  rw [ha_ord] at hdvd₂
  exact Nat.dvd_antisymm hdvd₁ hdvd₂

/-- Concrete composite `k = 4` witness (impossible from pointed-set equivalence alone). -/
theorem wielandBottomClass_four_orderOf :
    orderOf (SpherePower.classAt WielandPowerAttachment.pole
      (WielandPowerAttachment.bottom 4) rfl) = 4 :=
  wielandBottomClass_orderOf 4

end Consumers

end
end HigherToposTheory.PowerCompatibilityProbe
