module

public import HigherToposTheory.Chapter5.LocalizationUniversalProperty
public import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Localization.BaseChange

/-!
# Abelian groups with a prime inverted

[HTT Example 5.2.7.1, April 9, 2017, printed p. 365](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=383).

Let `C` be the ordinary category of abelian groups and `p` a prime. The class `S` consists of
the homomorphisms whose kernel and cokernel are `p`-power torsion groups
(`pPowerTorsionMaps`). We prove each assertion of the example.

* A homomorphism lies in `S` exactly when `- ⊗ ℤ[1/p]` sends it to an isomorphism
  (`pPowerTorsionMaps_iff_isIso_map`).
* The functor `M ↦ M ⊗ ℤ[1/p]` lands in the uniquely `p`-divisible groups
  (`uniquelyDivisible_tensorAway`). As a functor to that full subcategory it is left adjoint
  to the inclusion (`localizationAdjunction`), and the inclusion is fully faithful
  (Mathlib's `ObjectProperty.fullyFaithfulι`).
* On nerves the left adjoint is a localization in the sense of HTT Definition 5.2.7.2
  (`isLocalizationFunctor_nerveMap_localizationReflector`). The edges it inverts are exactly
  the morphisms of `S` (`isIso_homMk_map_nerveMap_localizationReflector_iff`). With HTT
  Proposition 5.2.7.12 this identifies the nerve of the uniquely `p`-divisible groups with
  `S⁻¹C`. Precomposition with the localization is fully faithful into every functor
  quasicategory, and its essential image is the functors inverting `S`
  (`localizationReflector_universalProperty`).

The proofs only use that every element of `M ⊗ ℤ[1/p]` is a fraction of an element of `M`
by a power of `p`, and that `m ⊗ 1` vanishes exactly when a power of `p` kills `m`. They
hold for every natural number `p`, in particular for every prime. The groups live in an
arbitrary universe `u`, so the nerves live in `SSet.{u+1}`.
-/

public section

open CategoryTheory TensorProduct
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

namespace AbelianGroupLocalization

variable (p : ℕ)

/-- The ring `ℤ[1/p]`. -/
abbrev IntAway : Type := Localization.Away (p : ℤ)

/-- **The class `S` of HTT Example 5.2.7.1.** The homomorphisms whose kernel and cokernel
consist of `p`-power torsion elements, that is, of elements killed by a power of `p`
(Mathlib's `Module.IsTorsion'` for the powers of `p`). -/
@[expose] def pPowerTorsionMaps : MorphismProperty AddCommGrpCat.{u} := fun _ N f ↦
  Module.IsTorsion' f.hom.ker (Submonoid.powers (p : ℤ)) ∧
    Module.IsTorsion' (N ⧸ f.hom.range) (Submonoid.powers (p : ℤ))

/-- The uniquely `p`-divisible abelian groups: multiplication by `p` is bijective. -/
@[expose] def uniquelyDivisible : ObjectProperty AddCommGrpCat.{u} := fun A ↦
  Function.Bijective (fun a : A ↦ p • a)

/-- The functor `M ↦ M ⊗ ℤ[1/p]` on abelian groups. -/
@[expose] def tensorAway : AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} where
  obj M := AddCommGrpCat.of (M ⊗[ℤ] IntAway p)
  map f := AddCommGrpCat.ofHom (LinearMap.rTensor (IntAway p) f.hom.toIntLinearMap).toAddMonoidHom
  map_id M := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.toIntLinearMap_injective
    exact TensorProduct.ext' fun _ _ ↦ rfl
  map_comp f g := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.toIntLinearMap_injective
    exact TensorProduct.ext' fun _ _ ↦ rfl

theorem tensorAway_map_tmul {M N : AddCommGrpCat.{u}} (f : M ⟶ N) (m : M) (r : IntAway p) :
    (tensorAway p).map f (m ⊗ₜ r) = f m ⊗ₜ r :=
  rfl

/-- The map `m ↦ m ⊗ 1`. -/
@[expose] def tensorAwayUnit (M : Type*) [AddCommGroup M] : M →ₗ[ℤ] M ⊗[ℤ] IntAway p :=
  (TensorProduct.mk ℤ M (IntAway p)).flip 1

theorem tensorAwayUnit_apply (M : Type*) [AddCommGroup M] (m : M) :
    tensorAwayUnit p M m = m ⊗ₜ 1 :=
  rfl

/-- Mathlib's localization instance for the tensor product uses the `ℤ`-module structure of
`ℤ[1/p]` coming from its algebra structure, while `M ⊗[ℤ] IntAway p` elaborates with
`AddCommGroup.toIntModule`. Mathlib's `AddCommMonoid.subsingletonIntModule` says that all
`ℤ`-module structures on a group are equal, so the statement holds for any of them. -/
private theorem isLocalizedModule_tensorAwayUnit_aux (M : Type*) [AddCommGroup M]
    (i : Module ℤ (IntAway p)) :
    letI := i
    IsLocalizedModule (Submonoid.powers (p : ℤ)) ((TensorProduct.mk ℤ M (IntAway p)).flip 1) := by
  obtain rfl : i = Algebra.toModule := Subsingleton.elim _ _
  let : Module ℤ (IntAway p) := Algebra.toModule
  have := IsLocalization.tensorProduct_isLocalizedModule (M := M) (Submonoid.powers (p : ℤ))
    (IntAway p)
  convert IsLocalizedModule.of_linearEquiv (Submonoid.powers (p : ℤ))
    (TensorProduct.mk ℤ (IntAway p) M 1) (TensorProduct.comm ℤ (IntAway p) M) using 2
  exact LinearMap.ext fun _ ↦ rfl

/-- The map `m ↦ m ⊗ 1` is a localization at the powers of `p`. -/
instance isLocalizedModule_tensorAwayUnit (M : Type*) [AddCommGroup M] :
    IsLocalizedModule (Submonoid.powers (p : ℤ)) (tensorAwayUnit p M) :=
  isLocalizedModule_tensorAwayUnit_aux p M _

section Criterion

variable {p} {M N M' N' : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup M']
  [AddCommGroup N']

/-- The element `p ^ k` of the powers of `p`. -/
private abbrev powerOf (p k : ℕ) : Submonoid.powers (p : ℤ) := ⟨(p : ℤ) ^ k, k, rfl⟩

private theorem powerOf_smul {A : Type*} [AddCommGroup A] (k : ℕ) (a : A) :
    powerOf p k • a = p ^ k • a := by
  rw [Submonoid.smul_def]
  change ((p : ℤ) ^ k) • a = _
  rw [← Int.natCast_pow, natCast_zsmul]

private theorem exists_eq_powerOf (c : Submonoid.powers (p : ℤ)) : ∃ k, c = powerOf p k := by
  obtain ⟨k, hk⟩ := c.2
  exact ⟨k, Subtype.ext hk.symm⟩

/-- Multiplication by a power of `p` is bijective on a localization at the powers of `p`. -/
private theorem bijective_nsmul_of_isLocalizedModule (η : M →ₗ[ℤ] M')
    [IsLocalizedModule (Submonoid.powers (p : ℤ)) η] (k : ℕ) :
    Function.Bijective (fun a : M' ↦ p ^ k • a) := by
  have h := (Module.End.isUnit_iff _).1 (IsLocalizedModule.map_units η (powerOf p k))
  have e : ⇑(algebraMap ℤ (Module.End ℤ M') (powerOf p k)) = fun a : M' ↦ p ^ k • a := by
    funext a
    rw [Module.algebraMap_end_apply]
    change ((p : ℤ) ^ k) • a = _
    rw [← Int.natCast_pow, natCast_zsmul]
  rw [e] at h
  exact h

private theorem exists_nsmul_eq (η : M →ₗ[ℤ] M') [IsLocalizedModule (Submonoid.powers (p : ℤ)) η]
    (y : M') : ∃ (j : ℕ) (m : M), p ^ j • y = η m := by
  obtain ⟨⟨m, s⟩, hs⟩ := IsLocalizedModule.surj (Submonoid.powers (p : ℤ)) η y
  obtain ⟨j, rfl⟩ := exists_eq_powerOf s
  exact ⟨j, m, (powerOf_smul j y).symm.trans hs⟩

private theorem exists_nsmul_eq_of_eq (η : M →ₗ[ℤ] M')
    [IsLocalizedModule (Submonoid.powers (p : ℤ)) η] {x₁ x₂ : M} (h : η x₁ = η x₂) :
    ∃ k : ℕ, p ^ k • x₁ = p ^ k • x₂ := by
  obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers (p : ℤ)) h
  obtain ⟨k, rfl⟩ := exists_eq_powerOf c
  exact ⟨k, by rwa [powerOf_smul, powerOf_smul] at hc⟩

variable (ηM : M →ₗ[ℤ] M') (ηN : N →ₗ[ℤ] N') [IsLocalizedModule (Submonoid.powers (p : ℤ)) ηM]
  [IsLocalizedModule (Submonoid.powers (p : ℤ)) ηN] (f : M →ₗ[ℤ] N) (g : M' →ₗ[ℤ] N')
  (hg : g ∘ₗ ηM = ηN ∘ₗ f)

include hg in
/-- The localized map is injective exactly when every element of the kernel is killed by a
power of `p`. -/
private theorem injective_iff_kernel :
    Function.Injective g ↔ ∀ x : M, f x = 0 → ∃ n : ℕ, p ^ n • x = 0 := by
  have hgm (m : M) : g (ηM m) = ηN (f m) := LinearMap.congr_fun hg m
  constructor
  · intro hinj x hx
    have h0 : ηM x = ηM 0 := hinj (by rw [hgm, hx, map_zero, map_zero, map_zero])
    obtain ⟨k, hk⟩ := exists_nsmul_eq_of_eq (p := p) ηM h0
    exact ⟨k, by rw [hk, smul_zero]⟩
  · intro hker
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    obtain ⟨j, m, hs⟩ := exists_nsmul_eq (p := p) ηM y
    have h1 : ηN (f m) = ηN 0 := by
      rw [← hgm, ← hs, map_nsmul, hy, smul_zero, map_zero]
    obtain ⟨k, hk⟩ := exists_nsmul_eq_of_eq (p := p) ηN h1
    obtain ⟨n, hn⟩ := hker (p ^ k • m) (by rw [map_nsmul, hk, smul_zero])
    have h2 : p ^ (n + k + j) • y = p ^ (n + k + j) • (0 : M') := by
      rw [smul_zero, pow_add, pow_add, mul_smul, mul_smul, hs, ← map_nsmul, ← map_nsmul, hn,
        map_zero]
    exact (bijective_nsmul_of_isLocalizedModule (p := p) ηM (n + k + j)).1 h2

include hg in
/-- The localized map is surjective exactly when every element of the target has a multiple by
a power of `p` in the image. -/
private theorem surjective_iff_cokernel :
    Function.Surjective g ↔ ∀ y : N, ∃ n : ℕ, ∃ x : M, f x = p ^ n • y := by
  have hgm (m : M) : g (ηM m) = ηN (f m) := LinearMap.congr_fun hg m
  constructor
  · intro hsurj y
    obtain ⟨z, hz⟩ := hsurj (ηN y)
    obtain ⟨j, m, hs⟩ := exists_nsmul_eq (p := p) ηM z
    have h1 : ηN (p ^ j • y) = ηN (f m) := by
      rw [map_nsmul, ← hz, ← map_nsmul, hs, hgm]
    obtain ⟨k, hk⟩ := exists_nsmul_eq_of_eq (p := p) ηN h1
    exact ⟨k + j, p ^ k • m, by rw [map_nsmul, ← hk, pow_add, mul_smul]⟩
  · intro hcok y
    obtain ⟨j, n, hs⟩ := exists_nsmul_eq (p := p) ηN y
    obtain ⟨k, x, hx⟩ := hcok n
    obtain ⟨z, hz⟩ := (bijective_nsmul_of_isLocalizedModule (p := p) ηM (k + j)).2 (ηM x)
    refine ⟨z, (bijective_nsmul_of_isLocalizedModule (p := p) ηN (k + j)).1 ?_⟩
    change p ^ (k + j) • g z = p ^ (k + j) • y
    rw [← map_nsmul]
    change g ((fun a : M' ↦ p ^ (k + j) • a) z) = _
    rw [hz, hgm, hx, map_nsmul, ← hs, ← mul_smul, ← pow_add]

end Criterion

/-- Membership in `S` spelled out on elements. -/
theorem pPowerTorsionMaps_iff {M N : AddCommGrpCat.{u}} (f : M ⟶ N) :
    pPowerTorsionMaps p f ↔ (∀ x : M, f x = 0 → ∃ n : ℕ, p ^ n • x = 0) ∧
      ∀ y : N, ∃ n : ℕ, ∃ x : M, f x = p ^ n • y := by
  refine and_congr ⟨fun h x hx ↦ ?_, fun h x ↦ ?_⟩ ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
  · obtain ⟨c, hc⟩ := @h ⟨x, hx⟩
    obtain ⟨n, rfl⟩ := exists_eq_powerOf c
    rw [powerOf_smul] at hc
    exact ⟨n, congrArg Subtype.val hc⟩
  · obtain ⟨n, hn⟩ := h x.1 x.2
    exact ⟨powerOf p n, by rw [powerOf_smul]; exact Subtype.ext hn⟩
  · obtain ⟨c, hc⟩ := @h (QuotientAddGroup.mk y)
    obtain ⟨n, rfl⟩ := exists_eq_powerOf c
    rw [powerOf_smul, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hc
    obtain ⟨x, hx⟩ := hc
    exact ⟨n, x, hx⟩
  · induction y using QuotientAddGroup.induction_on with
    | H y =>
      obtain ⟨n, x, hx⟩ := h y
      refine ⟨powerOf p n, ?_⟩
      rw [powerOf_smul, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
      exact ⟨x, hx⟩

/-- **HTT Example 5.2.7.1, first assertion.** A homomorphism of abelian groups lies in `S`
exactly when it becomes an isomorphism after tensoring with `ℤ[1/p]`. -/
theorem pPowerTorsionMaps_iff_isIso_map {M N : AddCommGrpCat.{u}} (f : M ⟶ N) :
    pPowerTorsionMaps p f ↔ IsIso ((tensorAway p).map f) := by
  have hg : (LinearMap.rTensor (IntAway p) f.hom.toIntLinearMap) ∘ₗ tensorAwayUnit p M =
      tensorAwayUnit p N ∘ₗ f.hom.toIntLinearMap :=
    LinearMap.ext fun m ↦ LinearMap.rTensor_tmul _ _ _ _
  rw [ConcreteCategory.isIso_iff_bijective, pPowerTorsionMaps_iff]
  exact (and_congr
    (injective_iff_kernel (p := p) (tensorAwayUnit p M) (tensorAwayUnit p N) _ _ hg)
    (surjective_iff_cokernel (p := p) (tensorAwayUnit p M) (tensorAwayUnit p N) _ _ hg)).symm

/-- Multiplication by every power of `p` is invertible on a uniquely `p`-divisible group. -/
theorem isUnit_algebraMap_of_uniquelyDivisible {A : AddCommGrpCat.{u}}
    (hA : uniquelyDivisible p A) (c : Submonoid.powers (p : ℤ)) :
    IsUnit (algebraMap ℤ (Module.End ℤ A) c) := by
  obtain ⟨k, hk⟩ := Submonoid.mem_powers_iff _ _ |>.1 c.2
  rw [← hk, map_pow]
  refine IsUnit.pow _ ((Module.End.isUnit_iff _).2 ?_)
  have h : ⇑(algebraMap ℤ (Module.End ℤ A) p) = fun a : A ↦ p • a := by
    funext a
    rw [Module.algebraMap_end_apply, natCast_zsmul]
  rw [h]
  exact hA

/-- Each `M ⊗ ℤ[1/p]` is uniquely `p`-divisible. -/
theorem uniquelyDivisible_tensorAway (M : AddCommGrpCat.{u}) :
    uniquelyDivisible p ((tensorAway p).obj M) := by
  have h := (Module.End.isUnit_iff _).1 (IsLocalizedModule.map_units (tensorAwayUnit p M)
    ⟨(p : ℤ), Submonoid.mem_powers _⟩)
  have h' : ⇑(algebraMap ℤ (Module.End ℤ ((tensorAway p).obj M))
      ((⟨(p : ℤ), Submonoid.mem_powers _⟩ : Submonoid.powers (p : ℤ)) : ℤ)) =
      fun a : (tensorAway p).obj M ↦ p • a := by
    funext a
    rw [Module.algebraMap_end_apply]
    exact natCast_zsmul _ _
  change Function.Bijective (fun a : (tensorAway p).obj M ↦ p • a)
  rw [← h']
  exact h

/-- The functor `M ↦ M ⊗ ℤ[1/p]` with values in the uniquely `p`-divisible groups. -/
@[expose] def localizationReflector :
    AddCommGrpCat.{u} ⥤ (uniquelyDivisible p).FullSubcategory :=
  (uniquelyDivisible p).lift (tensorAway p) (uniquelyDivisible_tensorAway p)

theorem localizationReflector_comp_ι :
    localizationReflector p ⋙ (uniquelyDivisible p).ι = tensorAway p :=
  rfl

/-- Two homomorphisms out of `M ⊗ ℤ[1/p]` into a uniquely `p`-divisible group agree when they
agree on the elements `m ⊗ 1`. -/
theorem tensorAway_hom_ext {M A : AddCommGrpCat.{u}} (hA : uniquelyDivisible p A)
    {φ ψ : (tensorAway p).obj M ⟶ A} (h : ∀ m : M, φ (m ⊗ₜ 1) = ψ (m ⊗ₜ 1)) : φ = ψ := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.toIntLinearMap_injective
  exact IsLocalizedModule.ext (Submonoid.powers (p : ℤ)) (tensorAwayUnit p M)
    (isUnit_algebraMap_of_uniquelyDivisible p hA) (LinearMap.ext h)

/-- The bijection of the adjunction: restriction along `m ↦ m ⊗ 1`. -/
private def localizationHomEquiv (M : AddCommGrpCat.{u})
    (A : (uniquelyDivisible p).FullSubcategory) :
    ((localizationReflector p).obj M ⟶ A) ≃ (M ⟶ (uniquelyDivisible p).ι.obj A) where
  toFun φ := AddCommGrpCat.ofHom (φ.hom.hom.comp (tensorAwayUnit p M).toAddMonoidHom)
  invFun ψ := ObjectProperty.homMk (AddCommGrpCat.ofHom
    (IsLocalizedModule.lift (Submonoid.powers (p : ℤ)) (tensorAwayUnit p M) ψ.hom.toIntLinearMap
      (isUnit_algebraMap_of_uniquelyDivisible p A.2)).toAddMonoidHom)
  left_inv φ := by
    apply ObjectProperty.hom_ext
    apply tensorAway_hom_ext p A.2
    intro m
    exact IsLocalizedModule.lift_apply _ (tensorAwayUnit p M) _
      (isUnit_algebraMap_of_uniquelyDivisible p A.2) m
  right_inv ψ := by
    apply AddCommGrpCat.hom_ext
    ext m
    exact IsLocalizedModule.lift_apply _ (tensorAwayUnit p M) _
      (isUnit_algebraMap_of_uniquelyDivisible p A.2) m

/-- **HTT Example 5.2.7.1, second assertion.** The functor `M ↦ M ⊗ ℤ[1/p]` is left adjoint
to the inclusion of the uniquely `p`-divisible groups. -/
def localizationAdjunction : localizationReflector p ⊣ (uniquelyDivisible p).ι :=
  Adjunction.mkOfHomEquiv
    { homEquiv := localizationHomEquiv p
      homEquiv_naturality_left_symm := by
        intro M M' A f ψ
        apply ObjectProperty.hom_ext
        apply tensorAway_hom_ext p A.2
        intro m
        exact (IsLocalizedModule.lift_apply (Submonoid.powers (p : ℤ)) (tensorAwayUnit p M)
          (f ≫ ψ).hom.toIntLinearMap (isUnit_algebraMap_of_uniquelyDivisible p A.2) m).trans
          (IsLocalizedModule.lift_apply (Submonoid.powers (p : ℤ)) (tensorAwayUnit p M')
            ψ.hom.toIntLinearMap (isUnit_algebraMap_of_uniquelyDivisible p A.2) (f m)).symm
      homEquiv_naturality_right := by
        intro M A A' φ ψ
        rfl }

/-- **HTT Example 5.2.7.1 and Definition 5.2.7.2.** On nerves, `M ↦ M ⊗ ℤ[1/p]` is a
localization: its right adjoint, the inclusion of the uniquely `p`-divisible groups, is
fully faithful. -/
theorem isLocalizationFunctor_nerveMap_localizationReflector :
    IsLocalizationFunctor (nerveMap (localizationReflector.{u} p)) :=
  ⟨nerveMap (uniquelyDivisible p).ι,
    isQuasicategoryLeftAdjoint_nerveMap (localizationAdjunction p),
    isFullyFaithful_nerveMap (uniquelyDivisible p).fullyFaithfulι⟩

/-- **HTT Example 5.2.7.1.** An edge of the nerve of abelian groups is inverted by the
localization exactly when its homomorphism lies in `S`. -/
theorem isIso_homMk_map_nerveMap_localizationReflector_iff
    {x y : (nerve AddCommGrpCat.{u}) _⦋0⦌} (e : (nerve AddCommGrpCat.{u}).Edge x y) :
    IsIso (SSet.HomotopyCategory.homMk (e.map (nerveMap (localizationReflector p)))) ↔
      pPowerTorsionMaps p (nerve.homEquiv e) := by
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  rw [isIso_homMk_nerve_iff, nerve.homEquiv_edgeMk_map_nerveMap, nerve.homEquiv_edgeMk]
  exact (ObjectProperty.isIso_hom_iff _).symm.trans (pPowerTorsionMaps_iff_isIso_map p f).symm

/-- **HTT Example 5.2.7.1 with Proposition 5.2.7.12.** The nerve of the uniquely
`p`-divisible groups is `S⁻¹C`. For every quasicategory `K`, precomposition with the
localization is fully faithful, and its essential image consists of the functors that send
every morphism of `S` to an equivalence. -/
theorem localizationReflector_universalProperty (K : SSet.{u + 1}) [K.Quasicategory] :
    SimplicialMap.IsFullyFaithful
        ((MonoidalClosed.pre (nerveMap (localizationReflector.{u} p))).app K) ∧
      ∀ F : nerve AddCommGrpCat.{u} ⟶ K,
        (SSet.mapHomotopyCategory
            ((MonoidalClosed.pre (nerveMap (localizationReflector.{u} p))).app K)).essImage
            (SSet.HomotopyCategory.mk
              (SSet.functionSpaceVertexEquiv _ K F)) ↔
          ∀ ⦃x y : (nerve AddCommGrpCat.{u}) _⦋0⦌⦄ (e : (nerve AddCommGrpCat.{u}).Edge x y),
            pPowerTorsionMaps p (nerve.homEquiv e) →
              IsIso (SSet.HomotopyCategory.homMk (e.map F)) := by
  have hL := isLocalizationFunctor_nerveMap_localizationReflector p
  refine ⟨hL.precomposition_isFullyFaithful K,
    fun F ↦ (hL.mem_essImage_precomposition_iff F).trans ?_⟩
  refine forall_congr' fun x ↦ forall_congr' fun y ↦ forall_congr' fun e ↦ ?_
  rw [isIso_homMk_map_nerveMap_localizationReflector_iff]

end AbelianGroupLocalization

end

end HigherToposTheory
