module

import HigherToposTheory.Chapter5.AbelianGroupLocalization
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.Field.Rat

/-! Witnesses for HTT Example 5.2.7.1 at the prime `2`.

The map `ℤ/2 → 0` and multiplication by `2` on `ℤ` lie in `S`. The map `ℤ → 0` does not.
The rationals are uniquely `2`-divisible and the integers are not. On the nerve, the edge of
multiplication by `2` is inverted by the localization and the edge of `ℤ → 0` is not. -/

open CategoryTheory HigherToposTheory HigherToposTheory.AbelianGroupLocalization

noncomputable section

private abbrev Z2 : AddCommGrpCat.{0} := AddCommGrpCat.of (ZMod 2)
private abbrev Triv : AddCommGrpCat.{0} := AddCommGrpCat.of PUnit
private abbrev Z : AddCommGrpCat.{0} := AddCommGrpCat.of ℤ

/-- The map `ℤ/2 → 0`. -/
private abbrev collapse : Z2 ⟶ Triv := AddCommGrpCat.ofHom 0

/-- Multiplication by `2` on `ℤ`. -/
private abbrev double : Z ⟶ Z := AddCommGrpCat.ofHom (2 • AddMonoidHom.id ℤ)

/-- The map `ℤ → 0`. -/
private abbrev killInt : Z ⟶ Triv := AddCommGrpCat.ofHom 0

/-- The kernel `ℤ/2` of `ℤ/2 → 0` is `2`-power torsion and the cokernel is trivial. -/
private theorem collapse_mem : pPowerTorsionMaps 2 collapse := by
  refine (pPowerTorsionMaps_iff 2 collapse).2 ⟨fun x _ ↦ ⟨1, ?_⟩, fun y ↦ ⟨0, 0, rfl⟩⟩
  change (2 : ℕ) • (x : ZMod 2) = 0
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- Hence `ℤ/2 ⊗ ℤ[1/2] → 0` is an isomorphism. -/
example : IsIso ((tensorAway 2).map collapse) :=
  (pPowerTorsionMaps_iff_isIso_map 2 collapse).1 collapse_mem

private theorem double_mem : pPowerTorsionMaps 2 double := by
  refine (pPowerTorsionMaps_iff 2 double).2 ⟨fun x hx ↦ ⟨0, ?_⟩, fun y ↦ ⟨1, y, ?_⟩⟩
  · have hx' : (2 : ℤ) * (x : ℤ) = 0 := by
      change (2 : ℕ) • (x : ℤ) = 0 at hx
      rwa [nsmul_eq_mul, Nat.cast_ofNat] at hx
    change (2 ^ 0 : ℕ) • (x : ℤ) = 0
    rw [pow_zero, one_smul]
    exact (mul_eq_zero.1 hx').resolve_left (by norm_num)
  · change (2 : ℕ) • (y : ℤ) = 2 ^ 1 • y
    rw [pow_one]

/-- Multiplication by `2` on `ℤ` lies in `S`: its cokernel is `ℤ/2`. -/
example : pPowerTorsionMaps 2 double := double_mem

/-- The map `ℤ → 0` does not lie in `S`: no power of `2` kills `1`. -/
example : ¬ pPowerTorsionMaps 2 killInt := by
  intro h
  obtain ⟨n, hn⟩ := ((pPowerTorsionMaps_iff 2 killInt).1 h).1 (1 : ℤ) rfl
  change (2 ^ n : ℕ) • (1 : ℤ) = 0 at hn
  rw [nsmul_eq_mul, mul_one] at hn
  exact pow_ne_zero n (by norm_num : (2 : ℤ) ≠ 0) (by exact_mod_cast hn)

/-- The rationals are uniquely `2`-divisible. -/
example : uniquelyDivisible 2 (AddCommGrpCat.of ℚ) := by
  refine ⟨fun a b h ↦ ?_, fun b ↦ ⟨b / 2, ?_⟩⟩
  · change (2 : ℕ) • (a : ℚ) = (2 : ℕ) • (b : ℚ) at h
    rw [nsmul_eq_mul, nsmul_eq_mul] at h
    exact mul_left_cancel₀ (by norm_num) h
  · change (2 : ℕ) • ((b : ℚ) / 2) = b
    rw [nsmul_eq_mul]
    ring

/-- The integers are not uniquely `2`-divisible. -/
example : ¬ uniquelyDivisible 2 Z := by
  intro h
  obtain ⟨a, ha⟩ := h.2 (1 : ℤ)
  have ha' : (2 : ℤ) * (a : ℤ) = 1 := by
    change (2 : ℕ) • (a : ℤ) = 1 at ha
    rwa [nsmul_eq_mul, Nat.cast_ofNat] at ha
  have key : (2 : ℤ) ∣ 1 := ⟨a, ha'.symm⟩
  norm_num at key

/-- On the nerve, the localization inverts the edge of multiplication by `2`. -/
example : IsIso (SSet.HomotopyCategory.homMk
    ((nerve.edgeMk double).map (nerveMap (localizationReflector 2)))) :=
  (isIso_homMk_map_nerveMap_localizationReflector_iff 2 (nerve.edgeMk double)).2
    (by rw [nerve.homEquiv_edgeMk]; exact double_mem)

/-- On the nerve, the localization does not invert the edge of `ℤ → 0`. -/
example : ¬ IsIso (SSet.HomotopyCategory.homMk
    ((nerve.edgeMk killInt).map (nerveMap (localizationReflector 2)))) := by
  intro h'
  have h := (isIso_homMk_map_nerveMap_localizationReflector_iff 2 (nerve.edgeMk killInt)).1 h'
  rw [nerve.homEquiv_edgeMk] at h
  obtain ⟨n, hn⟩ := ((pPowerTorsionMaps_iff 2 killInt).1 h).1 (1 : ℤ) rfl
  change (2 ^ n : ℕ) • (1 : ℤ) = 0 at hn
  rw [nsmul_eq_mul, mul_one] at hn
  exact pow_ne_zero n (by norm_num : (2 : ℤ) ≠ 0) (by exact_mod_cast hn)

/-- Multiplication by `2` on `ℤ` is not an isomorphism: `1` is not in its image. -/
private theorem not_isIso_double : ¬ IsIso double := by
  intro h
  obtain ⟨a, ha⟩ := ((ConcreteCategory.isIso_iff_bijective double).1 h).2 (1 : ℤ)
  have ha' : (2 : ℤ) * (a : ℤ) = 1 := by
    change (2 : ℕ) • (a : ℤ) = 1 at ha
    rwa [nsmul_eq_mul, Nat.cast_ofNat] at ha
  have key : (2 : ℤ) ∣ 1 := ⟨a, ha'.symm⟩
  norm_num at key

private abbrev pre2 :=
  (MonoidalClosed.pre (nerveMap (localizationReflector.{0} 2))).app (nerve AddCommGrpCat.{0})

/-- The essential image of precomposition with the localization, tested against
`K = N(Ab)`, excludes the identity of `N(Ab)`: it does not invert multiplication by `2`,
which lies in `S`. -/
example : ¬ (SSet.mapHomotopyCategory pre2).essImage
    (SSet.HomotopyCategory.mk
      (SSet.functionSpaceVertexEquiv _ _ (𝟙 (nerve AddCommGrpCat.{0})))) := by
  intro h
  have hinv := ((localizationReflector_universalProperty 2 (nerve AddCommGrpCat.{0})).2 _).1 h
    (nerve.edgeMk double) (by rw [nerve.homEquiv_edgeMk]; exact double_mem)
  have h2 := (isIso_homMk_nerve_iff (nerve.edgeMk double)).1 hinv
  rw [nerve.homEquiv_edgeMk] at h2
  exact not_isIso_double h2

/-- The essential image contains the nerve of `M ↦ M ⊗ ℤ[1/2]`, viewed as a functor
`N(Ab) → N(Ab)`: it inverts every morphism of `S`. -/
example : (SSet.mapHomotopyCategory pre2).essImage
    (SSet.HomotopyCategory.mk
      (SSet.functionSpaceVertexEquiv _ _ (nerveMap (tensorAway.{0} 2)))) := by
  refine ((localizationReflector_universalProperty 2 (nerve AddCommGrpCat.{0})).2 _).2 ?_
  intro x y e he
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  rw [nerve.homEquiv_edgeMk] at he
  rw [isIso_homMk_nerve_iff, nerve.homEquiv_edgeMk_map_nerveMap]
  exact (pPowerTorsionMaps_iff_isIso_map 2 f).1 he

end
