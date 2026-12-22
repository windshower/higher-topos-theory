module

public import HigherToposTheory.Chapter7.CoveringDimensionSpheres
public import HigherToposTheory.Chapter7.HomotopyDimensionParacompact
public import HigherToposTheory.Chapter7.LocalFillersHomotopyGroups
public import HigherToposTheory.Chapter7.RelativeSingularBasisSheaf
public import HigherToposTheory.Chapter7.SphereLocalExtension

import HigherToposTheory.Chapter7.SheafLimits
import Mathlib.Tactic.TFAE
import HigherToposTheory.Chapter7.StrictSheafGlobalSections
import all HigherToposTheory.Chapter7.LocalBoundaryFillers

/-!
# Homotopy dimension and extension of maps to spheres (HTT 7.2.3.7)

[HTT Corollary 7.2.3.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=758) (April 9, 2017,
printed pp. 740-741): for a paracompact space `X` and `n : ℕ` the following are equivalent:
(1) `X` has covering dimension at most `n`; (2) `Shv(X)` has homotopy dimension at most `n`;
(3) for every closed `A ⊆ X`, every `m ≥ n` and every continuous `f₀ : A → Sᵐ` there is a
continuous extension `X → Sᵐ` of `f₀`.

## How the statement is modelled

- *Paracompact* includes Hausdorff, as in the book: `T2Space X` and `ParacompactSpace X`.
- *Covering dimension at most `n`* is `HasCoveringDimLE X n`, for a natural number `n`.
- `Shv(X)` is `sheavesOfSpace (ULift X) spaces`, as in `hasHomotopyDimensionLE_sheavesOfSpace`;
  the universe lift does not change the open subsets of `X`. Homotopy dimension at most `n` is
  `HasHomotopyDimensionLE` at a final object, and condition (2) asks it at every final object.
- `Sᵐ` is the unit sphere of `EuclideanSpace ℝ (Fin (m + 1))`, and condition (3) for one `m` is
  `HasSphereExtensionProperty X m`.

## Main results

- `coveringDim_homotopyDim_sphereExtension_tfae`: HTT Corollary 7.2.3.7 as a `List.TFAE`.
- `exists_hasHomotopyDimensionLE_sheavesOfSpace_iff`: condition (2) at a single final object.
- `hasCoveringDimLE_iff_hasSphereExtensionProperty`: condition (3) for `m = n` alone suffices.
- `HasHomotopyDimensionLE.hasSphereExtensionProperty`: the implication (2) ⇒ (3).
- `exists_local_boundary_filler_relativeSingularSheaf_extensionSpace`: the sheaf of extensions of
  `f₀ : A → Sᵐ` has local boundary fillers in degrees `k ≤ m` over every open subset.
- `exists_local_boundary_filler_of_isBasis`: local boundary fillers over the members of a basis
  give local boundary fillers over every open subset.

## Proof of (2) ⇒ (3)

The proof follows the book. The extensions of `f₀` over the open Fσ subsets `V` of `X`, together
with their parametrized versions `V × |Δᵏ| → Sᵐ`, form the relative singular complexes of the
space `extensionOver A f₀ → X`. These satisfy descent on the basis of open Fσ subsets
(HTT 7.1.3.14) and so define an object `F` of `Shv(X)` (`relativeSingularSheaf`). Maps
`∂Δ[k] ⟶ F(V)` with `k ≤ m` extend to `Δ[k]` near each point when `V` is a basis member
(`exists_local_boundary_filler_extensionSpace`), hence over every open subset. This makes
`F ⟶ t` `n`-connective (`isNConnective_of_local_boundary_fillers`). By (2) there is a morphism
`t ⟶ F`, that is, a global section of `F`, which is a continuous extension of `f₀`.
(1) ⇒ (2) is HTT Theorem 7.2.3.6 and (3) ⇒ (1) is `HasSphereExtensionProperty.hasCoveringDimLE`.
-/

public section

open CategoryTheory Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### From a basis to all open subsets -/

section Basis

variable {X : Type (u + 1)} [TopologicalSpace X]

/-- **Local fillers from a basis.** Let `B` be a basis of `X` and `F` a sheaf of spaces on `X`.
If maps `∂Δ[k] ⟶ F(V)` extend to `Δ[k]` near each point of `V` whenever `V ∈ B`, then they do so
for every open subset `V`. -/
theorem exists_local_boundary_filler_of_isBasis
    {F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} {B : Set (Opens X)}
    (hB : Opens.IsBasis B) {k : ℕ}
    (hfill : ∀ V ∈ B, ∀ (g : (∂Δ[k] : SSet.{u}) ⟶ sheafSections F V) (x : X), x ∈ V →
      ∃ (W : Opens X) (hWV : W ≤ V), x ∈ W ∧ ∃ h : (Δ[k] : SSet.{u}) ⟶ sheafSections F W,
        (SSet.boundary k).ι ≫ h = g ≫ sheafSectionsRestriction F hWV)
    (V : Opens X) (g : (∂Δ[k] : SSet.{u}) ⟶ sheafSections F V) (x : X) (hx : x ∈ V) :
    ∃ (W : Opens X) (hWV : W ≤ V), x ∈ W ∧ ∃ h : (Δ[k] : SSet.{u}) ⟶ sheafSections F W,
      (SSet.boundary k).ι ≫ h = g ≫ sheafSectionsRestriction F hWV := by
  obtain ⟨V', hV'B, hxV', hV'V⟩ := Opens.isBasis_iff_nbhd.1 hB hx
  obtain ⟨W, hWV', hxW, h, hh⟩ := hfill V' hV'B (g ≫ sheafSectionsRestriction F hV'V) x hxV'
  refine ⟨W, hWV'.trans hV'V, hxW, ?_⟩
  cases k with
  | zero => exact ⟨h, SSet.boundary.hom_ext₀⟩
  | succ j =>
    have : (sheafSections F W).KanComplex := (spaces.vertexEquiv (sheafValue F W)).property
    obtain ⟨y, hy⟩ := (exists_simplex_extension_iff_simplicialMapClass_eq_const _).1 ⟨h, hh⟩
    refine (exists_simplex_extension_iff_simplicialMapClass_eq_const _).2 ⟨y, ?_⟩
    rw [← simplicialMapClasses_map_class,
      ← simplicialMapClasses_map_sheafSectionsRestriction_comp j hWV' hV'V,
      simplicialMapClasses_map_class, simplicialMapClasses_map_class]
    exact hy

end Basis

/-! ### (2) ⇒ (3) -/

section Extension

variable {X : Type u} [TopologicalSpace X]

/-- **Local fillers for the sheaf of extensions.** Let `A ⊆ X` be closed in a paracompact
Hausdorff space and `f₀ : A → Sᵐ`. On every open subset `V` of the universe lift of `X`, maps
`∂Δ[k] ⟶ F(V)` with `k ≤ m` into the sections of the sheaf `F` of extensions of `f₀` extend to
`Δ[k]` near each point of `V`. -/
theorem exists_local_boundary_filler_relativeSingularSheaf_extensionSpace [T2Space X]
    [ParacompactSpace X] {A : Set X} (hA : IsClosed A) {k m : ℕ} (hkm : k ≤ m)
    (f₀ : C(A, Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1))
    (V : Opens (ULift.{u + 1} X))
    (g : (∂Δ[k] : SSet.{u}) ⟶ sheafSections (relativeSingularSheaf
      (extensionOver (X := TopCat.of X) A f₀)) V)
    (x : ULift.{u + 1} X) (hx : x ∈ V) :
    ∃ (W : Opens (ULift.{u + 1} X)) (hWV : W ≤ V), x ∈ W ∧
      ∃ h : (Δ[k] : SSet.{u}) ⟶ sheafSections (relativeSingularSheaf
        (extensionOver (X := TopCat.of X) A f₀)) W,
        (SSet.boundary k).ι ≫ h = g ≫ sheafSectionsRestriction _ hWV := by
  let p := extensionOver (X := TopCat.of X) A f₀
  refine exists_local_boundary_filler_of_isBasis
    (isBasis_liftedParacompactOpens (TopCat.of X)) (fun V hV g x hx ↦ ?_) V g x hx
  let e := Homeomorph.ulift.{u + 1, u} (X := X)
  obtain ⟨W₀, hW₀V, hxW₀, τ, hτ⟩ := SphereLocalExtension.exists_local_boundary_filler_extensionSpace
    hA hkm f₀ (g ≫ eqToHom (sheafSections_relativeSingularSheaf p hV)) (x := x.down) hx
  obtain ⟨W, hWB, hxW, hWW₀⟩ := Opens.isBasis_iff_nbhd.1
    (isBasis_liftedParacompactOpens (TopCat.of X)) (show x ∈ e.opensCongr.symm W₀ from hxW₀)
  have hW : e.opensCongr W ≤ W₀ := by
    have h := e.opensCongr.monotone hWW₀
    rwa [OrderIso.apply_symm_apply] at h
  have hWV : W ≤ V := fun y hy ↦ hW₀V (hW hy)
  refine ⟨W, hWV, hxW, τ ≫ relativeSingularRestrict p (homOfLE hW) ≫
    eqToHom (sheafSections_relativeSingularSheaf p hWB).symm, ?_⟩
  rw [sheafSectionsRestriction_relativeSingularSheaf p hV hWB hWV, ← Category.assoc, hτ]
  simp only [Category.assoc]
  congr 2

/-- **HTT Corollary 7.2.3.7, (2) ⇒ (3).** Let `X` be a paracompact Hausdorff space such that
`Shv(X)` has homotopy dimension at most `n` at a final object `t`. Then for every `m ≥ n`, every
continuous map from a closed subset of `X` to `Sᵐ` extends continuously to `X`.

The extensions of `f₀ : A → Sᵐ` over the open Fσ subsets of `X` form a sheaf `F`. Maps from
`∂Δ[k]` to its sections extend locally for `k ≤ m`, so the morphism `F ⟶ t` is `n`-connective. A
morphism `t ⟶ F` is a global section of `F`, that is, an extension of `f₀`. -/
theorem HasHomotopyDimensionLE.hasSphereExtensionProperty [T2Space X] [ParacompactSpace X]
    {n : ℕ} {t : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (ht : IsFinal _ t)
    (h : HasHomotopyDimensionLE (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t n)
    {m : ℕ} (hnm : n ≤ m) : HasSphereExtensionProperty X m := by
  intro A hA f₀ hf₀
  let p := extensionOver (X := TopCat.of X) A ⟨f₀, hf₀⟩
  let F := relativeSingularSheaf p
  obtain ⟨e₁, h₁, h₀⟩ := ht.exists_hom F
  let e := Edge.mk e₁ h₁ h₀
  have hconn : IsNConnective ((n : WithTop ℕ) : WithBot (WithTop ℕ)) e := by
    refine isNConnective_of_local_boundary_fillers ht e fun k hk V g x hx ↦ ?_
    have hkn : k ≤ n := by exact_mod_cast hk
    exact exists_local_boundary_filler_relativeSingularSheaf_extensionSpace hA (hkn.trans hnm)
      ⟨f₀, hf₀⟩ V g x hx
  obtain ⟨s⟩ := h F e hconn
  obtain ⟨σ, hσ⟩ := (nonempty_sheafSections_top_iff p).1
    ((nonempty_edge_iff_nonempty_sheafSections_top ht F).1 ⟨s⟩)
  refine ⟨fun x ↦ (σ x).1.2, continuous_snd.comp (continuous_subtype_val.comp σ.continuous),
    fun a ↦ ?_⟩
  have h₁ : (σ a).1.1 = a := hσ a
  exact ((σ a).2 (by rw [h₁]; exact a.2)).trans (congrArg f₀ (Subtype.ext h₁))

end Extension

/-! ### The corollary -/

section Corollary

variable {X : Type u} [TopologicalSpace X]

/-- **HTT Corollary 7.2.3.7.** For a paracompact Hausdorff space `X` and `n : ℕ` the following are
equivalent:
1. `X` has covering dimension at most `n`;
2. `Shv(X)` has homotopy dimension at most `n` (at every final object);
3. for every `m ≥ n`, every continuous map from a closed subset of `X` to `Sᵐ` extends
   continuously to `X`.

`Shv(X)` has a final object (`hasHomotopyDimensionLE_sheavesOfSpace`), so condition 2 can equally
be asked at one final object (`exists_hasHomotopyDimensionLE_sheavesOfSpace_iff`). -/
theorem coveringDim_homotopyDim_sphereExtension_tfae [T2Space X] [ParacompactSpace X] (n : ℕ) :
    List.TFAE [
      HasCoveringDimLE X n,
      ∀ t, IsFinal (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t →
        HasHomotopyDimensionLE (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t n,
      ∀ m : ℕ, n ≤ m → HasSphereExtensionProperty X m] := by
  tfae_have 1 → 2 := fun h ↦ (hasHomotopyDimensionLE_sheavesOfSpace (hX := h)).2
  tfae_have 2 → 3 := fun h m hnm ↦ by
    obtain ⟨t, ht⟩ := exists_isFinal_sheavesOfSpace
      (C := spaces.{u}) (X := ULift.{u + 1} X) ⟨_, isFinal_onePointSpace⟩
    exact (h t ht).hasSphereExtensionProperty ht hnm
  tfae_have 3 → 1 := fun h ↦ (h n le_rfl).hasCoveringDimLE
  tfae_finish

/-- Condition 2 of HTT Corollary 7.2.3.7 at a single final object: for a paracompact Hausdorff
space `X`, some final object `t` of `Shv(X)` has `HasHomotopyDimensionLE t n` exactly when `X` has
covering dimension at most `n`. -/
theorem exists_hasHomotopyDimensionLE_sheavesOfSpace_iff [T2Space X] [ParacompactSpace X]
    (n : ℕ) :
    (∃ t, IsFinal (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t ∧
      HasHomotopyDimensionLE (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t n) ↔
      HasCoveringDimLE X n := by
  refine ⟨fun ⟨t, ht, h⟩ ↦ (h.hasSphereExtensionProperty ht le_rfl).hasCoveringDimLE,
    fun h ↦ ?_⟩
  obtain ⟨⟨t, ht⟩, h'⟩ := hasHomotopyDimensionLE_sheavesOfSpace (hX := h)
  exact ⟨t, ht, h' t ht⟩

/-- For a paracompact Hausdorff space, covering dimension at most `n` is equivalent to the
extension property for the single sphere `Sⁿ`, the case `m = n` of condition 3 of HTT
Corollary 7.2.3.7. -/
theorem hasCoveringDimLE_iff_hasSphereExtensionProperty [T2Space X] [ParacompactSpace X]
    (n : ℕ) : HasCoveringDimLE X n ↔ HasSphereExtensionProperty X n :=
  ⟨fun h ↦ by
    have e := (coveringDim_homotopyDim_sphereExtension_tfae (X := X) n).out 1 3
    exact e.1 h n le_rfl, HasSphereExtensionProperty.hasCoveringDimLE⟩

end Corollary

end

end HigherToposTheory
