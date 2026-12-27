import FiniteStage
import HigherToposTheory.Chapter7.AcyclicFiberHomology
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HomologyFunctorAccessible
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.SigmaConst

/-!
# Feasibility Probe: Localized Homology Acyclicity of Higher Eilenberg–MacLane Spaces `K(A, m)`

Building directly on `FiniteStage` (`EMFiberFeasibility`) and the packaged `#4778` acyclic-fiber
theorem (`HigherToposTheory.quasiIso_chainComplexMap_of_kanFibration_acyclicFibers`), this probe
proves localized homology acyclicity for the literal higher cocycle Eilenberg–MacLane complexes
`SimplicialEilenbergMacLane.cocycles A m` (`m ≥ 1`, and in particular `m ≥ 2`).

## Main verified results

1. **Simplicial contraction of `SimplicialEilenbergMacLane.cochains A m`**:
   - `cochainsContraction` / `cochainsContractionHomotopy`: explicit simplicial contraction
     `cochains A m ⊗ Δ[1] ⟶ cochains A m` sending `(c, t)` to the cochain agreeing with `c` on
     simplices lying in `t⁻¹(0)` and vanishing elsewhere.
   - `cochainsChainComplexHomotopyEquiv` / `quasiIso_chainComplexMap_cochains`: for any
     `AddCommGroup A`, any `m : ℕ`, and any coefficient `R` in a preadditive category with
     coproducts and homology, every terminal map `cochains A m ⟶ Δ[0]` induces a chain homotopy
     equivalence (hence `QuasiIso`).

2. **Inductive `K(A, m) → K(A, m + 1)` acyclicity via `#4778`**:
   - `quasiIso_chainComplexMap_coboundaryToCocycles_of_prev` and
     `quasiIso_chainComplexMap_cocycles_succ_of_prev`: using the Book's Kan fibration
     `coboundaryToCocycles A m : cochains A m ⟶ cocycles A (m + 1)`, the strict pullback
     `isPullback_cocycles m` over the unique vertex of `cocycles A (m + 1)`, the packaged
     `#4778` theorem `quasiIso_chainComplexMap_of_kanFibration_acyclicFibers`, and the
     contractibility of `cochains A m`, acyclicity propagates from `cocycles A m` to
     `cocycles A (m + 1)`.
   - `quasiIso_chainComplexMap_cocycles_finite_module`: for every `m : ℕ` (degree `m + 1 ≥ 1`),
     every finite abelian group `A : Type u`, and every `M : ModuleCat.{u} S` over a commutative
     ring `S` with `IsUnit (Fintype.card A : S)`, `cocycles A (m + 1) ⟶ Δ[0]` induces a `QuasiIso`
     (including `H₀`).
   - `quasiIso_chainComplexMap_cocycles_isPGroup` and `quasiIso_chainComplexMap_cocycles_zmod`:
     specializations to `ℤ[1/p]` (`EMFiberFeasibility.intAwayModule p`) for all finite abelian
     `p`-groups and all `ZMod p` (`[NeZero p]`), with explicit `H₀` isomorphism and positive-degree
     vanishing.

3. **Concrete `m = 2 / p = 2` non-vacuity witness & nontrivial consumers**:
   - `not_isZero_homology_two_cocycles_ZMod2_int` and
     `not_quasiIso_chainComplexMap_cocycles_ZMod2_two_int`: over `ℤ`,
     `H₂(K(ℤ/2, 2); ℤ) ≠ 0`, so `K(ℤ/2, 2)` is genuinely not integrally acyclic.
   - `quasiIso_chainComplexMap_cocycles_ZMod2_two_intAway2` and
     `isZero_homology_succ_cocycles_ZMod2_two_intAway2`: over `ℤ[1/2]`, `K(ℤ/2, 2)` is acyclic
     in all degrees (including `H₀` and `H₂ = 0`).
   - Nontrivial consumers:
     - Non-product Kan fibration `coboundaryToCocycles (ZMod 2) 2 : cochains (ZMod 2) 2 ⟶ K(ℤ/2, 3)`
       with fiber `K(ℤ/2, 2)` (`quasiIso_chainComplexMap_coboundaryToCocycles_ZMod2_two` and
       `quasiIso_chainComplexMap_cocycles_ZMod2_three_intAway2`).
     - Kan fibration `fst (∂Δ[2]) (cocycles (ZMod 2) 2) : ∂Δ[2] ⊗ K(ℤ/2, 2) ⟶ ∂Δ[2]` over the
       simplicial circle (`quasiIso_chainComplexMap_fst_circle_K_ZMod2_two`).

4. **Filtered-colimit extension to arbitrary elementwise `p`-primary torsion abelian groups**:
   - `cocyclesMap`, `isColimit_cocyclesSubgroupCocone`, and `quasiIso_chainComplexMap_cocycles_pPrimary`:
     for every prime `p`, every abelian group `A : Type 0` with `∀ a : A, ∃ k : ℕ, p ^ k • a = 0`,
     and every `m : ℕ` (degree `m + 1 ≥ 1`), `cocycles A (m + 1) ⟶ Δ[0]` induces a `QuasiIso`
     with `ℤ[1/p]` coefficients (including `H₀`), obtained by writing `cocycles A (m + 1)` as a
     filtered colimit over finite subgroups of `A` and applying `AB5` exactness of
     `SSet.homologyFunctor`.
   - Concrete infinite unbounded-exponent witness:
     `quasiIso_chainComplexMap_cocycles_unboundedTwoGroup_two_intAway2` for
     `UnboundedTwoGroup ≅ ⨁_{k ≥ 1} ℤ / 2^k` in degree `m = 2`.
-/

open CategoryTheory Limits Opposite SSet MonoidalCategory
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory HigherToposTheory.SimplicialEilenbergMacLane
open EMFiberFeasibility
open scoped Simplicial SSet.modelCategoryQuillen

universe u v

namespace HigherEMFibers

/-! ## Section 1: Explicit simplicial contraction and acyclicity of `cochains A m` -/

section CochainsContraction

variable (A : Type u) [AddCommGroup A] (m : ℕ)

/-- The zero `0`-simplex of `cochains A m`. -/
def zeroCochain : (cochains A m) _⦋0⦌ :=
  ⟨0, fun _ _ => rfl⟩

/-- Explicit simplicial contraction `cochains A m ⊗ Δ[1] ⟶ cochains A m`:
on a pair `(c, t)` over `Δ[n]`, restrict `c` to those `m`-simplices `α : ⦋m⦌ ⟶ ⦋n⦌`
whose vertices all map to `0` under `t : ⦋n⦌ ⟶ ⦋1⦌`, and set `0` elsewhere. -/
noncomputable def cochainsContraction :
    cochains A m ⊗ (Δ[1] : SSet.{u}) ⟶ cochains A m where
  app Δ := TypeCat.ofHom fun p =>
    ⟨fun α => by
      classical
      exact if ∀ k : Fin (m + 1), stdSimplex.asOrderHom p.2 (α.toOrderHom k) = 0 then
        p.1.1 α else 0,
     fun α hα => by
      classical
      dsimp only
      split_ifs
      · exact p.1.2 α hα
      · rfl⟩
  naturality Δ Γ θ := by
    apply ConcreteCategory.hom_ext
    intro p
    apply Subtype.ext
    funext α
    rfl

lemma ι₀_comp_cochainsContraction :
    SSet.ι₀ ≫ cochainsContraction A m = 𝟙 (cochains A m) := by
  ext Δ c
  apply Subtype.ext
  funext α
  obtain ⟨⟨n⟩⟩ := Δ
  have hall : ∀ k : Fin (m + 1),
      stdSimplex.asOrderHom ((SSet.ι₀ (X := cochains A m)).app (op ⦋n⦌) c).2 (α.toOrderHom k) = 0 :=
    fun k => SSet.ι₀_app_snd_apply c (α.toOrderHom k)
  change (if ∀ k : Fin (m + 1),
      stdSimplex.asOrderHom ((SSet.ι₀ (X := cochains A m)).app (op ⦋n⦌) c).2 (α.toOrderHom k) = 0
      then ((SSet.ι₀ (X := cochains A m)).app (op ⦋n⦌) c).1.1 α else 0) = c.1 α
  split_ifs
  rfl

lemma ι₁_comp_cochainsContraction :
    SSet.ι₁ ≫ cochainsContraction A m =
      stdSimplex.isTerminalObj₀.from (cochains A m) ≫
        SSet.const (X := (Δ[0] : SSet.{u})) (zeroCochain A m) := by
  ext Δ c
  apply Subtype.ext
  funext α
  obtain ⟨⟨n⟩⟩ := Δ
  have hnot : ¬ ∀ k : Fin (m + 1),
      stdSimplex.asOrderHom ((SSet.ι₁ (X := cochains A m)).app (op ⦋n⦌) c).2 (α.toOrderHom k) = 0 := by
    intro h
    have h0 := h (0 : Fin (m + 1))
    have h1 : stdSimplex.asOrderHom ((SSet.ι₁ (X := cochains A m)).app (op ⦋n⦌) c).2
        (α.toOrderHom 0) = 1 := SSet.ι₁_app_snd_apply c (α.toOrderHom 0)
    rw [h1] at h0
    exact (by decide : (1 : Fin 2) ≠ 0) h0
  change (if ∀ k : Fin (m + 1),
      stdSimplex.asOrderHom ((SSet.ι₁ (X := cochains A m)).app (op ⦋n⦌) c).2 (α.toOrderHom k) = 0
      then ((SSet.ι₁ (X := cochains A m)).app (op ⦋n⦌) c).1.1 α else 0) = 0
  split_ifs
  rfl

/-- Simplicial homotopy contracting `cochains A m` to its zero vertex. -/
noncomputable def cochainsContractionHomotopy :
    SSet.Homotopy (𝟙 (cochains A m))
      (stdSimplex.isTerminalObj₀.from (cochains A m) ≫
        SSet.const (X := (Δ[0] : SSet.{u})) (zeroCochain A m)) where
  h := cochainsContraction A m
  h₀ := ι₀_comp_cochainsContraction A m
  h₁ := ι₁_comp_cochainsContraction A m
  rel := by
    ext Δ ⟨⟨x, hx⟩, _⟩
    exact hx.elim

/-- Chain homotopy equivalence `(cochains A m).chainComplex R ≃ Δ[0].chainComplex R`. -/
noncomputable def cochainsChainComplexHomotopyEquiv
    {C : Type*} [Category.{v} C] [Preadditive C] [HasCoproducts.{u} C] (R : C) :
    HomotopyEquiv ((cochains A m).chainComplex R) ((Δ[0] : SSet.{u}).chainComplex R) where
  hom := SSet.chainComplexMap (stdSimplex.isTerminalObj₀.from (cochains A m)) R
  inv := SSet.chainComplexMap (SSet.const (X := (Δ[0] : SSet.{u})) (zeroCochain A m)) R
  homotopyHomInvId := by
    let f := stdSimplex.isTerminalObj₀.from (cochains A m)
    let s := SSet.const (X := (Δ[0] : SSet.{u})) (zeroCochain A m)
    have hL : SSet.chainComplexMap f R ≫ SSet.chainComplexMap s R =
        SSet.chainComplexMap (f ≫ s) R :=
      (((SSet.chainComplexFunctor C).obj R).map_comp f s).symm
    have hR : SSet.chainComplexMap (𝟙 (cochains A m)) R = 𝟙 ((cochains A m).chainComplex R) :=
      ((SSet.chainComplexFunctor C).obj R).map_id _
    exact (Homotopy.ofEq hL).trans
      (((cochainsContractionHomotopy A m).chainComplexMap R).symm.trans (Homotopy.ofEq hR))
  homotopyInvHomId := by
    refine Homotopy.ofEq ?_
    change (((SSet.chainComplexFunctor C).obj R).map _) ≫
      (((SSet.chainComplexFunctor C).obj R).map _) = _
    rw [← CategoryTheory.Functor.map_comp,
      stdSimplex.isTerminalObj₀.hom_ext
        (SSet.const (X := (Δ[0] : SSet.{u})) (zeroCochain A m) ≫
          stdSimplex.isTerminalObj₀.from (cochains A m)) (𝟙 (Δ[0] : SSet.{u})),
      CategoryTheory.Functor.map_id]

/-- `cochains A m` is `R`-acyclic for every abelian group `A`, every `m : ℕ`, and every `R : C`. -/
theorem quasiIso_chainComplexMap_cochains
    {C : Type*} [Category.{v} C] [Preadditive C] [HasCoproducts.{u} C] [CategoryWithHomology C]
    (R : C) (f : cochains A m ⟶ (Δ[0] : SSet.{u})) :
    QuasiIso (SSet.chainComplexMap f R) := by
  have hf : f = stdSimplex.isTerminalObj₀.from (cochains A m) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hf]
  exact (cochainsChainComplexHomotopyEquiv A m R).quasiIso_hom

end CochainsContraction

/-! ## Section 2: Inductive acyclicity of `cocycles A m` (`K(A, m)`) via `#4778` -/

section HigherInduction

/-- If `K(A, m) = cocycles A m` is `M`-acyclic, then every strict vertex fiber of the Book's
path-loop Kan fibration `coboundaryToCocycles A m : cochains A m ⟶ K(A, m + 1)` is `M`-acyclic,
so `#4778` (`quasiIso_chainComplexMap_of_kanFibration_acyclicFibers`) yields that
`coboundaryToCocycles A m` induces a `QuasiIso` on `SSet.chainComplexMap _ M`. -/
theorem quasiIso_chainComplexMap_coboundaryToCocycles_of_prev
    {S : Type u} [Ring S] (M : ModuleCat.{u} S)
    (A : Type u) [AddCommGroup A] (m : ℕ)
    (hm : QuasiIso (SSet.chainComplexMap
      (stdSimplex.isTerminalObj₀.from (cocycles A m : SSet.{u})) M)) :
    QuasiIso (SSet.chainComplexMap (coboundaryToCocycles A m) M) := by
  refine quasiIso_chainComplexMap_of_kanFibration_acyclicFibers M (coboundaryToCocycles A m) ?_
  intro b
  have hb : b = SSet.const (zeroVertex A (m + 1)) := by
    have : Subsingleton ((cocycles A (m + 1) : SSet.{u}) _⦋0⦌) :=
      subsingleton_cocycles_obj (A := A) (by omega)
    exact SSet.yonedaEquiv.injective (Subsingleton.elim _ _)
  subst hb
  let e : (cocycles A m : SSet.{u}) ≅
      pullback (coboundaryToCocycles A m) (SSet.const (zeroVertex A (m + 1))) :=
    (isPullback_cocycles (A := A) m).isoPullback
  have hfac : e.hom ≫ pullback.snd (coboundaryToCocycles A m) (SSet.const (zeroVertex A (m + 1))) =
      stdSimplex.isTerminalObj₀.from (cocycles A m : SSet.{u}) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have : IsIso (SSet.chainComplexMap e.hom M) :=
    inferInstanceAs (IsIso (((SSet.chainComplexFunctor _).obj M).map e.hom))
  have : QuasiIso (SSet.chainComplexMap e.hom M) := inferInstance
  have : QuasiIso (SSet.chainComplexMap e.hom M ≫
      SSet.chainComplexMap
        (pullback.snd (coboundaryToCocycles A m) (SSet.const (zeroVertex A (m + 1)))) M) := by
    change QuasiIso ((((SSet.chainComplexFunctor _).obj M).map e.hom) ≫
      (((SSet.chainComplexFunctor _).obj M).map _))
    rw [← CategoryTheory.Functor.map_comp, hfac]
    exact hm
  exact quasiIso_of_comp_left (SSet.chainComplexMap e.hom M)
    (SSet.chainComplexMap
      (pullback.snd (coboundaryToCocycles A m) (SSet.const (zeroVertex A (m + 1)))) M)

/-- **Inductive Eilenberg–MacLane step (`K(A, m) → K(A, m + 1)`):**
if `cocycles A m ⟶ Δ[0]` induces a `QuasiIso` with coefficients in `M : ModuleCat.{u} S`,
then every augmentation `cocycles A (m + 1) ⟶ Δ[0]` induces a `QuasiIso` (including `H₀`). -/
theorem quasiIso_chainComplexMap_cocycles_succ_of_prev
    {S : Type u} [Ring S] (M : ModuleCat.{u} S)
    (A : Type u) [AddCommGroup A] (m : ℕ)
    (hm : QuasiIso (SSet.chainComplexMap
      (stdSimplex.isTerminalObj₀.from (cocycles A m : SSet.{u})) M))
    (f : (cocycles A (m + 1) : SSet.{u}) ⟶ (Δ[0] : SSet.{u})) :
    QuasiIso (SSet.chainComplexMap f M) := by
  have hcob : QuasiIso (SSet.chainComplexMap (coboundaryToCocycles A m) M) :=
    quasiIso_chainComplexMap_coboundaryToCocycles_of_prev M A m hm
  have hcomp : QuasiIso (SSet.chainComplexMap (coboundaryToCocycles A m) M ≫
      SSet.chainComplexMap f M) := by
    change QuasiIso ((((SSet.chainComplexFunctor _).obj M).map (coboundaryToCocycles A m)) ≫
      (((SSet.chainComplexFunctor _).obj M).map f))
    rw [← CategoryTheory.Functor.map_comp]
    exact quasiIso_chainComplexMap_cochains A m M (coboundaryToCocycles A m ≫ f)
  exact quasiIso_of_comp_left (SSet.chainComplexMap (coboundaryToCocycles A m) M)
    (SSet.chainComplexMap f M)

/-- Base `m = 1` for general finite abelian groups and commutative ring coefficients with `|A|`
invertible (transported from `FiniteStage` via `nerveSingleObjIsoCocyclesOne`). -/
theorem quasiIso_chainComplexMap_cocycles_one_finite_module
    {S : Type u} [CommRing S] (M : ModuleCat.{u} S)
    (A : Type u) [AddCommGroup A] [Fintype A]
    (hunit : IsUnit (Fintype.card A : S))
    (f : (cocycles A 1 : SSet.{u}) ⟶ (Δ[0] : SSet.{u})) :
    QuasiIso (SSet.chainComplexMap f M) := by
  let e := nerveSingleObjIsoCocyclesOne A
  have hunitMul : IsUnit (Fintype.card (Multiplicative A) : S) := by
    simpa only [Fintype.card_multiplicative] using hunit
  have : IsIso (SSet.chainComplexMap e.hom M) :=
    inferInstanceAs (IsIso (((SSet.chainComplexFunctor _).obj M).map e.hom))
  have : QuasiIso (SSet.chainComplexMap e.hom M) := inferInstance
  have : QuasiIso (SSet.chainComplexMap (e.hom ≫ f) M) :=
    quasiIso_chainComplexMap_nerve_singleObj_module M (Multiplicative A) hunitMul (e.hom ≫ f)
  have : QuasiIso (SSet.chainComplexMap e.hom M ≫ SSet.chainComplexMap f M) := by
    change QuasiIso ((((SSet.chainComplexFunctor _).obj M).map e.hom) ≫
      (((SSet.chainComplexFunctor _).obj M).map f))
    rw [← CategoryTheory.Functor.map_comp]
    infer_instance
  exact quasiIso_of_comp_left (SSet.chainComplexMap e.hom M) (SSet.chainComplexMap f M)

/-- **All-degrees finite-group Eilenberg–MacLane acyclicity (`K(A, m + 1)`, all `m : ℕ`):**
for any finite abelian group `A : Type u` and any module `M : ModuleCat.{u} S` over a commutative
ring `S` in which `(Fintype.card A : S)` is a unit, every augmentation
`f : cocycles A (m + 1) ⟶ Δ[0]` induces a `QuasiIso` on `SSet.chainComplexMap f M`
(including `H₀`). -/
theorem quasiIso_chainComplexMap_cocycles_finite_module
    {S : Type u} [CommRing S] (M : ModuleCat.{u} S)
    (A : Type u) [AddCommGroup A] [Fintype A]
    (hunit : IsUnit (Fintype.card A : S)) :
    ∀ (m : ℕ) (f : (cocycles A (m + 1) : SSet.{u}) ⟶ (Δ[0] : SSet.{u})),
      QuasiIso (SSet.chainComplexMap f M) := by
  intro m
  induction m with
  | zero =>
    exact quasiIso_chainComplexMap_cocycles_one_finite_module M A hunit
  | succ m ih =>
    intro f
    exact quasiIso_chainComplexMap_cocycles_succ_of_prev M A (m + 1)
      (ih (stdSimplex.isTerminalObj₀.from (cocycles A (m + 1) : SSet.{u}))) f

/-- All-degrees `ℤ[1/p]`-acyclicity of `K(A, m + 1)` (`m : ℕ`) for any finite abelian `p`-group `A`. -/
theorem quasiIso_chainComplexMap_cocycles_isPGroup
    {p : ℕ} [Fact p.Prime] {A : Type} [AddCommGroup A] [Fintype A]
    (hA : IsPGroup p (Multiplicative A)) (m : ℕ)
    (f : (cocycles A (m + 1) : SSet.{0}) ⟶ (Δ[0] : SSet.{0})) :
    QuasiIso (SSet.chainComplexMap f (intAwayModule p)) := by
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card).1 hA
  have hcard : Fintype.card A = p ^ k := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_multiplicative] using hk
  have hunit : IsUnit (Fintype.card A : IntAway p) := by
    rw [hcard, Nat.cast_pow]
    exact (isUnit_natCast_intAway p).pow k
  exact quasiIso_chainComplexMap_cocycles_finite_module (intAwayModule p) A hunit m f

/-- All-degrees `ℤ[1/p]`-acyclicity of `K(ℤ/p, m + 1)` (`m : ℕ`) for every `p ≠ 0`. -/
theorem quasiIso_chainComplexMap_cocycles_zmod
    (p : ℕ) [NeZero p] (m : ℕ)
    (f : (cocycles (ZMod p) (m + 1) : SSet.{0}) ⟶ (Δ[0] : SSet.{0})) :
    QuasiIso (SSet.chainComplexMap f (intAwayModule p)) := by
  have hunit : IsUnit (Fintype.card (ZMod p) : IntAway p) := by
    rw [ZMod.card]
    exact isUnit_natCast_intAway p
  exact quasiIso_chainComplexMap_cocycles_finite_module (intAwayModule p) (ZMod p) hunit m f

/-- Explicit `H₀` isomorphism for `K(A, m + 1)` with `ℤ[1/p]` coefficients (finite abelian `p`-group). -/
theorem isIso_homologyMap_zero_cocycles_isPGroup
    {p : ℕ} [Fact p.Prime] {A : Type} [AddCommGroup A] [Fintype A]
    (hA : IsPGroup p (Multiplicative A)) (m : ℕ)
    (f : (cocycles A (m + 1) : SSet.{0}) ⟶ (Δ[0] : SSet.{0})) :
    IsIso (SSet.homologyMap f (intAwayModule p) 0) := by
  have := quasiIso_chainComplexMap_cocycles_isPGroup hA m f
  exact inferInstance

/-- Explicit positive-degree homology vanishing `H_{n+1}(K(A, m + 1); ℤ[1/p]) = 0`. -/
theorem isZero_homology_succ_cocycles_isPGroup
    {p : ℕ} [Fact p.Prime] {A : Type} [AddCommGroup A] [Fintype A]
    (hA : IsPGroup p (Multiplicative A)) (m n : ℕ) :
    IsZero ((cocycles A (m + 1) : SSet.{0}).homology (intAwayModule p) (n + 1)) := by
  have hdim : (Δ[0] : SSet.{0}).HasDimensionLT 1 := by
    change SSet.HasDimensionLT (Δ[0] : SSet.{0}) (0 + 1)
    infer_instance
  have hzero : IsZero ((Δ[0] : SSet.{0}).homology (intAwayModule p) (n + 1)) :=
    SSet.isZero_homology_of_hasDimensionLT (X := (Δ[0] : SSet.{0}))
      (R := intAwayModule p) (n + 1) 1 (by omega)
  let f := stdSimplex.isTerminalObj₀.from (cocycles A (m + 1) : SSet.{0})
  have hqi : QuasiIso (SSet.chainComplexMap f (intAwayModule p)) :=
    quasiIso_chainComplexMap_cocycles_isPGroup hA m f
  have : IsIso (SSet.homologyMap f (intAwayModule p) (n + 1)) :=
    (quasiIso_iff _).1 hqi (n + 1) |> (quasiIsoAt_iff_isIso_homologyMap _ (n + 1)).1
  exact hzero.of_iso (asIso (SSet.homologyMap f (intAwayModule p) (n + 1)))

end HigherInduction

/-! ## Section 3: Concrete `m = 2 / p = 2` non-vacuity witness and nontrivial consumers -/

section ConcreteM2P2

private abbrev KZ2_2 : SSet.{0} := (cocycles (ZMod 2) 2 : SSet.{0})
private abbrev intMod : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

/-- Concrete `m = 2, p = 2`: `K(ℤ/2, 2)` is `ℤ[1/2]`-acyclic (all degrees, including `H₀`). -/
theorem quasiIso_chainComplexMap_cocycles_ZMod2_two_intAway2 :
    QuasiIso (SSet.chainComplexMap (stdSimplex.isTerminalObj₀.from KZ2_2) (intAwayModule 2)) :=
  quasiIso_chainComplexMap_cocycles_zmod 2 1 _

/-- Concrete `m = 2, p = 2`: explicit `H₀` isomorphism for `K(ℤ/2, 2)`. -/
theorem isIso_homologyMap_zero_cocycles_ZMod2_two_intAway2 :
    IsIso (SSet.homologyMap (stdSimplex.isTerminalObj₀.from KZ2_2) (intAwayModule 2) 0) := by
  have := quasiIso_chainComplexMap_cocycles_ZMod2_two_intAway2
  exact inferInstance

/-- Concrete `m = 2, p = 2`: explicit vanishing `H_{n+1}(K(ℤ/2, 2); ℤ[1/2]) = 0` for all `n`. -/
theorem isZero_homology_succ_cocycles_ZMod2_two_intAway2 (n : ℕ) :
    IsZero (KZ2_2.homology (intAwayModule 2) (n + 1)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hA : IsPGroup 2 (Multiplicative (ZMod 2)) := by
    rw [IsPGroup.iff_card]
    exact ⟨1, by simp [Nat.card_eq_fintype_card, ZMod.card]⟩
  exact isZero_homology_succ_cocycles_isPGroup hA 1 n

/-- Concrete `m = 2, p = 2` non-prime group: `K(ℤ/4, 2)` is `ℤ[1/2]`-acyclic. -/
theorem quasiIso_chainComplexMap_cocycles_ZMod4_two_intAway2 :
    QuasiIso (SSet.chainComplexMap
      (stdSimplex.isTerminalObj₀.from (cocycles (ZMod 4) 2 : SSet.{0}))
      (intAwayModule 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hA : IsPGroup 2 (Multiplicative (ZMod 4)) := by
    rw [IsPGroup.iff_card]
    exact ⟨2, by simp [Nat.card_eq_fintype_card, ZMod.card]⟩
  exact quasiIso_chainComplexMap_cocycles_isPGroup hA 1 _

/-- Concrete `m = 2, p = 3`: `K(ℤ/3, 2)` is `ℤ[1/3]`-acyclic. -/
theorem quasiIso_chainComplexMap_cocycles_ZMod3_two_intAway3 :
    QuasiIso (SSet.chainComplexMap
      (stdSimplex.isTerminalObj₀.from (cocycles (ZMod 3) 2 : SSet.{0}))
      (intAwayModule 3)) :=
  quasiIso_chainComplexMap_cocycles_zmod 3 1 _

/-! ### Non-vacuity witness over `ℤ`: `H₂(K(ℤ/2, 2); ℤ) ≠ 0` -/

/-- The degree-2 detector `C₂(K(ℤ/2, 2); ℤ) ⟶ ℤ/2` evaluating a normalized 2-cocycle on `𝟙 ⦋2⦌`. -/
private noncomputable def kz2FaceDetector :
    (KZ2_2.chainComplex intMod).X 2 ⟶ ModuleCat.of ℤ (ZMod 2) :=
  Sigma.desc fun σ : KZ2_2 _⦋2⦌ =>
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (ZMod 2) (σ.1.1 (𝟙 ⦋2⦌)))

private lemma d32_comp_kz2FaceDetector :
    (KZ2_2.chainComplex intMod).d 3 2 ≫ kz2FaceDetector = 0 := by
  apply SSet.chainComplex_hom_ext
  intro τ
  rw [SSet.ιChainComplex_d_assoc, Preadditive.sum_comp, Fin.sum_univ_four]
  apply ModuleCat.hom_ext
  ext
  simp only [kz2FaceDetector, SSet.ιChainComplex, Fin.val_zero, pow_zero, Fin.val_one, pow_one,
    Fin.val_two, pow_two, neg_smul, one_smul, neg_mul, one_mul, neg_neg, Preadditive.neg_comp,
    Sigma.ι_comp_desc, comp_zero, ModuleCat.hom_add, ModuleCat.hom_neg, ModuleCat.hom_zero,
    ModuleCat.hom_ofHom, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.zero_apply,
    LinearMap.toSpanSingleton_apply]
  have hcoc := congrFun τ.2 (𝟙 ⦋3⦌)
  change ∑ i : Fin 4, ((-1 : ℤ) ^ (i : ℕ)) • τ.1.1 (SimplexCategory.δ i ≫ 𝟙 ⦋3⦌) = 0 at hcoc
  rw [Fin.sum_univ_four] at hcoc
  simp only [Category.comp_id, Fin.val_zero, pow_zero, Fin.val_one, pow_one, Fin.val_two, pow_two,
    neg_smul, one_smul, neg_mul, one_mul, neg_neg] at hcoc
  have hpow3 : ((-1 : ℤ) ^ (3 : Fin 4).val) = -1 := by decide
  simp only [hpow3, neg_smul, one_smul, Preadditive.neg_comp, Sigma.ι_comp_desc,
    ModuleCat.hom_neg, LinearMap.neg_apply, ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply] at hcoc ⊢
  change τ.1.1 (𝟙 ⦋2⦌ ≫ SimplexCategory.δ 0) + -(τ.1.1 (𝟙 ⦋2⦌ ≫ SimplexCategory.δ 1)) +
      τ.1.1 (𝟙 ⦋2⦌ ≫ SimplexCategory.δ 2) + -(τ.1.1 (𝟙 ⦋2⦌ ≫ SimplexCategory.δ 3)) = 0
  simp only [Category.id_comp]
  exact hcoc

/-- The nontrivial 2-simplex of `K(ℤ/2, 2)` taking value `1 : ZMod 2` on `𝟙 ⦋2⦌`. -/
private noncomputable def kz2SimplexOne : KZ2_2 _⦋2⦌ :=
  ⟨⟨fun α => by
      classical
      exact if Mono α then (1 : ZMod 2) else 0,
    fun α hα => by
      classical
      simp only [hα, ↓reduceIte]⟩,
   by
    funext β
    have hnotmono : ¬ Mono β := fun hm => by
      have := SimplexCategory.len_le_of_mono β
      simp only at this
      omega
    exact isNormalized_cobdry (c := fun α => by classical exact if Mono α then (1 : ZMod 2) else 0)
      (fun α hα => by classical simp only [hα, ↓reduceIte]) β hnotmono⟩

/-- The degenerate zero 2-simplex of `K(ℤ/2, 2)`. -/
private def kz2SimplexZero : KZ2_2 _⦋2⦌ :=
  ⟨⟨0, fun _ _ => rfl⟩, by
    funext β
    simp [cobdry]⟩

private lemma d21_kz2SimplexOne_sub_zero :
    (KZ2_2.ιChainComplex kz2SimplexOne - KZ2_2.ιChainComplex kz2SimplexZero) ≫
      (KZ2_2.chainComplex intMod).d 2 1 = 0 := by
  have hsub : Subsingleton (KZ2_2 _⦋1⦌) :=
    subsingleton_cocycles_obj (A := ZMod 2) (by omega)
  rw [Preadditive.sub_comp, SSet.ιChainComplex_d, SSet.ιChainComplex_d]
  have hface : ∀ i : Fin 3, KZ2_2.δ i kz2SimplexOne = KZ2_2.δ i kz2SimplexZero :=
    fun i => Subsingleton.elim _ _
  simp only [hface, sub_self]

/-- Non-vacuity: `H₂(K(ℤ/2, 2); ℤ)` is nonzero (detected by `kz2FaceDetector` on `σ₁ - σ₀`). -/
theorem not_isZero_homology_two_cocycles_ZMod2_int :
    ¬ IsZero (KZ2_2.homology intMod 2) := by
  intro hzero
  let S := (KZ2_2.chainComplex intMod).sc' 3 2 1
  have hd : S.f ≫ kz2FaceDetector = 0 := d32_comp_kz2FaceDetector
  let φH : S.homology ⟶ ModuleCat.of ℤ (ZMod 2) :=
    S.descHomology (S.iCycles ≫ kz2FaceDetector) (by rw [S.toCycles_i_assoc, hd])
  let z₂ : intMod ⟶ S.cycles :=
    S.liftCycles (KZ2_2.ιChainComplex kz2SimplexOne - KZ2_2.ιChainComplex kz2SimplexZero)
      d21_kz2SimplexOne_sub_zero
  have heval : (z₂ ≫ S.homologyπ ≫ φH) (1 : ℤ) = (1 : ZMod 2) := by
    have hπ : S.homologyπ ≫ φH = S.iCycles ≫ kz2FaceDetector := by
      simp [φH]
    rw [hπ, ← Category.assoc, ShortComplex.liftCycles_i]
    change ((KZ2_2.ιChainComplex kz2SimplexOne - KZ2_2.ιChainComplex kz2SimplexZero) ≫
      kz2FaceDetector) (1 : ℤ) = (1 : ZMod 2)
    rw [Preadditive.sub_comp]
    simp only [kz2FaceDetector, SSet.ιChainComplex, Sigma.ι_comp_desc, ModuleCat.hom_sub,
      ModuleCat.hom_ofHom, LinearMap.sub_apply, LinearMap.toSpanSingleton_apply, one_smul]
    have h1 : kz2SimplexOne.1.1 (𝟙 ⦋2⦌) = (1 : ZMod 2) := by
      classical
      change (if Mono (𝟙 ⦋2⦌) then (1 : ZMod 2) else 0) = 1
      split_ifs with hm
      · rfl
      · exact (hm inferInstance).elim
    have h0 : kz2SimplexZero.1.1 (𝟙 ⦋2⦌) = (0 : ZMod 2) := rfl
    rw [h1, h0, sub_zero]
  have hzeroS : IsZero S.homology :=
    hzero.of_iso (HomologicalComplex.isoSc' (KZ2_2.chainComplex intMod) 3 2 1 (by simp) (by simp) |>
      ShortComplex.homologyMapIso).symm
  have h0 : z₂ ≫ S.homologyπ ≫ φH = 0 := by
    rw [hzeroS.eq_of_src φH 0, comp_zero, comp_zero]
  rw [h0] at heval
  exact zero_ne_one heval

/-- Consequently, `K(ℤ/2, 2) ⟶ Δ[0]` is genuinely NOT a `QuasiIso` with `ℤ` coefficients. -/
theorem not_quasiIso_chainComplexMap_cocycles_ZMod2_two_int :
    ¬ QuasiIso (SSet.chainComplexMap (stdSimplex.isTerminalObj₀.from KZ2_2) intMod) := by
  intro hqi
  have hdim : (Δ[0] : SSet.{0}).HasDimensionLT 1 := by
    change SSet.HasDimensionLT (Δ[0] : SSet.{0}) (0 + 1)
    infer_instance
  have hzero : IsZero ((Δ[0] : SSet.{0}).homology intMod 2) :=
    SSet.isZero_homology_of_hasDimensionLT (X := (Δ[0] : SSet.{0})) (R := intMod) 2 1 (by omega)
  have : IsIso (SSet.homologyMap (stdSimplex.isTerminalObj₀.from KZ2_2) intMod 2) :=
    (quasiIso_iff _).1 hqi 2 |> (quasiIsoAt_iff_isIso_homologyMap _ 2).1
  exact not_isZero_homology_two_cocycles_ZMod2_int
    (hzero.of_iso (asIso (SSet.homologyMap (stdSimplex.isTerminalObj₀.from KZ2_2) intMod 2)))

/-! ### Nontrivial `m = 2 / p = 2` consumers -/

/-- **Consumer A (non-product path-loop Kan fibration with fiber `K(ℤ/2, 2)`):**
`coboundaryToCocycles (ZMod 2) 2 : cochains (ZMod 2) 2 ⟶ K(ℤ/2, 3)` is a Kan fibration whose
strict vertex fibers are `K(ℤ/2, 2)`, and induces a `QuasiIso` with `ℤ[1/2]` coefficients. -/
theorem quasiIso_chainComplexMap_coboundaryToCocycles_ZMod2_two :
    QuasiIso (SSet.chainComplexMap (coboundaryToCocycles (ZMod 2) 2) (intAwayModule 2)) :=
  quasiIso_chainComplexMap_coboundaryToCocycles_of_prev (intAwayModule 2) (ZMod 2) 2
    quasiIso_chainComplexMap_cocycles_ZMod2_two_intAway2

/-- Immediate step up to `m = 3`: `K(ℤ/2, 3)` is `ℤ[1/2]`-acyclic. -/
theorem quasiIso_chainComplexMap_cocycles_ZMod2_three_intAway2 :
    QuasiIso (SSet.chainComplexMap
      (stdSimplex.isTerminalObj₀.from (cocycles (ZMod 2) 3 : SSet.{0}))
      (intAwayModule 2)) :=
  quasiIso_chainComplexMap_cocycles_zmod 2 2 _

/-- **Consumer B (nontrivial Kan fibration over the simplicial circle `∂Δ[2]` with fiber `K(ℤ/2, 2)`):**
the projection `fst (∂Δ[2]) K(ℤ/2, 2) : ∂Δ[2] ⊗ K(ℤ/2, 2) ⟶ ∂Δ[2]` is a Kan fibration whose
strict vertex fibers are isomorphic to `K(ℤ/2, 2)` (which has `H₂(-; ℤ) ≠ 0`), and `#4778`
concludes that it induces a `QuasiIso` on `SSet.chainComplexMap _ (intAwayModule 2)`. -/
theorem fibration_fst_circle_K_ZMod2_two :
    HomotopicalAlgebra.Fibration (fst (∂Δ[2] : SSet.{0}) KZ2_2) := by
  have hKan : SSet.KanComplex KZ2_2 := inferInstance
  rw [SSet.KanComplex, HomotopicalAlgebra.isFibrant_iff, modelCategoryQuillen.fibration_iff] at hKan
  rw [modelCategoryQuillen.fibration_iff]
  intro X Y i hi
  have : HasLiftingProperty i (terminal.from KZ2_2) := hKan i hi
  refine ⟨fun {f g} sq => ?_⟩
  let sqK : CommSq (f ≫ snd (∂Δ[2] : SSet.{0}) KZ2_2) i (terminal.from KZ2_2) (terminal.from Y) :=
    ⟨terminal.hom_ext _ _⟩
  let lK : Y ⟶ KZ2_2 := sqK.lift
  refine ⟨⟨{ l := lift g lK, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, sq.w]
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd]
      exact sqK.fac_left
  · exact CartesianMonoidalCategory.lift_fst g lK

theorem quasiIso_chainComplexMap_fst_circle_K_ZMod2_two :
    QuasiIso (SSet.chainComplexMap (fst (∂Δ[2] : SSet.{0}) KZ2_2) (intAwayModule 2)) := by
  have : HomotopicalAlgebra.Fibration (fst (∂Δ[2] : SSet.{0}) KZ2_2) :=
    fibration_fst_circle_K_ZMod2_two
  refine quasiIso_chainComplexMap_of_kanFibration_acyclicFibers (intAwayModule 2)
    (fst (∂Δ[2] : SSet.{0}) KZ2_2) ?_
  intro b
  let p := fst (∂Δ[2] : SSet.{0}) KZ2_2
  let e : pullback p b ≅ KZ2_2 :=
    { hom := pullback.fst p b ≫ snd (∂Δ[2] : SSet.{0}) KZ2_2
      inv := pullback.lift
        (lift (stdSimplex.isTerminalObj₀.from KZ2_2 ≫ b) (𝟙 KZ2_2))
        (stdSimplex.isTerminalObj₀.from KZ2_2)
        (by dsimp [p]; rw [CartesianMonoidalCategory.lift_fst])
      hom_inv_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, CartesianMonoidalCategory.lift_fst]
            have hcond : pullback.fst p b ≫ p = pullback.snd p b ≫ b := pullback.condition
            dsimp [p] at hcond
            rw [hcond, ← Category.assoc,
              stdSimplex.isTerminalObj₀.hom_ext
                ((pullback.fst p b ≫ snd (∂Δ[2] : SSet.{0}) KZ2_2) ≫
                  stdSimplex.isTerminalObj₀.from KZ2_2)
                (pullback.snd p b)]
          · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      inv_hom_id := by
        rw [pullback.lift_fst_assoc, CartesianMonoidalCategory.lift_snd] }
  have hfac : pullback.snd p b = e.hom ≫ stdSimplex.isTerminalObj₀.from KZ2_2 :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hfac]
  change QuasiIso (((SSet.chainComplexFunctor _).obj (intAwayModule 2)).map
    (e.hom ≫ stdSimplex.isTerminalObj₀.from KZ2_2))
  rw [CategoryTheory.Functor.map_comp]
  have : IsIso (((SSet.chainComplexFunctor _).obj (intAwayModule 2)).map e.hom) :=
    (((SSet.chainComplexFunctor _).obj (intAwayModule 2)).mapIso e).isIso_hom
  have : QuasiIso (((SSet.chainComplexFunctor _).obj (intAwayModule 2)).map e.hom) := inferInstance
  have : QuasiIso (SSet.chainComplexMap (stdSimplex.isTerminalObj₀.from KZ2_2) (intAwayModule 2)) :=
    quasiIso_chainComplexMap_cocycles_ZMod2_two_intAway2
  infer_instance

end ConcreteM2P2

/-! ## Section 4: Filtered-colimit extension to arbitrary elementwise `p`-primary torsion groups -/

section ArbitraryPPrimary

/-! ### Exact colimit preservation for `SSet.homologyFunctor` -/

private lemma preservesColimitsOfShape_alternatingFaceMapComplex
    {C : Type*} [Category* C] [Preadditive C]
    {J : Type*} [Category* J] [HasColimitsOfShape J C] :
    PreservesColimitsOfShape J (AlgebraicTopology.alternatingFaceMapComplex C) where
  preservesColimit {F} :=
    preservesColimit_of_preserves_colimit_cocone (colimit.isColimit F)
      (HomologicalComplex.isColimitOfEval _ _ fun n =>
        isColimitOfPreserves ((evaluation _ _).obj (op ⦋n⦌)) (colimit.isColimit F))

private lemma preservesColimitsOfShape_chainComplexFunctorObj
    {C : Type*} [Category* C] [Preadditive C] [HasCoproducts.{u} C] (R : C)
    {J : Type*} [Category* J] [HasColimitsOfShape J C] [HasColimitsOfShape J (Type u)] :
    PreservesColimitsOfShape J ((SSet.chainComplexFunctor.{u} C).obj R) := by
  have := preservesColimitsOfShape_alternatingFaceMapComplex (C := C) (J := J)
  have : PreservesColimitsOfShape J
      ((SimplicialObject.whiskering (Type u) C).obj (sigmaConst.obj R)) :=
    { preservesColimit := fun {K} =>
        preservesColimit_of_preserves_colimit_cocone (colimit.isColimit K)
          (evaluationJointlyReflectsColimits _ fun n => by
            have : PreservesColimit K ((evaluation _ _).obj n) := inferInstance
            have : PreservesColimit (K ⋙ (evaluation _ _).obj n) (sigmaConst.obj R) :=
              PreservesColimitsOfSize.preservesColimitsOfShape.preservesColimit
            exact isColimitOfPreserves ((evaluation _ _).obj n ⋙ sigmaConst.obj R)
              (colimit.isColimit K)) }
  change PreservesColimitsOfShape J
    (((SimplicialObject.whiskering _ _).obj (sigmaConst.obj R)) ⋙
      AlgebraicTopology.alternatingFaceMapComplex C)
  infer_instance

private lemma preservesColimitsOfShape_homologyFunctor
    {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{u} C] (R : C) (k : ℕ)
    {J : Type*} [Category* J] [HasColimitsOfShape J C] [HasColimitsOfShape J (Type u)]
    [HasExactColimitsOfShape J C] :
    PreservesColimitsOfShape J (SSet.homologyFunctor.{u} R k) := by
  have := preservesColimitsOfShape_chainComplexFunctorObj R (J := J)
  have iso : SSet.homologyFunctor.{u} R k ≅
      (SSet.chainComplexFunctor.{u} C).obj R ⋙
        HomologicalComplex.shortComplexFunctor C (ComplexShape.down ℕ) k ⋙
        ShortComplex.homologyFunctor C :=
    NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by
      simp [SSet.homologyFunctor, SSet.homologyMap, HomologicalComplex.homologyMap])
  exact preservesColimitsOfShape_of_natIso iso.symm

private theorem quasiIso_of_isColimit_map
    {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{u} C] (R : C)
    {J : Type*} [Category* J] [HasColimitsOfShape J C] [HasColimitsOfShape J (Type u)]
    [HasExactColimitsOfShape J C]
    {F₁ F₂ : J ⥤ SSet.{u}} {c₁ : Cocone F₁} {c₂ : Cocone F₂}
    (hc₁ : IsColimit c₁) (hc₂ : IsColimit c₂)
    (α : F₁ ⟶ F₂) (φ : c₁.pt ⟶ c₂.pt)
    (hφ : ∀ j, c₁.ι.app j ≫ φ = α.app j ≫ c₂.ι.app j)
    (hα : ∀ j, QuasiIso (SSet.chainComplexMap (α.app j) R)) :
    QuasiIso (SSet.chainComplexMap φ R) := by
  rw [quasiIso_iff]
  intro k
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let H := SSet.homologyFunctor.{u} R k
  have : PreservesColimitsOfShape J H := preservesColimitsOfShape_homologyFunctor R k
  have hIso : ∀ j, IsIso (H.map (α.app j)) := fun j => by
    have := hα j
    exact (quasiIsoAt_iff_isIso_homologyMap _ k).1 inferInstance
  exact MorphismProperty.colimitsOfShape_le
    (W := MorphismProperty.isomorphisms C) (J := J) _
    (MorphismProperty.colimitsOfShape.mk' (F₁ ⋙ H) (F₂ ⋙ H)
      (H.mapCocone c₁) (H.mapCocone c₂)
      (isColimitOfPreserves H hc₁) (isColimitOfPreserves H hc₂)
      (Functor.whiskerRight α H) hIso (H.map φ)
      (fun j => by
        dsimp [Functor.mapCocone, Functor.whiskerRight]
        rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hφ j]))

/-! ### Functoriality of `cocycles A m` and filtered colimit over finite subgroups -/

/-- Functoriality of `SimplicialEilenbergMacLane.cocycles A m` in an `AddMonoidHom`. -/
def cocyclesMap {A B : Type u} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B) (m : ℕ) :
    (cocycles A m : SSet.{u}) ⟶ (cocycles B m : SSet.{u}) where
  app Δ := TypeCat.ofHom fun c =>
    ⟨⟨fun α => φ (c.1.1 α), fun α hα => by
        change φ (c.1.1 α) = 0
        rw [c.1.2 α hα, map_zero]⟩, by
      funext β
      have h := congrArg φ (congrFun c.2 β)
      simp only [cobdry, map_sum, map_zsmul, Pi.zero_apply, map_zero] at h ⊢
      exact h⟩
  naturality _ _ _ := rfl

lemma cocyclesMap_id {A : Type u} [AddCommGroup A] (m : ℕ) :
    cocyclesMap (AddMonoidHom.id A) m = 𝟙 (cocycles A m : SSet.{u}) :=
  rfl

lemma cocyclesMap_comp {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (φ : A →+ B) (ψ : B →+ C) (m : ℕ) :
    cocyclesMap (ψ.comp φ) m = cocyclesMap φ m ≫ cocyclesMap ψ m :=
  rfl

/-- The directed poset of finite subgroups of an abelian group `A`. -/
abbrev FinSubgroup (A : Type) [AddCommGroup A] := { H : AddSubgroup A // Finite H }

private lemma finite_sup_addSubgroup {A : Type} [AddCommGroup A]
    (H₁ H₂ : AddSubgroup A) [Finite H₁] [Finite H₂] :
    Finite (H₁ ⊔ H₂ : AddSubgroup A) := by
  let f : H₁ × H₂ → (H₁ ⊔ H₂ : AddSubgroup A) := fun p =>
    ⟨p.1.1 + p.2.1, AddSubgroup.add_mem _ ((le_sup_left : H₁ ≤ H₁ ⊔ H₂) p.1.2)
      ((le_sup_right : H₂ ≤ H₁ ⊔ H₂) p.2.2)⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    rw [AddSubgroup.mem_sup] at hx
    rcases hx with ⟨a, ha, b, hb, rfl⟩
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  exact Finite.of_surjective f hsurj

private instance finSubgroup_isFiltered {A : Type} [AddCommGroup A] :
    IsFiltered (FinSubgroup A) where
  cocone_objs H₁ H₂ := by
    have := H₁.2
    have := H₂.2
    have : Finite (H₁.1 ⊔ H₂.1 : AddSubgroup A) := finite_sup_addSubgroup H₁.1 H₂.1
    exact ⟨⟨H₁.1 ⊔ H₂.1, inferInstance⟩,
      homOfLE (show H₁.1 ≤ H₁.1 ⊔ H₂.1 from le_sup_left),
      homOfLE (show H₂.1 ≤ H₁.1 ⊔ H₂.1 from le_sup_right), trivial⟩
  cocone_maps {H₁ H₂} _ _ := ⟨H₂, 𝟙 H₂, Subsingleton.elim _ _⟩
  nonempty := ⟨⟨⊥, inferInstance⟩⟩

private lemma finite_zmultiples_of_nsmul_eq_zero {A : Type} [AddCommGroup A]
    {a : A} {N : ℕ} (hN : 0 < N) (ha : N • a = 0) :
    Finite (AddSubgroup.zmultiples a) := by
  let f : Fin N → AddSubgroup.zmultiples a := fun i =>
    ⟨(i.val : ℤ) • a, AddSubgroup.mem_zmultiples_iff.2 ⟨i.val, rfl⟩⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    rw [AddSubgroup.mem_zmultiples_iff] at hx
    rcases hx with ⟨k, rfl⟩
    have hmod_nonneg : 0 ≤ k % (N : ℤ) := Int.emod_nonneg k (by omega)
    have hmod_lt : k % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos k (by omega)
    let r : ℕ := (k % (N : ℤ)).toNat
    have hr_lt : r < N := by omega
    have hr_cast : (r : ℤ) = k % (N : ℤ) := Int.toNat_of_nonneg hmod_nonneg
    refine ⟨⟨r, hr_lt⟩, Subtype.ext ?_⟩
    change (r : ℤ) • a = k • a
    have hdiv : k = (k / (N : ℤ)) * (N : ℤ) + (r : ℤ) := by
      rw [hr_cast, mul_comm, add_comm]
      exact (Int.emod_add_mul_ediv k (N : ℤ)).symm
    conv_rhs => rw [hdiv, add_zsmul, mul_zsmul, natCast_zsmul, ha, zsmul_zero, zero_add]
  exact Finite.of_surjective f hsurj

private lemma finite_closure_finset_of_pPrimary {p : ℕ} [Fact p.Prime]
    {A : Type} [AddCommGroup A] (hA : ∀ a : A, ∃ k : ℕ, p ^ k • a = 0) (s : Finset A) :
    Finite (AddSubgroup.closure (s : Set A)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.coe_empty, AddSubgroup.closure_empty] using
      (inferInstance : Finite (⊥ : AddSubgroup A))
  | insert a s _ ih =>
    have hpos : 0 < p := (Fact.out : p.Prime).pos
    obtain ⟨k, hk⟩ := hA a
    have : Finite (AddSubgroup.zmultiples a) :=
      finite_zmultiples_of_nsmul_eq_zero (pow_pos hpos k) hk
    have := ih
    have heq : AddSubgroup.closure ((insert a s : Finset A) : Set A) =
        AddSubgroup.zmultiples a ⊔ AddSubgroup.closure (s : Set A) := by
      rw [Finset.coe_insert, Set.insert_eq, AddSubgroup.closure_union,
        AddSubgroup.zmultiples_eq_closure]
    rw [heq]
    exact finite_sup_addSubgroup _ _

private lemma finite_simplexHom (m : ℕ) (n : SimplexCategory) : Finite (⦋m⦌ ⟶ n) := by
  refine Finite.of_injective (fun α : ⦋m⦌ ⟶ n => (α.toOrderHom : Fin (m + 1) → Fin (n.len + 1))) ?_
  intro α β h
  ext k
  exact congrArg Fin.val (congrFun h k)

private def cocyclesSubgroupDiagram (A : Type) [AddCommGroup A] (m : ℕ) :
    FinSubgroup A ⥤ SSet.{0} where
  obj H := (cocycles H.1 m : SSet.{0})
  map h := cocyclesMap (AddSubgroup.inclusion (leOfHom h)) m
  map_id _ := rfl
  map_comp _ _ := rfl

private def cocyclesSubgroupCocone (A : Type) [AddCommGroup A] (m : ℕ) :
    Cocone (cocyclesSubgroupDiagram A m) where
  pt := (cocycles A m : SSet.{0})
  ι :=
    { app := fun H => cocyclesMap H.1.subtype m
      naturality := fun _ _ _ => rfl }

private noncomputable def isColimit_cocyclesSubgroupCocone
    {p : ℕ} [Fact p.Prime] {A : Type} [AddCommGroup A]
    (hA : ∀ a : A, ∃ k : ℕ, p ^ k • a = 0) (m : ℕ) :
    IsColimit (cocyclesSubgroupCocone A m) := by
  refine evaluationJointlyReflectsColimits _ fun Δ => ?_
  classical
  haveI : Fintype (⦋m⦌ ⟶ Δ.unop) := Fintype.ofFinite _
  let liftH (x : (cocycles A m : SSet.{0}).obj Δ) : FinSubgroup A :=
    ⟨AddSubgroup.closure ((Finset.univ.image (fun α : ⦋m⦌ ⟶ Δ.unop => x.1.1 α) : Finset A) : Set A),
      finite_closure_finset_of_pPrimary hA _⟩
  let liftVal (x : (cocycles A m : SSet.{0}).obj Δ) :
      ((cocyclesSubgroupDiagram A m).obj (liftH x)).obj Δ :=
    ⟨⟨fun α => ⟨x.1.1 α, AddSubgroup.subset_closure
        (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ α)))⟩,
      fun α hα => Subtype.ext (x.1.2 α hα)⟩,
     by
      funext β
      apply Subtype.ext
      have h := congrFun x.2 β
      change (liftH x).1.subtype
          (∑ i : Fin (m + 2), ((-1 : ℤ) ^ (i : ℕ)) •
            (⟨x.1.1 (SimplexCategory.δ i ≫ β), AddSubgroup.subset_closure
              (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ _)))⟩ :
                (liftH x).1)) = 0
      rw [map_sum]
      simp only [map_zsmul]
      exact h⟩
  have hlift_map (x : (cocycles A m : SSet.{0}).obj Δ) :
      ((cocyclesSubgroupCocone A m).ι.app (liftH x)).app Δ (liftVal x) = x := by
    apply Subtype.ext; apply Subtype.ext; funext α; rfl
  refine
    { desc := fun s => TypeCat.ofHom fun x => s.ι.app (liftH x) (liftVal x)
      fac := fun s H => by
        ext y
        let x := ((cocyclesSubgroupCocone A m).ι.app H).app Δ y
        have := H.2
        have := (liftH x).2
        let K : FinSubgroup A :=
          ⟨H.1 ⊔ (liftH x).1, finite_sup_addSubgroup H.1 (liftH x).1⟩
        let i₁ : H ⟶ K := homOfLE (show H.1 ≤ H.1 ⊔ (liftH x).1 from le_sup_left)
        let i₂ : liftH x ⟶ K := homOfLE (show (liftH x).1 ≤ H.1 ⊔ (liftH x).1 from le_sup_right)
        have heq : ((cocyclesSubgroupDiagram A m).map i₁).app Δ y =
            ((cocyclesSubgroupDiagram A m).map i₂).app Δ (liftVal x) := by
          apply Subtype.ext; apply Subtype.ext; funext α; apply Subtype.ext
          rfl
        have hw₁ := ConcreteCategory.congr_hom (s.w i₁) y
        have hw₂ := ConcreteCategory.congr_hom (s.w i₂) (liftVal x)
        change s.ι.app (liftH x) (liftVal x) = s.ι.app H y
        rw [← hw₁, ← hw₂]
        exact congrArg (s.ι.app K) heq.symm
      uniq := fun s g hg => by
        ext x
        have h := ConcreteCategory.congr_hom (hg (liftH x)) (liftVal x)
        change g x = s.ι.app (liftH x) (liftVal x)
        rw [← hlift_map x]
        exact h }

private def isColimit_const_terminal_finSubgroup (A : Type) [AddCommGroup A] :
    IsColimit (Cocone.mk (Δ[0] : SSet.{0})
      (NatTrans.mk (F := (Functor.const (FinSubgroup A)).obj (Δ[0] : SSet.{0}))
        (G := (Functor.const (FinSubgroup A)).obj (Δ[0] : SSet.{0}))
        (fun _ => 𝟙 (Δ[0] : SSet.{0})) (fun _ _ _ => by simp))) where
  desc s := s.ι.app ⟨⊥, inferInstance⟩
  fac s H := by
    have hle : (⟨⊥, inferInstance⟩ : FinSubgroup A) ⟶ H :=
      homOfLE (show (⊥ : AddSubgroup A) ≤ H.1 from bot_le)
    have hw := s.w hle
    change 𝟙 (Δ[0] : SSet.{0}) ≫ s.ι.app H = s.ι.app ⟨⊥, inferInstance⟩ at hw
    rw [Category.id_comp] at hw
    change 𝟙 (Δ[0] : SSet.{0}) ≫ s.ι.app ⟨⊥, inferInstance⟩ = s.ι.app H
    rw [Category.id_comp, hw]
  uniq s m hm := by
    have h := hm ⟨⊥, inferInstance⟩
    change 𝟙 (Δ[0] : SSet.{0}) ≫ m = s.ι.app ⟨⊥, inferInstance⟩ at h
    rwa [Category.id_comp] at h

/-- **All-degrees `ℤ[1/p]`-acyclicity for arbitrary elementwise `p`-primary torsion abelian groups:**
for any prime `p`, any abelian group `A : Type 0` such that every element is killed by some power
`p ^ k`, any `m : ℕ` (degree `m + 1 ≥ 1`), and any augmentation
`f : (cocycles A (m + 1) : SSet.{0}) ⟶ Δ[0]`, `SSet.chainComplexMap f (intAwayModule p)` is a
`QuasiIso` (including `H₀`). -/
theorem quasiIso_chainComplexMap_cocycles_pPrimary
    {p : ℕ} [Fact p.Prime] {A : Type} [AddCommGroup A]
    (hA : ∀ a : A, ∃ k : ℕ, p ^ k • a = 0) (m : ℕ)
    (f : (cocycles A (m + 1) : SSet.{0}) ⟶ (Δ[0] : SSet.{0})) :
    QuasiIso (SSet.chainComplexMap f (intAwayModule p)) := by
  have : AB5OfSize.{0, 0} (ModuleCat.{0} (IntAway p)) := inferInstance
  let c₁ := cocyclesSubgroupCocone A (m + 1)
  let c₂ : Cocone ((Functor.const (FinSubgroup A)).obj (Δ[0] : SSet.{0})) :=
    Cocone.mk (Δ[0] : SSet.{0})
      { app := fun _ => 𝟙 (Δ[0] : SSet.{0})
        naturality := fun _ _ _ => by simp }
  let α : cocyclesSubgroupDiagram A (m + 1) ⟶
      (Functor.const (FinSubgroup A)).obj (Δ[0] : SSet.{0}) :=
    { app := fun H => stdSimplex.isTerminalObj₀.from (cocycles H.1 (m + 1) : SSet.{0})
      naturality := fun _ _ _ => stdSimplex.isTerminalObj₀.hom_ext _ _ }
  refine quasiIso_of_isColimit_map (intAwayModule p)
    (isColimit_cocyclesSubgroupCocone hA (m + 1))
    (isColimit_const_terminal_finSubgroup A) α f
    (fun H => stdSimplex.isTerminalObj₀.hom_ext _ _)
    (fun H => ?_)
  have := H.2
  let _ : Fintype H.1 := Fintype.ofFinite H.1
  have hP : IsPGroup p (Multiplicative H.1) := fun x => by
    obtain ⟨k, hk⟩ := hA (Multiplicative.toAdd x).1
    refine ⟨k, ?_⟩
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one]
    exact Subtype.ext hk
  exact quasiIso_chainComplexMap_cocycles_isPGroup hP m _

/-- Concrete infinite, unbounded-exponent `2`-primary abelian group
`A = ⨁_{k : ℕ} ℤ / 2^(k + 1)`, realized as finitely supported sequences in
`∀ k : ℕ, ZMod (2 ^ (k + 1))`. -/
def unboundedTwoSubgroup : AddSubgroup (∀ k : ℕ, ZMod (2 ^ (k + 1))) where
  carrier := { f | ∃ N : ℕ, ∀ k, N ≤ k → f k = 0 }
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  add_mem' := fun ⟨N₁, h₁⟩ ⟨N₂, h₂⟩ =>
    ⟨max N₁ N₂, fun k hk => by
      simp [h₁ k (le_trans (le_max_left _ _) hk), h₂ k (le_trans (le_max_right _ _) hk)]⟩
  neg_mem' := fun ⟨N, h⟩ => ⟨N, fun k hk => by simp [h k hk]⟩

abbrev UnboundedTwoGroup : Type := unboundedTwoSubgroup

lemma isTwoPrimary_unboundedTwoGroup (x : UnboundedTwoGroup) :
    ∃ k : ℕ, 2 ^ k • x = 0 := by
  obtain ⟨N, hN⟩ := x.2
  refine ⟨N, Subtype.ext (funext fun k => ?_)⟩
  change (2 ^ N) • x.1 k = 0
  by_cases hk : N ≤ k
  · rw [hN k hk, smul_zero]
  · have hle : k + 1 ≤ N := by omega
    have hdvd : 2 ^ (k + 1) ∣ 2 ^ N := Nat.pow_dvd_pow 2 hle
    rcases hdvd with ⟨q, hq⟩
    have h0 : (2 ^ (k + 1)) • x.1 k = 0 := by
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rw [hq, mul_comm, mul_smul, h0, smul_zero]

/-- Concrete infinite unbounded-exponent `2`-primary witness in degree `m = 2`:
`K(⨁_{k ≥ 1} ℤ/2^k, 2)` is `ℤ[1/2]`-acyclic (including `H₀`). -/
theorem quasiIso_chainComplexMap_cocycles_unboundedTwoGroup_two_intAway2 :
    QuasiIso (SSet.chainComplexMap
      (stdSimplex.isTerminalObj₀.from (cocycles UnboundedTwoGroup 2 : SSet.{0}))
      (intAwayModule 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact quasiIso_chainComplexMap_cocycles_pPrimary isTwoPrimary_unboundedTwoGroup 1 _

end ArbitraryPPrimary

end HigherEMFibers
