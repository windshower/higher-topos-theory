import HigherToposTheory.Chapter1.HomogeneousBarCover
import HigherToposTheory.Chapter5.AbelianGroupLocalization
import HigherToposTheory.Foundations.SimplicialEilenbergMacLane
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomologyZero
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.PGroup

/-!
# Feasibility Probe: Acyclicity of Classifying Nerves of Finite Groups with Order Inverted

For HTT Warning 7.2.2.31 (toward the all-degrees `p`-primary homotopy premise), this probe
investigates the acyclicity of Eilenberg–MacLane fibers with `p` inverted on the pinned
Book + Mathlib sources, without assuming any output quasi-isomorphism and without touching
the `#4778` acyclic-fiber projection theorem itself.

## Main verified results

1. **Simplicial transfer on the literal classifying nerve `nerve (SingleObj G)`** (for any
   finite group `G : Type u` and any preadditive category `C` with `u`-small coproducts):
   - `homogeneousBarTransferSimplicial` and `homogeneousBarTransferChain`: explicit transfer
     morphism from `nerve (SingleObj G)` to the contractible universal cover
     `HomogeneousBar.coordinates G`.
   - `homogeneousBarTransferChain_comp_projection` and `homogeneousBarTransferChain_comp_terminal`:
     composing transfer with `HomogeneousBar.projection G` (resp. the terminal map to `Δ[0]`)
     gives `Fintype.card G • 𝟙 _` (resp. `Fintype.card G • chainComplexMap fBG R`).
   - `nerveSingleObjChainComplexHomotopyEquiv`: whenever `Fintype.card G` has an inverse
     endomorphism `invCard : R ⟶ R`, the literal vertex augmentation
     `SSet.chainComplexMap (stdSimplex.isTerminalObj₀.from _) R` is a chain homotopy
     equivalence (including in degree `0`).
   - `quasiIso_chainComplexMap_nerve_singleObj`, `isIso_homologyMap_zero_nerve_singleObj`,
     and `isZero_homology_succ_nerve_singleObj`.

2. **Concrete `ℤ[1/p]`-acyclicity for `ℤ/p` and all finite `p`-groups**:
   - `quasiIso_chainComplexMap_nerve_singleObj_module`: any commutative ring `S` in which
     `(Fintype.card G : S)` is a unit.
   - `quasiIso_chainComplexMap_nerve_singleObj_isPGroup`: any finite `p`-group with
     `R = Localization.Away (p : ℤ)` (`ℤ[1/p]`).
   - `quasiIso_chainComplexMap_nerve_singleObj_zmod`: literal classifying nerve of
     `Multiplicative (ZMod p)` with `ℤ[1/p]` coefficients (and concrete `p = 2`,
     plus `ZMod 4` with `ℤ[1/2]`).

3. **Non-vacuity witness over `ℤ`**:
   - `not_isZero_homology_one_nerve_ZMod2_int` and
     `not_quasiIso_chainComplexMap_nerve_ZMod2_int`: over `ℤ`,
     `H₁(nerve (SingleObj (Multiplicative (ZMod 2))); ℤ) ≠ 0`, so the vertex augmentation
     is genuinely not a quasi-isomorphism before inverting `2`.

4. **Nontrivial downstream consumer (comparison with Book `K(A, 1)` and `#4778` fiber input)**:
   - `nerveSingleObjIsoCocyclesOne`: explicit simplicial isomorphism
     `nerve (SingleObj (Multiplicative A)) ≅ (SimplicialEilenbergMacLane.cocycles A 1 : SSet.{u})`
     for every `AddCommGroup A`.
   - `hfib_coboundaryToCocycles_zmod` / `hfib_coboundaryToCocycles_ZMod2`: discharges the
     exact strict-vertex-fiber `QuasiIso` hypothesis of `#4778`'s acyclic-fiber theorem for
     the Book's literal path-loop Kan fibration
     `SimplicialEilenbergMacLane.coboundaryToCocycles (ZMod p) 1 : cochains (ZMod p) 1 ⟶ K(ZMod p, 2)`
     with `ℤ[1/p]` coefficients.
-/

open CategoryTheory Limits Opposite SSet MonoidalCategory
open HigherToposTheory
open scoped Simplicial SSet.modelCategoryQuillen

universe u v

namespace EMFiberFeasibility

/-! ## Section 1: Simplicial transfer and chain-homotopy equivalence for `nerve (SingleObj G)` -/

section SimplicialTransfer

variable {G : Type u} [Group G]

private lemma liftZero_zero {n : ℕ} (s : ComposableArrows (SingleObj G) n) :
    HomogeneousBar.liftZero s 0 = 1 := by
  change (s.map (𝟙 (0 : Fin (n + 1))))⁻¹ = 1
  rw [s.map_id]
  exact inv_one

private lemma liftAt_zero_eq_liftAt {n : ℕ} (s : ComposableArrows (SingleObj G) n)
    (k : Fin (n + 1)) (a : G) :
    HomogeneousBar.liftAt s 0 a =
      HomogeneousBar.liftAt s k (a * HomogeneousBar.liftZero s k) := by
  funext i
  simp [HomogeneousBar.liftAt, liftZero_zero]

private lemma coordinates_map_liftAt_zero {Δ Γ : SimplexCategoryᵒᵖ} (f : Δ ⟶ Γ)
    (s : (nerve (SingleObj G)).obj Δ) (a : G) :
    (HomogeneousBar.coordinates G).map f (HomogeneousBar.liftAt s 0 a) =
      HomogeneousBar.liftAt ((nerve (SingleObj G)).map f s) 0
        (a * HomogeneousBar.liftZero s (f.unop.toOrderHom 0)) := by
  change HomogeneousBar.liftAt s 0 a ∘ f.unop.toOrderHom =
    HomogeneousBar.liftAt ((nerve (SingleObj G)).map f.unop.op s) 0
      (a * HomogeneousBar.liftZero s (f.unop.toOrderHom 0))
  rw [HomogeneousBar.liftAt_naturality f.unop s 0
    (a * HomogeneousBar.liftZero s (f.unop.toOrderHom 0))]
  rw [← liftAt_zero_eq_liftAt s (f.unop.toOrderHom 0) a]

private lemma hom_nsmul_f {C : Type*} [Category.{v} C] [Preadditive C]
    {K L : ChainComplex C ℕ} (m : ℕ) (φ : K ⟶ L) (n : ℕ) :
    (m • φ).f n = m • φ.f n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [succ_nsmul, succ_nsmul]
    exact congrArg (· + φ.f n) ih

private lemma stdSimplex_zero_eq {n : ℕ} (x y : (Δ[0] : SSet.{u}) _⦋n⦌) : x = y :=
  stdSimplex.ext _ _ fun _ => Fin.ext (by omega)

variable (G)

/-- Simplicial contraction of `HomogeneousBar.coordinates G` to the constant vertex `1`. -/
def coordinatesContractionHomotopy :
    SSet.Homotopy (𝟙 (HomogeneousBar.coordinates G))
      (stdSimplex.isTerminalObj₀.from (HomogeneousBar.coordinates G) ≫
        SSet.const (X := (Δ[0] : SSet.{u})) (fun _ => (1 : G))) where
  h := HomogeneousBar.contraction G
  h₀ := HomogeneousBar.contraction_zero
  h₁ := by
    rw [HomogeneousBar.contraction_one]
    ext Δ x
    rfl
  rel := by
    ext Δ ⟨⟨x, hx⟩, _⟩
    exact hx.elim

variable [Fintype G]
variable {C : Type*} [Category.{v} C] [Preadditive C] [HasCoproducts.{u} C] (R : C)

/-- The simplicial transfer morphism from `nerve (SingleObj G)` to `HomogeneousBar.coordinates G`
on free simplicial objects with coefficients in `R`: each `n`-simplex `s` maps to the sum over
all `a : G` of its unique lifts `liftAt s 0 a`. -/
noncomputable def homogeneousBarTransferSimplicial :
    (nerve (SingleObj G) ⋙ sigmaConst.obj R) ⟶
      (HomogeneousBar.coordinates G ⋙ sigmaConst.obj R) where
  app Δ := Sigma.desc fun s =>
    ∑ a : G, Sigma.ι (fun _ : (HomogeneousBar.coordinates G).obj Δ => R)
      (HomogeneousBar.liftAt s 0 a)
  naturality Δ Γ f := by
    apply Limits.Sigma.hom_ext
    intro s
    simp only [Functor.comp_obj, Functor.comp_map, sigmaConst_obj_obj, sigmaConst_obj_map,
      Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, Preadditive.sum_comp, Sigma.map',
      Category.id_comp]
    symm
    refine Fintype.sum_equiv (Equiv.mulRight (HomogeneousBar.liftZero s (f.unop.toOrderHom 0)))
      _ _ fun a => ?_
    exact (Sigma.ι_comp_desc _ _).trans
      (congrArg (Sigma.ι (fun _ : (HomogeneousBar.coordinates G).obj Γ => R))
        (coordinates_map_liftAt_zero f s a))

/-- The chain transfer map `(nerve (SingleObj G)).chainComplex R ⟶ (coordinates G).chainComplex R`
induced by `homogeneousBarTransferSimplicial`. -/
noncomputable def homogeneousBarTransferChain :
    (nerve (SingleObj G)).chainComplex R ⟶ (HomogeneousBar.coordinates G).chainComplex R :=
  (AlgebraicTopology.alternatingFaceMapComplex C).map (homogeneousBarTransferSimplicial G R)

@[reassoc (attr := simp)]
lemma ιChainComplex_homogeneousBarTransferChain_f {n : ℕ}
    (s : (nerve (SingleObj G)) _⦋n⦌) :
    (nerve (SingleObj G)).ιChainComplex s ≫ (homogeneousBarTransferChain G R).f n =
      ∑ a : G, (HomogeneousBar.coordinates G).ιChainComplex (HomogeneousBar.liftAt s 0 a) := by
  dsimp [homogeneousBarTransferChain, homogeneousBarTransferSimplicial, SSet.ιChainComplex]
  simp

/-- Composing the bar transfer with `HomogeneousBar.projection G` multiplies chains by `|G|`. -/
theorem homogeneousBarTransferChain_comp_projection :
    homogeneousBarTransferChain G R ≫ SSet.chainComplexMap (HomogeneousBar.projection G) R =
      Fintype.card G • 𝟙 ((nerve (SingleObj G)).chainComplex R) := by
  ext n s
  rw [HomologicalComplex.comp_f, hom_nsmul_f, HomologicalComplex.id_f,
    ιChainComplex_homogeneousBarTransferChain_f_assoc, Preadditive.sum_comp,
    Preadditive.comp_nsmul, Category.comp_id]
  let s' : ComposableArrows (SingleObj G) n := s
  have hterm : ∀ a : G,
      (HomogeneousBar.coordinates G).ιChainComplex (HomogeneousBar.liftAt s' 0 a) ≫
          (SSet.chainComplexMap (HomogeneousBar.projection G) R).f n =
        (nerve (SingleObj G)).ιChainComplex s := fun a =>
    (SSet.ι_chainComplexMap_f (f := HomogeneousBar.projection G) (R := R)
      (x := HomogeneousBar.liftAt s' 0 a)).trans
      (congrArg (nerve (SingleObj G)).ιChainComplex (HomogeneousBar.simplex_liftAt s' 0 a))
  simp [s', hterm]

/-- Composing the bar transfer with any augmentation `coordinates G ⟶ Δ[0]` equals `|G|` times
the augmentation `nerve (SingleObj G) ⟶ Δ[0]`. -/
theorem homogeneousBarTransferChain_comp_terminal
    (fEG : HomogeneousBar.coordinates G ⟶ (Δ[0] : SSet.{u}))
    (fBG : nerve (SingleObj G) ⟶ (Δ[0] : SSet.{u})) :
    homogeneousBarTransferChain G R ≫ SSet.chainComplexMap fEG R =
      Fintype.card G • SSet.chainComplexMap fBG R := by
  ext n s
  rw [HomologicalComplex.comp_f, hom_nsmul_f,
    ιChainComplex_homogeneousBarTransferChain_f_assoc, Preadditive.sum_comp,
    Preadditive.comp_nsmul, SSet.ι_chainComplexMap_f]
  let s' : ComposableArrows (SingleObj G) n := s
  have hterm : ∀ a : G,
      (HomogeneousBar.coordinates G).ιChainComplex (HomogeneousBar.liftAt s' 0 a) ≫
          (SSet.chainComplexMap fEG R).f n =
        (Δ[0] : SSet.{u}).ιChainComplex (fBG.app (op ⦋n⦌) s) := fun a =>
    (SSet.ι_chainComplexMap_f (f := fEG) (R := R) (x := HomogeneousBar.liftAt s' 0 a)).trans
      (congrArg (Δ[0] : SSet.{u}).ιChainComplex (stdSimplex_zero_eq _ _))
  simp [s', hterm]

section InvertibleOrder

variable {R}

/-- Normalized chain transfer `(1 / |G|) · τ` when `|G|` is invertible on `R`. -/
noncomputable def normalizedBarTransferChain (invCard : R ⟶ R) :
    (nerve (SingleObj G)).chainComplex R ⟶ (HomogeneousBar.coordinates G).chainComplex R :=
  ((SSet.chainComplexFunctor C).map invCard).app (nerve (SingleObj G)) ≫
    homogeneousBarTransferChain G R

lemma normalizedBarTransferChain_comp_projection (invCard : R ⟶ R)
    (hinv : Fintype.card G • invCard = 𝟙 R) :
    normalizedBarTransferChain G invCard ≫ SSet.chainComplexMap (HomogeneousBar.projection G) R =
      𝟙 ((nerve (SingleObj G)).chainComplex R) := by
  rw [normalizedBarTransferChain, Category.assoc, homogeneousBarTransferChain_comp_projection,
    Preadditive.comp_nsmul, Category.comp_id]
  have hnat :
      Fintype.card G • ((SSet.chainComplexFunctor C).map invCard).app (nerve (SingleObj G)) =
        ((SSet.chainComplexFunctor C).map (Fintype.card G • invCard)).app (nerve (SingleObj G)) := by
    rw [Functor.map_nsmul]
    rfl
  rw [hnat, hinv, CategoryTheory.Functor.map_id]
  rfl

lemma normalizedBarTransferChain_comp_terminal (invCard : R ⟶ R)
    (hinv : Fintype.card G • invCard = 𝟙 R)
    (fEG : HomogeneousBar.coordinates G ⟶ (Δ[0] : SSet.{u}))
    (fBG : nerve (SingleObj G) ⟶ (Δ[0] : SSet.{u})) :
    normalizedBarTransferChain G invCard ≫ SSet.chainComplexMap fEG R =
      SSet.chainComplexMap fBG R := by
  rw [normalizedBarTransferChain, Category.assoc,
    homogeneousBarTransferChain_comp_terminal G R fEG fBG, Preadditive.comp_nsmul]
  have hnat :
      ((SSet.chainComplexFunctor C).map invCard).app (nerve (SingleObj G)) ≫
          SSet.chainComplexMap fBG R =
        SSet.chainComplexMap fBG R ≫ ((SSet.chainComplexFunctor C).map invCard).app (Δ[0]) :=
    (((SSet.chainComplexFunctor C).map invCard).naturality fBG).symm
  rw [hnat, ← Preadditive.comp_nsmul]
  have hnat' :
      Fintype.card G • ((SSet.chainComplexFunctor C).map invCard).app (Δ[0]) =
        ((SSet.chainComplexFunctor C).map (Fintype.card G • invCard)).app (Δ[0]) := by
    rw [Functor.map_nsmul]
    rfl
  rw [hnat', hinv, CategoryTheory.Functor.map_id]
  exact Category.comp_id _

/-- **Chain homotopy equivalence on the literal classifying nerve.**
For any finite group `G` and any object `R : C` on which `Fintype.card G` has an inverse
endomorphism `invCard : R ⟶ R`, the literal vertex augmentation
`SSet.chainComplexMap (stdSimplex.isTerminalObj₀.from (nerve (SingleObj G))) R`
is a chain homotopy equivalence to `(Δ[0]).chainComplex R`. -/
noncomputable def nerveSingleObjChainComplexHomotopyEquiv (invCard : R ⟶ R)
    (hinv : Fintype.card G • invCard = 𝟙 R) :
    HomotopyEquiv ((nerve (SingleObj G)).chainComplex R) ((Δ[0] : SSet.{u}).chainComplex R) where
  hom := SSet.chainComplexMap (stdSimplex.isTerminalObj₀.from (nerve (SingleObj G))) R
  inv := SSet.chainComplexMap
    (SSet.const (X := (Δ[0] : SSet.{u})) (fun _ => (1 : G)) ≫ HomogeneousBar.projection G) R
  homotopyHomInvId := by
    let fEG := stdSimplex.isTerminalObj₀.from (HomogeneousBar.coordinates G)
    let fBG := stdSimplex.isTerminalObj₀.from (nerve (SingleObj G))
    let s₀ : (Δ[0] : SSet.{u}) ⟶ HomogeneousBar.coordinates G :=
      SSet.const (X := (Δ[0] : SSet.{u})) (fun _ => (1 : G))
    let π := HomogeneousBar.projection G
    let τ := normalizedBarTransferChain G invCard
    let H : Homotopy
        (SSet.chainComplexMap (𝟙 (HomogeneousBar.coordinates G)) R)
        (SSet.chainComplexMap (fEG ≫ s₀) R) :=
      (coordinatesContractionHomotopy G).chainComplexMap R
    have hL :
        SSet.chainComplexMap fBG R ≫ SSet.chainComplexMap (s₀ ≫ π) R =
          (τ ≫ SSet.chainComplexMap (fEG ≫ s₀) R) ≫ SSet.chainComplexMap π R := by
      have h1 : SSet.chainComplexMap (fEG ≫ s₀) R =
          SSet.chainComplexMap fEG R ≫ SSet.chainComplexMap s₀ R :=
        ((SSet.chainComplexFunctor C).obj R).map_comp fEG s₀
      have h2 : SSet.chainComplexMap (s₀ ≫ π) R =
          SSet.chainComplexMap s₀ R ≫ SSet.chainComplexMap π R :=
        ((SSet.chainComplexFunctor C).obj R).map_comp s₀ π
      rw [h1, h2, ← Category.assoc τ, normalizedBarTransferChain_comp_terminal G invCard hinv fEG fBG,
        Category.assoc]
    have hR :
        (τ ≫ SSet.chainComplexMap (𝟙 (HomogeneousBar.coordinates G)) R) ≫
            SSet.chainComplexMap π R =
          𝟙 ((nerve (SingleObj G)).chainComplex R) := by
      have hid : SSet.chainComplexMap (𝟙 (HomogeneousBar.coordinates G)) R =
          𝟙 ((HomogeneousBar.coordinates G).chainComplex R) :=
        ((SSet.chainComplexFunctor C).obj R).map_id _
      rw [hid, Category.comp_id]
      exact normalizedBarTransferChain_comp_projection G invCard hinv
    exact (Homotopy.ofEq hL).trans
      (((H.symm.compLeft τ).compRight (SSet.chainComplexMap π R)).trans (Homotopy.ofEq hR))
  homotopyInvHomId := by
    refine Homotopy.ofEq ?_
    change (((SSet.chainComplexFunctor C).obj R).map _) ≫
      (((SSet.chainComplexFunctor C).obj R).map _) = _
    rw [← CategoryTheory.Functor.map_comp, stdSimplex.isTerminalObj₀.hom_ext
      ((SSet.const (X := (Δ[0] : SSet.{u})) (fun _ => (1 : G)) ≫ HomogeneousBar.projection G) ≫
        stdSimplex.isTerminalObj₀.from (nerve (SingleObj G))) (𝟙 (Δ[0] : SSet.{u})),
      CategoryTheory.Functor.map_id]

/-- **Acyclicity of the literal classifying nerve (all degrees, including `H₀`).**
For any finite group `G` and any object `R : C` (in a preadditive category with `u`-small
coproducts and homology) on which `Fintype.card G` has an inverse endomorphism, every morphism
`f : nerve (SingleObj G) ⟶ Δ[0]` induces a `QuasiIso` on `SSet.chainComplexMap f R`. -/
theorem quasiIso_chainComplexMap_nerve_singleObj [CategoryWithHomology C]
    (invCard : R ⟶ R) (hinv : Fintype.card G • invCard = 𝟙 R)
    (f : nerve (SingleObj G) ⟶ (Δ[0] : SSet.{u})) :
    QuasiIso (SSet.chainComplexMap f R) := by
  have hf : f = stdSimplex.isTerminalObj₀.from (nerve (SingleObj G)) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hf]
  exact (nerveSingleObjChainComplexHomotopyEquiv G invCard hinv).quasiIso_hom

/-- Explicit degree-`0` statement: `H₀` of the vertex augmentation is an isomorphism. -/
theorem isIso_homologyMap_zero_nerve_singleObj [CategoryWithHomology C]
    (invCard : R ⟶ R) (hinv : Fintype.card G • invCard = 𝟙 R)
    (f : nerve (SingleObj G) ⟶ (Δ[0] : SSet.{u})) :
    IsIso (SSet.homologyMap f R 0) := by
  have : QuasiIso (SSet.chainComplexMap f R) :=
    quasiIso_chainComplexMap_nerve_singleObj G invCard hinv f
  exact inferInstance

/-- Explicit positive-degree vanishing: `H_{n+1}(nerve (SingleObj G); R) = 0` for all `n`. -/
theorem isZero_homology_succ_nerve_singleObj [CategoryWithHomology C]
    (invCard : R ⟶ R) (hinv : Fintype.card G • invCard = 𝟙 R) (n : ℕ) :
    IsZero ((nerve (SingleObj G)).homology R (n + 1)) := by
  have hdim : (Δ[0] : SSet.{u}).HasDimensionLT 1 := by
    change SSet.HasDimensionLT (Δ[0] : SSet.{u}) (0 + 1)
    infer_instance
  have hzero : IsZero ((Δ[0] : SSet.{u}).homology R (n + 1)) :=
    SSet.isZero_homology_of_hasDimensionLT (X := (Δ[0] : SSet.{u})) (R := R) (n + 1) 1 (by omega)
  let e := (nerveSingleObjChainComplexHomotopyEquiv G invCard hinv).toHomologyIso (n + 1)
  exact hzero.of_iso e

end InvertibleOrder

end SimplicialTransfer

/-! ## Section 2: Module specialization, `ℤ[1/p]`, cyclic `ℤ/p`, and finite `p`-groups -/

section ModuleCoefficients

/-- Module-category specialization: if `S` is a commutative ring in which `(Fintype.card G : S)`
is a unit, then `nerve (SingleObj G)` is `M`-acyclic for every `M : ModuleCat.{u} S`. -/
theorem quasiIso_chainComplexMap_nerve_singleObj_module
    {S : Type u} [CommRing S] (M : ModuleCat.{u} S)
    (G : Type u) [Group G] [Fintype G] (hunit : IsUnit (Fintype.card G : S))
    (f : nerve (SingleObj G) ⟶ (Δ[0] : SSet.{u})) :
    QuasiIso (SSet.chainComplexMap f M) := by
  rcases hunit with ⟨u, hu⟩
  let invCard : M ⟶ M := ModuleCat.ofHom ((u⁻¹ : Sˣ).val • LinearMap.id)
  have hinv : Fintype.card G • invCard = 𝟙 M := by
    apply ModuleCat.hom_ext
    ext x
    change Fintype.card G • ((u⁻¹ : Sˣ).val • x) = x
    rw [← Nat.cast_smul_eq_nsmul S, smul_smul, ← hu, Units.mul_inv, one_smul]
  exact quasiIso_chainComplexMap_nerve_singleObj G invCard hinv f

/-- Positive-degree vanishing for module coefficients with `|G|` invertible. -/
theorem isZero_homology_succ_nerve_singleObj_module
    {S : Type u} [CommRing S] (M : ModuleCat.{u} S)
    (G : Type u) [Group G] [Fintype G] (hunit : IsUnit (Fintype.card G : S)) (n : ℕ) :
    IsZero ((nerve (SingleObj G)).homology M (n + 1)) := by
  rcases hunit with ⟨u, hu⟩
  let invCard : M ⟶ M := ModuleCat.ofHom ((u⁻¹ : Sˣ).val • LinearMap.id)
  have hinv : Fintype.card G • invCard = 𝟙 M := by
    apply ModuleCat.hom_ext
    ext x
    change Fintype.card G • ((u⁻¹ : Sˣ).val • x) = x
    rw [← Nat.cast_smul_eq_nsmul S, smul_smul, ← hu, Units.mul_inv, one_smul]
  exact isZero_homology_succ_nerve_singleObj G invCard hinv n

/-- The ring `ℤ[1/p]` reused directly from `HigherToposTheory.AbelianGroupLocalization.IntAway`. -/
abbrev IntAway (p : ℕ) : Type := AbelianGroupLocalization.IntAway p

/-- The free rank-1 module `ℤ[1/p]` in `ModuleCat.{0} (IntAway p)`. -/
noncomputable abbrev intAwayModule (p : ℕ) : ModuleCat.{0} (IntAway p) :=
  ModuleCat.of (IntAway p) (IntAway p)

lemma isUnit_natCast_intAway (p : ℕ) : IsUnit (p : IntAway p) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := IntAway p) (p : ℤ)
  simpa only [map_natCast] using h

/-- Any finite `p`-group has `ℤ[1/p]`-acyclic classifying nerve (all degrees including `H₀`). -/
theorem quasiIso_chainComplexMap_nerve_singleObj_isPGroup
    {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Fintype G] (hG : IsPGroup p G)
    (f : nerve (SingleObj G) ⟶ (Δ[0] : SSet.{0})) :
    QuasiIso (SSet.chainComplexMap f (intAwayModule p)) := by
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card).1 hG
  have hcard : Fintype.card G = p ^ k := by
    simpa only [Nat.card_eq_fintype_card] using hk
  have hunit : IsUnit (Fintype.card G : IntAway p) := by
    rw [hcard, Nat.cast_pow]
    exact (isUnit_natCast_intAway p).pow k
  exact quasiIso_chainComplexMap_nerve_singleObj_module (intAwayModule p) G hunit f

/-- The literal classifying nerve of the finite cyclic group `ℤ/p` (`Multiplicative (ZMod p)`)
is `ℤ[1/p]`-acyclic for every `p ≠ 0` (in particular every prime `p`). -/
theorem quasiIso_chainComplexMap_nerve_singleObj_zmod
    (p : ℕ) [NeZero p]
    (f : nerve (SingleObj (Multiplicative (ZMod p))) ⟶ (Δ[0] : SSet.{0})) :
    QuasiIso (SSet.chainComplexMap f (intAwayModule p)) := by
  have hunit : IsUnit (Fintype.card (Multiplicative (ZMod p)) : IntAway p) := by
    rw [Fintype.card_multiplicative, ZMod.card]
    exact isUnit_natCast_intAway p
  exact quasiIso_chainComplexMap_nerve_singleObj_module (intAwayModule p)
    (Multiplicative (ZMod p)) hunit f

/-- Concrete prime `p = 2`: `nerve (SingleObj (Multiplicative (ZMod 2)))` is `ℤ[1/2]`-acyclic. -/
theorem quasiIso_chainComplexMap_nerve_ZMod2_intAway2 :
    QuasiIso (SSet.chainComplexMap
      (stdSimplex.isTerminalObj₀.from (nerve (SingleObj (Multiplicative (ZMod 2)))))
      (intAwayModule 2)) :=
  quasiIso_chainComplexMap_nerve_singleObj_zmod 2 _

/-- Concrete prime `p = 2`, explicit `H₀` isomorphism. -/
theorem isIso_homologyMap_zero_nerve_ZMod2_intAway2 :
    IsIso (SSet.homologyMap
      (stdSimplex.isTerminalObj₀.from (nerve (SingleObj (Multiplicative (ZMod 2)))))
      (intAwayModule 2) 0) := by
  have := quasiIso_chainComplexMap_nerve_ZMod2_intAway2
  exact inferInstance

/-- Concrete prime `p = 2`, explicit vanishing of positive-degree homology. -/
theorem isZero_homology_succ_nerve_ZMod2_intAway2 (n : ℕ) :
    IsZero ((nerve (SingleObj (Multiplicative (ZMod 2)))).homology (intAwayModule 2) (n + 1)) := by
  have hunit : IsUnit (Fintype.card (Multiplicative (ZMod 2)) : IntAway 2) := by
    rw [Fintype.card_multiplicative, ZMod.card]
    exact isUnit_natCast_intAway 2
  exact isZero_homology_succ_nerve_singleObj_module (intAwayModule 2)
    (Multiplicative (ZMod 2)) hunit n

/-- Concrete prime `p = 3`: `nerve (SingleObj (Multiplicative (ZMod 3)))` is `ℤ[1/3]`-acyclic. -/
theorem quasiIso_chainComplexMap_nerve_ZMod3_intAway3 :
    QuasiIso (SSet.chainComplexMap
      (stdSimplex.isTerminalObj₀.from (nerve (SingleObj (Multiplicative (ZMod 3)))))
      (intAwayModule 3)) :=
  quasiIso_chainComplexMap_nerve_singleObj_zmod 3 _

/-- Concrete non-prime `2`-group witness: `B(ℤ/4)` is also `ℤ[1/2]`-acyclic. -/
theorem quasiIso_chainComplexMap_nerve_ZMod4_intAway2 :
    QuasiIso (SSet.chainComplexMap
      (stdSimplex.isTerminalObj₀.from (nerve (SingleObj (Multiplicative (ZMod 4)))))
      (intAwayModule 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hG : IsPGroup 2 (Multiplicative (ZMod 4)) := by
    rw [IsPGroup.iff_card]
    exact ⟨2, by simp [Nat.card_eq_fintype_card, ZMod.card]⟩
  exact quasiIso_chainComplexMap_nerve_singleObj_isPGroup hG _

end ModuleCoefficients

/-! ## Section 3: Non-vacuity witness over `ℤ` (`B(ℤ/2)` is not integrally acyclic) -/

section IntegralNonVacuity

private abbrev BZ2 : SSet.{0} := nerve (SingleObj (Multiplicative (ZMod 2)))
private abbrev intMod : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

/-- Degree-1 cocycle detector `C₁(B(ℤ/2); ℤ) ⟶ ℤ/2` sending an edge `e` to its label in `ℤ/2`. -/
private noncomputable def bz2EdgeDetector :
    (BZ2.chainComplex intMod).X 1 ⟶ ModuleCat.of ℤ (ZMod 2) :=
  Sigma.desc fun e : BZ2 _⦋1⦌ =>
    ModuleCat.ofHom
      (LinearMap.toSpanSingleton ℤ (ZMod 2)
        (Multiplicative.toAdd (e.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))))

private def singleObjHomToMul {M : Type u} [Monoid M] {x y : SingleObj M} (f : x ⟶ y) : M := f

private lemma singleObjHomToMul_comp {M : Type u} [Monoid M] {x y z : SingleObj M}
    (f : x ⟶ y) (g : y ⟶ z) :
    singleObjHomToMul (f ≫ g) = singleObjHomToMul g * singleObjHomToMul f := rfl

private lemma d21_comp_bz2EdgeDetector :
    (BZ2.chainComplex intMod).d 2 1 ≫ bz2EdgeDetector = 0 := by
  apply SSet.chainComplex_hom_ext
  intro σ
  let σ' : ComposableArrows (SingleObj (Multiplicative (ZMod 2))) 2 := σ
  rw [SSet.ιChainComplex_d_assoc, Preadditive.sum_comp, Fin.sum_univ_three]
  apply ModuleCat.hom_ext
  ext
  simp only [bz2EdgeDetector, SSet.ιChainComplex, Fin.val_zero, pow_zero, Fin.val_one, pow_one,
    neg_smul, one_smul, Fin.val_two, pow_two, neg_mul, one_mul, neg_neg, Preadditive.neg_comp,
    Sigma.ι_comp_desc, comp_zero, ModuleCat.hom_add, ModuleCat.hom_neg, ModuleCat.hom_zero,
    ModuleCat.hom_ofHom, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.zero_apply,
    LinearMap.toSpanSingleton_apply]
  have hcomp :
      singleObjHomToMul (σ'.map (homOfLE (by decide : (0 : Fin 3) ≤ 2))) =
        singleObjHomToMul (σ'.map (homOfLE (by decide : (1 : Fin 3) ≤ 2))) *
          singleObjHomToMul (σ'.map (homOfLE (by decide : (0 : Fin 3) ≤ 1))) := by
    rw [← singleObjHomToMul_comp, ← σ'.map_comp]
    rfl
  change Multiplicative.toAdd (singleObjHomToMul (σ'.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)))) +
      -(Multiplicative.toAdd (singleObjHomToMul (σ'.map (homOfLE (by decide : (0 : Fin 3) ≤ 2))))) +
      Multiplicative.toAdd (singleObjHomToMul (σ'.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)))) = 0
  rw [hcomp, toAdd_mul]
  abel

private lemma d10_bz2_eq_zero :
    (BZ2.chainComplex intMod).d 1 0 = 0 := by
  apply SSet.chainComplex_hom_ext
  intro e
  rw [SSet.ιChainComplex_d, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, neg_smul, one_smul, comp_zero]
  have hsub : BZ2.δ 0 e = BZ2.δ 1 e :=
    ComposableArrows.ext₀ rfl
  rw [hsub, add_neg_cancel]

/-- Non-vacuity: `H₁(B(ℤ/2); ℤ)` is nonzero (detected by the `ℤ/2`-valued edge homomorphism). -/
theorem not_isZero_homology_one_nerve_ZMod2_int :
    ¬ IsZero (BZ2.homology intMod 1) := by
  intro hzero
  let S := (BZ2.chainComplex intMod).sc' 2 1 0
  have hd : S.f ≫ bz2EdgeDetector = 0 := d21_comp_bz2EdgeDetector
  let φH : S.homology ⟶ ModuleCat.of ℤ (ZMod 2) :=
    S.descHomology (S.iCycles ≫ bz2EdgeDetector) (by rw [S.toCycles_i_assoc, hd])
  let e₁ : BZ2 _⦋1⦌ := ComposableArrows.mk₁
    (X₀ := SingleObj.star (Multiplicative (ZMod 2)))
    (X₁ := SingleObj.star (Multiplicative (ZMod 2)))
    (Multiplicative.ofAdd (1 : ZMod 2))
  let z₁ : intMod ⟶ S.cycles :=
    S.liftCycles (BZ2.ιChainComplex e₁) (by
      change BZ2.ιChainComplex e₁ ≫ (BZ2.chainComplex intMod).d 1 0 = 0
      rw [d10_bz2_eq_zero, comp_zero])
  have heval : (z₁ ≫ S.homologyπ ≫ φH) (1 : ℤ) = (1 : ZMod 2) := by
    have hπ : S.homologyπ ≫ φH = S.iCycles ≫ bz2EdgeDetector := by
      simp [φH]
    rw [hπ, ← Category.assoc, ShortComplex.liftCycles_i]
    change (BZ2.ιChainComplex e₁ ≫ bz2EdgeDetector) (1 : ℤ) = (1 : ZMod 2)
    simp only [bz2EdgeDetector, SSet.ιChainComplex, Sigma.ι_comp_desc]
    change (1 : ℤ) • Multiplicative.toAdd (e₁.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) =
      (1 : ZMod 2)
    rw [one_zsmul]
    change Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) = (1 : ZMod 2)
    simp
  have hzeroS : IsZero S.homology :=
    hzero.of_iso (HomologicalComplex.isoSc' (BZ2.chainComplex intMod) 2 1 0 (by simp) (by simp) |>
      ShortComplex.homologyMapIso).symm
  have h0 : z₁ ≫ S.homologyπ ≫ φH = 0 := by
    rw [hzeroS.eq_of_src φH 0, comp_zero, comp_zero]
  rw [h0] at heval
  exact zero_ne_one heval

/-- Consequently, `B(ℤ/2) ⟶ Δ[0]` is NOT a quasi-isomorphism with `ℤ` coefficients. -/
theorem not_quasiIso_chainComplexMap_nerve_ZMod2_int :
    ¬ QuasiIso (SSet.chainComplexMap (stdSimplex.isTerminalObj₀.from BZ2) intMod) := by
  intro hqi
  have hdim : (Δ[0] : SSet.{0}).HasDimensionLT 1 := by
    change SSet.HasDimensionLT (Δ[0] : SSet.{0}) (0 + 1)
    infer_instance
  have hzero : IsZero ((Δ[0] : SSet.{0}).homology intMod 1) :=
    SSet.isZero_homology_of_hasDimensionLT (X := (Δ[0] : SSet.{0})) (R := intMod) 1 1 (by omega)
  have : IsIso (SSet.homologyMap (stdSimplex.isTerminalObj₀.from BZ2) intMod 1) :=
    (quasiIso_iff _).1 hqi 1 |> (quasiIsoAt_iff_isIso_homologyMap _ 1).1
  exact not_isZero_homology_one_nerve_ZMod2_int
    (hzero.of_iso (asIso (SSet.homologyMap (stdSimplex.isTerminalObj₀.from BZ2) intMod 1)))

end IntegralNonVacuity

/-! ## Section 4: Nontrivial consumer — `nerve (SingleObj (Multiplicative A)) ≅ K(A, 1)` and
exact `#4778` fiber-acyclicity hypothesis for `cochains (ZMod p) 1 ⟶ K(ZMod p, 2)` -/

section EilenbergMacLaneConsumer

open HigherToposTheory.SimplicialEilenbergMacLane

private def edgeHom {n : ℕ} {i j : Fin (n + 1)} (h : i ≤ j) : ⦋1⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom
    { toFun := fun k => if k = 0 then i else j
      monotone' := fun a b hab => by
        fin_cases a <;> fin_cases b
        · exact le_rfl
        · exact h
        · exact absurd hab (by decide)
        · exact le_rfl }

private def triHom {n : ℕ} {i j k : Fin (n + 1)} (hij : i ≤ j) (hjk : j ≤ k) : ⦋2⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom
    { toFun := fun t => if t = 0 then i else if t = 1 then j else k
      monotone' := fun a b hab => by
        fin_cases a <;> fin_cases b
        · exact le_rfl
        · exact hij
        · exact hij.trans hjk
        · exact absurd hab (by decide)
        · exact le_rfl
        · exact hjk
        · exact absurd hab (by decide)
        · exact absurd hab (by decide)
        · exact le_rfl }

private lemma δ0_comp_triHom {n : ℕ} {i j k : Fin (n + 1)} (hij : i ≤ j) (hjk : j ≤ k) :
    SimplexCategory.δ (0 : Fin 3) ≫ triHom hij hjk = edgeHom hjk := by
  ext t; fin_cases t <;> rfl

private lemma δ1_comp_triHom {n : ℕ} {i j k : Fin (n + 1)} (hij : i ≤ j) (hjk : j ≤ k) :
    SimplexCategory.δ (1 : Fin 3) ≫ triHom hij hjk = edgeHom (hij.trans hjk) := by
  ext t; fin_cases t <;> rfl

private lemma δ2_comp_triHom {n : ℕ} {i j k : Fin (n + 1)} (hij : i ≤ j) (hjk : j ≤ k) :
    SimplexCategory.δ (2 : Fin 3) ≫ triHom hij hjk = edgeHom hij := by
  ext t; fin_cases t <;> rfl

private lemma edgeHom_eq_self {n : ℕ} (α : ⦋1⦌ ⟶ ⦋n⦌) :
    edgeHom (α.toOrderHom.monotone (Fin.zero_le 1)) = α := by
  ext t; fin_cases t <;> rfl

/-- Explicit simplicial isomorphism between the literal classifying nerve
`nerve (SingleObj (Multiplicative A))` and the Book's normalized 1-cocycle Eilenberg–MacLane
complex `SimplicialEilenbergMacLane.cocycles A 1` (`K(A, 1)`), for any abelian group `A`. -/
def nerveSingleObjIsoCocyclesOne (A : Type u) [AddCommGroup A] :
    nerve (SingleObj (Multiplicative A)) ≅ (cocycles A 1 : SSet.{u}) :=
  NatIso.ofComponents
    (fun Δ =>
      { hom := TypeCat.ofHom fun s =>
          let s' : ComposableArrows (SingleObj (Multiplicative A)) Δ.unop.len := s
          ⟨⟨fun α => Multiplicative.toAdd (s'.map (homOfLE (α.toOrderHom.monotone (Fin.zero_le 1)))),
            fun α hα => by
              rw [SimplexCategory.mono_iff_injective] at hα
              have heq : α.toOrderHom 0 = α.toOrderHom 1 := by
                by_contra hne
                apply hα
                intro a b hab
                fin_cases a <;> fin_cases b
                · rfl
                · exact absurd hab hne
                · exact absurd hab.symm hne
                · rfl
              change Multiplicative.toAdd
                (s'.map (homOfLE (α.toOrderHom.monotone (Fin.zero_le 1)))) = 0
              have hhom : homOfLE (α.toOrderHom.monotone (Fin.zero_le 1)) =
                  eqToHom heq := Subsingleton.elim _ _
              rw [hhom, eqToHom_map]
              change Multiplicative.toAdd (1 : Multiplicative A) = 0
              exact toAdd_one⟩,
           by
            funext β
            change ∑ i : Fin 3, ((-1 : ℤ) ^ (i : ℕ)) •
              Multiplicative.toAdd
                (s'.map (homOfLE ((SimplexCategory.δ i ≫ β).toOrderHom.monotone (Fin.zero_le 1)))) = 0
            rw [Fin.sum_univ_three]
            simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, neg_smul,
              one_smul, Fin.val_two, pow_two, neg_mul, one_mul, neg_neg]
            have h01 : β.toOrderHom 0 ≤ β.toOrderHom 1 := β.toOrderHom.monotone (by decide)
            have h12 : β.toOrderHom 1 ≤ β.toOrderHom 2 := β.toOrderHom.monotone (by decide)
            have h02 : β.toOrderHom 0 ≤ β.toOrderHom 2 := h01.trans h12
            have hcomp : singleObjHomToMul (s'.map (homOfLE h02)) =
                singleObjHomToMul (s'.map (homOfLE h12)) *
                  singleObjHomToMul (s'.map (homOfLE h01)) := by
              rw [← singleObjHomToMul_comp, ← s'.map_comp]
              rfl
            change Multiplicative.toAdd (singleObjHomToMul (s'.map (homOfLE h12))) +
              -(Multiplicative.toAdd (singleObjHomToMul (s'.map (homOfLE h02)))) +
              Multiplicative.toAdd (singleObjHomToMul (s'.map (homOfLE h01))) = 0
            rw [hcomp, toAdd_mul]
            abel⟩
        inv := TypeCat.ofHom fun c =>
          { obj := fun _ => SingleObj.star _
            map := fun {i j} h => Multiplicative.ofAdd (c.1.1 (edgeHom (leOfHom h)))
            map_id := fun i => by
              have hnotmono : ¬ Mono (edgeHom (le_refl i)) := by
                rw [SimplexCategory.mono_iff_injective]
                intro hinj
                exact (by decide : (0 : Fin 2) ≠ 1) (hinj (by rfl))
              change Multiplicative.ofAdd (c.1.1 (edgeHom (le_refl i))) = 1
              rw [c.1.2 _ hnotmono, ofAdd_zero]
            map_comp := fun {i j k} hij hjk => by
              have hcoc : ∑ t : Fin 3, ((-1 : ℤ) ^ (t : ℕ)) •
                  c.1.1 (SimplexCategory.δ t ≫ triHom (leOfHom hij) (leOfHom hjk)) = 0 :=
                congrFun c.2 (triHom (leOfHom hij) (leOfHom hjk))
              rw [Fin.sum_univ_three] at hcoc
              simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, neg_smul,
                one_smul, Fin.val_two, pow_two, neg_mul, one_mul, neg_neg,
                δ0_comp_triHom, δ1_comp_triHom, δ2_comp_triHom] at hcoc
              have hadd : c.1.1 (edgeHom ((leOfHom hij).trans (leOfHom hjk))) =
                  c.1.1 (edgeHom (leOfHom hjk)) + c.1.1 (edgeHom (leOfHom hij)) := by
                apply eq_of_sub_eq_zero
                calc c.1.1 (edgeHom ((leOfHom hij).trans (leOfHom hjk))) -
                      (c.1.1 (edgeHom (leOfHom hjk)) + c.1.1 (edgeHom (leOfHom hij)))
                    = -(c.1.1 (edgeHom (leOfHom hjk)) +
                        -c.1.1 (edgeHom ((leOfHom hij).trans (leOfHom hjk))) +
                        c.1.1 (edgeHom (leOfHom hij))) := by abel
                  _ = -0 := by rw [hcoc]
                  _ = 0 := neg_zero
              change Multiplicative.ofAdd (c.1.1 (edgeHom ((leOfHom hij).trans (leOfHom hjk)))) =
                Multiplicative.ofAdd (c.1.1 (edgeHom (leOfHom hjk))) *
                  Multiplicative.ofAdd (c.1.1 (edgeHom (leOfHom hij)))
              rw [hadd, ofAdd_add] }
        hom_inv_id := by
          ext s
          refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j h => ?_
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
          change Multiplicative.ofAdd (Multiplicative.toAdd (s.map (homOfLE (leOfHom h)))) = s.map h
          rw [ofAdd_toAdd]
          rfl
        inv_hom_id := by
          ext c
          apply Subtype.ext; apply Subtype.ext
          funext α
          change Multiplicative.toAdd
            (Multiplicative.ofAdd (c.1.1 (edgeHom (α.toOrderHom.monotone (Fin.zero_le 1))))) =
            c.1.1 α
          rw [toAdd_ofAdd, edgeHom_eq_self] })
    (fun {Δ Γ} θ => by
      ext s
      apply Subtype.ext; apply Subtype.ext
      funext α
      rfl)

/-- The Book's Eilenberg–MacLane complex `K(A, 1) = cocycles A 1` is `ℤ[1/p]`-acyclic
for any finite abelian `p`-group `A` (including on `H₀`). -/
theorem quasiIso_chainComplexMap_cocyclesOne_isPGroup
    {p : ℕ} [Fact p.Prime] {A : Type} [AddCommGroup A] [Fintype A]
    (hA : IsPGroup p (Multiplicative A))
    (f : (cocycles A 1 : SSet.{0}) ⟶ (Δ[0] : SSet.{0})) :
    QuasiIso (SSet.chainComplexMap f (intAwayModule p)) := by
  let e := nerveSingleObjIsoCocyclesOne A
  have : IsIso (SSet.chainComplexMap e.hom (intAwayModule p)) :=
    inferInstanceAs (IsIso (((SSet.chainComplexFunctor _).obj (intAwayModule p)).map e.hom))
  have : QuasiIso (SSet.chainComplexMap e.hom (intAwayModule p)) := inferInstance
  have : QuasiIso (SSet.chainComplexMap (e.hom ≫ f) (intAwayModule p)) :=
    quasiIso_chainComplexMap_nerve_singleObj_isPGroup hA (e.hom ≫ f)
  have : QuasiIso (SSet.chainComplexMap e.hom (intAwayModule p) ≫
      SSet.chainComplexMap f (intAwayModule p)) := by
    change QuasiIso ((((SSet.chainComplexFunctor _).obj (intAwayModule p)).map e.hom) ≫
      (((SSet.chainComplexFunctor _).obj (intAwayModule p)).map f))
    rw [← CategoryTheory.Functor.map_comp]
    infer_instance
  exact quasiIso_of_comp_left (SSet.chainComplexMap e.hom (intAwayModule p))
    (SSet.chainComplexMap f (intAwayModule p))

/-- The Book's Eilenberg–MacLane complex `K(ℤ/p, 1) = cocycles (ZMod p) 1` is `ℤ[1/p]`-acyclic
(including on `H₀`). -/
theorem quasiIso_chainComplexMap_cocyclesOne_zmod (p : ℕ) [NeZero p]
    (f : (cocycles (ZMod p) 1 : SSet.{0}) ⟶ (Δ[0] : SSet.{0})) :
    QuasiIso (SSet.chainComplexMap f (intAwayModule p)) := by
  let e := nerveSingleObjIsoCocyclesOne (ZMod p)
  have : IsIso (SSet.chainComplexMap e.hom (intAwayModule p)) :=
    inferInstanceAs (IsIso (((SSet.chainComplexFunctor _).obj (intAwayModule p)).map e.hom))
  have : QuasiIso (SSet.chainComplexMap e.hom (intAwayModule p)) := inferInstance
  have : QuasiIso (SSet.chainComplexMap (e.hom ≫ f) (intAwayModule p)) :=
    quasiIso_chainComplexMap_nerve_singleObj_zmod p (e.hom ≫ f)
  have : QuasiIso (SSet.chainComplexMap e.hom (intAwayModule p) ≫
      SSet.chainComplexMap f (intAwayModule p)) := by
    change QuasiIso ((((SSet.chainComplexFunctor _).obj (intAwayModule p)).map e.hom) ≫
      (((SSet.chainComplexFunctor _).obj (intAwayModule p)).map f))
    rw [← CategoryTheory.Functor.map_comp]
    infer_instance
  exact quasiIso_of_comp_left (SSet.chainComplexMap e.hom (intAwayModule p))
    (SSet.chainComplexMap f (intAwayModule p))

/-- **Nontrivial `#4778` consumer input (general finite abelian `p`-group `A`).**
For the Book's literal universal path-loop Kan fibration
`coboundaryToCocycles A 1 : cochains A 1 ⟶ K(A, 2)`,
every strict vertex fiber `pullback.snd (coboundaryToCocycles A 1) b` induces a
quasi-isomorphism on `SSet.chainComplexMap _ (intAwayModule p)` (including `H₀`). -/
theorem hfib_coboundaryToCocycles_isPGroup
    {p : ℕ} [Fact p.Prime] {A : Type} [AddCommGroup A] [Fintype A]
    (hA : IsPGroup p (Multiplicative A)) :
    ∀ b : (Δ[0] : SSet.{0}) ⟶ (cocycles A 2 : SSet.{0}),
      QuasiIso (SSet.chainComplexMap
        (pullback.snd (coboundaryToCocycles A 1) b) (intAwayModule p)) := by
  intro b
  have hb : b = SSet.const (zeroVertex A 2) := by
    have : Subsingleton ((cocycles A 2 : SSet.{0}) _⦋0⦌) :=
      subsingleton_cocycles_obj (A := A) (by omega)
    exact SSet.yonedaEquiv.injective (Subsingleton.elim _ _)
  subst hb
  let e : (cocycles A 1 : SSet.{0}) ≅
      pullback (coboundaryToCocycles A 1) (SSet.const (zeroVertex A 2)) :=
    (isPullback_cocycles (A := A) 1).isoPullback
  have hfac : e.hom ≫ pullback.snd (coboundaryToCocycles A 1)
      (SSet.const (zeroVertex A 2)) =
      stdSimplex.isTerminalObj₀.from (cocycles A 1 : SSet.{0}) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have : IsIso (SSet.chainComplexMap e.hom (intAwayModule p)) :=
    inferInstanceAs (IsIso (((SSet.chainComplexFunctor _).obj (intAwayModule p)).map e.hom))
  have : QuasiIso (SSet.chainComplexMap e.hom (intAwayModule p)) := inferInstance
  have : QuasiIso (SSet.chainComplexMap e.hom (intAwayModule p) ≫
      SSet.chainComplexMap
        (pullback.snd (coboundaryToCocycles A 1) (SSet.const (zeroVertex A 2)))
        (intAwayModule p)) := by
    change QuasiIso ((((SSet.chainComplexFunctor _).obj (intAwayModule p)).map e.hom) ≫
      (((SSet.chainComplexFunctor _).obj (intAwayModule p)).map _))
    rw [← CategoryTheory.Functor.map_comp, hfac]
    exact quasiIso_chainComplexMap_cocyclesOne_isPGroup hA _
  exact quasiIso_of_comp_left (SSet.chainComplexMap e.hom (intAwayModule p))
    (SSet.chainComplexMap
      (pullback.snd (coboundaryToCocycles A 1) (SSet.const (zeroVertex A 2)))
      (intAwayModule p))

/-- **Nontrivial `#4778` consumer input (general `p ≠ 0`).**
For the Book's literal universal path-loop Kan fibration
`coboundaryToCocycles (ZMod p) 1 : cochains (ZMod p) 1 ⟶ K(ZMod p, 2)`,
every strict vertex fiber `pullback.snd (coboundaryToCocycles (ZMod p) 1) b` induces a
quasi-isomorphism on `SSet.chainComplexMap _ (intAwayModule p)` (including `H₀`).
This directly discharges the `hfib` premise of `#4778`'s
`quasiIso_chainComplexMap_of_kanFibration_acyclicFibers`. -/
theorem hfib_coboundaryToCocycles_zmod (p : ℕ) [NeZero p] :
    ∀ b : (Δ[0] : SSet.{0}) ⟶ (cocycles (ZMod p) 2 : SSet.{0}),
      QuasiIso (SSet.chainComplexMap
        (pullback.snd (coboundaryToCocycles (ZMod p) 1) b) (intAwayModule p)) := by
  intro b
  have hb : b = SSet.const (zeroVertex (ZMod p) 2) := by
    have : Subsingleton ((cocycles (ZMod p) 2 : SSet.{0}) _⦋0⦌) :=
      subsingleton_cocycles_obj (A := ZMod p) (by omega)
    exact SSet.yonedaEquiv.injective (Subsingleton.elim _ _)
  subst hb
  let e : (cocycles (ZMod p) 1 : SSet.{0}) ≅
      pullback (coboundaryToCocycles (ZMod p) 1) (SSet.const (zeroVertex (ZMod p) 2)) :=
    (isPullback_cocycles (A := ZMod p) 1).isoPullback
  have hfac : e.hom ≫ pullback.snd (coboundaryToCocycles (ZMod p) 1)
      (SSet.const (zeroVertex (ZMod p) 2)) =
      stdSimplex.isTerminalObj₀.from (cocycles (ZMod p) 1 : SSet.{0}) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have : IsIso (SSet.chainComplexMap e.hom (intAwayModule p)) :=
    inferInstanceAs (IsIso (((SSet.chainComplexFunctor _).obj (intAwayModule p)).map e.hom))
  have : QuasiIso (SSet.chainComplexMap e.hom (intAwayModule p)) := inferInstance
  have : QuasiIso (SSet.chainComplexMap e.hom (intAwayModule p) ≫
      SSet.chainComplexMap
        (pullback.snd (coboundaryToCocycles (ZMod p) 1) (SSet.const (zeroVertex (ZMod p) 2)))
        (intAwayModule p)) := by
    change QuasiIso ((((SSet.chainComplexFunctor _).obj (intAwayModule p)).map e.hom) ≫
      (((SSet.chainComplexFunctor _).obj (intAwayModule p)).map _))
    rw [← CategoryTheory.Functor.map_comp, hfac]
    exact quasiIso_chainComplexMap_cocyclesOne_zmod p _
  exact quasiIso_of_comp_left (SSet.chainComplexMap e.hom (intAwayModule p))
    (SSet.chainComplexMap
      (pullback.snd (coboundaryToCocycles (ZMod p) 1) (SSet.const (zeroVertex (ZMod p) 2)))
      (intAwayModule p))

/-- Concrete prime `p = 2` specialization of `hfib_coboundaryToCocycles_zmod`, together with the
Book's Kan-fibration instance for `coboundaryToCocycles (ZMod 2) 1`. -/
theorem hfib_coboundaryToCocycles_ZMod2 :
    HomotopicalAlgebra.Fibration (coboundaryToCocycles (ZMod 2) 1) ∧
      ∀ b : (Δ[0] : SSet.{0}) ⟶ (cocycles (ZMod 2) 2 : SSet.{0}),
        QuasiIso (SSet.chainComplexMap
          (pullback.snd (coboundaryToCocycles (ZMod 2) 1) b) (intAwayModule 2)) :=
  ⟨inferInstance, hfib_coboundaryToCocycles_zmod 2⟩

end EilenbergMacLaneConsumer

end EMFiberFeasibility
