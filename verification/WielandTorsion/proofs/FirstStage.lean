import HigherToposTheory.Chapter7.AcyclicFiberHomology
import HigherToposTheory.Chapter6.KanSuspensionDelooping
import HigherToposTheory.Foundations.EilenbergMacLaneComparison
import HigherToposTheory.Foundations.SimplicialHomotopyGroupsEquivalences
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Whitehead-tower / first-nonvanishing Hurewicz probe

A checked, noncircular Lean 4.36 probe for the first-nonvanishing simplicial Hurewicz
`p`-primary torsion extraction and its interface to `#4778` (`AcyclicFiberHomology`)
and connected covers (`eilenbergSubcomplex` / `classMap` / `coboundaryToCocycles`).
-/

open CategoryTheory Limits Opposite SSet Simplicial HomotopicalAlgebra
open HigherToposTheory HigherToposTheory.SimplicialHomotopyGroup
open HigherToposTheory.SimplicialEilenbergMacLane HigherToposTheory.EilenbergMacLaneComparison
open scoped SSet.modelCategoryQuillen

namespace WhiteheadHurewiczProbe

noncomputable section

/-! ## Section 1: Localization away from `p` -/

abbrev powersSubmonoid (p : ℕ) : Submonoid ℤ := Submonoid.powers (p : ℤ)

abbrev coeffRing (p : ℕ) : Type 0 := Localization (powersSubmonoid p)

abbrev coeffMod (p : ℕ) : ModuleCat.{0} (coeffRing p) :=
  ModuleCat.of (coeffRing p) (coeffRing p)

/-- The `coeffRing p`-module structure on `LocalizedModule (powersSubmonoid p) A`. -/
abbrev locModule (p : ℕ) (A : Type 0) [AddCommGroup A] : Type 0 :=
  LocalizedModule (powersSubmonoid p) A

abbrev locModCat (p : ℕ) (A : Type 0) [AddCommGroup A] : ModuleCat.{0} (coeffRing p) :=
  ModuleCat.of (coeffRing p) (locModule p A)

lemma pPower_zsmul_eq_zero_of_mk_eq_zero {p : ℕ} {A : Type 0} [AddCommGroup A] {a : A}
    (h : LocalizedModule.mk a (1 : powersSubmonoid p) = 0) :
    ∃ k : ℕ, ((p : ℤ) ^ k) • a = 0 := by
  rw [← LocalizedModule.zero_mk (1 : powersSubmonoid p), LocalizedModule.mk_eq] at h
  obtain ⟨⟨s, k, rfl⟩, hs⟩ := h
  refine ⟨k, ?_⟩
  simpa only [Submonoid.smul_def, one_smul, smul_zero] using hs

/-! ## Section 2: First-nonvanishing normalized Hurewicz retraction in degree `n + 2` -/

section FirstNonvanishingHurewicz

variable {p n : ℕ} {X : SSet.{0}} [X.KanComplex] {x : X _⦋0⦌}
variable (hX : ∀ d, d < n + 2 → Subsingleton (X _⦋d⦌))

omit [X.KanComplex] in
/-- In an `(n + 1)`-reduced simplicial set `X`, every simplex of degree `k` with `0 < k < n + 2`
is degenerate. -/
lemma mem_degenerate_of_pos_of_lt (x : X _⦋0⦌) (hX : ∀ d, d < n + 2 → Subsingleton (X _⦋d⦌))
    {k : ℕ} (hk0 : 0 < k) (hk : k < n + 2) (σ : X _⦋k⦌) :
    σ ∈ X.degenerate k := by
  have hconst : σ = X.map (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0).op x :=
    (hX k hk).elim _ _
  have hepi : Epi (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0) :=
    @IsSplitEpi.epi _ _ _ _ _
      (IsSplitEpi.mk' ⟨SimplexCategory.const ⦋0⦌ ⦋k⦌ 0, Subsingleton.elim _ _⟩)
  exact (SSet.mem_degenerate_iff X σ).2 ⟨0, hk0, SimplexCategory.const ⦋k⦌ ⦋0⦌ 0, hepi, x, hconst.symm⟩

omit [X.KanComplex] in
/-- In an `(n + 1)`-reduced simplicial set `X`, the normalized `(n + 1)`-chains vanish. -/
lemma isZero_normalizedChainComplex_succ (x : X _⦋0⦌)
    (hX : ∀ d, d < n + 2 → Subsingleton (X _⦋d⦌)) :
    IsZero ((X.normalizedChainComplex (coeffMod p)).X (n + 1)) := by
  rw [IsZero.iff_id_eq_zero]
  apply SSet.normalizedChainComplex_hom_ext
  intro σ hσ
  have hdeg := mem_degenerate_of_pos_of_lt x hX (Nat.succ_pos n) (Nat.lt_succ_self _) σ
  exact (hσ hdeg).elim

/-- The cofan defining `classChainMap`. -/
def classChainCofan (p : ℕ) (x : X _⦋0⦌) (hX : ∀ d, d < n + 2 → Subsingleton (X _⦋d⦌)) :
    Cofan (fun (_ : X.nonDegenerate (n + 2)) ↦ coeffMod p) :=
  Cofan.mk (locModCat p (Additive (SimplicialHomotopyGroup X (n + 2) x)))
    fun σ ↦ ModuleCat.ofHom
      (LinearMap.toSpanSingleton (coeffRing p)
        (locModule p (Additive (SimplicialHomotopyGroup X (n + 2) x)))
        (LocalizedModule.mk (classCochain x hX σ.1) 1))

/-- The `coeffRing p`-linear map on normalized `(n + 2)`-chains induced by
`EilenbergMacLaneComparison.classCochain x hX`. -/
def classChainMap (p : ℕ) (x : X _⦋0⦌) (hX : ∀ d, d < n + 2 → Subsingleton (X _⦋d⦌)) :
    (X.normalizedChainComplex (coeffMod p)).X (n + 2) ⟶
      locModCat p (Additive (SimplicialHomotopyGroup X (n + 2) x)) :=
  (X.isColimitCofanNormalizedChainComplex (coeffMod p) (n + 2)).desc
    (classChainCofan p x hX)

/-- `classChainMap` evaluates on any `(n + 2)`-simplex (degenerate or nondegenerate) as
`r ↦ r • mk (classCochain σ) 1`, because `classCochain` is normalized. -/
lemma ιNormalizedChainComplex_comp_classChainMap (p : ℕ) (x : X _⦋0⦌)
    (hX : ∀ d, d < n + 2 → Subsingleton (X _⦋d⦌)) (σ : X _⦋n + 2⦌) (r : coeffRing p) :
    (X.ιNormalizedChainComplex (R := coeffMod p) σ ≫ classChainMap p x hX) r =
      r • LocalizedModule.mk (classCochain x hX σ) 1 := by
  by_cases hσ : σ ∈ X.nonDegenerate (n + 2)
  · have hfac : X.ιNormalizedChainComplex (R := coeffMod p) σ ≫ classChainMap p x hX =
        (classChainCofan p x hX).inj ⟨σ, hσ⟩ :=
      (X.isColimitCofanNormalizedChainComplex (coeffMod p) (n + 2)).fac
        (classChainCofan p x hX) ⟨σ, hσ⟩
    rw [hfac]
    rfl
  · have hdeg : σ ∈ X.degenerate (n + 2) := by
      simpa [SSet.nonDegenerate, Set.mem_compl_iff] using hσ
    rw [X.ιNormalizedChainComplex_eq_zero σ hdeg, Limits.zero_comp]
    obtain ⟨m, hm, f, hf, τ, rfl⟩ := (SSet.mem_degenerate_iff X σ).1 hdeg
    have hnm : ¬ Mono f := fun hmono ↦ by
      have hle := SimplexCategory.len_le_of_mono f
      simp only at hle
      omega
    have hcz : classCochain x hX (X.map f.op τ) = 0 :=
      classCochain_isNormalized hX ⦋m⦌ τ f hnm
    rw [hcz, LocalizedModule.zero_mk, smul_zero]
    rfl

/-- `classChainMap` vanishes on all normalized `(n + 3)`-boundaries, by
`EilenbergMacLaneComparison.cobdry_classCochain` (the homotopy addition theorem). -/
lemma d_comp_classChainMap (p : ℕ) (x : X _⦋0⦌)
    (hX : ∀ d, d < n + 2 → Subsingleton (X _⦋d⦌)) :
    (X.normalizedChainComplex (coeffMod p)).d (n + 3) (n + 2) ≫ classChainMap p x hX = 0 := by
  apply SSet.normalizedChainComplex_hom_ext
  intro z _
  rw [comp_zero, ← Category.assoc, X.ιNormalizedChainComplex_d z, Preadditive.sum_comp]
  simp_rw [Preadditive.zsmul_comp]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  rw [ModuleCat.hom_zero, LinearMap.zero_apply]
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  have hterm (i : Fin (n + 4)) :
      ((((-1 : ℤ) ^ i.val) • (X.ιNormalizedChainComplex (R := coeffMod p) (X.δ i z) ≫
        classChainMap p x hX)) r) =
      r • LocalizedModule.mk (((-1 : ℤ) ^ i.val) • classCochain x hX (X.δ i z)) 1 := by
    change (((-1 : ℤ) ^ i.val) • ((X.ιNormalizedChainComplex (R := coeffMod p) (X.δ i z) ≫
        classChainMap p x hX) r)) = _
    rw [ιNormalizedChainComplex_comp_classChainMap p x hX (X.δ i z) r]
    rw [smul_comm]
    congr 1
    exact (map_zsmul (LocalizedModule.mkLinearMap (powersSubmonoid p)
      (Additive (SimplicialHomotopyGroup X (n + 2) x))).toAddMonoidHom _ _).symm
  simp_rw [hterm, ← Finset.smul_sum]
  have hsum : ∑ i : Fin (n + 4),
      LocalizedModule.mk (((-1 : ℤ) ^ i.val) • classCochain x hX (X.δ i z))
        (1 : powersSubmonoid p) =
      LocalizedModule.mk (∑ i : Fin (n + 4),
        ((-1 : ℤ) ^ i.val) • classCochain x hX (X.δ i z)) 1 :=
    (map_sum (LocalizedModule.mkLinearMap (powersSubmonoid p)
      (Additive (SimplicialHomotopyGroup X (n + 2) x)))
      (fun i : Fin (n + 4) ↦ ((-1 : ℤ) ^ i.val) • classCochain x hX (X.δ i z))
      Finset.univ).symm
  rw [hsum]
  have hcob : ∑ i : Fin (n + 4), ((-1 : ℤ) ^ i.val) • classCochain x hX (X.δ i z) = 0 := by
    have h0 := cobdry_classCochain (x := x) hX (k := ⦋n + 3⦌) z (𝟙 ⦋n + 3⦌)
    simpa [cobdry, SimplicialObject.δ] using h0
  rw [hcob, LocalizedModule.zero_mk, smul_zero]

/-- The localized Hurewicz retraction from normalized `H_{n+2}(X; ℤ[1/p])` to
`LocalizedModule (powersSubmonoid p) (Additive π_{n+2}(X, x))`. -/
def hurewiczRetraction (p : ℕ) (x : X _⦋0⦌)
    (hX : ∀ d, d < n + 2 → Subsingleton (X _⦋d⦌)) :
    (X.normalizedChainComplex (coeffMod p)).homology (n + 2) ⟶
      locModCat p (Additive (SimplicialHomotopyGroup X (n + 2) x)) :=
  let C := X.normalizedChainComplex (coeffMod p)
  let S := C.sc' (n + 3) (n + 2) (n + 1)
  (C.homologyIsoSc' (n + 3) (n + 2) (n + 1) (by simp) (by simp)).hom ≫
    S.descHomology (S.iCycles ≫ classChainMap p x hX) (by
      rw [← Category.assoc, ShortComplex.toCycles_i]
      exact d_comp_classChainMap p x hX)

/-- Evaluation of `hurewiczRetraction` on any normalized `(n + 2)`-simplex (which is
automatically a cycle because the normalized `(n + 1)`-chains are zero). -/
lemma hurewiczRetraction_on_simplex (p : ℕ) (x : X _⦋0⦌)
    (hX : ∀ d, d < n + 2 → Subsingleton (X _⦋d⦌)) (σ : X _⦋n + 2⦌) :
    let C := X.normalizedChainComplex (coeffMod p)
    let S := C.sc' (n + 3) (n + 2) (n + 1)
    have hcyc : X.ιNormalizedChainComplex (R := coeffMod p) σ ≫ S.g = 0 :=
      (isZero_normalizedChainComplex_succ x hX).eq_of_tgt _ _
    (S.liftCycles (X.ιNormalizedChainComplex (R := coeffMod p) σ) hcyc ≫
      S.homologyπ ≫ (C.homologyIsoSc' (n + 3) (n + 2) (n + 1) (by simp) (by simp)).inv ≫
      hurewiczRetraction p x hX) (1 : coeffRing p) =
      LocalizedModule.mk (classCochain x hX σ) 1 := by
  intro C S hcyc
  dsimp only [hurewiczRetraction]
  rw [Iso.inv_hom_id_assoc, ShortComplex.π_descHomology,
    ← Category.assoc, ShortComplex.liftCycles_i]
  simpa using ιNormalizedChainComplex_comp_classChainMap p x hX σ (1 : coeffRing p)

/-- **First-nonvanishing simplicial Hurewicz `p`-primary torsion theorem.**
Let `X` be an `(n + 1)`-reduced Kan complex (`n + 2 ≥ 2`) with vertex `x`. If
`X ⟶ Δ[0]` induces a quasi-isomorphism on `SSet.chainComplexMap _ (coeffMod p)`
(coefficients `ℤ[1/p]`), then every element of `SimplicialHomotopyGroup X (n + 2) x` is
killed by a power of `p`. -/
theorem firstNonvanishing_pPowerTorsion_of_quasiIso_chainComplexMap
    (p : ℕ) (x : X _⦋0⦌) (hX : ∀ d, d < n + 2 → Subsingleton (X _⦋d⦌))
    [QuasiIso (SSet.chainComplexMap (stdSimplex.isTerminalObj₀.from X) (coeffMod p))] :
    ∀ γ : SimplicialHomotopyGroup X (n + 2) x, ∃ k : ℕ, γ ^ (p ^ k) = 1 := by
  have hZeroPt : IsZero ((Δ[0] : SSet.{0}).homology (coeffMod p) (n + 2)) :=
    SSet.isZero_homology_of_hasDimensionLT (Δ[0] : SSet.{0}) (coeffMod p) (n + 2) 1 (by omega)
  have hIsoPt : IsIso (SSet.homologyMap (stdSimplex.isTerminalObj₀.from X) (coeffMod p) (n + 2)) :=
    (quasiIsoAt_iff_isIso_homologyMap _ (n + 2)).1 inferInstance
  have hZeroX : IsZero (X.homology (coeffMod p) (n + 2)) :=
    hZeroPt.of_iso (asIso (SSet.homologyMap (stdSimplex.isTerminalObj₀.from X) (coeffMod p) (n + 2)))
  have hIsoNorm : IsIso (HomologicalComplex.homologyMap
      (X.toNormalizedChainComplex (coeffMod p)) (n + 2)) :=
    (quasiIsoAt_iff_isIso_homologyMap _ (n + 2)).1 inferInstance
  have hZeroNorm : IsZero ((X.normalizedChainComplex (coeffMod p)).homology (n + 2)) :=
    hZeroX.of_iso (asIso (HomologicalComplex.homologyMap
      (X.toNormalizedChainComplex (coeffMod p)) (n + 2))).symm
  intro γ
  obtain ⟨q, rfl⟩ := SimplicialHomotopyGroup.mk_surjective γ
  let σ : X _⦋n + 2⦌ := SSet.yonedaEquiv q.map
  have hmk : LocalizedModule.mk (classCochain x hX σ) (1 : powersSubmonoid p) = 0 := by
    rw [← hurewiczRetraction_on_simplex p x hX σ]
    have h0 : hurewiczRetraction p x hX = 0 := hZeroNorm.eq_of_src _ _
    simp [h0]
  have hclass : classCochain x hX σ = Additive.ofMul (SimplicialHomotopyGroup.mk q) := by
    simp [classCochain, σ, ptSimplexOf_yonedaEquiv]
  rw [hclass] at hmk
  obtain ⟨k, hk⟩ := pPower_zsmul_eq_zero_of_mk_eq_zero hmk
  refine ⟨k, ?_⟩
  have hpow : Additive.ofMul ((SimplicialHomotopyGroup.mk q) ^ (p ^ k)) =
      (0 : Additive (SimplicialHomotopyGroup X (n + 2) x)) := by
    rw [ofMul_pow, ← natCast_zsmul, Nat.cast_pow]
    exact hk
  exact Additive.ofMul.injective (by rw [hpow, ofMul_one])

end FirstNonvanishingHurewicz

/-! ## Section 3: Connected-cover specialization via `eilenbergSubcomplex` -/

/-- For any `(n + 1)`-connected Kan complex `F` (i.e. `F ⟶ Δ[0]` lifts against `(∂Δ[j]).ι` for
all `j ≤ n + 2`) that is `ℤ[1/p]`-acyclic, every element of `π_{n+2}(F, x₀)` has `p`-power
order. Uses `eilenbergSubcomplex (n + 2) F x₀` and `#4778`'s
`quasiIso_chainComplexMap_of_hasSimplicialHomotopyInverse`. -/
theorem firstNonvanishing_pPowerTorsion_of_boundaryLifting
    {p n : ℕ} {F : SSet.{0}} [F.KanComplex] (x₀ : F _⦋0⦌)
    (hLift : ∀ j : ℕ, j ≤ n + 2 →
      HasLiftingProperty (SSet.boundary.{0} j).ι (stdSimplex.isTerminalObj₀.from F))
    [QuasiIso (SSet.chainComplexMap (stdSimplex.isTerminalObj₀.from F) (coeffMod p))] :
    ∀ γ : SimplicialHomotopyGroup F (n + 2) x₀, ∃ k : ℕ, γ ^ (p ^ k) = 1 := by
  let E := eilenbergSubcomplex (n + 2) F x₀
  let e₀ := eilenbergBasepoint (n + 2) F x₀
  have hInv : LeanFormalizations.Quasicategories.HasSimplicialHomotopyInverse E.ι :=
    hasSimplicialHomotopyInverse_eilenbergSubcomplex_ι (by omega) x₀ hLift
  have hQIE : QuasiIso (SSet.chainComplexMap E.ι (coeffMod p)) :=
    quasiIso_chainComplexMap_of_hasSimplicialHomotopyInverse (coeffMod p) hInv
  have hComp : E.ι ≫ stdSimplex.isTerminalObj₀.from F =
      stdSimplex.isTerminalObj₀.from (E : SSet.{0}) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have hQITerm : QuasiIso (SSet.chainComplexMap (stdSimplex.isTerminalObj₀.from (E : SSet.{0}))
      (coeffMod p)) := by
    rw [← hComp]
    change QuasiIso (((SSet.chainComplexFunctor _).obj (coeffMod p)).map
      (E.ι ≫ stdSimplex.isTerminalObj₀.from F))
    rw [Functor.map_comp]
    exact quasiIso_comp (SSet.chainComplexMap E.ι (coeffMod p))
      (SSet.chainComplexMap (stdSimplex.isTerminalObj₀.from F) (coeffMod p))
  have hTorE := firstNonvanishing_pPowerTorsion_of_quasiIso_chainComplexMap p e₀
    (fun _ hd ↦ subsingleton_eilenbergSubcomplex_obj (n + 2) F x₀ hd)
  have hBij : Function.Bijective (SimplicialHomotopyGroup.map (n := n + 2) (x := e₀) E.ι x₀ rfl) :=
    SimplicialHomotopyGroup.map_bijective_of_hasSimplicialHomotopyInverse (x := e₀) hInv x₀ rfl
  intro γ
  obtain ⟨α, rfl⟩ := hBij.surjective γ
  obtain ⟨k, hk⟩ := hTorE α
  refine ⟨k, ?_⟩
  change (SimplicialHomotopyGroup.mapMonoidHom (n := n + 1) E.ι x₀ rfl α) ^ (p ^ k) = 1
  rw [← map_pow, hk]
  exact _root_.map_one _

/-! ## Section 4: One-step Whitehead-tower acyclicity descent via `#4778` -/

/-- The Whitehead connected-cover pullback of `coboundaryToCocycles π (n + 1)` along
`EilenbergMacLaneComparison.classMap y hY : Y ⟶ K(π, n + 2)`. -/
abbrev whiteheadNext {n : ℕ} {Y : SSet.{0}} [Y.KanComplex] (y : Y _⦋0⦌)
    (hY : ∀ d, d < n + 2 → Subsingleton (Y _⦋d⦌)) : SSet.{0} :=
  pullback (classMap y hY)
    (coboundaryToCocycles (Additive (SimplicialHomotopyGroup Y (n + 2) y)) (n + 1))

/-- The canonical projection `whiteheadNext y hY ⟶ Y`. -/
abbrev whiteheadProj {n : ℕ} {Y : SSet.{0}} [Y.KanComplex] (y : Y _⦋0⦌)
    (hY : ∀ d, d < n + 2 → Subsingleton (Y _⦋d⦌)) : whiteheadNext y hY ⟶ Y :=
  pullback.fst (classMap y hY)
    (coboundaryToCocycles (Additive (SimplicialHomotopyGroup Y (n + 2) y)) (n + 1))

/-- `whiteheadProj y hY` is a Kan fibration. -/
instance fibration_whiteheadProj {n : ℕ} {Y : SSet.{0}} [Y.KanComplex] (y : Y _⦋0⦌)
    (hY : ∀ d, d < n + 2 → Subsingleton (Y _⦋d⦌)) :
    Fibration (whiteheadProj y hY) := by
  have hpb : IsPullback
      (pullback.snd (classMap y hY)
        (coboundaryToCocycles (Additive (SimplicialHomotopyGroup Y (n + 2) y)) (n + 1)))
      (whiteheadProj y hY)
      (coboundaryToCocycles (Additive (SimplicialHomotopyGroup Y (n + 2) y)) (n + 1))
      (classMap y hY) :=
    (IsPullback.of_hasPullback _ _).flip
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B i hi
  have : HasLiftingProperty i
      (coboundaryToCocycles (Additive (SimplicialHomotopyGroup Y (n + 2) y)) (n + 1)) :=
    (SSet.modelCategoryQuillen.fibration_iff _).1 inferInstance i hi
  exact hpb.hasLiftingProperty i

/-- Every strict vertex fiber `pullback (whiteheadProj y hY) b` is isomorphic over `Δ[0]` to
`K(π_{n+2}(Y, y), n + 1)`. -/
def whiteheadVertexFiberIso {n : ℕ} {Y : SSet.{0}} [Y.KanComplex] (y : Y _⦋0⦌)
    (hY : ∀ d, d < n + 2 → Subsingleton (Y _⦋d⦌)) (b : (Δ[0] : SSet.{0}) ⟶ Y) :
    pullback (whiteheadProj y hY) b ≅
      (cocycles (Additive (SimplicialHomotopyGroup Y (n + 2) y)) (n + 1) : SSet.{0}) := by
  let π := Additive (SimplicialHomotopyGroup Y (n + 2) y)
  have hb : b ≫ classMap y hY = SSet.const (zeroVertex π (n + 2)) :=
    stdSimplex_hom_eq (subsingleton_cocycles_obj (by omega)) _ _
  have h1 : IsPullback (pullback.fst (whiteheadProj y hY) b) (pullback.snd (whiteheadProj y hY) b)
      (whiteheadProj y hY) b := IsPullback.of_hasPullback _ _
  have h2 : IsPullback (pullback.snd (classMap y hY) (coboundaryToCocycles π (n + 1)))
      (whiteheadProj y hY) (coboundaryToCocycles π (n + 1)) (classMap y hY) :=
    (IsPullback.of_hasPullback _ _).flip
  have hpaste : IsPullback
      (pullback.fst (whiteheadProj y hY) b ≫
        pullback.snd (classMap y hY) (coboundaryToCocycles π (n + 1)))
      (pullback.snd (whiteheadProj y hY) b)
      (coboundaryToCocycles π (n + 1))
      (SSet.const (zeroVertex π (n + 2))) := by
    rw [← hb]
    exact h1.paste_horiz h2
  exact hpaste.isoIsPullback _ _ (isPullback_cocycles (A := π) (n + 1))

/-- **Whitehead-tower acyclicity step consuming `#4778`.**
Given an `(n + 1)`-reduced `ℤ[1/p]`-acyclic Kan complex `Y`, Part 1 proves `π_{n+2}(Y, y)` is
elementwise `p`-primary torsion; feeding that proof into the separate localized
Eilenberg–MacLane acyclicity interface `hEM` yields `ℤ[1/p]`-acyclicity of `whiteheadNext y hY`
directly from `#4778` (`quasiIso_chainComplexMap_of_kanFibration_acyclicFibers`). -/
theorem quasiIso_whiteheadNext_of_localizedEM
    {p n : ℕ} {Y : SSet.{0}} [Y.KanComplex] (y : Y _⦋0⦌)
    (hY : ∀ d, d < n + 2 → Subsingleton (Y _⦋d⦌))
    [QuasiIso (SSet.chainComplexMap (stdSimplex.isTerminalObj₀.from Y) (coeffMod p))]
    (hEM : (∀ γ : SimplicialHomotopyGroup Y (n + 2) y, ∃ k : ℕ, γ ^ (p ^ k) = 1) →
      QuasiIso (SSet.chainComplexMap
        (stdSimplex.isTerminalObj₀.from
          (cocycles (Additive (SimplicialHomotopyGroup Y (n + 2) y)) (n + 1) : SSet.{0}))
        (coeffMod p))) :
    QuasiIso (SSet.chainComplexMap
      (stdSimplex.isTerminalObj₀.from (whiteheadNext y hY)) (coeffMod p)) := by
  have hTor := firstNonvanishing_pPowerTorsion_of_quasiIso_chainComplexMap p y hY
  have hK : QuasiIso (SSet.chainComplexMap
      (stdSimplex.isTerminalObj₀.from
        (cocycles (Additive (SimplicialHomotopyGroup Y (n + 2) y)) (n + 1) : SSet.{0}))
      (coeffMod p)) := hEM hTor
  have hq : QuasiIso (SSet.chainComplexMap (whiteheadProj y hY) (coeffMod p)) := by
    refine quasiIso_chainComplexMap_of_kanFibration_acyclicFibers (coeffMod p)
      (whiteheadProj y hY) fun b ↦ ?_
    let e := whiteheadVertexFiberIso y hY b
    have he : e.hom ≫ stdSimplex.isTerminalObj₀.from _ = pullback.snd (whiteheadProj y hY) b :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← he]
    change QuasiIso (((SSet.chainComplexFunctor _).obj (coeffMod p)).map
      (e.hom ≫ stdSimplex.isTerminalObj₀.from _))
    rw [Functor.map_comp]
    have : IsIso (SSet.chainComplexMap e.hom (coeffMod p)) :=
      inferInstanceAs (IsIso (((SSet.chainComplexFunctor _).obj (coeffMod p)).map e.hom))
    exact quasiIso_comp (SSet.chainComplexMap e.hom (coeffMod p))
      (SSet.chainComplexMap (stdSimplex.isTerminalObj₀.from _) (coeffMod p))
  have hterm : whiteheadProj y hY ≫ stdSimplex.isTerminalObj₀.from Y =
      stdSimplex.isTerminalObj₀.from (whiteheadNext y hY) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [← hterm]
  change QuasiIso (((SSet.chainComplexFunctor _).obj (coeffMod p)).map
    (whiteheadProj y hY ≫ stdSimplex.isTerminalObj₀.from Y))
  rw [Functor.map_comp]
  exact quasiIso_comp (SSet.chainComplexMap (whiteheadProj y hY) (coeffMod p))
    (SSet.chainComplexMap (stdSimplex.isTerminalObj₀.from Y) (coeffMod p))

end

end WhiteheadHurewiczProbe
