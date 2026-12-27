import Integration
import EMLocalized
import FirstStage
import LocalizedAugmentation
import HigherToposTheory.Chapter1.CWSpacesModelEquivalence

/-!
# Joint Torsion Consumer for HTT Warning 7.2.2.31

Downstream interoperability consumer assembling the newly verified torsion ingredients on one
unified pin (Book candidate `#4778` + Shared `#1177` + Book `#4776` + CW/collar/Wieland providers):

1. **Discharges `hEM` in `WhiteheadHurewiczProbe.quasiIso_whiteheadNext_of_localizedEM`** via
   `HigherEMFibers.quasiIso_chainComplexMap_cocycles_pPrimary`, exposing `quasiIso_whiteheadNext`
   (and concrete `p = 2`) with NO `hEM` hypothesis.
2. **Connects `LocalizedAugmentationProbe` + `SimplyConnectedSpace` on the literal
   `WielandPowerAttachment.space p`** to the first Whitehead/Hurewicz stage:
   - discharges boundary lifting `(∂Δ[j]).ι` for `j ≤ 2` on `TopCat.toSSet.obj (WielandPowerAttachment.space p)`
     directly from `SimplyConnectedSpace`,
   - proves **unconditionally** that the entire second simplicial homotopy group
     `SimplicialHomotopyGroup (TopCat.toSSet.obj (WielandPowerAttachment.space p)) 2 x₀`
     is elementwise `p`-primary torsion (`simplicial_pi2_pPowerTorsion`, with concrete `p = 2` test),
   - proves **unconditionally** that the first Whitehead connected cover `whiteheadNext` of the
     1-reduced Eilenberg subcomplex `eilenbergSubcomplex 2 (TopCat.toSSet.obj (WielandPowerAttachment.space p)) x₀`
     is `ℤ[1/p]`-acyclic (`quasiIso_firstWhiteheadNext_wieland`, with concrete `p = 2` test).
3. **Connects directly to `WielandCoefficientIntegration.obstruction`**, identifying the exact
   remaining gaps preventing supplying `hx_ge2` (without reimplementing `whitehead-assembly` or
   `power-compatibility`, and without claiming `hS`):
   - `hHigherSimplicial` (`whitehead-assembly`): all-degree (`≥ 3`) simplicial Whitehead induction,
   - `hPowerTransport` (`power-compatibility`): power/multiplication transport from
     `SimplicialHomotopyGroup (cgSingular.obj (coefficient p)) (j + 2)` to Mathlib's topological
     `π_ (j + 2) (cgForgetToTop.obj (coefficient p))`.
-/

open CategoryTheory Limits Opposite SSet Simplicial HomotopicalAlgebra
open SSet.HomotopyCategory (homMk)
open HigherToposTheory HigherToposTheory.SphereAttachment
open HigherToposTheory.WielandProfiniteSite HigherToposTheory.PointedCompactOpen
open HigherToposTheory.SimplicialEilenbergMacLane HigherToposTheory.EilenbergMacLaneComparison
open LeanFormalizations.Quasicategories (IsFinal boundaryLastVertex)
open EMFiberFeasibility HigherEMFibers WhiteheadHurewiczProbe
open WielandCoefficientIntegration
open scoped Simplicial Topology unitInterval

namespace JointTorsionConsumer

noncomputable section

/-! ## Section 1: Discharging `hEM` in `WhiteheadHurewiczProbe.quasiIso_whiteheadNext_of_localizedEM` -/

/-- The `ℤ[1/p]` module coefficient objects used by `FirstStage`, `EMLocalized`, and
`LocalizedAugmentation` are definitionally equal. -/
theorem coeffMod_eq_intAwayModule (p : ℕ) :
    WhiteheadHurewiczProbe.coeffMod p = EMFiberFeasibility.intAwayModule p :=
  rfl

theorem localizedAugIntAwayModule_eq_intAwayModule (p : ℕ) :
    LocalizedAugmentationProbe.intAwayModule p = EMFiberFeasibility.intAwayModule p :=
  rfl

/-- **Discharged Whitehead-tower acyclicity step (no `hEM` hypothesis):**
for any prime `p`, any `n : ℕ`, and any `(n + 1)`-reduced `ℤ[1/p]`-acyclic Kan complex `Y`,
`HigherEMFibers.quasiIso_chainComplexMap_cocycles_pPrimary` discharges the `hEM` hypothesis of
`WhiteheadHurewiczProbe.quasiIso_whiteheadNext_of_localizedEM`, yielding `ℤ[1/p]`-acyclicity of
`whiteheadNext y hY` directly from the geometric hypotheses on `Y`. -/
theorem quasiIso_whiteheadNext
    {p n : ℕ} [Fact p.Prime] {Y : SSet.{0}} [Y.KanComplex] (y : Y _⦋0⦌)
    (hY : ∀ d, d < n + 2 → Subsingleton (Y _⦋d⦌))
    [QuasiIso (SSet.chainComplexMap (stdSimplex.isTerminalObj₀.from Y) (intAwayModule p))] :
    QuasiIso (SSet.chainComplexMap
      (stdSimplex.isTerminalObj₀.from (whiteheadNext y hY)) (intAwayModule p)) := by
  refine quasiIso_whiteheadNext_of_localizedEM (p := p) y hY ?_
  intro hTor
  have hAdd : ∀ a : Additive (SimplicialHomotopyGroup Y (n + 2) y), ∃ k : ℕ, p ^ k • a = 0 := by
    intro a
    obtain ⟨k, hk⟩ := hTor (Additive.toMul a)
    refine ⟨k, ?_⟩
    have hpow : Additive.ofMul ((Additive.toMul a) ^ (p ^ k)) =
        Additive.ofMul (1 : SimplicialHomotopyGroup Y (n + 2) y) := congrArg Additive.ofMul hk
    simpa only [ofMul_pow, ofMul_toMul, ofMul_one] using hpow
  exact quasiIso_chainComplexMap_cocycles_pPrimary (p := p) hAdd n _

/-- Concrete prime `p = 2` instantiation of the `hEM`-free Whitehead acyclicity step. -/
theorem quasiIso_whiteheadNext_p2
    {n : ℕ} {Y : SSet.{0}} [Y.KanComplex] (y : Y _⦋0⦌)
    (hY : ∀ d, d < n + 2 → Subsingleton (Y _⦋d⦌))
    [QuasiIso (SSet.chainComplexMap (stdSimplex.isTerminalObj₀.from Y) (intAwayModule 2))] :
    QuasiIso (SSet.chainComplexMap
      (stdSimplex.isTerminalObj₀.from (whiteheadNext y hY)) (intAwayModule 2)) :=
  quasiIso_whiteheadNext (p := 2) y hY

/-! ## Section 2: Simple connectivity → boundary lifting (`j ≤ 2`) and literal first-stage torsion -/

section BoundaryLifting

private theorem subsingleton_pi1_of_simplyConnected {X : Type*} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) :
    Subsingleton (π_ 1 X x) := by
  obtain ⟨h⟩ := ((simply_connected_iff_unique_homotopic X).mp inferInstance).2 x x
  have : Subsingleton (FundamentalGroup X x) :=
    ⟨fun a b => by
      cases a
      cases b
      exact congrArg _ ((h.uniq _).trans (h.uniq _).symm)⟩
  exact (HomotopyGroup.pi1EquivFundamentalGroup (X := X) (x := x)).injective.subsingleton

private theorem hasLiftingProperty_boundary_zero {F : SSet.{0}} (x₀ : F _⦋0⦌) :
    HasLiftingProperty (SSet.boundary.{0} 0).ι (stdSimplex.isTerminalObj₀.from F) := by
  refine ⟨fun {a b} _ => ?_⟩
  refine CommSq.HasLift.mk' ⟨SSet.const x₀, ?_, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hInit : IsInitial ((∂Δ[0] : (Δ[0] : SSet.{0}).Subcomplex) : SSet.{0}) :=
    SSet.boundary_zero.{0} ▸ SSet.Subcomplex.isInitialBot
  exact hInit.hom_ext _ _

private theorem hasLiftingProperty_boundary_one_toSSet {X : TopCat.{0}} [PathConnectedSpace X] :
    HasLiftingProperty (SSet.boundary.{0} 1).ι
      (stdSimplex.isTerminalObj₀.from (TopCat.toSSet.obj X)) := by
  refine ⟨fun {a b} _ => ?_⟩
  let v₀ : (∂Δ[1] : SSet.{0}) _⦋0⦌ :=
    ⟨stdSimplex.obj₀Equiv.symm 0, by rw [SSet.boundary_obj_eq_univ 0 1 (by omega)]; trivial⟩
  let v₁ : (∂Δ[1] : SSet.{0}) _⦋0⦌ :=
    ⟨stdSimplex.obj₀Equiv.symm 1, by rw [SSet.boundary_obj_eq_univ 0 1 (by omega)]; trivial⟩
  let y₀ : X := TopCat.toSSetObj₀Equiv (a.app (op ⦋0⦌) v₀)
  let y₁ : X := TopCat.toSSetObj₀Equiv (a.app (op ⦋0⦌) v₁)
  let γ : Path y₀ y₁ := PathConnectedSpace.somePath y₀ y₁
  let coord : C(SimplexCategory.toTop.{0}.obj ⦋1⦌, I) :=
    ⟨fun p => ⟨p.down.weights 1, p.down.nonneg 1, by
        have hsum : p.down.weights 0 + p.down.weights 1 = 1 := by
          have ht := p.down.total
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at ht
          exact ht
        have h0 : (0 : ℝ) ≤ p.down.weights 0 := p.down.nonneg 0
        linarith⟩,
      Continuous.subtype_mk
        ((Convexity.StdSimplex.continuous_weights_apply (R := ℝ) (1 : Fin 2)).comp
          continuous_uliftDown) _⟩
  let s1 : (TopCat.toSSet.obj X) _⦋1⦌ :=
    ULift.up (TopCat.ofHom (γ.toContinuousMap.comp coord))
  refine CommSq.HasLift.mk' ⟨SSet.yonedaEquiv.symm s1, ?_, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  refine SSet.boundary.hom_ext fun j => ?_
  rw [← Category.assoc, SSet.boundary.ι_ι]
  apply SSet.yonedaEquiv.injective
  apply TopCat.toSSetObj₀Equiv.injective
  have hface : SSet.yonedaEquiv (stdSimplex.δ j ≫ SSet.yonedaEquiv.symm s1) =
      (TopCat.toSSet.obj X).δ j s1 := by
    change ((TopCat.toSSet.obj X).map (SimplexCategory.δ j).op) s1 = _
    rfl
  rw [hface]
  fin_cases j
  · dsimp only
    have hδ₀ : TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj X).δ (0 : Fin 2) s1) = y₁ := by
      have hdef0 : (default : Convexity.StdSimplex ℝ (Fin 1)).weights 0 = 1 := by
        have ht := (default : Convexity.StdSimplex ℝ (Fin 1)).total
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_one] at ht
        exact ht
      have h1 : ((SimplexCategory.toTop.{0}.map (SimplexCategory.δ (0 : Fin 2)) default).down).1 1 = 1 := by
        change (Convexity.StdSimplex.map (SimplexCategory.δ (0 : Fin 2)).toOrderHom
          (default : Convexity.StdSimplex ℝ (Fin 1))).weights 1 = 1
        simp only [Convexity.StdSimplex.map, SimplexCategory.δ]
        change (Finsupp.mapDomain Fin.succ (default : Convexity.StdSimplex ℝ (Fin 1)).weights) 1 = 1
        have hdef : (default : Convexity.StdSimplex ℝ (Fin 1)).weights = Finsupp.single 0 1 := by
          apply Finsupp.ext
          intro i
          fin_cases i
          exact hdef0.trans (Finsupp.single_eq_same).symm
        rw [hdef, Finsupp.mapDomain_single]
        simp
      change γ ⟨((SimplexCategory.toTop.{0}.map (SimplexCategory.δ (0 : Fin 2)) default).down).1 1, _⟩ = y₁
      convert γ.target using 2
      exact Subtype.ext h1
    have ha₀ : SSet.yonedaEquiv (SSet.boundary.ι (0 : Fin 2) ≫ a) = a.app (op ⦋0⦌) v₁ := by
      rw [SSet.yonedaEquiv_comp]
      congr 1
      apply Subtype.ext
      apply stdSimplex.obj₀Equiv.injective
      rfl
    change TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj X).δ (0 : Fin 2) s1) =
      TopCat.toSSetObj₀Equiv (SSet.yonedaEquiv (SSet.boundary.ι (0 : Fin 2) ≫ a))
    rw [hδ₀, ha₀]
  · dsimp only
    have hδ₁ : TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj X).δ (1 : Fin 2) s1) = y₀ := by
      have h0 : ((SimplexCategory.toTop.{0}.map (SimplexCategory.δ (1 : Fin 2)) default).down).1 1 = 0 := by
        change (Convexity.StdSimplex.map (SimplexCategory.δ (1 : Fin 2)).toOrderHom
          (default : Convexity.StdSimplex ℝ (Fin 1))).weights 1 = 0
        change (Finsupp.mapDomain (Fin.succAbove (1 : Fin 2))
          (default : Convexity.StdSimplex ℝ (Fin 1)).weights) 1 = 0
        exact Finsupp.mapDomain_of_notMem_range _ _ (by
          rintro ⟨i, hi⟩
          fin_cases i
          exact absurd hi (by decide))
      change γ ⟨((SimplexCategory.toTop.{0}.map (SimplexCategory.δ (1 : Fin 2)) default).down).1 1, _⟩ = y₀
      convert γ.source using 2
      exact Subtype.ext h0
    have ha₁ : SSet.yonedaEquiv (SSet.boundary.ι (1 : Fin 2) ≫ a) = a.app (op ⦋0⦌) v₀ := by
      rw [SSet.yonedaEquiv_comp]
      congr 1
      apply Subtype.ext
      apply stdSimplex.obj₀Equiv.injective
      rfl
    change TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj X).δ (1 : Fin 2) s1) =
      TopCat.toSSetObj₀Equiv (SSet.yonedaEquiv (SSet.boundary.ι (1 : Fin 2) ≫ a))
    rw [hδ₁, ha₁]

private theorem hasLiftingProperty_boundary_two_cgSingular
    (Y : CompactlyGeneratedWeakHausdorff.{0}) [SimplyConnectedSpace Y.obj] :
    HasLiftingProperty (SSet.boundary.{0} 2).ι
      (stdSimplex.isTerminalObj₀.from (cgSingular.obj Y)) := by
  let : (cgSingular.obj Y).KanComplex := CWSpacesModelEquivalence.cgSingular_kanComplex Y
  refine ⟨fun {a b} _ => ?_⟩
  let y : (cgSingular.obj Y) _⦋0⦌ := a.app (op ⦋0⦌) (boundaryLastVertex 1)
  have hsubTop : Subsingleton (π_ 1 Y.obj (TopologicalCategory.singularVertexEquiv Y y)) :=
    subsingleton_pi1_of_simplyConnected _
  have hsubSimp : Subsingleton (SimplicialHomotopyGroup (cgSingular.obj Y) 1 y) :=
    (singularHomotopyGroupEquiv 0 Y y).injective.subsingleton
  have hc : (SSet.const y : (∂Δ[2] : SSet.{0}) ⟶ cgSingular.obj Y).app (op ⦋0⦌)
      (boundaryLastVertex 1) = y := by
    change ((cgSingular.obj Y).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op) y = y
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌)]
    simp
  have heqClass : SimplicialHomotopyGroup.sphereClass a rfl =
      SimplicialHomotopyGroup.sphereClass
        (SSet.const y : (∂Δ[2] : SSet.{0}) ⟶ cgSingular.obj Y) hc :=
    hsubSimp.elim _ _
  obtain ⟨hH_simp, _⟩ := (sphereClass_eq_iff_exists_pointedHomotopy (n := 1) rfl hc).mp heqClass
  have hcls : simplicialMapClass a = simplicialMapClass (SSet.const y) :=
    (simplicialMapClass_eq_iff_homotopy a (SSet.const y)).2 ⟨hH_simp⟩
  obtain ⟨s2, hs2⟩ := (exists_simplex_extension_iff_simplicialMapClass_eq_const a).2 ⟨y, hcls⟩
  exact CommSq.HasLift.mk' ⟨s2, hs2, stdSimplex.isTerminalObj₀.hom_ext _ _⟩

/-- **Boundary lifting (`j ≤ 2`) from simple connectivity:**
for any small CGWH space `Y` with `[SimplyConnectedSpace Y.obj]`, its singular complex
`TopCat.toSSet.obj (cgForgetToTop.obj Y)` lifts against `(∂Δ[j]).ι` for all `j ≤ 2`. -/
theorem hasLiftingProperty_boundary_of_simplyConnected
    (Y : CompactlyGeneratedWeakHausdorff.{0}) [SimplyConnectedSpace Y.obj] :
    ∀ j : ℕ, j ≤ 2 →
      HasLiftingProperty (SSet.boundary.{0} j).ι
        (stdSimplex.isTerminalObj₀.from (TopCat.toSSet.obj (cgForgetToTop.obj Y))) := by
  intro j hj
  match j with
  | 0 =>
    obtain ⟨y₀⟩ : Nonempty Y.obj := inferInstance
    exact hasLiftingProperty_boundary_zero (TopCat.toSSetObj₀Equiv.symm y₀)
  | 1 =>
    have : PathConnectedSpace (cgForgetToTop.obj Y) := inferInstanceAs (PathConnectedSpace Y.obj)
    exact hasLiftingProperty_boundary_one_toSSet
  | 2 =>
    have hCG := hasLiftingProperty_boundary_two_cgSingular Y
    let e := cgSingularIso.app Y
    refine ⟨fun {a b} _ => ?_⟩
    have sqCG : CommSq (a ≫ e.inv) (SSet.boundary.{0} 2).ι
        (stdSimplex.isTerminalObj₀.from (cgSingular.obj Y)) b :=
      ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    refine CommSq.HasLift.mk' ⟨sqCG.lift ≫ e.hom, ?_, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    rw [← Category.assoc, sqCG.fac_left, Category.assoc, e.inv_hom_id]
    exact Category.comp_id a
  | n + 3 => omega

end BoundaryLifting

/-! ## Section 3: Literal geometric coefficient `WielandPowerAttachment.space p` —
first-stage simplicial `π₂` torsion and `ℤ[1/p]`-acyclic Whitehead cover -/

/-- The singular complex of the literal Wieland power attachment `WielandPowerAttachment.space p`. -/
abbrev wielandSing (p : ℕ) : SSet.{0} :=
  TopCat.toSSet.obj (WielandPowerAttachment.space p)

/-- The canonical basepoint vertex in `wielandSing p` corresponding to `basepoint p`. -/
abbrev wielandSingBasepoint (p : ℕ) : (wielandSing p) _⦋0⦌ :=
  TopCat.toSSetObj₀Equiv.symm (basepoint p)

/-- The corresponding vertex in `cgSingular.obj (coefficient p)` under `cgSingularIso`. -/
abbrev wielandCGBasepoint (p : ℕ) : (cgSingular.obj (coefficient p)) _⦋0⦌ :=
  (cgSingularIso.inv.app (coefficient p)).app (op ⦋0⦌) (wielandSingBasepoint p)

theorem singularVertexEquiv_wielandCGBasepoint (p : ℕ) :
    TopologicalCategory.singularVertexEquiv (coefficient p) (wielandCGBasepoint p) =
      basepoint p := by
  let e : cgSingular.obj (coefficient p) ≅ wielandSing p := cgSingularIso.app (coefficient p)
  have hid : ((e.inv ≫ e.hom).app (op ⦋0⦌)) (wielandSingBasepoint p) = wielandSingBasepoint p := by
    rw [e.inv_hom_id]
    rfl
  change TopCat.toSSetObj₀Equiv (((e.inv ≫ e.hom).app (op ⦋0⦌)) (wielandSingBasepoint p)) =
    basepoint p
  rw [hid]
  exact TopCat.toSSetObj₀Equiv.apply_symm_apply (basepoint p)

/-- Boundary lifting (`j ≤ 2`) for the singular complex of the literal Wieland power attachment,
discharged unconditionally from `simplyConnectedSpace_coefficient`. -/
theorem hasLiftingProperty_boundary_wieland (p : ℕ) :
    ∀ j : ℕ, j ≤ 2 →
      HasLiftingProperty (SSet.boundary.{0} j).ι
        (stdSimplex.isTerminalObj₀.from (wielandSing p)) := by
  have : SimplyConnectedSpace (coefficient p).obj :=
    simplyConnectedSpace_coefficient p
  exact hasLiftingProperty_boundary_of_simplyConnected (coefficient p)

/-- `ℤ[1/p]`-acyclicity (all degrees including `H₀`) of the literal singular complex `wielandSing p`,
imported directly from `LocalizedAugmentationProbe`. -/
theorem quasiIso_wielandSing_intAway (p : ℕ) [Fact p.Prime] :
    QuasiIso (SSet.chainComplexMap
      (stdSimplex.isTerminalObj₀.from (wielandSing p)) (intAwayModule p)) :=
  LocalizedAugmentationProbe.quasiIso_chainComplexMap_toSSet_wielandPowerAttachment_intAwayModule p
    (Fact.out : p.Prime).one_le _

/-- **Unconditional degree-2 simplicial `p`-primary torsion on the literal power attachment:**
for every prime `p`, EVERY element of `SimplicialHomotopyGroup (TopCat.toSSet.obj (WielandPowerAttachment.space p)) 2 x₀`
is killed by a power of `p`. Combines `LocalizedAugmentationProbe`, `SimplyConnectedSpace`,
and `WhiteheadHurewiczProbe.firstNonvanishing_pPowerTorsion_of_boundaryLifting`. -/
theorem simplicial_pi2_pPowerTorsion (p : ℕ) [Fact p.Prime] :
    letI : (wielandSing p).KanComplex := singularSet_kanComplex _
    ∀ γ : SimplicialHomotopyGroup (wielandSing p) 2 (wielandSingBasepoint p),
      ∃ k : ℕ, γ ^ (p ^ k) = 1 := by
  let : (wielandSing p).KanComplex := singularSet_kanComplex _
  have : QuasiIso (SSet.chainComplexMap
      (stdSimplex.isTerminalObj₀.from (wielandSing p)) (coeffMod p)) :=
    quasiIso_wielandSing_intAway p
  exact firstNonvanishing_pPowerTorsion_of_boundaryLifting (p := p) (n := 0)
    (wielandSingBasepoint p) (hasLiftingProperty_boundary_wieland p)

/-- Concrete `p = 2`, positive-degree (`n = 2`) witness on the literal `WielandPowerAttachment.space 2`. -/
theorem simplicial_pi2_pPowerTorsion_p2 :
    letI : (wielandSing 2).KanComplex := singularSet_kanComplex _
    ∀ γ : SimplicialHomotopyGroup (wielandSing 2) 2 (wielandSingBasepoint 2),
      ∃ k : ℕ, γ ^ (2 ^ k) = 1 :=
  simplicial_pi2_pPowerTorsion 2

/-- The 1-reduced Eilenberg subcomplex of the literal singular complex `wielandSing p`. -/
abbrev wielandEilenbergSub (p : ℕ) : SSet.{0} :=
  (eilenbergSubcomplex 2 (wielandSing p) (wielandSingBasepoint p) : SSet.{0})

/-- The basepoint of `wielandEilenbergSub p`. -/
abbrev wielandEilenbergBasepoint (p : ℕ) : (wielandEilenbergSub p) _⦋0⦌ :=
  eilenbergBasepoint 2 (wielandSing p) (wielandSingBasepoint p)

/-- **Unconditional first Whitehead stage on the literal power attachment (no `hEM` hypothesis):**
on `E₁ = eilenbergSubcomplex 2 (wielandSing p) x₀`, the connected cover `whiteheadNext` killing `π₂`
is `ℤ[1/p]`-acyclic (all degrees including `H₀`). -/
theorem quasiIso_firstWhiteheadNext_wieland (p : ℕ) [Fact p.Prime] :
    letI : (wielandSing p).KanComplex := singularSet_kanComplex _
    have hE : ∀ d, d < 2 → Subsingleton ((wielandEilenbergSub p) _⦋d⦌) :=
      fun _ hd => subsingleton_eilenbergSubcomplex_obj 2 (wielandSing p) (wielandSingBasepoint p) hd
    QuasiIso (SSet.chainComplexMap
      (stdSimplex.isTerminalObj₀.from (whiteheadNext (n := 0) (wielandEilenbergBasepoint p) hE))
      (intAwayModule p)) := by
  let : (wielandSing p).KanComplex := singularSet_kanComplex _
  intro hE
  let E := eilenbergSubcomplex 2 (wielandSing p) (wielandSingBasepoint p)
  have hInv : LeanFormalizations.Quasicategories.HasSimplicialHomotopyInverse E.ι :=
    hasSimplicialHomotopyInverse_eilenbergSubcomplex_ι (by omega)
      (wielandSingBasepoint p) (hasLiftingProperty_boundary_wieland p)
  have hQIE : QuasiIso (SSet.chainComplexMap E.ι (intAwayModule p)) :=
    quasiIso_chainComplexMap_of_hasSimplicialHomotopyInverse (intAwayModule p) hInv
  have hQIF : QuasiIso (SSet.chainComplexMap
      (stdSimplex.isTerminalObj₀.from (wielandSing p)) (intAwayModule p)) :=
    quasiIso_wielandSing_intAway p
  have hComp : E.ι ≫ stdSimplex.isTerminalObj₀.from (wielandSing p) =
      stdSimplex.isTerminalObj₀.from (wielandEilenbergSub p) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have hQITerm : QuasiIso (SSet.chainComplexMap
      (stdSimplex.isTerminalObj₀.from (wielandEilenbergSub p)) (intAwayModule p)) := by
    rw [← hComp]
    change QuasiIso (((SSet.chainComplexFunctor _).obj (intAwayModule p)).map
      (E.ι ≫ stdSimplex.isTerminalObj₀.from (wielandSing p)))
    rw [Functor.map_comp]
    exact quasiIso_comp (SSet.chainComplexMap E.ι (intAwayModule p))
      (SSet.chainComplexMap (stdSimplex.isTerminalObj₀.from (wielandSing p)) (intAwayModule p))
  exact quasiIso_whiteheadNext (p := p) (n := 0) (wielandEilenbergBasepoint p) hE

/-- Concrete `p = 2` test of the unconditional `ℤ[1/2]`-acyclic first Whitehead stage on
`WielandPowerAttachment.space 2`. -/
theorem quasiIso_firstWhiteheadNext_wieland_p2 :
    letI : (wielandSing 2).KanComplex := singularSet_kanComplex _
    have hE : ∀ d, d < 2 → Subsingleton ((wielandEilenbergSub 2) _⦋d⦌) :=
      fun _ hd => subsingleton_eilenbergSubcomplex_obj 2 (wielandSing 2) (wielandSingBasepoint 2) hd
    QuasiIso (SSet.chainComplexMap
      (stdSimplex.isTerminalObj₀.from (whiteheadNext (n := 0) (wielandEilenbergBasepoint 2) hE))
      (intAwayModule 2)) :=
  quasiIso_firstWhiteheadNext_wieland 2

/-! ## Section 4: `cgSingular ≅ TopCat.toSSet` group isomorphism and downstream connection to
`WielandCoefficientIntegration.obstruction` -/

/-- Exact group isomorphism between the simplicial homotopy groups of `cgSingular.obj (coefficient p)`
(used by `#4776`) and `TopCat.toSSet.obj (WielandPowerAttachment.space p)` (used by
`LocalizedAugmentation` and `FirstStage`), induced by `cgSingularIso`. -/
def cgSingularPiMulEquivToSSet (p n : ℕ) :
    letI : (cgSingular.obj (coefficient p)).KanComplex :=
      CWSpacesModelEquivalence.cgSingular_kanComplex (coefficient p)
    letI : (wielandSing p).KanComplex := singularSet_kanComplex _
    SimplicialHomotopyGroup (cgSingular.obj (coefficient p)) (n + 1) (wielandCGBasepoint p) ≃*
      SimplicialHomotopyGroup (wielandSing p) (n + 1) (wielandSingBasepoint p) := by
  letI : (cgSingular.obj (coefficient p)).KanComplex :=
    CWSpacesModelEquivalence.cgSingular_kanComplex (coefficient p)
  letI : (wielandSing p).KanComplex := singularSet_kanComplex _
  let e : cgSingular.obj (coefficient p) ≅ wielandSing p := cgSingularIso.app (coefficient p)
  have hbase : (e.hom.app (op ⦋0⦌)) (wielandCGBasepoint p) = wielandSingBasepoint p := by
    change ((e.inv ≫ e.hom).app (op ⦋0⦌)) (wielandSingBasepoint p) = wielandSingBasepoint p
    rw [e.inv_hom_id]
    rfl
  have hinv : LeanFormalizations.Quasicategories.HasSimplicialHomotopyInverse e.hom :=
    ⟨e.inv,
      ⟨by rw [e.hom_inv_id]; exact SSet.RelativeMorphism.Homotopy.refl _⟩,
      ⟨by rw [e.inv_hom_id]; exact SSet.RelativeMorphism.Homotopy.refl _⟩⟩
  exact MulEquiv.ofBijective
    (SimplicialHomotopyGroup.mapMonoidHom (n := n) e.hom (wielandSingBasepoint p) hbase)
    (SimplicialHomotopyGroup.map_bijective_of_hasSimplicialHomotopyInverse hinv
      (wielandSingBasepoint p) hbase)

/-- Unconditional degree-2 simplicial `p`-primary torsion transported to `cgSingular.obj (coefficient p)`. -/
theorem simplicial_pi2_pPowerTorsion_cgSingular (p : ℕ) [Fact p.Prime] :
    letI : (cgSingular.obj (coefficient p)).KanComplex :=
      CWSpacesModelEquivalence.cgSingular_kanComplex (coefficient p)
    ∀ γ : SimplicialHomotopyGroup (cgSingular.obj (coefficient p)) 2 (wielandCGBasepoint p),
      ∃ k : ℕ, γ ^ (p ^ k) = 1 := by
  let : (cgSingular.obj (coefficient p)).KanComplex :=
    CWSpacesModelEquivalence.cgSingular_kanComplex (coefficient p)
  let : (wielandSing p).KanComplex := singularSet_kanComplex _
  let e := cgSingularPiMulEquivToSSet p 1
  intro γ
  obtain ⟨k, hk⟩ := simplicial_pi2_pPowerTorsion p (e γ)
  refine ⟨k, ?_⟩
  apply e.injective
  rw [map_pow, map_one]
  exact hk

local notation "B" p => nerve (SingleObj (Multiplicative (ZMod p)))
local notation "b" p => nerveVertex (SingleObj.star (Multiplicative (ZMod p)))

/-- **Downstream specialization of `WielandCoefficientIntegration.obstruction`:**
combines the verified `WielandCoefficientIntegration.obstruction` (from `WielandResult.obstruction`
and `#4776`) with the unconditional degree-2 simplicial `p`-primary torsion proved above.

Discharged unconditionally in this consumer:
- `PathConnectedSpace`, `SimplyConnectedSpace`, `CompactSpace`, `T2Space`, finite 3-cell CW,
  finite simplicial model, and exact prime order `p` of `bottomClass p` (`WielandCoefficientIntegration`),
- `π₁ = 1` (degree `1` torsion, both topological and simplicial),
- `ℤ[1/p]`-acyclicity of `wielandSing p` (`LocalizedAugmentationProbe`) and of `whiteheadNext`
  with NO `hEM` hypothesis (`HigherEMFibers.quasiIso_chainComplexMap_cocycles_pPrimary`),
- full degree-2 simplicial `p`-primary torsion (`simplicial_pi2_pPowerTorsion`),
- `MulEquiv` transport between `wielandSing p` and `cgSingular.obj (coefficient p)`.

Exact remaining open interfaces exposed:
- `hS`: pointed Sullivan mapping-space weak homotopy equivalence (Miller input; not claimed),
- `hHigherSimplicial` (owned by `whitehead-assembly`): simplicial `p`-primary torsion in
  degrees `j + 3` (`j ≥ 0`),
- `hPowerTransport` (owned by `power-compatibility`): transport of elementwise `p`-primary
  torsion from `SimplicialHomotopyGroup (cgSingular.obj (coefficient p)) (j + 2)` to Mathlib's
  topological `π_ (j + 2) (cgForgetToTop.obj (coefficient p)) (basepoint p)` (upgrading `#4776`'s
  pointed-set `singularHomotopyGroupEquiv`). -/
theorem obstruction_of_higher_simplicial_torsion_and_power_transport
    (p : ℕ) [Fact p.Prime]
    (hS : IsWeakHomotopyEquivalence
      (TopCat.const (X := basedMaps (PointedCompactOpen.realizedVertex (B p) (b p)) (basepoint p))
        (Y := TopCat.of PUnit.{1}) PUnit.unit).hom)
    (hHigherSimplicial :
      letI : (wielandSing p).KanComplex := singularSet_kanComplex _
      ∀ j : ℕ, ∀ γ : SimplicialHomotopyGroup (wielandSing p) (j + 3) (wielandSingBasepoint p),
        ∃ k : ℕ, γ ^ (p ^ k) = 1)
    (hPowerTransport :
      letI : (cgSingular.obj (coefficient p)).KanComplex :=
        CWSpacesModelEquivalence.cgSingular_kanComplex (coefficient p)
      ∀ j : ℕ,
        (∀ γ : SimplicialHomotopyGroup (cgSingular.obj (coefficient p)) (j + 2)
            (wielandCGBasepoint p),
          ∃ k : ℕ, γ ^ (p ^ k) = 1) →
        (∀ γ : π_ (j + 2) (cgForgetToTop.obj (coefficient p)) (basepoint p),
          ∃ k : ℕ, γ ^ (p ^ k) = 1)) :
    let K := coefficient p
    let YK := cgForgetToTop.obj K
    let C := (wielandInfinitySheaves p : SSet.{1})
    let hd : ConstantDeckDiagonals p YK := (WielandReview.pointed_iff p K (basepoint p)).1 hS
    let e := circleLoopConstantSheafEdge p K hd
    IsIso (homMk (e.map (spaceStalk p))) ∧ IsNConnective ⊤ e ∧ ¬ IsIso (homMk e) ∧
      (∀ U, ¬ simplicialGeometricWeakEquivalences ((circleLoopConstantSingular p YK).app U)) ∧
      hypercompletion C ≠ ⊤ ∧ (∀ n, ¬ IsLocallyOfHomotopyDimensionLE.{0} C n) ∧
      (∃ t : C _⦋0⦌, IsFinal C t ∧ ∀ n : WithBot ℕ, ¬ HasHomotopyDimensionLE C t n) ∧
      ∀ t : C _⦋0⦌, IsFinal C t → ∀ n : WithBot ℕ,
        ∃ (U : C _⦋0⦌) (f : Edge U t),
          IsNConnective (n.map (fun k : ℕ ↦ (k : WithTop ℕ))) f ∧ ¬ Nonempty (Edge t U) := by
  let : (cgSingular.obj (coefficient p)).KanComplex :=
    CWSpacesModelEquivalence.cgSingular_kanComplex (coefficient p)
  let : (wielandSing p).KanComplex := singularSet_kanComplex _
  have hx_ge2 : ∀ j : ℕ,
      ∀ γ : π_ (j + 2) (cgForgetToTop.obj (coefficient p)) (basepoint p),
        ∃ k : ℕ, γ ^ (p ^ k) = 1 := by
    intro j
    apply hPowerTransport j
    cases j with
    | zero =>
      exact simplicial_pi2_pPowerTorsion_cgSingular p
    | succ j =>
      let e := cgSingularPiMulEquivToSSet p (j + 2)
      intro γ
      obtain ⟨k, hk⟩ := hHigherSimplicial j (e γ)
      refine ⟨k, ?_⟩
      apply e.injective
      rw [map_pow, map_one]
      exact hk
  exact WielandCoefficientIntegration.obstruction p hS hx_ge2

/-- Concrete `p = 2` instantiation of the downstream obstruction specialization. -/
theorem obstruction_two_of_higher_simplicial_torsion_and_power_transport
    (hS : IsWeakHomotopyEquivalence
      (TopCat.const (X := basedMaps (PointedCompactOpen.realizedVertex (B 2) (b 2)) (basepoint 2))
        (Y := TopCat.of PUnit.{1}) PUnit.unit).hom)
    (hHigherSimplicial :
      letI : (wielandSing 2).KanComplex := singularSet_kanComplex _
      ∀ j : ℕ, ∀ γ : SimplicialHomotopyGroup (wielandSing 2) (j + 3) (wielandSingBasepoint 2),
        ∃ k : ℕ, γ ^ (2 ^ k) = 1)
    (hPowerTransport :
      letI : (cgSingular.obj (coefficient 2)).KanComplex :=
        CWSpacesModelEquivalence.cgSingular_kanComplex (coefficient 2)
      ∀ j : ℕ,
        (∀ γ : SimplicialHomotopyGroup (cgSingular.obj (coefficient 2)) (j + 2)
            (wielandCGBasepoint 2),
          ∃ k : ℕ, γ ^ (2 ^ k) = 1) →
        (∀ γ : π_ (j + 2) (cgForgetToTop.obj (coefficient 2)) (basepoint 2),
          ∃ k : ℕ, γ ^ (2 ^ k) = 1)) :
    let K := coefficient 2
    let YK := cgForgetToTop.obj K
    let C := (wielandInfinitySheaves 2 : SSet.{1})
    let hd : ConstantDeckDiagonals 2 YK := (WielandReview.pointed_iff 2 K (basepoint 2)).1 hS
    let e := circleLoopConstantSheafEdge 2 K hd
    IsIso (homMk (e.map (spaceStalk 2))) ∧ IsNConnective ⊤ e ∧ ¬ IsIso (homMk e) ∧
      (∀ U, ¬ simplicialGeometricWeakEquivalences ((circleLoopConstantSingular 2 YK).app U)) ∧
      hypercompletion C ≠ ⊤ ∧ (∀ n, ¬ IsLocallyOfHomotopyDimensionLE.{0} C n) ∧
      (∃ t : C _⦋0⦌, IsFinal C t ∧ ∀ n : WithBot ℕ, ¬ HasHomotopyDimensionLE C t n) ∧
      ∀ t : C _⦋0⦌, IsFinal C t → ∀ n : WithBot ℕ,
        ∃ (U : C _⦋0⦌) (f : Edge U t),
          IsNConnective (n.map (fun k : ℕ ↦ (k : WithTop ℕ))) f ∧ ¬ Nonempty (Edge t U) :=
  obstruction_of_higher_simplicial_torsion_and_power_transport 2 hS hHigherSimplicial hPowerTransport

end
end JointTorsionConsumer
