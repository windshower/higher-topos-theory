module

public import HigherToposTheory.Chapter1.EuclideanSpherePower
public import HigherToposTheory.Chapter1.FiniteCWSimplicialModels
public import HigherToposTheory.Chapter1.SingularSphereComparison
public import HigherToposTheory.Chapter1.SingularWeakEquivalences
public import HigherToposTheory.Chapter5.SimplicialCoveringHomology
public import HigherToposTheory.Chapter7.WielandPowerAttachment
public import HigherToposTheory.Chapter7.WielandAttachmentTopology
public import HigherToposTheory.Chapter7.WielandAttachmentCW
import all HigherToposTheory.Chapter1.EuclideanSpherePower
import all HigherToposTheory.Chapter1.WeakHomotopySphere
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
public import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Data.Rat.Init
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels

/-!
# Singular homology of the literal Wieland sphere-power attachment

This probe establishes, unconditionally on the Book's live Lean 4.36 pin:
1. Natural isomorphism `H_n(K; R) ≅ H_n^{sing}(|K|; R)` for every small simplicial set `K`
   and every abelian group `R : AddCommGrpCat.{0}`.
2. Exact singular homology of `EuclideanSphere 2` with arbitrary abelian group coefficients `R`:
   `H_0 ≅ R`, `H_2 ≅ R`, and `H_m = 0` for `m ∉ {0, 2}`.
3. Exact action of the literal based power map `SpherePower.powerMap o k` on singular homology:
   `H_m(powerMap o k; R) = k • 𝟙` for all `m ≥ 1`, `k : ℕ`, and `R : AddCommGrpCat.{0}`.
4. Excision / cofiber exact sequence for the literal pushout `SphereAttachment.space d`,
   reducing its singular homology to `H_2(d; R)`.
5. Complete integral, localized (`ℤ[1/p]`, `ℚ`), and torsion (`ZMod q`) homology of
   `WielandPowerAttachment.space k` with nontrivial discriminating consumers.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology SSet Opposite
open HigherToposTheory HigherToposTheory.SphereAttachment
open scoped Simplicial Topology Topology.Homotopy unitInterval

namespace WielandAttachmentHomologyProbe

noncomputable section

/-- Singular homology in degree `n` with coefficients in `R : AddCommGrpCat.{0}`. -/
abbrev H (R : AddCommGrpCat.{0}) (n : ℕ) : TopCat.{0} ⥤ AddCommGrpCat.{0} :=
  (singularHomologyFunctor AddCommGrpCat.{0} n).obj R

/-! ### Section 1: Simplicial-singular homology bridge and homotopy invariance -/

section SimplicialSingularBridge

/-- Constant classifying map into `BG PUnit.{1}`. -/
private def trivialBGMap (S : SSet.{0}) : S ⟶ BG PUnit.{1} :=
  { app := fun _ => TypeCat.ofHom fun _ =>
      { obj := fun _ => SingleObj.star PUnit.{1}
        map := fun _ => PUnit.unit
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl }
    naturality := fun _ _ _ => by
      ext _
      exact ComposableArrows.ext (fun _ => rfl) (fun _ _ => rfl) }

/-- The trivial-group simplicial cover of `S` is canonically isomorphic to `S`. -/
private def trivialCoverIso {S : SSet.{0}} (α : S ⟶ BG PUnit.{1}) :
    simplicialCover α ≅ S where
  hom :=
    { app := fun _ => TypeCat.ofHom Prod.fst
      naturality := fun _ _ _ => by ext p; rfl }
  inv :=
    { app := fun _ => TypeCat.ofHom fun s => (s, PUnit.unit)
      naturality := fun _ _ _ => by
        ext s
        exact Prod.ext rfl rfl }
  hom_inv_id := by
    ext _ p
    exact Prod.ext rfl rfl
  inv_hom_id := by
    ext _ s
    rfl

/-- Every simplicial geometric weak equivalence into a Kan complex induces a quasi-isomorphism
on simplicial chain complexes with coefficients in any abelian group `R`. -/
theorem quasiIso_chainComplexMap_of_geometricWeakEquivalence (R : AddCommGrpCat.{0})
    {K X : SSet.{0}} [X.KanComplex] {f : K ⟶ X}
    (hf : simplicialGeometricWeakEquivalences f) :
    QuasiIso (SSet.chainComplexMap f R) := by
  have : QuasiIso (SSet.chainComplexMap
      (simplicialCover.map f (trivialBGMap X)) R) :=
    simplicialCover.quasiIso_chainComplexMap_of_geometric R hf (trivialBGMap X)
  let eK := trivialCoverIso (f ≫ trivialBGMap X)
  let eX := trivialCoverIso (trivialBGMap X)
  have hnat : SSet.chainComplexMap (simplicialCover.map f (trivialBGMap X)) R ≫
        SSet.chainComplexMap eX.hom R =
      SSet.chainComplexMap eK.hom R ≫ SSet.chainComplexMap f R := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    rfl
  have : IsIso (SSet.chainComplexMap eK.hom R) :=
    ((SSet.chainComplexFunctor AddCommGrpCat.{0}).obj R).map_isIso eK.hom
  have : IsIso (SSet.chainComplexMap eX.hom R) :=
    ((SSet.chainComplexFunctor AddCommGrpCat.{0}).obj R).map_isIso eX.hom
  have : QuasiIso (SSet.chainComplexMap eK.hom R ≫ SSet.chainComplexMap f R) := by
    rw [← hnat]
    exact quasiIso_comp (SSet.chainComplexMap (simplicialCover.map f (trivialBGMap X)) R)
      (SSet.chainComplexMap eX.hom R)
  exact quasiIso_of_comp_left (SSet.chainComplexMap eK.hom R) (SSet.chainComplexMap f R)

/-- The realization-singular unit `K ⟶ Sing |K|` induces a quasi-isomorphism on chains. -/
instance quasiIso_chainComplexMap_unit (K : SSet.{0}) (R : AddCommGrpCat.{0}) :
    QuasiIso (SSet.chainComplexMap (sSetTopAdj.unit.app K) R) := by
  have : ((SSet.toTop ⋙ TopCat.toSSet).obj K).KanComplex := singularSet_kanComplex |K|
  exact quasiIso_chainComplexMap_of_geometricWeakEquivalence R
    (simplicialGeometricWeakEquivalences_unit K)

/-- Natural isomorphism between simplicial homology of `K` and singular homology of `|K|`. -/
def sSetToSingularIso (K : SSet.{0}) (R : AddCommGrpCat.{0}) (n : ℕ) :
    K.homology R n ≅ (H R n).obj |K| := by
  have hIso : IsIso (SSet.homologyMap (sSetTopAdj.unit.app K) R n) := by
    change IsIso (HomologicalComplex.homologyMap
      (SSet.chainComplexMap (sSetTopAdj.unit.app K) R) n)
    rw [← quasiIsoAt_iff_isIso_homologyMap]
    infer_instance
  exact @asIso _ _ _ _ (SSet.homologyMap (sSetTopAdj.unit.app K) R n) hIso

@[reassoc]
theorem sSetToSingularIso_naturality {K L : SSet.{0}} (f : K ⟶ L)
    (R : AddCommGrpCat.{0}) (n : ℕ) :
    SSet.homologyMap f R n ≫ (sSetToSingularIso L R n).hom =
      (sSetToSingularIso K R n).hom ≫ (H R n).map (SSet.toTop.map f) := by
  change SSet.homologyMap f R n ≫ SSet.homologyMap (sSetTopAdj.unit.app L) R n =
    SSet.homologyMap (sSetTopAdj.unit.app K) R n ≫
      SSet.homologyMap (TopCat.toSSet.map (SSet.toTop.map f)) R n
  rw [← SSet.homologyMap_comp, ← SSet.homologyMap_comp]
  congr 1
  exact sSetTopAdj.unit.naturality f

theorem singularHomology_map_eq_of_homotopic {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (h : f.hom.Homotopic g.hom) (R : AddCommGrpCat.{0}) (n : ℕ) :
    (H R n).map f = (H R n).map g := by
  obtain ⟨H'⟩ := h
  exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor H' R n

theorem isIso_singularHomology_map_of_he {X Y : TopCat.{0}} {f : C(X, Y)}
    (hf : AttachmentHomotopy.HE f) (R : AddCommGrpCat.{0}) (n : ℕ) :
    IsIso ((H R n).map (TopCat.ofHom f)) := by
  obtain ⟨g, hgf, hfg⟩ := hf
  refine ⟨⟨(H R n).map (TopCat.ofHom g), ?_, ?_⟩⟩
  · rw [← CategoryTheory.Functor.map_comp]
    exact (singularHomology_map_eq_of_homotopic (f := TopCat.ofHom (g.comp f))
      (g := 𝟙 X) hgf R n).trans ((H R n).map_id X)
  · rw [← CategoryTheory.Functor.map_comp]
    exact (singularHomology_map_eq_of_homotopic (f := TopCat.ofHom (f.comp g))
      (g := 𝟙 Y) hfg R n).trans ((H R n).map_id Y)

theorem isZero_singularHomology_of_contractible (X : TopCat.{0}) [ContractibleSpace X]
    (R : AddCommGrpCat.{0}) {n : ℕ} (hn : n ≠ 0) :
    IsZero ((H R n).obj X) := by
  obtain ⟨x, ⟨h⟩⟩ := id_nullhomotopic X
  let pt : TopCat.{0} := TopCat.of PUnit
  let p : X ⟶ pt := TopCat.ofHom (ContinuousMap.const X PUnit.unit)
  let s : pt ⟶ X := TopCat.ofHom (ContinuousMap.const pt x)
  have hpt : IsZero ((H R n).obj pt) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace AddCommGrpCat.{0} n R pt hn
  have hid : (H R n).map (p ≫ s) = 𝟙 _ := by
    rw [← (H R n).map_id]
    exact singularHomology_map_eq_of_homotopic ⟨h.symm⟩ R n
  rw [IsZero.iff_id_eq_zero, ← hid, (H R n).map_comp, hpt.eq_of_src ((H R n).map s) 0, comp_zero]

theorem singularHomology_map_const_eq_zero (X Y : TopCat.{0}) (y : Y)
    (R : AddCommGrpCat.{0}) {n : ℕ} (hn : n ≠ 0) :
    (H R n).map (TopCat.ofHom (ContinuousMap.const X y)) = 0 := by
  let pt : TopCat.{0} := TopCat.of PUnit
  let p : X ⟶ pt := TopCat.ofHom (ContinuousMap.const X PUnit.unit)
  let s : pt ⟶ Y := TopCat.ofHom (ContinuousMap.const pt y)
  have hfac : TopCat.ofHom (ContinuousMap.const X y) = p ≫ s := rfl
  have hpt : IsZero ((H R n).obj pt) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace AddCommGrpCat.{0} n R pt hn
  rw [hfac, (H R n).map_comp, hpt.eq_of_src ((H R n).map s) 0, comp_zero]

theorem isZero_sSet_homology_of_contractible_realization (K : SSet.{0})
    (hK : ContractibleSpace |K|) (R : AddCommGrpCat.{0}) {n : ℕ} (hn : n ≠ 0) :
    IsZero (K.homology R n) :=
  (@isZero_singularHomology_of_contractible |K| hK R n hn).of_iso (sSetToSingularIso K R n)

end SimplicialSingularBridge

/-! ### Section 2: Exact singular homology of the Euclidean two-sphere -/

section SphereTwoHomology

private abbrev bdry3 : SSet.{0} := (∂Δ[3] : (Δ[3] : SSet.{0}).Subcomplex).toSSet
private abbrev bdry3Incl : bdry3 ⟶ (Δ[3] : SSet.{0}) :=
  (∂Δ[3] : (Δ[3] : SSet.{0}).Subcomplex).ι

private theorem isIso_normalized_bdry3Incl_f (R : AddCommGrpCat.{0}) {n : ℕ} (hn : n ≠ 3) :
    IsIso ((SSet.normalizedChainComplexMap bdry3Incl R).f n) := by
  by_cases hlt : n < 3
  · have huniv : (∂Δ[3] : (Δ[3] : SSet.{0}).Subcomplex).obj (op ⦋n⦌) = Set.univ :=
      SSet.boundary_obj_eq_univ n 3 hlt
    let cf : Cofan (fun _ : (Δ[3] : SSet.{0}).nonDegenerate n => R) :=
      Cofan.mk ((bdry3.normalizedChainComplex R).X n)
        (fun s => bdry3.ιNormalizedChainComplex ⟨s.1, huniv ▸ Set.mem_univ s.1⟩)
    let inv : ((Δ[3] : SSet.{0}).normalizedChainComplex R).X n ⟶
        (bdry3.normalizedChainComplex R).X n :=
      ((Δ[3] : SSet.{0}).isColimitCofanNormalizedChainComplex R n).desc cf
    refine ⟨⟨inv, ?_, ?_⟩⟩
    · apply bdry3.normalizedChainComplex_hom_ext
      intro x hx
      rw [Category.comp_id, SSet.ι_normalizedChainComplexMap_f_assoc]
      have hx' : x.val ∈ (Δ[3] : SSet.{0}).nonDegenerate n :=
        (SSet.nonDegenerate_iff_of_mono bdry3Incl x).2 hx
      exact ((Δ[3] : SSet.{0}).isColimitCofanNormalizedChainComplex R n).fac cf ⟨⟨x.val, hx'⟩⟩
    · apply (Δ[3] : SSet.{0}).normalizedChainComplex_hom_ext
      intro x hx
      rw [Category.comp_id, ← Category.assoc]
      have hfac : (Δ[3] : SSet.{0}).ιNormalizedChainComplex x ≫ inv =
          bdry3.ιNormalizedChainComplex ⟨x, huniv ▸ Set.mem_univ x⟩ :=
        ((Δ[3] : SSet.{0}).isColimitCofanNormalizedChainComplex R n).fac cf ⟨⟨x, hx⟩⟩
      rw [hfac, SSet.ι_normalizedChainComplexMap_f]
      rfl
  · have hgt : 4 ≤ n := by omega
    have h1 : IsZero ((bdry3.normalizedChainComplex R).X n) :=
      bdry3.isZero_normalizedChainComplex_X_of_hasDimensionLT R n 3 (by omega)
    have h2 : IsZero (((Δ[3] : SSet.{0}).normalizedChainComplex R).X n) :=
      (Δ[3] : SSet.{0}).isZero_normalizedChainComplex_X_of_hasDimensionLT R n 4 hgt
    exact ⟨⟨0, h1.eq_of_src _ _, h2.eq_of_src _ _⟩⟩

private theorem mono_normalized_bdry3Incl (R : AddCommGrpCat.{0}) :
    Mono (SSet.normalizedChainComplexMap bdry3Incl R) := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  by_cases hn : n = 3
  · subst hn
    have h0 : IsZero ((bdry3.normalizedChainComplex R).X 3) :=
      bdry3.isZero_normalizedChainComplex_X_of_hasDimensionLT R 3 3 le_rfl
    exact ⟨fun _ _ _ => h0.eq_of_tgt _ _⟩
  · have := isIso_normalized_bdry3Incl_f R hn
    infer_instance

private theorem subsingleton_orderEmbedding_fin4 : Subsingleton (Fin 4 ↪o Fin 4) := by
  refine ⟨fun f g => ?_⟩
  have hid (h : Fin 4 ↪o Fin 4) : ∀ i : Fin 4, h i = i := by
    have h01 : (h 0 : ℕ) < (h 1 : ℕ) := h.strictMono (by decide)
    have h12 : (h 1 : ℕ) < (h 2 : ℕ) := h.strictMono (by decide)
    have h23 : (h 2 : ℕ) < (h 3 : ℕ) := h.strictMono (by decide)
    have h3 : (h 3 : ℕ) < 4 := (h 3).isLt
    intro i
    fin_cases i
    · exact Fin.ext (by change (h 0 : ℕ) = 0; omega)
    · exact Fin.ext (by change (h 1 : ℕ) = 1; omega)
    · exact Fin.ext (by change (h 2 : ℕ) = 2; omega)
    · exact Fin.ext (by change (h 3 : ℕ) = 3; omega)
  ext i
  exact congrArg Fin.val ((hid f i).trans (hid g i).symm)

private def delta3TopNondegIso (R : AddCommGrpCat.{0}) :
    ((Δ[3] : SSet.{0}).normalizedChainComplex R).X 3 ≅ R := by
  have : Subsingleton (Fin 4 ↪o Fin 4) := subsingleton_orderEmbedding_fin4
  have : Subsingleton ((Δ[3] : SSet.{0}).nonDegenerate 3) :=
    (SSet.stdSimplex.nonDegenerateEquiv (n := 3) (d := 3)).injective.subsingleton
  let top : (Δ[3] : SSet.{0}).nonDegenerate 3 :=
    (SSet.stdSimplex.nonDegenerateEquiv (n := 3) (d := 3)).symm (OrderIso.refl (Fin 4)).toOrderEmbedding
  let cf : Cofan (fun _ : (Δ[3] : SSet.{0}).nonDegenerate 3 => R) :=
    Cofan.mk R (fun _ => 𝟙 R)
  refine
    { hom := ((Δ[3] : SSet.{0}).isColimitCofanNormalizedChainComplex R 3).desc cf
      inv := (Δ[3] : SSet.{0}).ιNormalizedChainComplex top.1
      hom_inv_id := by
        apply (Δ[3] : SSet.{0}).normalizedChainComplex_hom_ext
        intro x hx
        rw [Category.comp_id, ← Category.assoc]
        have hfac : (Δ[3] : SSet.{0}).ιNormalizedChainComplex x ≫
            ((Δ[3] : SSet.{0}).isColimitCofanNormalizedChainComplex R 3).desc cf = 𝟙 R :=
          ((Δ[3] : SSet.{0}).isColimitCofanNormalizedChainComplex R 3).fac cf ⟨⟨x, hx⟩⟩
        rw [hfac, Category.id_comp]
        have heq : (⟨x, hx⟩ : (Δ[3] : SSet.{0}).nonDegenerate 3) = top := Subsingleton.elim _ _
        exact congrArg (fun s : (Δ[3] : SSet.{0}).nonDegenerate 3 =>
          (Δ[3] : SSet.{0}).ιNormalizedChainComplex s.1) heq.symm
      inv_hom_id := ((Δ[3] : SSet.{0}).isColimitCofanNormalizedChainComplex R 3).fac cf ⟨top⟩ }

private theorem pair_bdry3_homology (R : AddCommGrpCat.{0}) :
    Nonempty ((SSetPair.of bdry3Incl).homology R 3 ≅ R) ∧
      ∀ m : ℕ, m ≠ 3 → IsZero ((SSetPair.of bdry3Incl).homology R m) := by
  let P := SSetPair.of bdry3Incl
  let fN := SSet.normalizedChainComplexMap bdry3Incl R
  have : Mono fN := mono_normalized_bdry3Incl R
  let Q := cokernel fN
  let S₁ := P.chainComplexShortComplex R
  let S₂ := ShortComplex.mk fN (cokernel.π fN) (cokernel.condition fN)
  have hS₁ : S₁.ShortExact := P.shortExact_chainComplexShortComplex R
  have hS₂ : S₂.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel fN) }
  let qCocone : CokernelCofork (SSet.chainComplexMap P.hom R) :=
    CokernelCofork.ofπ ((Δ[3] : SSet.{0}).toNormalizedChainComplex R ≫ cokernel.π fN) (by
      change SSet.chainComplexMap bdry3Incl R ≫
        (Δ[3] : SSet.{0}).toNormalizedChainComplex R ≫ cokernel.π fN = 0
      rw [← Category.assoc, ← SSet.toNormalizedChainComplex_normalizedChainComplexMap bdry3Incl R,
        Category.assoc, cokernel.condition, comp_zero])
  let qMap : P.chainComplex R ⟶ Q :=
    (P.isColimitCokernelCoforkChainComplex R).desc qCocone
  let φ : S₁ ⟶ S₂ :=
    { τ₁ := bdry3.toNormalizedChainComplex R
      τ₂ := (Δ[3] : SSet.{0}).toNormalizedChainComplex R
      τ₃ := qMap
      comm₁₂ := SSet.toNormalizedChainComplex_normalizedChainComplexMap bdry3Incl R
      comm₂₃ := ((P.isColimitCokernelCoforkChainComplex R).fac qCocone WalkingParallelPair.one).symm }
  have hq : QuasiIso qMap :=
    HomologicalComplex.HomologySequence.quasiIso_τ₃ φ hS₁ hS₂
      (inferInstanceAs (QuasiIso (bdry3.toNormalizedChainComplex R)))
      (inferInstanceAs (QuasiIso ((Δ[3] : SSet.{0}).toNormalizedChainComplex R)))
  have hEvalCok (m : ℕ) : IsColimit (CokernelCofork.ofπ ((cokernel.π fN).f m)
      (by
        have hc := congrArg (fun g : _ ⟶ Q => g.f m) (cokernel.condition fN)
        simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] using hc)) :=
    CokernelCofork.mapIsColimit _ (cokernelIsCokernel fN) (HomologicalComplex.eval _ _ m)
  have hQzero : ∀ m : ℕ, m ≠ 3 → IsZero (Q.X m) := by
    intro m hm
    have : IsIso (fN.f m) := isIso_normalized_bdry3Incl_f R hm
    have hπ : (cokernel.π fN).f m = 0 := by
      rw [← cancel_epi (fN.f m), comp_zero]
      have hc := congrArg (fun g : _ ⟶ Q => g.f m) (cokernel.condition fN)
      simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] using hc
    have : Epi ((cokernel.π fN).f m) := Cofork.IsColimit.epi (hEvalCok m)
    rw [IsZero.iff_id_eq_zero, ← cancel_epi ((cokernel.π fN).f m), hπ, zero_comp, comp_zero]
  have hQ3 : Q.X 3 ≅ R := by
    have h0 : IsZero ((bdry3.normalizedChainComplex R).X 3) :=
      bdry3.isZero_normalizedChainComplex_X_of_hasDimensionLT R 3 3 le_rfl
    have hf0 : fN.f 3 = 0 := h0.eq_of_src _ _
    have : IsIso ((cokernel.π fN).f 3) :=
      CokernelCofork.IsColimit.isIso_π _ (hEvalCok 3) hf0
    exact (asIso ((cokernel.π fN).f 3)).symm ≪≫ delta3TopNondegIso R
  have hH3 : Q.homology 3 ≅ R := by
    have hd1 : (Q.sc' 4 3 2).f = 0 := (hQzero 4 (by decide)).eq_of_src _ _
    have hd2 : (Q.sc' 4 3 2).g = 0 := (hQzero 2 (by decide)).eq_of_tgt _ _
    exact (HomologicalComplex.homologyIsoSc' Q 4 3 2 (by simp) (by simp)) ≪≫
      (ShortComplex.LeftHomologyData.ofZeros (Q.sc' 4 3 2) hd1 hd2).homologyIso ≪≫ hQ3
  have hqIso (m : ℕ) : IsIso (HomologicalComplex.homologyMap qMap m) := by
    rw [← quasiIsoAt_iff_isIso_homologyMap]
    infer_instance
  constructor
  · exact ⟨@asIso _ _ _ _ (HomologicalComplex.homologyMap qMap 3) (hqIso 3) ≪≫ hH3⟩
  · intro m hm
    have hQm : IsZero (Q.homology m) :=
      (HomologicalComplex.ExactAt.of_isZero (hQzero m hm)).isZero_homology
    exact hQm.of_iso (@asIso _ _ _ _ (HomologicalComplex.homologyMap qMap m) (hqIso m))

private theorem contractible_realize_delta3 :
    ContractibleSpace |(Δ[3] : SSet.{0})| := by
  let e : |(Δ[3] : SSet.{0})| ≃ₜ Convexity.StdSimplex ℝ (Fin 4) :=
    (TopCat.homeoOfIso (SSet.toTopSimplex.app ⦋3⦌)).trans Homeomorph.ulift
  let vertex : Convexity.StdSimplex ℝ (Fin 4) := .single 0
  let contraction (p : I × Convexity.StdSimplex ℝ (Fin 4)) :=
    Convexity.convexCombPair (R := ℝ) (unitInterval.symm p.1) p.1
      (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) p.2 vertex
  have hcont : Continuous contraction := by
    rw [(Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff]
    refine continuous_pi fun i ↦ ?_
    simp only [contraction, Function.comp_apply, Convexity.StdSimplex.weights_convexCombPair,
      unitInterval.coe_symm_eq, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    fun_prop
  have : ContractibleSpace (Convexity.StdSimplex ℝ (Fin 4)) :=
    (contractible_iff_id_nullhomotopic _).2 ⟨vertex,
      ⟨⟨⟨contraction, hcont⟩, by intro x; simp [contraction], by intro x; simp [contraction]⟩⟩⟩
  exact e.contractibleSpace

/-- Exact singular homology of `EuclideanSphere 2` in degree 2: `H₂(S²; R) ≅ R`. -/
theorem nonempty_singularHomologySphereTwoIso (R : AddCommGrpCat.{0}) :
    Nonempty ((H R 2).obj (TopCat.of (EuclideanSphere 2)) ≅ R) := by
  let P := SSetPair.of bdry3Incl
  have hD3 : IsZero ((Δ[3] : SSet.{0}).homology R 3) :=
    isZero_sSet_homology_of_contractible_realization Δ[3] contractible_realize_delta3 R (by decide)
  have hD2 : IsZero ((Δ[3] : SSet.{0}).homology R 2) :=
    isZero_sSet_homology_of_contractible_realization Δ[3] contractible_realize_delta3 R (by decide)
  have : Mono (P.homologyδ R 3 2 rfl) :=
    ShortComplex.Exact.mono_g (P.homology_exact₃ R 3 2 rfl) (hD3.eq_of_src _ _)
  have : Epi (P.homologyδ R 3 2 rfl) :=
    ShortComplex.Exact.epi_f (P.homology_exact₁ R 3 2 rfl) (hD2.eq_of_tgt _ _)
  have : IsIso (P.homologyδ R 3 2 rfl) := isIso_of_mono_of_epi _
  obtain ⟨eP3⟩ := (pair_bdry3_homology R).1
  let eTop : |bdry3| ≅ TopCat.of (EuclideanSphere 2) :=
    TopCat.isoOfHomeo (SingularSphereComparison.realizedBoundarySphereHomeo 2)
  exact ⟨((H R 2).mapIso eTop).symm ≪≫ (sSetToSingularIso bdry3 R 2).symm ≪≫
    (asIso (P.homologyδ R 3 2 rfl)).symm ≪≫ eP3⟩

/-- Singular homology of `EuclideanSphere 2` vanishes in all degrees other than 0 and 2. -/
theorem isZero_singularHomologySphereTwo (R : AddCommGrpCat.{0})
    (m : ℕ) (hm0 : m ≠ 0) (hm2 : m ≠ 2) :
    IsZero ((H R m).obj (TopCat.of (EuclideanSphere 2))) := by
  let P := SSetPair.of bdry3Incl
  have hDm : IsZero ((Δ[3] : SSet.{0}).homology R m) :=
    isZero_sSet_homology_of_contractible_realization Δ[3] contractible_realize_delta3 R hm0
  have hPm1 : IsZero (P.homology R (m + 1)) :=
    (pair_bdry3_homology R).2 (m + 1) (by omega)
  have hBm : IsZero (bdry3.homology R m) := by
    have hEx := P.homology_exact₁ R (m + 1) m rfl
    have : Mono (SSet.homologyMap bdry3Incl R m) :=
      hEx.mono_g (hPm1.eq_of_src _ _)
    rw [IsZero.iff_id_eq_zero, ← cancel_mono (SSet.homologyMap bdry3Incl R m),
      Category.id_comp, zero_comp]
    exact hDm.eq_of_tgt _ _
  let eTop : |bdry3| ≅ TopCat.of (EuclideanSphere 2) :=
    TopCat.isoOfHomeo (SingularSphereComparison.realizedBoundarySphereHomeo 2)
  exact hBm.of_iso (((H R m).mapIso eTop).symm ≪≫ (sSetToSingularIso bdry3 R m).symm)

/-- Singular homology of `EuclideanSphere 2` in degree 0 is `R`. -/
def singularHomologyZeroSphereTwoIso (R : AddCommGrpCat.{0}) :
    (H R 0).obj (TopCat.of (EuclideanSphere 2)) ≅ R := by
  have : PathConnectedSpace (TopCat.of (EuclideanSphere 2)) :=
    isPathConnected_iff_pathConnectedSpace.mp
      (isPathConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by
        rw [finrank_euclideanSpace_fin]; decide)) (0 : Ambient) zero_le_one)
  exact asIso (TopCat.singularHomology₀ε (TopCat.of (EuclideanSphere 2)) R)

end SphereTwoHomology

/-! ### Section 3: Exact action of the literal `SpherePower.powerMap o k` on singular homology -/

section PowerMapAction

/-- Simplicial excision: a pushout square of simplicial sets along a monomorphism induces
an isomorphism on relative chain complexes. -/
private theorem isIso_sSetPair_chainComplexMap_of_isPushout (R : AddCommGrpCat.{0})
    {A A' B B' : SSet.{0}} {f : A ⟶ A'} {g : A ⟶ B} {f' : B ⟶ B'} {g' : A' ⟶ B'}
    (sq : IsPushout g f f' g') [Mono f] [Mono f'] :
    IsIso (SSetPair.chainComplexMap (P := SSetPair.of f) (P' := SSetPair.of f')
      (SSetPair.homMk g g' sq.w) R) := by
  have : PreservesColimitsOfShape WalkingSpan ((SSet.chainComplexFunctor AddCommGrpCat.{0}).obj R) :=
    HomologicalComplex.preservesColimitsOfShape_of_eval _ fun n => by
      have : PreservesColimitsOfShape WalkingSpan (sigmaConst.obj R) :=
        PreservesColimitsOfSize.preservesColimitsOfShape
      exact preservesColimitsOfShape_of_natIso
        (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by
          simp [SSet.chainComplexFunctor, SimplicialObject.whiskering]) :
          ((evaluation _ _).obj (op ⦋n⦌) ⋙ sigmaConst.obj R) ≅
            ((SSet.chainComplexFunctor AddCommGrpCat.{0}).obj R ⋙ HomologicalComplex.eval _ _ n))
  let P := SSetPair.of f
  let P' := SSetPair.of f'
  let φP : P ⟶ P' := SSetPair.homMk g g' sq.w
  have hPush : IsPushout (SSet.chainComplexMap P.hom R) (SSet.chainComplexMap φP.left R)
      (SSet.chainComplexMap φP.right R) (SSet.chainComplexMap P'.hom R) :=
    (sq.map ((SSet.chainComplexFunctor AddCommGrpCat.{0}).obj R)).flip
  have : IsIso (cokernel.map _ _ _ _ hPush.w) := isIso_cokernel_map_of_isPushout hPush
  let e : P.chainComplex R ≅ cokernel (SSet.chainComplexMap P.hom R) :=
    (P.isColimitCokernelCoforkChainComplex R).coconePointUniqueUpToIso (colimit.isColimit _)
  let e' : P'.chainComplex R ≅ cokernel (SSet.chainComplexMap P'.hom R) :=
    (P'.isColimitCokernelCoforkChainComplex R).coconePointUniqueUpToIso (colimit.isColimit _)
  have he : P.chainComplexπ R ≫ e.hom = cokernel.π (SSet.chainComplexMap P.hom R) :=
    (P.isColimitCokernelCoforkChainComplex R).comp_coconePointUniqueUpToIso_hom
      (colimit.isColimit _) WalkingParallelPair.one
  have he' : P'.chainComplexπ R ≫ e'.hom = cokernel.π (SSet.chainComplexMap P'.hom R) :=
    (P'.isColimitCokernelCoforkChainComplex R).comp_coconePointUniqueUpToIso_hom
      (colimit.isColimit _) WalkingParallelPair.one
  have hnat : P.chainComplexπ R ≫ SSetPair.chainComplexMap φP R =
      SSet.chainComplexMap φP.right R ≫ P'.chainComplexπ R :=
    (((SSetPair.chainComplexFunctorπ AddCommGrpCat.{0}).app R).naturality φP).symm
  have hcomm : SSetPair.chainComplexMap φP R ≫ e'.hom = e.hom ≫ cokernel.map _ _ _ _ hPush.w := by
    apply (cancel_epi (P.chainComplexπ R)).1
    rw [← Category.assoc, hnat, Category.assoc, he', ← Category.assoc, he, cokernel.π_desc]
  have hfac : SSetPair.chainComplexMap φP R = e.hom ≫ cokernel.map _ _ _ _ hPush.w ≫ e'.inv := by
    rw [← Category.assoc, ← hcomm, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hfac]
  infer_instance

private theorem subsingleton_deltaZero_obj (m : SimplexCategoryᵒᵖ) :
    Subsingleton ((Δ[0] : SSet.{0}).obj m) := by
  refine ⟨fun a b => ?_⟩
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  ext i
  exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)

/-- Unique map from any simplicial set to `Δ[0]`. -/
private def toDeltaZero (X : SSet.{0}) : X ⟶ (Δ[0] : SSet.{0}) where
  app m := TypeCat.ofHom fun _ => SSet.stdSimplex.objEquiv.symm (SimplexCategory.const m.unop ⦋0⦌ 0)
  naturality _ _ _ := by
    ext _
    exact (subsingleton_deltaZero_obj _).elim _ _

/-- The 0-th vertex of `∂Δ[3]`. -/
private def bdry3Vertex : (Δ[0] : SSet.{0}) ⟶ bdry3 :=
  SSet.Subcomplex.lift (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋3⦌ 0)) (by
    intro m y hy
    rcases hy with ⟨x, rfl⟩
    rw [SSet.mem_boundary_iff_notMem_range]
    refine ⟨1, ?_⟩
    rintro ⟨i, hi⟩
    have h0 : (0 : Fin 4) = 1 := hi
    exact absurd h0 (by decide))

private instance : Mono bdry3Vertex := by
  have hcomp : bdry3Vertex ≫ bdry3Incl =
      SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋3⦌ 0) :=
    SSet.Subcomplex.lift_ι _ _
  have : Mono (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋3⦌ 0) :
      (Δ[0] : SSet.{0}) ⟶ Δ[3]) := by
    rw [NatTrans.mono_iff_mono_app]
    intro m
    rw [mono_iff_injective]
    intro x y _
    exact (subsingleton_deltaZero_obj m).elim x y
  exact mono_of_mono_fac hcomp

/-- Simplicial wedge sum `∂Δ[3] ∨ ∂Δ[3]`. -/
private abbrev bdry3Wedge : SSet.{0} := pushout bdry3Vertex bdry3Vertex

private def bdry3Const : bdry3 ⟶ bdry3 := toDeltaZero bdry3 ≫ bdry3Vertex

private theorem bdry3Vertex_const : bdry3Vertex ≫ bdry3Const = bdry3Vertex := by
  change bdry3Vertex ≫ toDeltaZero bdry3 ≫ bdry3Vertex = bdry3Vertex
  have h1 : bdry3Vertex ≫ toDeltaZero bdry3 = 𝟙 (Δ[0] : SSet.{0}) := by
    apply NatTrans.ext
    funext m
    ext x
    exact (subsingleton_deltaZero_obj m).elim _ _
  rw [← Category.assoc, h1, Category.id_comp]

private def bdry3WedgeProj₁ : bdry3Wedge ⟶ bdry3 :=
  pushout.desc (𝟙 bdry3) bdry3Const (by rw [Category.comp_id, bdry3Vertex_const])

private def bdry3WedgeProj₂ : bdry3Wedge ⟶ bdry3 :=
  pushout.desc bdry3Const (𝟙 bdry3) (by rw [Category.comp_id, bdry3Vertex_const])

/-- Joint injectivity of the two fold projections on the homology of `∂Δ[3] ∨ ∂Δ[3]`. -/
private theorem bdry3Wedge_proj_jointly_injective (R : AddCommGrpCat.{0}) (m : ℕ)
    {A : AddCommGrpCat.{0}} (α β : A ⟶ bdry3Wedge.homology R m)
    (h1 : α ≫ SSet.homologyMap bdry3WedgeProj₁ R m = β ≫ SSet.homologyMap bdry3WedgeProj₁ R m)
    (h2 : α ≫ SSet.homologyMap bdry3WedgeProj₂ R m = β ≫ SSet.homologyMap bdry3WedgeProj₂ R m) :
    α = β := by
  let inl := pushout.inl bdry3Vertex bdry3Vertex
  let inr := pushout.inr bdry3Vertex bdry3Vertex
  have : Mono inl := MorphismProperty.IsStableUnderCobaseChange.of_isPushout
    (P := MorphismProperty.monomorphisms SSet.{0}) (IsPushout.of_hasPushout bdry3Vertex bdry3Vertex)
    inferInstance
  let P₀ := SSetPair.of bdry3Vertex
  let P₁ := SSetPair.of inl
  let φ : P₀ ⟶ P₁ := SSetPair.homMk bdry3Vertex inr pushout.condition
  have : IsIso (SSetPair.chainComplexMap φ R) :=
    isIso_sSetPair_chainComplexMap_of_isPushout R (IsPushout.of_hasPushout bdry3Vertex bdry3Vertex)
  let ψ : P₁ ⟶ P₀ := SSetPair.homMk (toDeltaZero bdry3) bdry3WedgeProj₂ (by
    change toDeltaZero bdry3 ≫ bdry3Vertex = inl ≫ bdry3WedgeProj₂
    exact (pushout.inl_desc bdry3Const (𝟙 bdry3) _).symm)
  have hφψ : φ ≫ ψ = 𝟙 P₀ := by
    apply MorphismProperty.Arrow.Hom.ext
    · apply NatTrans.ext
      funext d
      ext x
      exact (subsingleton_deltaZero_obj d).elim _ _
    · change inr ≫ bdry3WedgeProj₂ = 𝟙 bdry3
      exact pushout.inr_desc bdry3Const (𝟙 bdry3) _
  have : IsIso (SSetPair.homologyMap ψ R m) := by
    have h1' : SSetPair.homologyMap φ R m ≫ SSetPair.homologyMap ψ R m = 𝟙 _ := by
      rw [← SSetPair.homologyMap_comp, hφψ, SSetPair.homologyMap_id]
    have : IsIso (SSetPair.homologyMap φ R m) :=
      (HomologicalComplex.homologyFunctor AddCommGrpCat.{0} _ m).map_isIso _
    have : IsIso (SSetPair.homologyMap φ R m ≫ SSetPair.homologyMap ψ R m) := by
      rw [h1']; infer_instance
    exact IsIso.of_isIso_comp_left (SSetPair.homologyMap φ R m) (SSetPair.homologyMap ψ R m)
  suffices hdiff : α - β = 0 from sub_eq_zero.mp hdiff
  let δ : A ⟶ P₁.right.homology R m := α - β
  have hd1 : δ ≫ SSet.homologyMap bdry3WedgeProj₁ R m = 0 := by
    change (α - β) ≫ SSet.homologyMap bdry3WedgeProj₁ R m = 0
    rw [Preadditive.sub_comp, h1, sub_self]
  have hd2 : δ ≫ SSet.homologyMap bdry3WedgeProj₂ R m = 0 := by
    change (α - β) ≫ SSet.homologyMap bdry3WedgeProj₂ R m = 0
    rw [Preadditive.sub_comp, h2, sub_self]
  have hπψ : P₁.homologyπ R m ≫ SSetPair.homologyMap ψ R m =
      SSet.homologyMap bdry3WedgeProj₂ R m ≫ P₀.homologyπ R m := by
    have hc : P₁.chainComplexπ R ≫ SSetPair.chainComplexMap ψ R =
        SSet.chainComplexMap bdry3WedgeProj₂ R ≫ P₀.chainComplexπ R :=
      (((SSetPair.chainComplexFunctorπ AddCommGrpCat.{0}).app R).naturality ψ).symm
    exact (HomologicalComplex.homologyMap_comp _ _ m).symm.trans
      ((congrArg (fun g => HomologicalComplex.homologyMap g m) hc).trans
        (HomologicalComplex.homologyMap_comp _ _ m))
  have hdπ : δ ≫ P₁.homologyπ R m = 0 := by
    apply (cancel_mono (SSetPair.homologyMap ψ R m)).1
    rw [Category.assoc, hπψ]
    change (δ ≫ SSet.homologyMap bdry3WedgeProj₂ R m) ≫ P₀.homologyπ R m =
      0 ≫ SSetPair.homologyMap ψ R m
    rw [hd2]
    exact zero_comp.trans zero_comp.symm
  ext a
  have hmem : P₁.homologyπ R m (δ a) = 0 := by
    have h := ConcreteCategory.congr_hom hdπ a
    exact h
  have hex := (ShortComplex.ab_exact_iff _).1 (P₁.homology_exact₂ R m) (δ a) hmem
  obtain ⟨y, hy⟩ := hex
  have hq1_inl : SSet.homologyMap P₁.hom R m ≫ SSet.homologyMap bdry3WedgeProj₁ R m = 𝟙 _ := by
    change SSet.homologyMap inl R m ≫ SSet.homologyMap bdry3WedgeProj₁ R m = 𝟙 _
    rw [← SSet.homologyMap_comp]
    have : inl ≫ bdry3WedgeProj₁ = 𝟙 bdry3 := pushout.inl_desc _ _ _
    rw [this, SSet.homologyMap_id]
  have hy0 : y = 0 := by
    have h1y : SSet.homologyMap bdry3WedgeProj₁ R m (SSet.homologyMap P₁.hom R m y) = y :=
      ConcreteCategory.congr_hom hq1_inl y
    have h2y : SSet.homologyMap bdry3WedgeProj₁ R m (δ a) = 0 :=
      ConcreteCategory.congr_hom hd1 a
    exact h1y.symm.trans ((congrArg _ hy).trans h2y)
  change δ a = 0
  rw [← hy, hy0, map_zero]

/-- Topological wedge sum `S² ∨_o S²` based at `o : EuclideanSphere 2`. -/
private abbrev sphereWedge (o : EuclideanSphere 2) : TopCat.{0} :=
  pushout (TopCat.ofHom (ContinuousMap.const PUnit o))
    (TopCat.ofHom (ContinuousMap.const PUnit o))

private def sphereWedgeInl (o : EuclideanSphere 2) :
    TopCat.of (EuclideanSphere 2) ⟶ sphereWedge o :=
  pushout.inl _ _

private def sphereWedgeInr (o : EuclideanSphere 2) :
    TopCat.of (EuclideanSphere 2) ⟶ sphereWedge o :=
  pushout.inr _ _

private def sphereWedgeProj₁ (o : EuclideanSphere 2) :
    sphereWedge o ⟶ TopCat.of (EuclideanSphere 2) :=
  pushout.desc (𝟙 _) (TopCat.ofHom (ContinuousMap.const _ o)) (by ext _; rfl)

private def sphereWedgeProj₂ (o : EuclideanSphere 2) :
    sphereWedge o ⟶ TopCat.of (EuclideanSphere 2) :=
  pushout.desc (TopCat.ofHom (ContinuousMap.const _ o)) (𝟙 _) (by ext _; rfl)

private def deltaZeroPt : |(Δ[0] : SSet.{0})| :=
  SSet.toTopSimplex.inv.app ⦋0⦌ (ULift.up (Convexity.StdSimplex.single (0 : Fin 1)))

private theorem subsingleton_realize_deltaZero : Subsingleton |(Δ[0] : SSet.{0})| := by
  let e : |(Δ[0] : SSet.{0})| ≃ₜ Convexity.StdSimplex ℝ (Fin 1) :=
    (TopCat.homeoOfIso (SSet.toTopSimplex.app ⦋0⦌)).trans Homeomorph.ulift
  have : Subsingleton (Convexity.StdSimplex ℝ (Fin 1)) := by
    refine ⟨fun a b => ?_⟩
    apply Convexity.StdSimplex.ext
    apply Finsupp.ext
    intro i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have ha := a.total
    have hb := b.total
    rw [Finsupp.sum_fintype _ _ (by simp), Fintype.sum_unique] at ha hb
    exact ha.trans hb.symm
  exact e.injective.subsingleton

/-- A homeomorphism `|∂Δ[3]| ≃ₜ S²` taking the realized vertex `|v₀|` to `o`. -/
private def sphereHomeoAt (o : EuclideanSphere 2) : |bdry3| ≃ₜ EuclideanSphere 2 :=
  let h := SingularSphereComparison.realizedBoundarySphereHomeo 2
  let x₀ := h (SSet.toTop.map bdry3Vertex deltaZeroPt)
  h.trans ((onePointCubeInteriorSphere x₀).symm.trans (onePointCubeInteriorSphere o))

private theorem sphereHomeoAt_vertex (o : EuclideanSphere 2) (u : |(Δ[0] : SSet.{0})|) :
    sphereHomeoAt o (SSet.toTop.map bdry3Vertex u) = o := by
  have hu : u = deltaZeroPt := subsingleton_realize_deltaZero.elim _ _
  subst hu
  dsimp [sphereHomeoAt]
  let x₀ := SingularSphereComparison.realizedBoundarySphereHomeo 2
    (SSet.toTop.map bdry3Vertex deltaZeroPt)
  have h1 : (onePointCubeInteriorSphere x₀).symm x₀ = OnePoint.infty :=
    (onePointCubeInteriorSphere x₀).symm_apply_eq.mpr (onePointCubeInteriorSphere_infty x₀).symm
  change onePointCubeInteriorSphere o ((onePointCubeInteriorSphere x₀).symm x₀) = o
  rw [h1, onePointCubeInteriorSphere_infty]

private def deltaZeroIsoPUnit : |(Δ[0] : SSet.{0})| ≅ TopCat.of PUnit :=
  TopCat.isoOfHomeo
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => deltaZeroPt
      left_inv := fun _ => subsingleton_realize_deltaZero.elim _ _
      right_inv := fun _ => rfl
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }

private def sphereHomeoAtIso (o : EuclideanSphere 2) :
    |bdry3| ≅ TopCat.of (EuclideanSphere 2) :=
  TopCat.isoOfHomeo (sphereHomeoAt o)

private theorem bdry3Vertex_sphereHomeoAt (o : EuclideanSphere 2) :
    SSet.toTop.map bdry3Vertex ≫ (sphereHomeoAtIso o).hom =
      deltaZeroIsoPUnit.hom ≫ TopCat.ofHom (ContinuousMap.const PUnit o) := by
  apply TopCat.ext
  intro u
  exact sphereHomeoAt_vertex o u

private def realizedWedgeCocone (o : EuclideanSphere 2) :
    PushoutCocone (SSet.toTop.map bdry3Vertex) (SSet.toTop.map bdry3Vertex) :=
  PushoutCocone.mk
    ((sphereHomeoAtIso o).hom ≫ sphereWedgeInl o)
    ((sphereHomeoAtIso o).hom ≫ sphereWedgeInr o) (by
      rw [← Category.assoc, bdry3Vertex_sphereHomeoAt, Category.assoc]
      symm
      rw [← Category.assoc, bdry3Vertex_sphereHomeoAt, Category.assoc]
      exact (deltaZeroIsoPUnit.hom ≫= pushout.condition).symm)

private def isColimit_realizedWedgeCocone (o : EuclideanSphere 2) :
    IsColimit (realizedWedgeCocone o) := by
  let eS := sphereHomeoAtIso o
  refine PushoutCocone.IsColimit.mk _
    (fun s => pushout.desc (eS.inv ≫ s.inl) (eS.inv ≫ s.inr) (by
      rw [← cancel_epi deltaZeroIsoPUnit.hom, ← Category.assoc, ← bdry3Vertex_sphereHomeoAt,
        Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, ← bdry3Vertex_sphereHomeoAt,
        Category.assoc, Iso.hom_inv_id_assoc]
      exact s.condition))
    (fun s => by simp [sphereWedgeInl, eS])
    (fun s => by simp [sphereWedgeInr, eS])
    (fun s m hm1 hm2 => by
      apply pushout.hom_ext
      · rw [← cancel_epi eS.hom, ← Category.assoc]
        simpa [sphereWedgeInl, eS] using hm1
      · rw [← cancel_epi eS.hom, ← Category.assoc]
        simpa [sphereWedgeInr, eS] using hm2)

/-- Identification of the realized simplicial wedge `|∂Δ[3] ∨ ∂Δ[3]|` with `S² ∨_o S²`. -/
private def realizedWedgeIso (o : EuclideanSphere 2) :
    |bdry3Wedge| ≅ sphereWedge o :=
  ((IsPushout.of_hasPushout bdry3Vertex bdry3Vertex).map SSet.toTop).isColimit.coconePointUniqueUpToIso
    (isColimit_realizedWedgeCocone o)

private theorem realizedWedgeIso_inl (o : EuclideanSphere 2) :
    SSet.toTop.map (pushout.inl bdry3Vertex bdry3Vertex) ≫ (realizedWedgeIso o).hom =
      (sphereHomeoAtIso o).hom ≫ sphereWedgeInl o :=
  ((IsPushout.of_hasPushout bdry3Vertex bdry3Vertex).map
    SSet.toTop).isColimit.comp_coconePointUniqueUpToIso_hom
    (isColimit_realizedWedgeCocone o) WalkingSpan.left

private theorem realizedWedgeIso_inr (o : EuclideanSphere 2) :
    SSet.toTop.map (pushout.inr bdry3Vertex bdry3Vertex) ≫ (realizedWedgeIso o).hom =
      (sphereHomeoAtIso o).hom ≫ sphereWedgeInr o :=
  ((IsPushout.of_hasPushout bdry3Vertex bdry3Vertex).map
    SSet.toTop).isColimit.comp_coconePointUniqueUpToIso_hom
    (isColimit_realizedWedgeCocone o) WalkingSpan.right

private theorem realizedWedgeIso_proj₁ (o : EuclideanSphere 2) :
    (realizedWedgeIso o).hom ≫ sphereWedgeProj₁ o =
      SSet.toTop.map bdry3WedgeProj₁ ≫ (sphereHomeoAtIso o).hom := by
  apply ((IsPushout.of_hasPushout bdry3Vertex bdry3Vertex).map SSet.toTop).hom_ext
  · rw [← Category.assoc, realizedWedgeIso_inl, Category.assoc]
    have hp1 : sphereWedgeInl o ≫ sphereWedgeProj₁ o = 𝟙 _ := pushout.inl_desc _ _ _
    have hq1 : pushout.inl bdry3Vertex bdry3Vertex ≫ bdry3WedgeProj₁ = 𝟙 bdry3 :=
      pushout.inl_desc _ _ _
    rw [hp1, Category.comp_id, ← CategoryTheory.Functor.map_comp_assoc, hq1,
      CategoryTheory.Functor.map_id, Category.id_comp]
  · rw [← Category.assoc, realizedWedgeIso_inr, Category.assoc]
    have hp2 : sphereWedgeInr o ≫ sphereWedgeProj₁ o =
        TopCat.ofHom (ContinuousMap.const (TopCat.of (EuclideanSphere 2)) o) :=
      pushout.inr_desc _ _ _
    have hq2 : pushout.inr bdry3Vertex bdry3Vertex ≫ bdry3WedgeProj₁ = bdry3Const :=
      pushout.inr_desc _ _ _
    rw [hp2, ← CategoryTheory.Functor.map_comp_assoc, hq2]
    apply TopCat.ext
    intro x
    change o = sphereHomeoAt o (SSet.toTop.map (toDeltaZero bdry3 ≫ bdry3Vertex) x)
    rw [SSet.toTop.map_comp]
    exact (sphereHomeoAt_vertex o _).symm

private theorem realizedWedgeIso_proj₂ (o : EuclideanSphere 2) :
    (realizedWedgeIso o).hom ≫ sphereWedgeProj₂ o =
      SSet.toTop.map bdry3WedgeProj₂ ≫ (sphereHomeoAtIso o).hom := by
  apply ((IsPushout.of_hasPushout bdry3Vertex bdry3Vertex).map SSet.toTop).hom_ext
  · rw [← Category.assoc, realizedWedgeIso_inl, Category.assoc]
    have hp1 : sphereWedgeInl o ≫ sphereWedgeProj₂ o =
        TopCat.ofHom (ContinuousMap.const (TopCat.of (EuclideanSphere 2)) o) :=
      pushout.inl_desc _ _ _
    have hq1 : pushout.inl bdry3Vertex bdry3Vertex ≫ bdry3WedgeProj₂ = bdry3Const :=
      pushout.inl_desc _ _ _
    rw [hp1, ← CategoryTheory.Functor.map_comp_assoc, hq1]
    apply TopCat.ext
    intro x
    change o = sphereHomeoAt o (SSet.toTop.map (toDeltaZero bdry3 ≫ bdry3Vertex) x)
    rw [SSet.toTop.map_comp]
    exact (sphereHomeoAt_vertex o _).symm
  · rw [← Category.assoc, realizedWedgeIso_inr, Category.assoc]
    have hp2 : sphereWedgeInr o ≫ sphereWedgeProj₂ o = 𝟙 _ := pushout.inr_desc _ _ _
    have hq2 : pushout.inr bdry3Vertex bdry3Vertex ≫ bdry3WedgeProj₂ = 𝟙 bdry3 :=
      pushout.inr_desc _ _ _
    rw [hp2, Category.comp_id, ← CategoryTheory.Functor.map_comp_assoc, hq2,
      CategoryTheory.Functor.map_id, Category.id_comp]

/-- Joint injectivity of the topological wedge projections on singular homology. -/
private theorem sphereWedge_proj_jointly_injective (o : EuclideanSphere 2)
    (R : AddCommGrpCat.{0}) (m : ℕ) {A : AddCommGrpCat.{0}}
    (α β : A ⟶ (H R m).obj (sphereWedge o))
    (h1 : α ≫ (H R m).map (sphereWedgeProj₁ o) = β ≫ (H R m).map (sphereWedgeProj₁ o))
    (h2 : α ≫ (H R m).map (sphereWedgeProj₂ o) = β ≫ (H R m).map (sphereWedgeProj₂ o)) :
    α = β := by
  let eW : bdry3Wedge.homology R m ≅ (H R m).obj (sphereWedge o) :=
    sSetToSingularIso bdry3Wedge R m ≪≫ (H R m).mapIso (realizedWedgeIso o)
  let eS : bdry3.homology R m ≅ (H R m).obj (TopCat.of (EuclideanSphere 2)) :=
    sSetToSingularIso bdry3 R m ≪≫ (H R m).mapIso (sphereHomeoAtIso o)
  have hp1 : eW.hom ≫ (H R m).map (sphereWedgeProj₁ o) =
      SSet.homologyMap bdry3WedgeProj₁ R m ≫ eS.hom := by
    dsimp [eW, eS]
    rw [Category.assoc, ← (H R m).map_comp, realizedWedgeIso_proj₁, (H R m).map_comp,
      sSetToSingularIso_naturality_assoc]
  have hp2 : eW.hom ≫ (H R m).map (sphereWedgeProj₂ o) =
      SSet.homologyMap bdry3WedgeProj₂ R m ≫ eS.hom := by
    dsimp [eW, eS]
    rw [Category.assoc, ← (H R m).map_comp, realizedWedgeIso_proj₂, (H R m).map_comp,
      sSetToSingularIso_naturality_assoc]
  have hp1' : eW.inv ≫ SSet.homologyMap bdry3WedgeProj₁ R m ≫ eS.hom =
      (H R m).map (sphereWedgeProj₁ o) := by
    rw [← hp1, Iso.inv_hom_id_assoc]
  have hp2' : eW.inv ≫ SSet.homologyMap bdry3WedgeProj₂ R m ≫ eS.hom =
      (H R m).map (sphereWedgeProj₂ o) := by
    rw [← hp2, Iso.inv_hom_id_assoc]
  apply (cancel_mono eW.inv).1
  apply bdry3Wedge_proj_jointly_injective R m
  · apply (cancel_mono eS.hom).1
    rw [Category.assoc, Category.assoc, Category.assoc, hp1', Category.assoc, hp1']
    exact h1
  · apply (cancel_mono eS.hom).1
    rw [Category.assoc, Category.assoc, Category.assoc, hp2', Category.assoc, hp2']
    exact h2

/-- The equator pinch map `S² → S² ∨_o S²` corresponding to `GenLoop.transAt 0`. -/
private def spherePinch (o : EuclideanSphere 2) :
    C(EuclideanSphere 2, sphereWedge o) :=
  let base : sphereWedge o := sphereWedgeInl o o
  let hseam : sphereWedgeInr o o = base :=
    (ConcreteCategory.congr_hom (pushout.condition
      (f := TopCat.ofHom (ContinuousMap.const PUnit o))
      (g := TopCat.ofHom (ContinuousMap.const PUnit o))) PUnit.unit).symm
  let c1 : GenLoop (Fin 2) (sphereWedge o) base :=
    ⟨(sphereWedgeInl o).hom.comp (sphereCube o),
      fun _ ht => congrArg (sphereWedgeInl o) (sphereCube_boundary o ht)⟩
  let c2 : GenLoop (Fin 2) (sphereWedge o) base :=
    ⟨(sphereWedgeInr o).hom.comp (sphereCube o),
      fun _ ht => (congrArg (sphereWedgeInr o) (sphereCube_boundary o ht)).trans hseam⟩
  sphereMapOfGenLoop o (GenLoop.transAt 0 c1 c2)

private theorem proj₁_comp_spherePinch_homotopic (o : EuclideanSphere 2) :
    ((sphereWedgeProj₁ o).hom.comp (spherePinch o)).Homotopic
      (ContinuousMap.id (EuclideanSphere 2)) := by
  let base : sphereWedge o := sphereWedgeInl o o
  let hseam : sphereWedgeInr o o = base :=
    (ConcreteCategory.congr_hom (pushout.condition
      (f := TopCat.ofHom (ContinuousMap.const PUnit o))
      (g := TopCat.ofHom (ContinuousMap.const PUnit o))) PUnit.unit).symm
  let c1 : GenLoop (Fin 2) (sphereWedge o) base :=
    ⟨(sphereWedgeInl o).hom.comp (sphereCube o),
      fun _ ht => congrArg (sphereWedgeInl o) (sphereCube_boundary o ht)⟩
  let c2 : GenLoop (Fin 2) (sphereWedge o) base :=
    ⟨(sphereWedgeInr o).hom.comp (sphereCube o),
      fun _ ht => (congrArg (sphereWedgeInr o) (sphereCube_boundary o ht)).trans hseam⟩
  let idC : GenLoop (Fin 2) (EuclideanSphere 2) o :=
    ⟨sphereCube o, fun _ ht => sphereCube_boundary o ht⟩
  have hinl (y : EuclideanSphere 2) : sphereWedgeProj₁ o (sphereWedgeInl o y) = y :=
    ConcreteCategory.congr_hom (pushout.inl_desc (𝟙 (TopCat.of (EuclideanSphere 2)))
      (TopCat.ofHom (ContinuousMap.const _ o)) _) y
  have hinr (y : EuclideanSphere 2) : sphereWedgeProj₁ o (sphereWedgeInr o y) = o :=
    ConcreteCategory.congr_hom (pushout.inr_desc (𝟙 (TopCat.of (EuclideanSphere 2)))
      (TopCat.ofHom (ContinuousMap.const _ o)) _) y
  have hcomp : (((sphereWedgeProj₁ o).hom.comp (spherePinch o)).comp (sphereCube o)) =
      (GenLoop.transAt 0 idC GenLoop.const).val := by
    apply ContinuousMap.ext
    intro t
    change sphereWedgeProj₁ o (sphereMapOfGenLoop o (GenLoop.transAt 0 c1 c2) (sphereCube o t)) =
      (GenLoop.transAt 0 idC GenLoop.const) t
    rw [sphereMapOfGenLoop_apply]
    simp only [GenLoop.transAt, GenLoop.coe_copy]
    split_ifs with h
    · exact hinl _
    · exact hinr _
  apply homotopic_of_sphereCube o
  rw [hcomp]
  have hclass : (⟦GenLoop.transAt 0 idC GenLoop.const⟧ : π_ 2 (EuclideanSphere 2) o) = ⟦idC⟧ := by
    let x : π_ 2 (EuclideanSphere 2) o := ⟦idC⟧
    have hm := (HomotopyGroup.mul_spec (i := 0) (p := GenLoop.const) (q := idC)).symm
    exact hm.trans (one_mul x)
  exact Quotient.exact hclass

private theorem proj₂_comp_spherePinch_homotopic (o : EuclideanSphere 2) :
    ((sphereWedgeProj₂ o).hom.comp (spherePinch o)).Homotopic
      (ContinuousMap.id (EuclideanSphere 2)) := by
  let base : sphereWedge o := sphereWedgeInl o o
  let hseam : sphereWedgeInr o o = base :=
    (ConcreteCategory.congr_hom (pushout.condition
      (f := TopCat.ofHom (ContinuousMap.const PUnit o))
      (g := TopCat.ofHom (ContinuousMap.const PUnit o))) PUnit.unit).symm
  let c1 : GenLoop (Fin 2) (sphereWedge o) base :=
    ⟨(sphereWedgeInl o).hom.comp (sphereCube o),
      fun _ ht => congrArg (sphereWedgeInl o) (sphereCube_boundary o ht)⟩
  let c2 : GenLoop (Fin 2) (sphereWedge o) base :=
    ⟨(sphereWedgeInr o).hom.comp (sphereCube o),
      fun _ ht => (congrArg (sphereWedgeInr o) (sphereCube_boundary o ht)).trans hseam⟩
  let idC : GenLoop (Fin 2) (EuclideanSphere 2) o :=
    ⟨sphereCube o, fun _ ht => sphereCube_boundary o ht⟩
  have hinl (y : EuclideanSphere 2) : sphereWedgeProj₂ o (sphereWedgeInl o y) = o :=
    ConcreteCategory.congr_hom (pushout.inl_desc (TopCat.ofHom (ContinuousMap.const _ o))
      (𝟙 (TopCat.of (EuclideanSphere 2))) _) y
  have hinr (y : EuclideanSphere 2) : sphereWedgeProj₂ o (sphereWedgeInr o y) = y :=
    ConcreteCategory.congr_hom (pushout.inr_desc (TopCat.ofHom (ContinuousMap.const _ o))
      (𝟙 (TopCat.of (EuclideanSphere 2))) _) y
  have hcomp : (((sphereWedgeProj₂ o).hom.comp (spherePinch o)).comp (sphereCube o)) =
      (GenLoop.transAt 0 GenLoop.const idC).val := by
    apply ContinuousMap.ext
    intro t
    change sphereWedgeProj₂ o (sphereMapOfGenLoop o (GenLoop.transAt 0 c1 c2) (sphereCube o t)) =
      (GenLoop.transAt 0 GenLoop.const idC) t
    rw [sphereMapOfGenLoop_apply]
    simp only [GenLoop.transAt, GenLoop.coe_copy]
    split_ifs with h
    · exact hinl _
    · exact hinr _
  apply homotopic_of_sphereCube o
  rw [hcomp]
  have hclass : (⟦GenLoop.transAt 0 GenLoop.const idC⟧ : π_ 2 (EuclideanSphere 2) o) = ⟦idC⟧ := by
    let x : π_ 2 (EuclideanSphere 2) o := ⟦idC⟧
    have hm := (HomotopyGroup.mul_spec (i := 0) (p := idC) (q := GenLoop.const)).symm
    exact hm.trans (mul_one x)
  exact Quotient.exact hclass

/-- The equator pinch induces the diagonal sum `inl_* + inr_*` in positive singular homology. -/
private theorem singularHomology_map_spherePinch (o : EuclideanSphere 2)
    (R : AddCommGrpCat.{0}) {m : ℕ} (hm : m ≠ 0) :
    (H R m).map (TopCat.ofHom (spherePinch o)) =
      (H R m).map (sphereWedgeInl o) + (H R m).map (sphereWedgeInr o) := by
  apply sphereWedge_proj_jointly_injective o R m
  · rw [← (H R m).map_comp, Preadditive.add_comp, ← (H R m).map_comp, ← (H R m).map_comp]
    have h1 : sphereWedgeInl o ≫ sphereWedgeProj₁ o = 𝟙 _ := pushout.inl_desc _ _ _
    have h2 : sphereWedgeInr o ≫ sphereWedgeProj₁ o =
        TopCat.ofHom (ContinuousMap.const (TopCat.of (EuclideanSphere 2)) o) :=
      pushout.inr_desc _ _ _
    rw [h1, h2, (H R m).map_id,
      singularHomology_map_const_eq_zero (TopCat.of (EuclideanSphere 2))
        (TopCat.of (EuclideanSphere 2)) o R hm, add_zero]
    exact (singularHomology_map_eq_of_homotopic (f := TopCat.ofHom (spherePinch o) ≫ sphereWedgeProj₁ o)
      (g := 𝟙 _) (proj₁_comp_spherePinch_homotopic o) R m).trans ((H R m).map_id _)
  · rw [← (H R m).map_comp, Preadditive.add_comp, ← (H R m).map_comp, ← (H R m).map_comp]
    have h1 : sphereWedgeInl o ≫ sphereWedgeProj₂ o =
        TopCat.ofHom (ContinuousMap.const (TopCat.of (EuclideanSphere 2)) o) :=
      pushout.inl_desc _ _ _
    have h2 : sphereWedgeInr o ≫ sphereWedgeProj₂ o = 𝟙 _ := pushout.inr_desc _ _ _
    rw [h1, h2, (H R m).map_id,
      singularHomology_map_const_eq_zero (TopCat.of (EuclideanSphere 2))
        (TopCat.of (EuclideanSphere 2)) o R hm, zero_add]
    exact (singularHomology_map_eq_of_homotopic (f := TopCat.ofHom (spherePinch o) ≫ sphereWedgeProj₂ o)
      (g := 𝟙 _) (proj₂_comp_spherePinch_homotopic o) R m).trans ((H R m).map_id _)

/-- Exact action of the literal based `SpherePower.powerMap o k` on positive singular homology:
multiplication by `k` for every `k : ℕ`, `m ≥ 1`, and abelian group `R`. -/
theorem singularHomology_map_powerMap (o : EuclideanSphere 2) (k : ℕ)
    (R : AddCommGrpCat.{0}) {m : ℕ} (hm : m ≠ 0) :
    (H R m).map (TopCat.ofHom (SpherePower.powerMap o k)) =
      k • 𝟙 ((H R m).obj (TopCat.of (EuclideanSphere 2))) := by
  induction k with
  | zero =>
    have h0 : SpherePower.powerMap o 0 = ContinuousMap.const (EuclideanSphere 2) o := by
      apply ContinuousMap.ext
      intro x
      obtain ⟨t, rfl⟩ := sphereCube_surjective o x
      exact sphereMapOfGenLoop_apply o _ t
    rw [h0, zero_nsmul]
    exact singularHomology_map_const_eq_zero (TopCat.of (EuclideanSphere 2))
      (TopCat.of (EuclideanSphere 2)) o R hm
  | succ k ih =>
    let fold : sphereWedge o ⟶ TopCat.of (EuclideanSphere 2) :=
      pushout.desc (𝟙 (TopCat.of (EuclideanSphere 2))) (TopCat.ofHom (SpherePower.powerMap o k)) (by
        apply TopCat.ext
        intro _
        exact (SpherePower.powerMap_pole o k).symm)
    have hfold_inl (y : EuclideanSphere 2) : fold (sphereWedgeInl o y) = y :=
      ConcreteCategory.congr_hom (pushout.inl_desc (𝟙 (TopCat.of (EuclideanSphere 2)))
        (TopCat.ofHom (SpherePower.powerMap o k)) _) y
    have hfold_inr (y : EuclideanSphere 2) :
        fold (sphereWedgeInr o y) = SpherePower.powerMap o k y :=
      ConcreteCategory.congr_hom (pushout.inr_desc (𝟙 (TopCat.of (EuclideanSphere 2)))
        (TopCat.ofHom (SpherePower.powerMap o k)) _) y
    have hfac : TopCat.ofHom (SpherePower.powerMap o (k + 1)) =
        TopCat.ofHom (spherePinch o) ≫ fold := by
      apply TopCat.ext
      intro x
      obtain ⟨t, rfl⟩ := sphereCube_surjective o x
      change sphereMapOfGenLoop o (GenLoop.transAt 0 (SpherePower.identityCube o)
          (SpherePower.powerLoop (SpherePower.identityCube o) k)) (sphereCube o t) =
        fold (sphereMapOfGenLoop o _ (sphereCube o t))
      rw [sphereMapOfGenLoop_apply, sphereMapOfGenLoop_apply]
      simp only [GenLoop.transAt, GenLoop.coe_copy]
      split_ifs with h
      · exact (hfold_inl _).symm
      · exact (sphereMapOfGenLoop_apply o _ _).symm.trans (hfold_inr _).symm
    rw [hfac, (H R m).map_comp, singularHomology_map_spherePinch o R hm, Preadditive.add_comp,
      ← (H R m).map_comp, ← (H R m).map_comp]
    have hl : sphereWedgeInl o ≫ fold = 𝟙 _ := pushout.inl_desc _ _ _
    have hr : sphereWedgeInr o ≫ fold = TopCat.ofHom (SpherePower.powerMap o k) :=
      pushout.inr_desc _ _ _
    rw [hl, hr, (H R m).map_id, ih, succ_nsmul]
    exact add_comm _ _

end PowerMapAction

/-! ### Section 4: Excision / cofiber exact sequence for the literal `SphereAttachment.space d` -/

section AttachmentExcision

open FinitePosetAttachment PosetRealizationGeometry FiniteSimplicialApproximation
open StarRealization FiniteCellAssembly FiniteCWSimplicialModels AttachmentHomotopy FaceComparison

private abbrev E3 : Type := ULift.{0} (Fin 3)

private def sphereToLInf : EuclideanSphere 2 ≃ₜ ConePair.Sphere E3 :=
  Homeomorph.ulift.symm.trans (euclideanSphereHomeo.{0} 3)

private def diskToLInf : SphereAttachment.Disk ≃ₜ ConePair.Disk E3 :=
  Homeomorph.ulift.symm.trans (euclideanDiskHomeo.{0} 3)

private theorem diskToLInf_comm (s : EuclideanSphere 2) :
    diskToLInf (SphereExtendsToBall.sphereInclusion 2 s) = sphInc (sphereToLInf s) := by
  rcases s with ⟨x, hx⟩
  have h : (⟨SphereExtendsToBall.sphereInclusion 2 ⟨x, hx⟩⟩ : (TopCat.disk.{0} 3 : TopCat.{0})) =
      TopCat.diskBoundaryInclusion.{0} 3 ⟨⟨x, hx⟩⟩ := by
    apply ULift.ext
    apply Subtype.ext
    simp [TopCat.diskBoundaryInclusion]
    rfl
  change euclideanDiskHomeo.{0} 3 ⟨SphereExtendsToBall.sphereInclusion 2 ⟨x, hx⟩⟩ =
    sphInc (euclideanSphereHomeo.{0} 3 ⟨⟨x, hx⟩⟩)
  rw [h]
  exact euclideanPair_comm.{0} 3 ⟨⟨x, hx⟩⟩

/-- Conjugating `d : C(S², S²)` to the `l_∞` sphere model. -/
private def conjAttaching (d : C(EuclideanSphere 2, EuclideanSphere 2)) :
    C(ConePair.Sphere E3, ConePair.Sphere E3) :=
  (sphereToLInf : C(_, _)).comp (d.comp (sphereToLInf.symm : C(_, _)))

private theorem attachmentReframeSquare (d : C(EuclideanSphere 2, EuclideanSphere 2)) :
    IsPushout (TopCat.ofHom (conjAttaching d)) (TopCat.ofHom (sphInc (E := E3)))
      ((TopCat.isoOfHomeo (X := TopCat.of (EuclideanSphere 2))
        (Y := TopCat.of (ConePair.Sphere E3)) sphereToLInf).inv ≫
          TopCat.ofHom (SphereAttachment.bottom d))
      ((TopCat.isoOfHomeo (X := TopCat.of SphereAttachment.Disk)
        (Y := TopCat.of (ConePair.Disk E3)) diskToLInf).inv ≫
          TopCat.ofHom (SphereAttachment.cell d)) := by
  let sq0 : IsPushout (TopCat.ofHom d) (TopCat.ofHom (SphereExtendsToBall.sphereInclusion 2))
      (TopCat.ofHom (SphereAttachment.bottom d)) (TopCat.ofHom (SphereAttachment.cell d)) :=
    IsPushout.of_hasPushout _ _
  let eS : TopCat.of (EuclideanSphere 2) ≅ TopCat.of (ConePair.Sphere E3) :=
    TopCat.isoOfHomeo sphereToLInf
  let eD : TopCat.of SphereAttachment.Disk ≅ TopCat.of (ConePair.Disk E3) :=
    TopCat.isoOfHomeo diskToLInf
  exact sq0.of_iso eS eS eD (Iso.refl _)
    (by
      apply TopCat.ext; intro s
      change sphereToLInf (d s) = sphereToLInf (d (sphereToLInf.symm (sphereToLInf s)))
      rw [sphereToLInf.symm_apply_apply])
    (by
      apply TopCat.ext; intro s
      exact diskToLInf_comm s)
    (by rw [Iso.hom_inv_id_assoc]; exact Category.comp_id _)
    (by rw [Iso.hom_inv_id_assoc]; exact Category.comp_id _)

/-- Homeomorphic identification of the `l_∞` attachment pushout with the literal
Euclidean pushout `SphereAttachment.space d`, intertwining the bottom sphere inclusions. -/
private def attachmentReframeIso (d : C(EuclideanSphere 2, EuclideanSphere 2)) :
    PO sphInc (conjAttaching d) ≅ SphereAttachment.space d :=
  (attachmentReframeSquare d).isoPushout.symm

private theorem attachmentReframeIso_inl (d : C(EuclideanSphere 2, EuclideanSphere 2)) :
    TopCat.ofHom (left sphInc (conjAttaching d)) ≫ (attachmentReframeIso d).hom =
      (TopCat.isoOfHomeo (X := TopCat.of (ConePair.Sphere E3))
        (Y := TopCat.of (EuclideanSphere 2)) sphereToLInf.symm).hom ≫
        TopCat.ofHom (SphereAttachment.bottom d) := by
  exact (attachmentReframeSquare d).inl_isoPushout_inv

/-- Simplicial poset model of `SphereAttachment.space d` retaining the attaching homotopy
and bottom-sphere commutativity. -/
private structure AttachmentPosetModel (d : C(EuclideanSphere 2, EuclideanSphere 2)) where
  P : Type
  Q : Type
  instP : PartialOrder P
  instQ : PartialOrder Q
  instFinP : Fintype P
  instFinQ : Fintype Q
  m : P →o Q
  eP : |nerve P| ≃ₜ EuclideanSphere 2
  eQ : |nerve Q| ≃ₜ EuclideanSphere 2
  eCone : |nerve (WithTop P)| ≃ₜ ConePair.Disk E3
  hAtt : ((eQ : C(_, _)).comp (SSet.toTop.map (nerveMap m.monotone.functor)).hom).Homotopy
    (d.comp (eP : C(_, _)))
  F : C(|nerve (Obj m)|, SphereAttachment.space d)
  hF : AttachmentHomotopy.HE F
  hBot : ∀ y : |nerve Q|,
    F (SSet.toTop.map (nerveMap (cylToObj m).monotone.functor) (SSet.toTop.map (J m) y)) =
      SphereAttachment.bottom d (eQ y)

attribute [local instance] AttachmentPosetModel.instP AttachmentPosetModel.instQ
  AttachmentPosetModel.instFinP AttachmentPosetModel.instFinQ

/-- Construct an explicit finite poset model for any `SphereAttachment.space d` from any
finite simplicial triangulation of the 2-sphere. -/
private theorem exists_attachmentPosetModel_of_triangulation
    {V : Type} [Fintype V] [DecidableEq V] (K : Set (Finset V))
    (a : Realize K ≃ₜ ConePair.Sphere E3)
    (d : C(EuclideanSphere 2, EuclideanSphere 2)) :
    Nonempty (AttachmentPosetModel d) := by
  classical
  let g := conjAttaching d
  let f : C(Realize K, Realize K) :=
    (a.symm : C(ConePair.Sphere E3, Realize K)).comp (g.comp (a : C(Realize K, ConePair.Sphere E3)))
  obtain ⟨n, l, hl, ⟨H⟩⟩ := Mesh.finite_nerve_approximation f
  let T := Mesh.levels K (n + 1)
  let m : Faces T.cells →o Faces K := imageFace l hl
  let eu : |nerve (Faces T.cells)| ≃ₜ Realize K := Layers.nerveBaryHomeo.trans T.chart.e
  let ea : |nerve (Faces T.cells)| ≃ₜ ConePair.Sphere E3 := eu.trans a
  let er : |nerve (Faces K)| ≃ₜ Realize K := Layers.nerveBaryHomeo
  let p : C(|nerve (Faces K)|, ConePair.Sphere E3) :=
    (a : C(Realize K, ConePair.Sphere E3)).comp (er : C(|nerve (Faces K)|, Realize K))
  have hp : AttachmentHomotopy.HE p := he_comp (he_homeo er) (he_homeo a)
  have : Nonempty (ConePair.Sphere E3) := sphere_nonempty_succ 2
  have : Nonempty (Faces T.cells) :=
    ((nerveHomeo (ea.symm (Classical.arbitrary (ConePair.Sphere E3)))).val).nonempty
  have hsub : (p.comp (domMap m)).Homotopic
      ((a : C(Realize K, ConePair.Sphere E3)).comp
        (f.comp (eu : C(|nerve (Faces T.cells)|, Realize K)))) :=
    (ContinuousMap.Homotopic.refl (a : C(Realize K, ConePair.Sphere E3))).comp ⟨H.symm⟩
  have haf : (a : C(Realize K, ConePair.Sphere E3)).comp
      (f.comp (eu : C(|nerve (Faces T.cells)|, Realize K))) =
      g.comp (ea : C(|nerve (Faces T.cells)|, ConePair.Sphere E3)) := by
    apply ContinuousMap.ext
    intro x
    change a (a.symm (g (a (eu x)))) = g (a (eu x))
    rw [a.apply_symm_apply]
  rw [haf] at hsub
  obtain ⟨Hs⟩ := hsub
  obtain ⟨_, k, hk, hbot⟩ :=
    poset_cell (Y := TopCat.of (ConePair.Sphere E3)) m ea p hp g (lInfSphere_hep E3) Hs
  let refr := attachmentReframeIso d
  let F : C(|nerve (Obj m)|, SphereAttachment.space d) := refr.hom.hom.comp k
  have hF : AttachmentHomotopy.HE F := he_comp hk (he_homeo (TopCat.homeoOfIso refr))
  let eP : |nerve (Faces T.cells)| ≃ₜ EuclideanSphere 2 := ea.trans sphereToLInf.symm
  let eQ : |nerve (Faces K)| ≃ₜ EuclideanSphere 2 := er.trans (a.trans sphereToLInf.symm)
  have hAtt : ((eQ : C(_, _)).comp (SSet.toTop.map (nerveMap m.monotone.functor)).hom).Homotopy
      (d.comp (eP : C(_, _))) := by
    let H' := (ContinuousMap.Homotopy.refl (sphereToLInf.symm : C(ConePair.Sphere E3, EuclideanSphere 2))).comp Hs
    refine H'.cast (ContinuousMap.ext fun _ => rfl) (by
      apply ContinuousMap.ext
      intro x
      change sphereToLInf.symm (sphereToLInf (d (sphereToLInf.symm (ea x)))) =
        d (sphereToLInf.symm (ea x))
      rw [sphereToLInf.symm_apply_apply])
  have hBot : ∀ y : |nerve (Faces K)|,
      F (SSet.toTop.map (nerveMap (cylToObj m).monotone.functor) (SSet.toTop.map (J m) y)) =
        SphereAttachment.bottom d (eQ y) := by
    intro y
    change refr.hom (k (SSet.toTop.map (nerveMap (cylToObj m).monotone.functor) (SSet.toTop.map (J m) y))) = _
    rw [hbot y]
    exact ConcreteCategory.congr_hom (attachmentReframeIso_inl d) (p y)
  exact ⟨{
    P := Faces T.cells
    Q := Faces K
    instP := inferInstance
    instQ := inferInstance
    instFinP := inferInstance
    instFinQ := inferInstance
    m := m
    eP := eP
    eQ := eQ
    eCone := ConePair.nerveDisk ea
    hAtt := hAtt
    F := F
    hF := hF
    hBot := hBot
  }⟩

/-- Construct an explicit finite poset model for any `SphereAttachment.space d` via
`Mesh.finite_nerve_approximation` and `FiniteCellAssembly.poset_cell`. -/
private theorem exists_attachmentPosetModel (d : C(EuclideanSphere 2, EuclideanSphere 2)) :
    Nonempty (AttachmentPosetModel d) :=
  exists_attachmentPosetModel_of_triangulation
    (proper (ULift.{0} (Fin 4))) (sphereTriangulation.{0} 2) d

private theorem mono_nerveMap_of_injective {A B : Type} [PartialOrder A] [PartialOrder B]
    (f : A →o B) (hf : Function.Injective f) :
    Mono (nerveMap f.monotone.functor) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  intro s t hst
  exact ComposableArrows.ext
    (fun i => hf (congrArg (fun u : (nerve B).obj n => u.obj i) hst))
    (fun _ _ => Subsingleton.elim _ _)

/-- Naturality of the connecting homomorphism `SSetPair.homologyδ` for a morphism of pairs. -/
private theorem sSetPair_homologyδ_naturality {P Q : SSetPair.{0}} (φ : P ⟶ Q)
    (R : AddCommGrpCat.{0}) (n m : ℕ) (h : m + 1 = n) :
    SSetPair.homologyMap φ R n ≫ Q.homologyδ R n m h =
      P.homologyδ R n m h ≫ SSet.homologyMap φ.left R m := by
  let ψ : P.chainComplexShortComplex R ⟶ Q.chainComplexShortComplex R :=
    { τ₁ := SSet.chainComplexMap φ.left R
      τ₂ := SSet.chainComplexMap φ.right R
      τ₃ := SSetPair.chainComplexMap φ R
      comm₁₂ := by
        change SSet.chainComplexMap φ.left R ≫ SSet.chainComplexMap Q.hom R =
          SSet.chainComplexMap P.hom R ≫ SSet.chainComplexMap φ.right R
        rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
        congr 1
        exact φ.w
      comm₂₃ := (((SSetPair.chainComplexFunctorπ AddCommGrpCat.{0}).app R).naturality φ) }
  exact (HomologicalComplex.HomologySequence.δ_naturality ψ
    (P.shortExact_chainComplexShortComplex R)
    (Q.shortExact_chainComplexShortComplex R) n m (by simpa)).symm

private theorem sSet_homologyMap_comp_homology₀ε {X Y : SSet.{0}} (f : X ⟶ Y)
    (R : AddCommGrpCat.{0}) :
    SSet.homologyMap f R 0 ≫ Y.homology₀ε R = X.homology₀ε R := by
  have hiX : IsIso ((X.chainComplex R).iCycles 0) :=
    HomologicalComplex.isIso_iCycles _ 0 0 (by simp) (by simp)
  apply (cancel_epi ((X.chainComplex R).homologyπ 0)).1
  apply (cancel_epi (inv ((X.chainComplex R).iCycles 0))).1
  apply SSet.chainComplex_hom_ext
  intro x
  have hlift : X.ιChainComplex x ≫ inv ((X.chainComplex R).iCycles 0) =
      (X.chainComplex R).liftCycles (X.ιChainComplex x) 0 (by simp) (by simp) := by
    apply (cancel_mono ((X.chainComplex R).iCycles 0)).1
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, HomologicalComplex.liftCycles_i]
  have hcyc : (X.chainComplex R).liftCycles (X.ιChainComplex x) 0 (by simp) (by simp) ≫
      HomologicalComplex.cyclesMap (SSet.chainComplexMap f R) 0 =
      (Y.chainComplex R).liftCycles (Y.ιChainComplex (f.app _ x)) 0 (by simp) (by simp) := by
    apply (cancel_mono ((Y.chainComplex R).iCycles 0)).1
    rw [Category.assoc, HomologicalComplex.cyclesMap_i, HomologicalComplex.liftCycles_i_assoc,
      HomologicalComplex.liftCycles_i, SSet.ι_chainComplexMap_f]
  calc X.ιChainComplex x ≫ inv ((X.chainComplex R).iCycles 0) ≫ (X.chainComplex R).homologyπ 0 ≫
          SSet.homologyMap f R 0 ≫ Y.homology₀ε R
      = (X.chainComplex R).liftCycles (X.ιChainComplex x) 0 (by simp) (by simp) ≫
          (X.chainComplex R).homologyπ 0 ≫
            HomologicalComplex.homologyMap (SSet.chainComplexMap f R) 0 ≫ Y.homology₀ε R := by
        rw [← Category.assoc, hlift]
    _ = ((X.chainComplex R).liftCycles (X.ιChainComplex x) 0 (by simp) (by simp) ≫
          HomologicalComplex.cyclesMap (SSet.chainComplexMap f R) 0) ≫
            (Y.chainComplex R).homologyπ 0 ≫ Y.homology₀ε R := by
        rw [HomologicalComplex.homologyπ_naturality_assoc, Category.assoc]
    _ = 𝟙 R := by
        rw [hcyc, SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε]
    _ = X.ιChainComplex x ≫ inv ((X.chainComplex R).iCycles 0) ≫
          (X.chainComplex R).homologyπ 0 ≫ X.homology₀ε R := by
        rw [← Category.assoc, hlift, SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε]

private theorem isZero_conePair_homology_one {P : Type} [PartialOrder P]
    (eP : |nerve P| ≃ₜ EuclideanSphere 2)
    (eCone : |nerve (WithTop P)| ≃ₜ ConePair.Disk E3)
    (R : AddCommGrpCat.{0})
    [Mono (nerveMap (coneSource (P := P)).monotone.functor)] :
    IsZero ((SSetPair.of (nerveMap (coneSource (P := P)).monotone.functor)).homology R 1) := by
  let coneIncl : nerve P ⟶ nerve (WithTop P) :=
    nerveMap (coneSource (P := P)).monotone.functor
  let P_cone := SSetPair.of coneIncl
  have hConeContract : ContractibleSpace |nerve (WithTop P)| :=
    haveI : ContractibleSpace (ConePair.Disk E3) :=
      (convex_closedBall (0 : E3 → ℝ) 1).contractibleSpace ⟨0, by simp⟩
    eCone.contractibleSpace
  have hH1 : IsZero ((nerve (WithTop P)).homology R 1) :=
    isZero_sSet_homology_of_contractible_realization (nerve (WithTop P)) hConeContract R (by decide)
  have hSpherePC : PathConnectedSpace (EuclideanSphere 2) :=
    isPathConnected_iff_pathConnectedSpace.mp
      (isPathConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by
        rw [finrank_euclideanSpace_fin]; decide)) (0 : Ambient) zero_le_one)
  have hDiskPC : PathConnectedSpace (ConePair.Disk E3) :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_closedBall (0 : E3 → ℝ) 1).isPathConnected ⟨0, by simp⟩)
  have : PathConnectedSpace |nerve P| := eP.symm.pathConnectedSpace
  have : PathConnectedSpace |nerve (WithTop P)| := eCone.symm.pathConnectedSpace
  have hεNat : (H R 0).map (SSet.toTop.map coneIncl) ≫
      TopCat.singularHomology₀ε |nerve (WithTop P)| R =
      TopCat.singularHomology₀ε |nerve P| R :=
    sSet_homologyMap_comp_homology₀ε (TopCat.toSSet.map (SSet.toTop.map coneIncl)) R
  have hIsoTop : IsIso ((H R 0).map (SSet.toTop.map coneIncl)) := by
    have : IsIso (TopCat.singularHomology₀ε |nerve P| R) := inferInstance
    have : IsIso (TopCat.singularHomology₀ε |nerve (WithTop P)| R) := inferInstance
    have : IsIso ((H R 0).map (SSet.toTop.map coneIncl) ≫
        TopCat.singularHomology₀ε |nerve (WithTop P)| R) := by
      rw [hεNat]; infer_instance
    exact IsIso.of_isIso_comp_right ((H R 0).map (SSet.toTop.map coneIncl))
      (TopCat.singularHomology₀ε |nerve (WithTop P)| R)
  have hIso0 : IsIso (SSet.homologyMap P_cone.hom R 0) := by
    change IsIso (SSet.homologyMap coneIncl R 0)
    have hnat := sSetToSingularIso_naturality coneIncl R 0
    have : IsIso (SSet.homologyMap coneIncl R 0 ≫ (sSetToSingularIso (nerve (WithTop P)) R 0).hom) := by
      rw [hnat]; infer_instance
    exact IsIso.of_isIso_comp_right (SSet.homologyMap coneIncl R 0)
      (sSetToSingularIso (nerve (WithTop P)) R 0).hom
  have hMonoδ : Mono (P_cone.homologyδ R 1 0 rfl) :=
    ShortComplex.Exact.mono_g (P_cone.homology_exact₃ R 1 0 rfl) (hH1.eq_of_src _ _)
  have hδ0 : P_cone.homologyδ R 1 0 rfl = 0 := by
    apply (cancel_mono (SSet.homologyMap P_cone.hom R 0)).1
    rw [zero_comp]
    exact P_cone.homologyδ_comp R 1 0 rfl
  rw [IsZero.iff_id_eq_zero, ← cancel_mono (P_cone.homologyδ R 1 0 rfl),
    Category.id_comp, zero_comp, hδ0]

/-- **Excision / cofiber exact sequence for the literal sphere attachment `SphereAttachment.space d`.**

For any continuous attaching map `d : C(EuclideanSphere 2, EuclideanSphere 2)` and any
abelian group `R : AddCommGrpCat.{0}`:
- `H_0(space d; R) ≅ R`,
- `H_1(space d; R) = 0`,
- `H_n(space d; R) = 0` for all `n ≥ 4`,
- There is a connecting morphism `connect₃ : H_3(space d; R) ⟶ H_2(S²; R)` making
  `0 ⟶ H_3(space d; R) —connect₃→ H_2(S²; R) —H_2(d)→ H_2(S²; R) —H_2(bottom d)→ H_2(space d; R) ⟶ 0`
  exact. -/
theorem sphereAttachment_homology_exact (d : C(EuclideanSphere 2, EuclideanSphere 2))
    (R : AddCommGrpCat.{0}) :
    Nonempty ((H R 0).obj (SphereAttachment.space d) ≅ R) ∧
      IsZero ((H R 1).obj (SphereAttachment.space d)) ∧
      (∀ n : ℕ, 4 ≤ n → IsZero ((H R n).obj (SphereAttachment.space d))) ∧
      (∃ (connect₃ : (H R 3).obj (SphereAttachment.space d) ⟶
            (H R 2).obj (TopCat.of (EuclideanSphere 2)))
         (hcomp₃ : connect₃ ≫ (H R 2).map (TopCat.ofHom d) = 0),
        Mono connect₃ ∧
        (ShortComplex.mk connect₃ ((H R 2).map (TopCat.ofHom d)) hcomp₃).Exact) ∧
      (∃ hcomp₂ : (H R 2).map (TopCat.ofHom d) ≫
            (H R 2).map (TopCat.ofHom (SphereAttachment.bottom d)) = 0,
        (ShortComplex.mk ((H R 2).map (TopCat.ofHom d))
          ((H R 2).map (TopCat.ofHom (SphereAttachment.bottom d))) hcomp₂).Exact ∧
        Epi ((H R 2).map (TopCat.ofHom (SphereAttachment.bottom d)))) := by
  obtain ⟨M⟩ := exists_attachmentPosetModel d
  let coneIncl : nerve M.P ⟶ nerve (WithTop M.P) :=
    nerveMap (coneSource (P := M.P)).monotone.functor
  let cylIncl : nerve (cylinder M.m) ⟶ nerve (Obj M.m) :=
    nerveMap (cylToObj M.m).monotone.functor
  have : Mono coneIncl :=
    mono_nerveMap_of_injective (coneSource (P := M.P)) (fun _ _ h => WithTop.coe_inj.mp h)
  have : Mono cylIncl :=
    mono_nerveMap_of_injective (cylToObj M.m) (fun _ _ h => Subtype.ext h)
  let P_cone := SSetPair.of coneIncl
  let P_obj := SSetPair.of cylIncl
  let sq := FinitePosetAttachment.explicit_square M.m
  let φ : P_cone ⟶ P_obj :=
    SSetPair.homMk (nerveMap (ICyl M.m).monotone.functor)
      (nerveMap (coneToObj M.m).monotone.functor) sq.w
  have : IsIso (SSetPair.chainComplexMap φ R) :=
    isIso_sSetPair_chainComplexMap_of_isPushout R sq
  have hExcIso (n : ℕ) : IsIso (SSetPair.homologyMap φ R n) :=
    (HomologicalComplex.homologyFunctor AddCommGrpCat.{0} _ n).map_isIso
      (SSetPair.chainComplexMap φ R)
  have hConeContract : ContractibleSpace |nerve (WithTop M.P)| :=
    haveI : ContractibleSpace (ConePair.Disk E3) :=
      (convex_closedBall (0 : E3 → ℝ) 1).contractibleSpace ⟨0, by simp⟩
    M.eCone.contractibleSpace
  have hConeZero (n : ℕ) (hn : n ≠ 0) : IsZero ((nerve (WithTop M.P)).homology R n) :=
    isZero_sSet_homology_of_contractible_realization (nerve (WithTop M.P)) hConeContract R hn
  -- For `n ≥ 1`, `P_cone.homologyδ R (n + 1) n : H_{n+1}(cone, P) ≅ H_n(P)`.
  have hConeδIso (n : ℕ) (hn : n ≠ 0) : IsIso (P_cone.homologyδ R (n + 1) n rfl) := by
    have : Mono (P_cone.homologyδ R (n + 1) n rfl) :=
      ShortComplex.Exact.mono_g (P_cone.homology_exact₃ R (n + 1) n rfl)
        ((hConeZero (n + 1) (Nat.succ_ne_zero n)).eq_of_src _ _)
    have : Epi (P_cone.homologyδ R (n + 1) n rfl) :=
      ShortComplex.Exact.epi_f (P_cone.homology_exact₁ R (n + 1) n rfl)
        ((hConeZero n hn).eq_of_tgt _ _)
    exact isIso_of_mono_of_epi _
  -- Homology isomorphisms identifying `P`, `Q`, `cylinder`, `Obj` with `S²` and `space d`.
  let eP (n : ℕ) : (nerve M.P).homology R n ≅ (H R n).obj (TopCat.of (EuclideanSphere 2)) :=
    sSetToSingularIso (nerve M.P) R n ≪≫ (H R n).mapIso (TopCat.isoOfHomeo M.eP)
  let eQ (n : ℕ) : (nerve M.Q).homology R n ≅ (H R n).obj (TopCat.of (EuclideanSphere 2)) :=
    sSetToSingularIso (nerve M.Q) R n ≪≫ (H R n).mapIso (TopCat.isoOfHomeo M.eQ)
  have hR_iso (n : ℕ) : IsIso (SSet.homologyMap (FinitePosetAttachment.R M.m) R n) := by
    have : IsIso ((H R n).map (SSet.toTop.map (FinitePosetAttachment.R M.m))) :=
      isIso_singularHomology_map_of_he (FinitePosetAttachment.realizeProjection_he M.m) R n
    have hnat := sSetToSingularIso_naturality (FinitePosetAttachment.R M.m) R n
    have : IsIso (SSet.homologyMap (FinitePosetAttachment.R M.m) R n ≫
        (sSetToSingularIso (nerve M.Q) R n).hom) := by
      rw [hnat]; infer_instance
    exact IsIso.of_isIso_comp_right (SSet.homologyMap (FinitePosetAttachment.R M.m) R n)
      (sSetToSingularIso (nerve M.Q) R n).hom
  let eCyl_nerve (n : ℕ) : (nerve (cylinder M.m)).homology R n ≅
      (H R n).obj (TopCat.of (EuclideanSphere 2)) :=
    (@asIso _ _ _ _ (SSet.homologyMap (FinitePosetAttachment.R M.m) R n) (hR_iso n)) ≪≫ eQ n
  have hF_iso (n : ℕ) : IsIso ((H R n).map (TopCat.ofHom M.F)) :=
    isIso_singularHomology_map_of_he M.hF R n
  let eObj_nerve (n : ℕ) : (nerve (Obj M.m)).homology R n ≅ (H R n).obj (SphereAttachment.space d) :=
    sSetToSingularIso (nerve (Obj M.m)) R n ≪≫
      @asIso _ _ _ _ ((H R n).map (TopCat.ofHom M.F)) (hF_iso n)
  -- `eCyl_nerve n` and `eObj_nerve n` intertwine `cylIncl` with `SphereAttachment.bottom d`.
  have hBotComm_nerve (n : ℕ) :
      SSet.homologyMap cylIncl R n ≫ (eObj_nerve n).hom =
        (eCyl_nerve n).hom ≫ (H R n).map (TopCat.ofHom (SphereAttachment.bottom d)) := by
    have hJinv : SSet.homologyMap (FinitePosetAttachment.J M.m) R n ≫
        SSet.homologyMap (FinitePosetAttachment.R M.m) R n = 𝟙 _ := by
      rw [← SSet.homologyMap_comp, FinitePosetAttachment.JR, SSet.homologyMap_id]
    have hRinv : (@asIso _ _ _ _ (SSet.homologyMap (FinitePosetAttachment.R M.m) R n)
        (hR_iso n)).inv = SSet.homologyMap (FinitePosetAttachment.J M.m) R n := by
      apply (cancel_mono (SSet.homologyMap (FinitePosetAttachment.R M.m) R n)).1
      rw [asIso_inv, IsIso.inv_hom_id, hJinv]
    have hJeq : (eCyl_nerve n).inv = (eQ n).inv ≫ SSet.homologyMap (FinitePosetAttachment.J M.m) R n := by
      change (eQ n).inv ≫ (@asIso _ _ _ _ (SSet.homologyMap (FinitePosetAttachment.R M.m) R n)
        (hR_iso n)).inv = _
      rw [hRinv]
    apply (cancel_epi (eCyl_nerve n).inv).1
    rw [Iso.inv_hom_id_assoc, hJeq]
    change (eQ n).inv ≫ (SSet.homologyMap (FinitePosetAttachment.J M.m) R n ≫
        SSet.homologyMap cylIncl R n) ≫ (eObj_nerve n).hom = _
    rw [← SSet.homologyMap_comp]
    dsimp only [eObj_nerve, eQ]
    rw [Iso.trans_hom, Iso.trans_inv, Category.assoc, sSetToSingularIso_naturality_assoc]
    have htop : SSet.toTop.map (FinitePosetAttachment.J M.m ≫ cylIncl) ≫ TopCat.ofHom M.F =
        (TopCat.isoOfHomeo M.eQ).hom ≫ TopCat.ofHom (SphereAttachment.bottom d) := by
      apply TopCat.ext
      intro y
      change M.F (SSet.toTop.map (FinitePosetAttachment.J M.m ≫ cylIncl) y) =
        SphereAttachment.bottom d (M.eQ y)
      rw [SSet.toTop.map_comp]
      exact M.hBot y
    rw [asIso_hom, ← (H R n).map_comp, htop, (H R n).map_comp,
      Iso.inv_hom_id_assoc, Functor.mapIso_inv,
      ← (H R n).map_comp_assoc, Iso.inv_hom_id, (H R n).map_id, Category.id_comp]
  let eCyl (n : ℕ) : P_obj.left.homology R n ≅
      (H R n).obj (TopCat.of (EuclideanSphere 2)) :=
    eCyl_nerve n
  let eObj (n : ℕ) : P_obj.right.homology R n ≅ (H R n).obj (SphereAttachment.space d) :=
    eObj_nerve n
  have hBotComm (n : ℕ) :
      SSet.homologyMap P_obj.hom R n ≫ (eObj n).hom =
        (eCyl n).hom ≫ (H R n).map (TopCat.ofHom (SphereAttachment.bottom d)) :=
    hBotComm_nerve n
  -- `eP n` and `eQ n` intertwine `nerveMap m` with `d`.
  have hAttComm (n : ℕ) :
      SSet.homologyMap (nerveMap M.m.monotone.functor) R n ≫ (eQ n).hom =
        (eP n).hom ≫ (H R n).map (TopCat.ofHom d) := by
    dsimp only [eP, eQ]
    rw [Iso.trans_hom, Iso.trans_hom, sSetToSingularIso_naturality_assoc, Category.assoc,
      Functor.mapIso_hom, Functor.mapIso_hom, ← (H R n).map_comp, ← (H R n).map_comp]
    congr 1
    exact singularHomology_map_eq_of_homotopic ⟨M.hAtt⟩ R n
  -- Relative group `P_obj.homology R (n + 1)` identifies with `H_n(S²)` for `n ≥ 1`,
  -- intertwining `P_obj.homologyδ` with `H_n(d)`.
  let eRel (n : ℕ) (hn : n ≠ 0) :
      P_obj.homology R (n + 1) ≅ (H R n).obj (TopCat.of (EuclideanSphere 2)) :=
    (@asIso _ _ _ _ (SSetPair.homologyMap φ R (n + 1)) (hExcIso (n + 1))).symm ≪≫
      @asIso _ _ _ _ (P_cone.homologyδ R (n + 1) n rfl) (hConeδIso n hn) ≪≫ eP n
  have hδComm (n : ℕ) (hn : n ≠ 0) :
      P_obj.homologyδ R (n + 1) n rfl ≫ (eCyl n).hom =
        (eRel n hn).hom ≫ (H R n).map (TopCat.ofHom d) := by
    apply (cancel_epi (SSetPair.homologyMap φ R (n + 1))).1
    have hnat := sSetPair_homologyδ_naturality φ R (n + 1) n rfl
    rw [← Category.assoc, hnat, Category.assoc]
    have hRelPhi : SSetPair.homologyMap φ R (n + 1) ≫ (eRel n hn).hom =
        P_cone.homologyδ R (n + 1) n rfl ≫ (eP n).hom := by
      change SSetPair.homologyMap φ R (n + 1) ≫
          inv (SSetPair.homologyMap φ R (n + 1)) ≫
            P_cone.homologyδ R (n + 1) n rfl ≫ (eP n).hom = _
      rw [IsIso.hom_inv_id_assoc]
    have hδ_rhs : SSetPair.homologyMap φ R (n + 1) ≫ (eRel n hn).hom ≫
        (H R n).map (TopCat.ofHom d) =
        P_cone.homologyδ R (n + 1) n rfl ≫
          SSet.homologyMap (nerveMap M.m.monotone.functor) R n ≫ (eQ n).hom := by
      calc SSetPair.homologyMap φ R (n + 1) ≫ (eRel n hn).hom ≫ (H R n).map (TopCat.ofHom d)
          = (SSetPair.homologyMap φ R (n + 1) ≫ (eRel n hn).hom) ≫ (H R n).map (TopCat.ofHom d) :=
            (Category.assoc _ _ _).symm
        _ = (P_cone.homologyδ R (n + 1) n rfl ≫ (eP n).hom) ≫ (H R n).map (TopCat.ofHom d) := by
            rw [hRelPhi]
        _ = P_cone.homologyδ R (n + 1) n rfl ≫ ((eP n).hom ≫ (H R n).map (TopCat.ofHom d)) :=
            Category.assoc _ _ _
        _ = P_cone.homologyδ R (n + 1) n rfl ≫
              SSet.homologyMap (nerveMap M.m.monotone.functor) R n ≫ (eQ n).hom :=
            congrArg (P_cone.homologyδ R (n + 1) n rfl ≫ ·) (hAttComm n).symm
    rw [hδ_rhs]
    change P_cone.homologyδ R (n + 1) n rfl ≫
        SSet.homologyMap (nerveMap (ICyl M.m).monotone.functor) R n ≫
          SSet.homologyMap (FinitePosetAttachment.R M.m) R n ≫ (eQ n).hom =
      P_cone.homologyδ R (n + 1) n rfl ≫
        SSet.homologyMap (nerveMap M.m.monotone.functor) R n ≫ (eQ n).hom
    have hIJ : SSet.homologyMap (nerveMap (ICyl M.m).monotone.functor) R n ≫
        SSet.homologyMap (FinitePosetAttachment.R M.m) R n ≫ (eQ n).hom =
        SSet.homologyMap (nerveMap M.m.monotone.functor) R n ≫ (eQ n).hom := by
      rw [← Category.assoc, ← SSet.homologyMap_comp, FinitePosetAttachment.IJ]
    exact congrArg (P_cone.homologyδ R (n + 1) n rfl ≫ ·) hIJ
  -- Helper: if `H_n(C) = 0` and `H_n(D, C) = 0`, then `H_n(D) = 0`.
  have hObjZero_of_ends {n : ℕ}
      (hC : IsZero (P_obj.left.homology R n))
      (hRel : IsZero (P_obj.homology R n)) :
      IsZero ((H R n).obj (SphereAttachment.space d)) := by
    have hEx := P_obj.homology_exact₂ R n
    have : Mono (P_obj.homologyπ R n) := hEx.mono_g (hC.eq_of_src _ _)
    have hD : IsZero (P_obj.right.homology R n) := by
      rw [IsZero.iff_id_eq_zero, ← cancel_mono (P_obj.homologyπ R n),
        Category.id_comp, zero_comp]
      exact hRel.eq_of_tgt _ _
    exact hD.of_iso (eObj n).symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Degree 0: path-connectedness of `SphereAttachment.space d`.
    exact ⟨asIso (TopCat.singularHomology₀ε (SphereAttachment.space d) R)⟩
  · -- Degree 1: `H_1(S²) = 0` and `H_1(cone, P) = 0`.
    have hC1 : IsZero (P_obj.left.homology R 1) :=
      (isZero_singularHomologySphereTwo R 1 (by decide) (by decide)).of_iso (eCyl 1)
    have hCone1 : IsZero (P_cone.homology R 1) :=
      isZero_conePair_homology_one M.eP M.eCone R
    have hRel1 : IsZero (P_obj.homology R 1) :=
      hCone1.of_iso (@asIso _ _ _ _ (SSetPair.homologyMap φ R 1) (hExcIso 1)).symm
    exact hObjZero_of_ends hC1 hRel1
  · -- Degrees `n ≥ 4`: `H_n(S²) = 0` and `H_{n-1}(S²) = 0`.
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm0 : m ≠ 0 := by omega
    have hCn : IsZero (P_obj.left.homology R (m + 1)) :=
      (isZero_singularHomologySphereTwo R (m + 1) (by omega) (by omega)).of_iso (eCyl (m + 1))
    have hReln : IsZero (P_obj.homology R (m + 1)) :=
      (isZero_singularHomologySphereTwo R m hm0 (by omega)).of_iso (eRel m hm0)
    exact hObjZero_of_ends hCn hReln
  · -- Degree 3 → 2 connecting map: `0 → H_3(space d) —connect₃→ H_2(S²) —H_2(d)→ H_2(S²)`.
    let connect₃ : (H R 3).obj (SphereAttachment.space d) ⟶
        (H R 2).obj (TopCat.of (EuclideanSphere 2)) :=
      (eObj 3).inv ≫ P_obj.homologyπ R 3 ≫ (eRel 2 (by decide)).hom
    have hcomp₃ : connect₃ ≫ (H R 2).map (TopCat.ofHom d) = 0 := by
      dsimp only [connect₃]
      rw [Category.assoc, Category.assoc, ← hδComm 2 (by decide),
        P_obj.comp_homologyδ_assoc R 3 2 rfl, zero_comp, comp_zero]
    refine ⟨connect₃, hcomp₃, ?_, ?_⟩
    · have hC3 : IsZero (P_obj.left.homology R 3) :=
        (isZero_singularHomologySphereTwo R 3 (by decide) (by decide)).of_iso (eCyl 3)
      have : Mono (P_obj.homologyπ R 3) :=
        (P_obj.homology_exact₂ R 3).mono_g (hC3.eq_of_src _ _)
      dsimp only [connect₃]
      infer_instance
    · let S₁ := ShortComplex.mk (P_obj.homologyπ R 3) (P_obj.homologyδ R 3 2 rfl)
        (P_obj.comp_homologyδ R 3 2 rfl)
      let S₂ := ShortComplex.mk connect₃ ((H R 2).map (TopCat.ofHom d)) hcomp₃
      let eSC : S₁ ≅ S₂ := ShortComplex.isoMk (eObj 3) (eRel 2 (by decide)) (eCyl 2)
        (by dsimp [S₁, S₂, connect₃]; rw [Iso.hom_inv_id_assoc])
        (by dsimp [S₁, S₂]; exact (hδComm 2 (by decide)).symm)
      exact ShortComplex.exact_of_iso eSC (P_obj.homology_exact₃ R 3 2 rfl)
  · -- Degree 2 exactness and epimorphism: `H_2(S²) —H_2(d)→ H_2(S²) —H_2(bottom d)→ H_2(space d) → 0`.
    have hcomp₂ : (H R 2).map (TopCat.ofHom d) ≫
        (H R 2).map (TopCat.ofHom (SphereAttachment.bottom d)) = 0 := by
      apply (cancel_epi (eRel 2 (by decide)).hom).1
      rw [← Category.assoc, ← hδComm 2 (by decide), Category.assoc, ← hBotComm 2,
        P_obj.homologyδ_comp_assoc R 3 2 rfl, zero_comp, comp_zero]
    refine ⟨hcomp₂, ?_, ?_⟩
    · let S₁ := ShortComplex.mk (P_obj.homologyδ R 3 2 rfl) (SSet.homologyMap P_obj.hom R 2)
        (P_obj.homologyδ_comp R 3 2 rfl)
      let S₂ := ShortComplex.mk ((H R 2).map (TopCat.ofHom d))
        ((H R 2).map (TopCat.ofHom (SphereAttachment.bottom d))) hcomp₂
      let eSC : S₁ ≅ S₂ := ShortComplex.isoMk (eRel 2 (by decide)) (eCyl 2) (eObj 2)
        (by dsimp [S₁, S₂]; exact (hδComm 2 (by decide)).symm)
        (by dsimp [S₁, S₂]; exact (hBotComm 2).symm)
      exact ShortComplex.exact_of_iso eSC (P_obj.homology_exact₁ R 3 2 rfl)
    · have hRel2 : IsZero (P_obj.homology R 2) :=
        (isZero_singularHomologySphereTwo R 1 (by decide) (by decide)).of_iso (eRel 1 (by decide))
      have : Epi (SSet.homologyMap P_obj.hom R 2) :=
        (P_obj.homology_exact₂ R 2).epi_f (hRel2.eq_of_tgt _ _)
      have hfac : (H R 2).map (TopCat.ofHom (SphereAttachment.bottom d)) =
          (eCyl 2).inv ≫ SSet.homologyMap P_obj.hom R 2 ≫ (eObj 2).hom := by
        rw [hBotComm 2, Iso.inv_hom_id_assoc]
      rw [hfac]
      infer_instance

end AttachmentExcision

/-! ### Section 5: Complete integral, localized, and torsion homology of `WielandPowerAttachment.space k` -/

section WielandSpaceHomology

/-- Kernel isomorphism from an exact short complex with a monomorphism on the left. -/
private def isoKernelOfExactMono {A B C : AddCommGrpCat.{0}} (f : A ⟶ B) (g : B ⟶ C)
    (hfg : f ≫ g = 0) (hex : (ShortComplex.mk f g hfg).Exact) [Mono f] :
    A ≅ kernel g :=
  let lift {T : AddCommGrpCat.{0}} (k : T ⟶ B) (hk : k ≫ g = 0) : T ⟶ A :=
    have h : ∀ t : T, ∃ a : A, f a = k t := fun t =>
      (ShortComplex.ab_exact_iff _).1 hex (k t) (ConcreteCategory.congr_hom hk t)
    AddCommGrpCat.ofHom
      { toFun := fun t => (h t).choose
        map_zero' := (AddCommGrpCat.mono_iff_injective f).1 inferInstance (by
          rw [(h 0).choose_spec, map_zero, map_zero])
        map_add' := fun x y => (AddCommGrpCat.mono_iff_injective f).1 inferInstance (
          calc f ((h (x + y)).choose) = k (x + y) := (h (x + y)).choose_spec
            _ = k x + k y := map_add k.hom x y
            _ = f ((h x).choose) + f ((h y).choose) := by
              rw [(h x).choose_spec, (h y).choose_spec]
            _ = f ((h x).choose + (h y).choose) := (map_add f.hom _ _).symm) }
  let hlim : IsLimit (KernelFork.ofι f hfg) :=
    KernelFork.IsLimit.ofι _ _
      (fun {T} k hk => lift k hk)
      (fun {T} k hk => by
        ext t
        exact ((ShortComplex.ab_exact_iff _).1 hex (k t)
          (ConcreteCategory.congr_hom hk t)).choose_spec)
      (fun {T} k hk m hm => by
        apply (cancel_mono f).1
        rw [hm]
        ext t
        exact ((ShortComplex.ab_exact_iff _).1 hex (k t)
          (ConcreteCategory.congr_hom hk t)).choose_spec.symm)
  hlim.conePointUniqueUpToIso (limit.isLimit _)

/-- Cokernel isomorphism from an exact short complex with an epimorphism on the right. -/
private def isoCokernelOfExactEpi {A B C : AddCommGrpCat.{0}} (f : A ⟶ B) (g : B ⟶ C)
    (hfg : f ≫ g = 0) (hex : (ShortComplex.mk f g hfg).Exact) [Epi g] :
    C ≅ cokernel f :=
  let hcolim : IsColimit (CokernelCofork.ofπ g hfg) :=
    CokernelCofork.IsColimit.ofπ _ _
      (fun {T} k hk =>
        have hsurj : Function.Surjective g := (AddCommGrpCat.epi_iff_surjective g).1 inferInstance
        have hwd : ∀ b₁ b₂ : B, g b₁ = g b₂ → k b₁ = k b₂ := fun b₁ b₂ hb => by
          have hsub : g (b₁ - b₂) = 0 := by rw [map_sub, hb, sub_self]
          obtain ⟨a, ha⟩ := (ShortComplex.ab_exact_iff _).1 hex (b₁ - b₂) hsub
          have hka : k (b₁ - b₂) = 0 := by
            rw [← ha]
            exact ConcreteCategory.congr_hom hk a
          exact sub_eq_zero.mp (by rwa [map_sub] at hka)
        AddCommGrpCat.ofHom
          { toFun := fun c => k (hsurj c).choose
            map_zero' := by
              rw [hwd (hsurj 0).choose 0 ((hsurj 0).choose_spec.trans (map_zero g.hom).symm),
                map_zero]
            map_add' := fun x y => by
              rw [hwd (hsurj (x + y)).choose ((hsurj x).choose + (hsurj y).choose) (by
                rw [(hsurj (x + y)).choose_spec, map_add, (hsurj x).choose_spec,
                  (hsurj y).choose_spec]), map_add] })
      (fun {T} k hk => by
        ext b
        have hsurj : Function.Surjective g := (AddCommGrpCat.epi_iff_surjective g).1 inferInstance
        have hwd : ∀ b₁ b₂ : B, g b₁ = g b₂ → k b₁ = k b₂ := fun b₁ b₂ hb => by
          have hsub : g (b₁ - b₂) = 0 := by rw [map_sub, hb, sub_self]
          obtain ⟨a, ha⟩ := (ShortComplex.ab_exact_iff _).1 hex (b₁ - b₂) hsub
          have hka : k (b₁ - b₂) = 0 := by
            rw [← ha]
            exact ConcreteCategory.congr_hom hk a
          exact sub_eq_zero.mp (by rwa [map_sub] at hka)
        exact hwd (hsurj (g b)).choose b (hsurj (g b)).choose_spec)
      (fun {T} k hk m hm => by
        apply (cancel_epi g).1
        rw [hm]
        ext b
        have hsurj : Function.Surjective g := (AddCommGrpCat.epi_iff_surjective g).1 inferInstance
        have hwd : ∀ b₁ b₂ : B, g b₁ = g b₂ → k b₁ = k b₂ := fun b₁ b₂ hb => by
          have hsub : g (b₁ - b₂) = 0 := by rw [map_sub, hb, sub_self]
          obtain ⟨a, ha⟩ := (ShortComplex.ab_exact_iff _).1 hex (b₁ - b₂) hsub
          have hka : k (b₁ - b₂) = 0 := by
            rw [← ha]
            exact ConcreteCategory.congr_hom hk a
          exact sub_eq_zero.mp (by rwa [map_sub] at hka)
        exact (hwd (hsurj (g b)).choose b (hsurj (g b)).choose_spec).symm)
  hcolim.coconePointUniqueUpToIso (colimit.isColimit _)

/-- Universal singular homology characterization of the literal `WielandPowerAttachment.space k`
for every `k : ℕ` and every abelian group `R : AddCommGrpCat.{0}`:
- `H_0 ≅ R`,
- `H_1 = 0`,
- `H_2 ≅ cokernel (k • 𝟙 R)`,
- `H_3 ≅ kernel (k • 𝟙 R)`,
- `H_n = 0` for all `n ≥ 4`. -/
theorem wielandPowerAttachment_homology_universal (k : ℕ) (R : AddCommGrpCat.{0}) :
    Nonempty ((H R 0).obj (WielandPowerAttachment.space k) ≅ R) ∧
      IsZero ((H R 1).obj (WielandPowerAttachment.space k)) ∧
      Nonempty ((H R 2).obj (WielandPowerAttachment.space k) ≅ cokernel (k • 𝟙 R)) ∧
      Nonempty ((H R 3).obj (WielandPowerAttachment.space k) ≅ kernel (k • 𝟙 R)) ∧
      (∀ n : ℕ, 4 ≤ n → IsZero ((H R n).obj (WielandPowerAttachment.space k))) := by
  let d := SpherePower.powerMap WielandPowerAttachment.pole k
  obtain ⟨h0, h1, hge4, ⟨connect₃, hcomp₃, hMono₃, hex₃⟩, ⟨hcomp₂, hex₂, hEpi₂⟩⟩ :=
    sphereAttachment_homology_exact d R
  obtain ⟨eS2⟩ := nonempty_singularHomologySphereTwoIso R
  have hd_eq : (H R 2).map (TopCat.ofHom d) =
      k • 𝟙 ((H R 2).obj (TopCat.of (EuclideanSphere 2))) :=
    singularHomology_map_powerMap WielandPowerAttachment.pole k R (by decide)
  have hconj : eS2.inv ≫ (H R 2).map (TopCat.ofHom d) ≫ eS2.hom = k • 𝟙 R := by
    rw [hd_eq, Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, Iso.inv_hom_id]
  have hsq : (H R 2).map (TopCat.ofHom d) ≫ eS2.hom = eS2.hom ≫ (k • 𝟙 R) := by
    rw [← hconj, Iso.hom_inv_id_assoc]
  refine ⟨h0, h1, ?_, ?_, hge4⟩
  · -- `H_2 ≅ cokernel (H_2(d)) ≅ cokernel (k • 𝟙 R)`
    let eCok₁ : (H R 2).obj (WielandPowerAttachment.space k) ≅
        cokernel ((H R 2).map (TopCat.ofHom d)) :=
      isoCokernelOfExactEpi _ _ hcomp₂ hex₂
    let eCok₂ : cokernel ((H R 2).map (TopCat.ofHom d)) ≅ cokernel (k • 𝟙 R) :=
      cokernel.mapIso _ _ eS2 eS2 hsq
    exact ⟨eCok₁ ≪≫ eCok₂⟩
  · -- `H_3 ≅ kernel (H_2(d)) ≅ kernel (k • 𝟙 R)`
    let eKer₁ : (H R 3).obj (WielandPowerAttachment.space k) ≅
        kernel ((H R 2).map (TopCat.ofHom d)) :=
      isoKernelOfExactMono _ _ hcomp₃ hex₃
    let eKer₂ : kernel ((H R 2).map (TopCat.ofHom d)) ≅ kernel (k • 𝟙 R) :=
      kernel.mapIso _ _ eS2 eS2 hsq
    exact ⟨eKer₁ ≪≫ eKer₂⟩

/-- If multiplication by `k` is an automorphism of `R`, then all positive-degree singular
homology groups of `WielandPowerAttachment.space k` with coefficients in `R` vanish. -/
theorem wielandPowerAttachment_acyclic_of_isIso_nsmul (k : ℕ) (R : AddCommGrpCat.{0})
    (hIso : IsIso (k • 𝟙 R)) :
    ∀ n : ℕ, 1 ≤ n → IsZero ((H R n).obj (WielandPowerAttachment.space k)) := by
  obtain ⟨_, h1, ⟨e2⟩, ⟨e3⟩, hge4⟩ := wielandPowerAttachment_homology_universal k R
  intro n hn
  match n with
  | 0 => omega
  | 1 => exact h1
  | 2 =>
    have hπ0 : cokernel.π (k • 𝟙 R) = 0 := by
      rw [← cancel_epi (k • 𝟙 R), cokernel.condition, comp_zero]
    have hCok0 : IsZero (cokernel (k • 𝟙 R)) := by
      rw [IsZero.iff_id_eq_zero, ← cancel_epi (cokernel.π (k • 𝟙 R)), hπ0, zero_comp, comp_zero]
    exact hCok0.of_iso e2
  | 3 =>
    have hι0 : kernel.ι (k • 𝟙 R) = 0 := by
      rw [← cancel_mono (k • 𝟙 R), kernel.condition, zero_comp]
    have hKer0 : IsZero (kernel (k • 𝟙 R)) := by
      rw [IsZero.iff_id_eq_zero, ← cancel_mono (kernel.ι (k • 𝟙 R)), hι0, comp_zero, zero_comp]
    exact hKer0.of_iso e3
  | n + 4 => exact hge4 (n + 4) (by omega)

/-- Helper: `cokernel f ≅ Y` when `f = 0`. -/
private def cokernelIsoOfEqZero {X Y : AddCommGrpCat.{0}} (f : X ⟶ Y) (hf : f = 0) :
    cokernel f ≅ Y := by
  have : IsIso (cokernel.π f) :=
    CokernelCofork.IsColimit.isIso_π (CokernelCofork.ofπ (cokernel.π f) (cokernel.condition f))
      (cokernelIsCokernel f) hf
  exact (asIso (cokernel.π f)).symm

/-- Helper: `kernel f ≅ X` when `f = 0`. -/
private def kernelIsoOfEqZero {X Y : AddCommGrpCat.{0}} (f : X ⟶ Y) (hf : f = 0) :
    kernel f ≅ X := by
  have : IsIso (kernel.ι f) :=
    KernelFork.IsLimit.isIso_ι (KernelFork.ofι (kernel.ι f) (kernel.condition f))
      (kernelIsKernel f) hf
  exact asIso (kernel.ι f)

/-- Helper: `cokernel (k • 𝟙 (AddCommGrpCat.of ℤ)) ≅ AddCommGrpCat.of (ZMod k)`. -/
private def cokernelIntNsmulIsoZMod (k : ℕ) :
    cokernel (k • 𝟙 (AddCommGrpCat.of ℤ)) ≅ AddCommGrpCat.of (ZMod k) := by
  let π : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of (ZMod k) :=
    AddCommGrpCat.ofHom (Int.castAddHom (ZMod k))
  have hcond : (k • 𝟙 (AddCommGrpCat.of ℤ)) ≫ π = 0 := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    change ((k • x : ℤ) : ZMod k) = 0
    simp
  have hsurj : Function.Surjective π := ZMod.intCast_surjective
  have hwd : ∀ {T : AddCommGrpCat.{0}} (g : AddCommGrpCat.of ℤ ⟶ T),
      (k • 𝟙 (AddCommGrpCat.of ℤ)) ≫ g = 0 →
      ∀ z₁ z₂ : ℤ, (z₁ : ZMod k) = (z₂ : ZMod k) → g z₁ = g z₂ := by
    intro T g hg z₁ z₂ hz
    have hg1 : g (k : ℤ) = 0 := by
      have h1 := ConcreteCategory.congr_hom hg (1 : ℤ)
      change g (k • (1 : ℤ)) = 0 at h1
      simpa [nsmul_eq_mul] using h1
    have h0 : ((z₁ - z₂ : ℤ) : ZMod k) = 0 := by rw [Int.cast_sub, hz, sub_self]
    obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (z₁ - z₂) k).1 h0
    have hq' : z₁ - z₂ = q • (k : ℤ) := by
      rw [hq, mul_comm, zsmul_eq_mul]
      rfl
    have hsub : g (z₁ - z₂) = 0 := by
      rw [hq', map_zsmul, hg1, smul_zero]
    exact sub_eq_zero.mp (by rwa [map_sub] at hsub)
  let descFn {T : AddCommGrpCat.{0}} (g : AddCommGrpCat.of ℤ ⟶ T)
      (hg : (k • 𝟙 (AddCommGrpCat.of ℤ)) ≫ g = 0) : AddCommGrpCat.of (ZMod k) ⟶ T :=
    AddCommGrpCat.ofHom
      { toFun := fun c => g (hsurj c).choose
        map_zero' := by
          rw [hwd g hg (hsurj 0).choose 0
            ((hsurj 0).choose_spec.trans Int.cast_zero.symm), map_zero]
        map_add' := fun x y => by
          have hxy : (((hsurj (x + y)).choose : ℤ) : ZMod k) =
              (((hsurj x).choose + (hsurj y).choose : ℤ) : ZMod k) := by
            rw [Int.cast_add]
            exact (hsurj (x + y)).choose_spec.trans
              (congrArg₂ (· + ·) (hsurj x).choose_spec.symm (hsurj y).choose_spec.symm)
          rw [hwd g hg _ _ hxy, map_add] }
  have hcolim : IsColimit (CokernelCofork.ofπ π hcond) :=
    CokernelCofork.IsColimit.ofπ _ _
      (fun {T} g hg => descFn g hg)
      (fun {T} g hg => by
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro z
        exact hwd g hg (hsurj (z : ZMod k)).choose z (hsurj (z : ZMod k)).choose_spec)
      (fun {T} g hg m hm => by
        have : Epi π := (AddCommGrpCat.epi_iff_surjective π).2 hsurj
        apply (cancel_epi π).1
        rw [hm]
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro z
        exact (hwd g hg (hsurj (z : ZMod k)).choose z (hsurj (z : ZMod k)).choose_spec).symm)
  exact (colimit.isColimit _).coconePointUniqueUpToIso hcolim

/-- **Integral singular homology of `WielandPowerAttachment.space k` for every `k ≥ 1`:**
- `H_0(space k; ℤ) ≅ ℤ`,
- `H_2(space k; ℤ) ≅ ZMod k`,
- `H_n(space k; ℤ) = 0` for all `n ≥ 1, n ≠ 2`. -/
theorem wielandPowerAttachment_integral_homology (k : ℕ) (hk : 1 ≤ k) :
    Nonempty ((H (AddCommGrpCat.of ℤ) 0).obj (WielandPowerAttachment.space k) ≅
        AddCommGrpCat.of ℤ) ∧
      Nonempty ((H (AddCommGrpCat.of ℤ) 2).obj (WielandPowerAttachment.space k) ≅
        AddCommGrpCat.of (ZMod k)) ∧
      (∀ n : ℕ, 1 ≤ n → n ≠ 2 →
        IsZero ((H (AddCommGrpCat.of ℤ) n).obj (WielandPowerAttachment.space k))) := by
  obtain ⟨h0, h1, ⟨e2⟩, ⟨e3⟩, hge4⟩ :=
    wielandPowerAttachment_homology_universal k (AddCommGrpCat.of ℤ)
  refine ⟨h0, ⟨e2 ≪≫ cokernelIntNsmulIsoZMod k⟩, ?_⟩
  intro n hn hn2
  match n with
  | 0 => omega
  | 1 => exact h1
  | 2 => exact (hn2 rfl).elim
  | 3 =>
    have hMono : Mono (k • 𝟙 (AddCommGrpCat.of ℤ)) := by
      rw [AddCommGrpCat.mono_iff_injective]
      intro a b hab
      have hk0 : (k : ℤ) ≠ 0 := by omega
      change (k : ℤ) * a = (k : ℤ) * b at hab
      exact mul_left_cancel₀ hk0 hab
    have hι0 : kernel.ι (k • 𝟙 (AddCommGrpCat.of ℤ)) = 0 := by
      rw [← cancel_mono (k • 𝟙 (AddCommGrpCat.of ℤ)), kernel.condition, zero_comp]
    have hKer0 : IsZero (kernel (k • 𝟙 (AddCommGrpCat.of ℤ))) := by
      rw [IsZero.iff_id_eq_zero, ← cancel_mono (kernel.ι (k • 𝟙 (AddCommGrpCat.of ℤ))),
        hι0, comp_zero, zero_comp]
    exact hKer0.of_iso e3
  | n + 4 => exact hge4 (n + 4) (by omega)

/-- **Discriminating `k = 0` integral homology** (attaching along the constant map yields
`S² ∨ S³`, with `H_2 ≅ ℤ` and `H_3 ≅ ℤ`). -/
theorem wielandPowerAttachment_integral_homology_zero :
    Nonempty ((H (AddCommGrpCat.of ℤ) 2).obj (WielandPowerAttachment.space 0) ≅
        AddCommGrpCat.of ℤ) ∧
      Nonempty ((H (AddCommGrpCat.of ℤ) 3).obj (WielandPowerAttachment.space 0) ≅
        AddCommGrpCat.of ℤ) := by
  obtain ⟨_, _, ⟨e2⟩, ⟨e3⟩, _⟩ :=
    wielandPowerAttachment_homology_universal 0 (AddCommGrpCat.of ℤ)
  have hz : (0 : ℕ) • 𝟙 (AddCommGrpCat.of ℤ) = 0 := zero_nsmul _
  exact ⟨⟨e2 ≪≫ cokernelIsoOfEqZero _ hz⟩, ⟨e3 ≪≫ kernelIsoOfEqZero _ hz⟩⟩

/-- **Localized homology away from `k`:** for every `k ≥ 1`, all positive-degree singular
homology groups of `WielandPowerAttachment.space k` with `ℤ[1/k]`-coefficients vanish. -/
theorem wielandPowerAttachment_localized_acyclic (k : ℕ) (_hk : 1 ≤ k) :
    ∀ n : ℕ, 1 ≤ n →
      IsZero ((H (AddCommGrpCat.of (Localization.Away (k : ℤ))) n).obj
        (WielandPowerAttachment.space k)) := by
  apply wielandPowerAttachment_acyclic_of_isIso_nsmul k
  let S := Localization.Away (k : ℤ)
  let u : Sˣ := (IsLocalization.Away.algebraMap_isUnit (S := S) (k : ℤ)).unit
  let inv : AddCommGrpCat.of S ⟶ AddCommGrpCat.of S :=
    AddCommGrpCat.ofHom (AddMonoidHom.mulLeft ((u⁻¹ : Sˣ) : S))
  have hu : (u : S) = (k : S) := by
    change algebraMap ℤ S (k : ℤ) = (k : S)
    simp
  refine ⟨⟨inv, ?_, ?_⟩⟩
  · ext x
    change ((u⁻¹ : Sˣ) : S) * (k • x) = x
    rw [nsmul_eq_mul, ← mul_assoc, ← hu, Units.inv_mul, one_mul]
  · ext x
    change k • (((u⁻¹ : Sˣ) : S) * x) = x
    rw [nsmul_eq_mul, ← mul_assoc, ← hu, Units.mul_inv, one_mul]

/-- **Rational homology:** for every `k ≥ 1`, all positive-degree rational singular homology
groups of `WielandPowerAttachment.space k` vanish. -/
theorem wielandPowerAttachment_rational_acyclic (k : ℕ) (hk : 1 ≤ k) :
    ∀ n : ℕ, 1 ≤ n →
      IsZero ((H (AddCommGrpCat.of ℚ) n).obj (WielandPowerAttachment.space k)) := by
  apply wielandPowerAttachment_acyclic_of_isIso_nsmul k
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let inv : AddCommGrpCat.of ℚ ⟶ AddCommGrpCat.of ℚ :=
    AddCommGrpCat.ofHom (AddMonoidHom.mulLeft (k : ℚ)⁻¹)
  refine ⟨⟨inv, ?_, ?_⟩⟩
  · ext x
    change (k : ℚ)⁻¹ * (k • x) = x
    rw [nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hk0, one_mul]
  · ext x
    change k • ((k : ℚ)⁻¹ * x) = x
    rw [nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hk0, one_mul]

/-- **Mod-`k` homology:** `H_2(space k; ZMod k) ≅ ZMod k` and `H_3(space k; ZMod k) ≅ ZMod k`. -/
theorem wielandPowerAttachment_modSelf_homology (k : ℕ) :
    Nonempty ((H (AddCommGrpCat.of (ZMod k)) 2).obj (WielandPowerAttachment.space k) ≅
        AddCommGrpCat.of (ZMod k)) ∧
      Nonempty ((H (AddCommGrpCat.of (ZMod k)) 3).obj (WielandPowerAttachment.space k) ≅
        AddCommGrpCat.of (ZMod k)) := by
  obtain ⟨_, _, ⟨e2⟩, ⟨e3⟩, _⟩ :=
    wielandPowerAttachment_homology_universal k (AddCommGrpCat.of (ZMod k))
  have hz : k • 𝟙 (AddCommGrpCat.of (ZMod k)) = 0 := by
    ext x
    change k • x = 0
    simp [nsmul_eq_mul]
  exact ⟨⟨e2 ≪≫ cokernelIsoOfEqZero _ hz⟩, ⟨e3 ≪≫ kernelIsoOfEqZero _ hz⟩⟩

/-- **Coprime-torsion acyclicity:** if `Nat.Coprime k q`, all positive-degree mod-`q` homology
groups of `WielandPowerAttachment.space k` vanish. -/
theorem wielandPowerAttachment_coprime_acyclic (k q : ℕ) (hcop : Nat.Coprime k q) :
    ∀ n : ℕ, 1 ≤ n →
      IsZero ((H (AddCommGrpCat.of (ZMod q)) n).obj (WielandPowerAttachment.space k)) := by
  apply wielandPowerAttachment_acyclic_of_isIso_nsmul k
  let u : (ZMod q)ˣ := ZMod.unitOfCoprime k hcop
  let inv : AddCommGrpCat.of (ZMod q) ⟶ AddCommGrpCat.of (ZMod q) :=
    AddCommGrpCat.ofHom (AddMonoidHom.mulLeft ((u⁻¹ : (ZMod q)ˣ) : ZMod q))
  have hu : (u : ZMod q) = (k : ZMod q) := ZMod.coe_unitOfCoprime k hcop
  refine ⟨⟨inv, ?_, ?_⟩⟩
  · ext x
    change ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * (k • x) = x
    rw [nsmul_eq_mul, ← mul_assoc, ← hu, Units.inv_mul, one_mul]
  · ext x
    change k • (((u⁻¹ : (ZMod q)ˣ) : ZMod q) * x) = x
    rw [nsmul_eq_mul, ← mul_assoc, ← hu, Units.mul_inv, one_mul]

/-- **Nontrivial discriminating consumer at `p = 2` (contrasted with `k = 0` and `q = 3`):**
Checks simultaneously on the literal `WielandPowerAttachment.space 2`:
1. `H_2(space 2; ℤ) ≅ ZMod 2` (in particular nontrivial and 2-torsion),
2. `H_3(space 2; ℤ) = 0` and `H_n(space 2; ℤ) = 0` for all `n ≥ 1, n ≠ 2`,
3. `H_n(space 2; ℤ[1/2]) = 0` and `H_n(space 2; ℚ) = 0` for all `n ≥ 1`,
4. `H_2(space 2; ZMod 2) ≅ ZMod 2` and `H_3(space 2; ZMod 2) ≅ ZMod 2`,
5. `H_2(space 2; ZMod 3) = 0` and `H_3(space 2; ZMod 3) = 0`,
6. Contrast at `k = 0`: `H_3(space 0; ℤ) ≅ ℤ` (nontrivial, unlike `k = 2`). -/
theorem consumer_two_and_zero_contrast :
    Nonempty ((H (AddCommGrpCat.of ℤ) 2).obj (WielandPowerAttachment.space 2) ≅
        AddCommGrpCat.of (ZMod 2)) ∧
      Nontrivial ((H (AddCommGrpCat.of ℤ) 2).obj (WielandPowerAttachment.space 2)) ∧
      (∀ x : (H (AddCommGrpCat.of ℤ) 2).obj (WielandPowerAttachment.space 2), 2 • x = 0) ∧
      (∀ n : ℕ, 1 ≤ n → n ≠ 2 →
        IsZero ((H (AddCommGrpCat.of ℤ) n).obj (WielandPowerAttachment.space 2))) ∧
      (∀ n : ℕ, 1 ≤ n →
        IsZero ((H (AddCommGrpCat.of (Localization.Away (2 : ℤ))) n).obj
          (WielandPowerAttachment.space 2))) ∧
      (∀ n : ℕ, 1 ≤ n →
        IsZero ((H (AddCommGrpCat.of ℚ) n).obj (WielandPowerAttachment.space 2))) ∧
      Nonempty ((H (AddCommGrpCat.of (ZMod 2)) 2).obj (WielandPowerAttachment.space 2) ≅
        AddCommGrpCat.of (ZMod 2)) ∧
      Nonempty ((H (AddCommGrpCat.of (ZMod 2)) 3).obj (WielandPowerAttachment.space 2) ≅
        AddCommGrpCat.of (ZMod 2)) ∧
      IsZero ((H (AddCommGrpCat.of (ZMod 3)) 2).obj (WielandPowerAttachment.space 2)) ∧
      IsZero ((H (AddCommGrpCat.of (ZMod 3)) 3).obj (WielandPowerAttachment.space 2)) ∧
      Nontrivial ((H (AddCommGrpCat.of ℤ) 3).obj (WielandPowerAttachment.space 0)) := by
  obtain ⟨_, ⟨e2⟩, hZero⟩ := wielandPowerAttachment_integral_homology 2 (by decide)
  obtain ⟨hMod2_2, hMod2_3⟩ := wielandPowerAttachment_modSelf_homology 2
  have hMod3 := wielandPowerAttachment_coprime_acyclic 2 3 (by decide)
  obtain ⟨_, ⟨e0_3⟩⟩ := wielandPowerAttachment_integral_homology_zero
  refine ⟨⟨e2⟩, ?_, ?_, hZero,
    wielandPowerAttachment_localized_acyclic 2 (by decide),
    wielandPowerAttachment_rational_acyclic 2 (by decide),
    hMod2_2, hMod2_3, hMod3 2 (by decide), hMod3 3 (by decide), ?_⟩
  · exact ⟨⟨e2.inv 0, e2.inv 1, fun h => by
      have := congrArg e2.hom h
      simp only [Iso.inv_hom_id_apply] at this
      exact zero_ne_one this⟩⟩
  · intro x
    apply (AddCommGrpCat.mono_iff_injective e2.hom).1 inferInstance
    rw [map_nsmul, map_zero, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  · exact ⟨⟨e0_3.inv 0, e0_3.inv 1, fun h => by
      have := congrArg e0_3.hom h
      simp only [Iso.inv_hom_id_apply] at this
      exact zero_ne_one this⟩⟩

end WielandSpaceHomology

end
end WielandAttachmentHomologyProbe
