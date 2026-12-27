module

public import AttachmentHomology
public import HigherToposTheory.Chapter5.AbelianGroupLocalization
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.MapHomologicalComplex
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Localized Augmentation Quasi-Isomorphism for `WielandPowerAttachment.space p`

Interoperability probe refining `AttachmentHomology` (`WielandAttachmentHomologyProbe`) to the
exact augmentation quasi-isomorphism interface required by `em-fiber-feasibility` and `#4778`
(`AcyclicFiberHomology`):

1. **Exact augmentation criterion (arbitrary `C`):** if `X : SSet.{w}` is connected and
   `IsZero (X.homology R n)` for all `n ≥ 1`, then the literal terminal augmentation
   `f : X ⟶ Δ[0]` is a `QuasiIso` on `SSet.chainComplexMap f R` — proved directly via the
   canonical `H₀` augmentation equation `SSet.homologyMap f R 0 ≫ Δ[0].homology₀ε R = X.homology₀ε R`
   and the literal homology maps `SSet.homologyMap f R n` in every degree `n ≥ 1`.
2. **Topological vs. simplicial singular nerve equivalence:** `QuasiIso` of the literal
   topological augmentation `t : X ⟶ TopCat.of PUnit` on `singularChainComplexFunctor` is
   equivalent to `QuasiIso` of `f : TopCat.toSSet.obj X ⟶ Δ[0]` on `SSet.chainComplexMap`.
3. **Coefficient category transport:** via Mathlib's `SSet.chainComplexFunctorObjCompMapIso` and
   `HomologicalComplex.quasiIso_map_iff_of_preservesHomology` applied to the exact,
   coproduct-preserving, isomorphism-reflecting forgetful functor
   `forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w}`, `QuasiIso (SSet.chainComplexMap f M)` is
   equivalent to `QuasiIso (SSet.chainComplexMap f (AddCommGrpCat.of M))`.
   In particular, `intAwayModule p := ModuleCat.of (IntAway p) (IntAway p)` (used by
   `em-fiber-feasibility` and `#4778`) transports with zero mismatch to
   `AddCommGrpCat.of (Localization.Away (p : ℤ))` (used by `AttachmentHomology`).
4. **Application to `WielandPowerAttachment.space p` and concrete `p = 2` consumer:**
   establishes the exact augmentation `QuasiIso` on both `WielandPowerAttachment.space p` and
   `TopCat.toSSet.obj (WielandPowerAttachment.space p)` with `intAwayModule p`, plus a
   discriminating `p = 2` consumer with `#4778`-shaped strict vertex-fiber compatibility and
   non-vacuity contrasts over `ℤ` and at `k = 0`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology SSet Opposite
open HigherToposTheory WielandAttachmentHomologyProbe
open scoped Simplicial

namespace LocalizedAugmentationProbe

noncomputable section

/-! ### Section 1: Exact simplicial and topological augmentation criterion -/

section AugmentationCriterion

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  [CategoryWithHomology C]

/-- Naturality of the canonical `H₀` augmentation `SSet.homology₀ε` for every simplicial map. -/
theorem sSet_homologyMap_comp_homology₀ε {X Y : SSet.{w}} (f : X ⟶ Y) (R : C) :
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

/-- The terminal `0`-simplex `Δ[0]` is connected. -/
instance isConnected_stdSimplex_zero : (Δ[0] : SSet.{w}).IsConnected := by
  have hsub : Subsingleton (π₀ (Δ[0] : SSet.{w})) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨x, rfl⟩ := π₀.mk_surjective a
    obtain ⟨y, rfl⟩ := π₀.mk_surjective b
    congr 1
    exact SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
  have : SSet.IsPreconnected (Δ[0] : SSet.{w}) := hsub
  exact {}

/-- Positive-degree simplicial homology of `Δ[0]` vanishes for every coefficient object `R : C`. -/
theorem isZero_homology_stdSimplex_zero (R : C) (n : ℕ) (hn : 1 ≤ n) :
    IsZero ((Δ[0] : SSet.{w}).homology R n) := by
  have : (Δ[0] : SSet.{w}).HasDimensionLT 1 := by
    change SSet.HasDimensionLT (Δ[0] : SSet.{w}) (0 + 1)
    infer_instance
  exact SSet.isZero_homology_of_hasDimensionLT (X := (Δ[0] : SSet.{w})) (R := R) n 1 hn

/-- For any connected simplicial set `X`, the literal augmentation `f : X ⟶ Δ[0]` induces an
isomorphism on `H₀` (certified via the canonical augmentation triangle `homology₀ε`). -/
theorem isIso_homologyMap_zero_of_isConnected {X : SSet.{w}} [X.IsConnected]
    (f : X ⟶ (Δ[0] : SSet.{w})) (R : C) :
    IsIso (SSet.homologyMap f R 0) := by
  have hcomp : SSet.homologyMap f R 0 ≫ (Δ[0] : SSet.{w}).homology₀ε R = X.homology₀ε R :=
    sSet_homologyMap_comp_homology₀ε f R
  have : IsIso (SSet.homologyMap f R 0 ≫ (Δ[0] : SSet.{w}).homology₀ε R) := by
    rw [hcomp]
    infer_instance
  exact IsIso.of_isIso_comp_right (SSet.homologyMap f R 0) ((Δ[0] : SSet.{w}).homology₀ε R)

/-- If `H_n(X; R) = 0` for `n ≥ 1`, then the literal augmentation `f : X ⟶ Δ[0]` induces an
isomorphism on `H_n`. -/
theorem isIso_homologyMap_pos_of_isZero {X : SSet.{w}} (f : X ⟶ (Δ[0] : SSet.{w}))
    (R : C) {n : ℕ} (hn : 1 ≤ n) (hX : IsZero (X.homology R n)) :
    IsIso (SSet.homologyMap f R n) := by
  have h0 : IsZero ((Δ[0] : SSet.{w}).homology R n) := isZero_homology_stdSimplex_zero R n hn
  exact ⟨⟨0, hX.eq_of_src _ _, h0.eq_of_src _ _⟩⟩

/-- **Exact augmentation quasi-isomorphism criterion:** if `X : SSet.{w}` is connected and
`IsZero (X.homology R n)` for all `n ≥ 1`, then any morphism `f : X ⟶ Δ[0]` induces a
`QuasiIso` on `SSet.chainComplexMap f R` (using the actual augmentation in degree `0` and the
actual map `SSet.homologyMap f R n` in every degree `n ≥ 1`). -/
theorem quasiIso_chainComplexMap_to_stdSimplex₀_of_isConnected_of_isZero
    {X : SSet.{w}} [X.IsConnected] (f : X ⟶ (Δ[0] : SSet.{w})) (R : C)
    (hpos : ∀ n : ℕ, 1 ≤ n → IsZero (X.homology R n)) :
    QuasiIso (SSet.chainComplexMap f R) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  match n with
  | 0 => exact isIso_homologyMap_zero_of_isConnected f R
  | k + 1 =>
    exact isIso_homologyMap_pos_of_isZero f R (Nat.succ_le_succ (Nat.zero_le k))
      (hpos (k + 1) (Nat.succ_le_succ (Nat.zero_le k)))

/-- `TopCat.toSSet.obj (TopCat.of PUnit)` is terminal in `SSet.{w}`. -/
def isTerminal_toSSet_pUnit : IsTerminal (TopCat.toSSet.obj (TopCat.of PUnit.{w + 1})) :=
  IsTerminal.ofUniqueHom
    (fun X =>
      { app := fun n => TypeCat.ofHom (fun _ =>
          ULift.up (TopCat.ofHom (ContinuousMap.const (SimplexCategory.toTop.{w}.obj n.unop)
            (PUnit.unit : PUnit.{w + 1}))))
        naturality := fun _ _ _ => by
          ext x
          apply ULift.ext
          apply TopCat.ext
          intro _
          rfl })
    (fun _ _ => by
      ext n x
      apply ULift.ext
      apply TopCat.ext
      intro _
      rfl)

/-- Canonical isomorphism between the singular nerve of the point and `Δ[0]`. -/
def toSSetPUnitIsoStdSimplex₀ :
    TopCat.toSSet.obj (TopCat.of PUnit.{w + 1}) ≅ (Δ[0] : SSet.{w}) :=
  isTerminal_toSSet_pUnit.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀

/-- The literal topological augmentation `t : X ⟶ TopCat.of PUnit` induces a `QuasiIso` on
`singularChainComplexFunctor` if and only if the literal simplicial augmentation
`f : TopCat.toSSet.obj X ⟶ Δ[0]` induces a `QuasiIso` on `SSet.chainComplexMap`. -/
theorem quasiIso_singularChainComplexMap_iff_toSSet (X : TopCat.{w})
    (t : X ⟶ TopCat.of PUnit.{w + 1})
    (f : TopCat.toSSet.obj X ⟶ (Δ[0] : SSet.{w})) (R : C) :
    QuasiIso (((singularChainComplexFunctor C).obj R).map t) ↔
      QuasiIso (SSet.chainComplexMap f R) := by
  change QuasiIso (SSet.chainComplexMap (TopCat.toSSet.map t) R) ↔
    QuasiIso (SSet.chainComplexMap f R)
  let e : TopCat.toSSet.obj (TopCat.of PUnit.{w + 1}) ≅ (Δ[0] : SSet.{w}) :=
    toSSetPUnitIsoStdSimplex₀
  have hcomp : TopCat.toSSet.map t ≫ e.hom = f :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hch : SSet.chainComplexMap (TopCat.toSSet.map t) R ≫ SSet.chainComplexMap e.hom R =
      SSet.chainComplexMap f R := by
    rw [← Functor.map_comp, hcomp]
  have : IsIso (SSet.chainComplexMap e.hom R) :=
    ((SSet.chainComplexFunctor C).obj R).map_isIso e.hom
  have : QuasiIso (SSet.chainComplexMap e.hom R) := inferInstance
  constructor
  · intro _
    rw [← hch]
    exact quasiIso_comp (SSet.chainComplexMap (TopCat.toSSet.map t) R)
      (SSet.chainComplexMap e.hom R)
  · intro hf
    have : QuasiIso (SSet.chainComplexMap (TopCat.toSSet.map t) R ≫
        SSet.chainComplexMap e.hom R) := by
      rwa [hch]
    exact quasiIso_of_comp_right
      (SSet.chainComplexMap (TopCat.toSSet.map t) R)
      (SSet.chainComplexMap e.hom R)

end AugmentationCriterion

/-! ### Section 2: Functorial coefficient transport (`ModuleCat S ⥤ AddCommGrpCat`) -/

section CoefficientTransport

universe w v₁ v₂ u₁ u₂

/-- **General functorial transport of simplicial chain quasi-isomorphisms:**
if `F : C ⥤ D` is additive, preserves `w`-small coproducts, preserves homology, and reflects
isomorphisms, then `SSet.chainComplexMap f R` is a `QuasiIso` in `C` if and only if
`SSet.chainComplexMap f (F.obj R)` is a `QuasiIso` in `D`. -/
theorem quasiIso_chainComplexMap_iff_map
    {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    [Preadditive C] [Preadditive D] [HasCoproducts.{w} C] [HasCoproducts.{w} D]
    [CategoryWithHomology C] [CategoryWithHomology D]
    (F : C ⥤ D) [F.Additive] [F.PreservesHomology] [F.ReflectsIsomorphisms]
    [∀ (T : Type w), PreservesColimitsOfShape (Discrete T) F]
    (R : C) {X Y : SSet.{w}} (f : X ⟶ Y) :
    QuasiIso (SSet.chainComplexMap f R) ↔ QuasiIso (SSet.chainComplexMap f (F.obj R)) := by
  let e := SSet.chainComplexFunctorObjCompMapIso F R
  have hnat : (F.mapHomologicalComplex (.down ℕ)).map (SSet.chainComplexMap f R) ≫ e.hom.app Y =
      e.hom.app X ≫ SSet.chainComplexMap f (F.obj R) :=
    e.hom.naturality f
  have hsq : QuasiIso ((F.mapHomologicalComplex (.down ℕ)).map (SSet.chainComplexMap f R)) ↔
      QuasiIso (SSet.chainComplexMap f (F.obj R)) := by
    have : IsIso (e.hom.app X) := inferInstance
    have : IsIso (e.hom.app Y) := inferInstance
    have : QuasiIso (e.hom.app X) := inferInstance
    have : QuasiIso (e.hom.app Y) := inferInstance
    constructor
    · intro _
      have : QuasiIso (e.hom.app X ≫ SSet.chainComplexMap f (F.obj R)) := by
        rw [← hnat]
        infer_instance
      exact quasiIso_of_comp_left (e.hom.app X) (SSet.chainComplexMap f (F.obj R))
    · intro _
      have : QuasiIso ((F.mapHomologicalComplex (.down ℕ)).map (SSet.chainComplexMap f R) ≫
          e.hom.app Y) := by
        rw [hnat]
        infer_instance
      exact quasiIso_of_comp_right
        ((F.mapHomologicalComplex (.down ℕ)).map (SSet.chainComplexMap f R))
        (e.hom.app Y)
  rw [← hsq, HomologicalComplex.quasiIso_map_iff_of_preservesHomology]

/-- **Module-to-abelian-group transport on simplicial chains:**
for any ring `S` and any `M : ModuleCat.{w} S`, transporting along
`forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w}` gives an exact equivalence of `QuasiIso`
on `SSet.chainComplexMap f`. -/
theorem quasiIso_chainComplexMap_moduleCat_iff_addCommGrp
    {S : Type w} [Ring S] (M : ModuleCat.{w} S) {X Y : SSet.{w}} (f : X ⟶ Y) :
    QuasiIso (SSet.chainComplexMap f M) ↔
      QuasiIso (SSet.chainComplexMap f (AddCommGrpCat.of M)) :=
  quasiIso_chainComplexMap_iff_map (forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w}) M f

/-- **Module-to-abelian-group transport on topological singular chains:**
for any ring `S`, `M : ModuleCat.{w} S`, and continuous morphism `g : X ⟶ Y` in `TopCat.{w}`. -/
theorem quasiIso_singularChainComplexMap_moduleCat_iff_addCommGrp
    {S : Type w} [Ring S] (M : ModuleCat.{w} S) {X Y : TopCat.{w}} (g : X ⟶ Y) :
    QuasiIso (((singularChainComplexFunctor (ModuleCat.{w} S)).obj M).map g) ↔
      QuasiIso (((singularChainComplexFunctor AddCommGrpCat.{w}).obj (AddCommGrpCat.of M)).map g) :=
  quasiIso_chainComplexMap_moduleCat_iff_addCommGrp M (TopCat.toSSet.map g)

end CoefficientTransport

/-! ### Section 3: Exact augmentation quasi-isomorphisms for `WielandPowerAttachment.space p` -/

section WielandLocalizedAugmentation

/-- The ring `ℤ[1/p]`, matching `HigherToposTheory.AbelianGroupLocalization.IntAway` and
`EMFiberFeasibility.IntAway`. -/
abbrev IntAway (p : ℕ) : Type := AbelianGroupLocalization.IntAway p

/-- The free rank-1 module `ℤ[1/p]` in `ModuleCat.{0} (IntAway p)`, matching
`EMFiberFeasibility.intAwayModule` and the `ModuleCat` coefficient interface of `#4778`. -/
noncomputable abbrev intAwayModule (p : ℕ) : ModuleCat.{0} (IntAway p) :=
  ModuleCat.of (IntAway p) (IntAway p)

/-- The singular nerve `TopCat.toSSet.obj (WielandPowerAttachment.space p)` is connected
(from `PathConnectedSpace (WielandPowerAttachment.space p)`). -/
instance isConnected_toSSet_wielandPowerAttachment (p : ℕ) :
    (TopCat.toSSet.obj (WielandPowerAttachment.space p)).IsConnected :=
  inferInstance

/-- **Reusable module-coefficient augmentation quasi-isomorphism for `WielandPowerAttachment.space p`:**
for any ring `S` and any `M : ModuleCat.{0} S` on which multiplication by `p` is an isomorphism
(in particular whenever `(p : S)` is a unit), the literal simplicial augmentation
`f : TopCat.toSSet.obj (WielandPowerAttachment.space p) ⟶ Δ[0]` is a `QuasiIso`. -/
theorem quasiIso_chainComplexMap_toSSet_wielandPowerAttachment_of_isIso_nsmul
    (p : ℕ) {S : Type} [Ring S] (M : ModuleCat.{0} S)
    (hIso : IsIso (p • 𝟙 (AddCommGrpCat.of M)))
    (f : TopCat.toSSet.obj (WielandPowerAttachment.space p) ⟶ (Δ[0] : SSet.{0})) :
    QuasiIso (SSet.chainComplexMap f M) := by
  rw [quasiIso_chainComplexMap_moduleCat_iff_addCommGrp]
  exact quasiIso_chainComplexMap_to_stdSimplex₀_of_isConnected_of_isZero f (AddCommGrpCat.of M)
    (wielandPowerAttachment_acyclic_of_isIso_nsmul p (AddCommGrpCat.of M) hIso)

/-- Convenience version: if `(p : S)` is a unit in a ring `S`, then `WielandPowerAttachment.space p`
has acyclic literal singular nerve over every `M : ModuleCat.{0} S`. -/
theorem quasiIso_chainComplexMap_toSSet_wielandPowerAttachment_of_isUnit
    (p : ℕ) {S : Type} [Ring S] (M : ModuleCat.{0} S) (hu : IsUnit (p : S))
    (f : TopCat.toSSet.obj (WielandPowerAttachment.space p) ⟶ (Δ[0] : SSet.{0})) :
    QuasiIso (SSet.chainComplexMap f M) := by
  apply quasiIso_chainComplexMap_toSSet_wielandPowerAttachment_of_isIso_nsmul p M
  obtain ⟨u, hup⟩ := hu
  let inv : AddCommGrpCat.of M ⟶ AddCommGrpCat.of M :=
    AddCommGrpCat.ofHom
      (AddMonoidHom.mk' (fun x : M => ((u⁻¹ : Sˣ) : S) • x) (fun x y => smul_add _ x y))
  refine ⟨⟨inv, ?_, ?_⟩⟩
  · ext x
    change ((u⁻¹ : Sˣ) : S) • (p • x) = x
    rw [← Nat.cast_smul_eq_nsmul S, ← mul_smul, ← hup, Units.inv_mul, one_smul]
  · ext x
    change p • (((u⁻¹ : Sˣ) : S) • x) = x
    rw [← Nat.cast_smul_eq_nsmul S, ← mul_smul, ← hup, Units.mul_inv, one_smul]

/-- **Exact `AddCommGrpCat` augmentation `QuasiIso` on the literal singular nerve of
`WielandPowerAttachment.space p` with `ℤ[1/p]`.** -/
theorem quasiIso_chainComplexMap_toSSet_wielandPowerAttachment_addCommGrp
    (p : ℕ) (hp : 1 ≤ p)
    (f : TopCat.toSSet.obj (WielandPowerAttachment.space p) ⟶ (Δ[0] : SSet.{0})) :
    QuasiIso (SSet.chainComplexMap f (AddCommGrpCat.of (IntAway p))) :=
  quasiIso_chainComplexMap_to_stdSimplex₀_of_isConnected_of_isZero f
    (AddCommGrpCat.of (IntAway p))
    (wielandPowerAttachment_localized_acyclic p hp)

/-- **Exact `AddCommGrpCat` augmentation `QuasiIso` on the literal topological space
`WielandPowerAttachment.space p` with `ℤ[1/p]`.** -/
theorem quasiIso_singularChainComplexMap_wielandPowerAttachment_addCommGrp
    (p : ℕ) (hp : 1 ≤ p)
    (t : WielandPowerAttachment.space p ⟶ TopCat.of PUnit.{1}) :
    QuasiIso (((singularChainComplexFunctor AddCommGrpCat.{0}).obj
      (AddCommGrpCat.of (IntAway p))).map t) :=
  (quasiIso_singularChainComplexMap_iff_toSSet (WielandPowerAttachment.space p) t
    (SSet.stdSimplex.isTerminalObj₀.from _) (AddCommGrpCat.of (IntAway p))).2
    (quasiIso_chainComplexMap_toSSet_wielandPowerAttachment_addCommGrp p hp _)

/-- **Exact `intAwayModule p` augmentation `QuasiIso` on the literal singular nerve of
`WielandPowerAttachment.space p`** (matching the exact `ModuleCat.{0} (IntAway p)` coefficient
object of `em-fiber-feasibility` and `#4778`). -/
theorem quasiIso_chainComplexMap_toSSet_wielandPowerAttachment_intAwayModule
    (p : ℕ) (hp : 1 ≤ p)
    (f : TopCat.toSSet.obj (WielandPowerAttachment.space p) ⟶ (Δ[0] : SSet.{0})) :
    QuasiIso (SSet.chainComplexMap f (intAwayModule p)) :=
  (quasiIso_chainComplexMap_moduleCat_iff_addCommGrp (intAwayModule p) f).2
    (quasiIso_chainComplexMap_toSSet_wielandPowerAttachment_addCommGrp p hp f)

/-- **Exact `intAwayModule p` augmentation `QuasiIso` on the literal topological space
`WielandPowerAttachment.space p`.** -/
theorem quasiIso_singularChainComplexMap_wielandPowerAttachment_intAwayModule
    (p : ℕ) (hp : 1 ≤ p)
    (t : WielandPowerAttachment.space p ⟶ TopCat.of PUnit.{1}) :
    QuasiIso (((singularChainComplexFunctor (ModuleCat.{0} (IntAway p))).obj
      (intAwayModule p)).map t) :=
  (quasiIso_singularChainComplexMap_iff_toSSet (WielandPowerAttachment.space p) t
    (SSet.stdSimplex.isTerminalObj₀.from _) (intAwayModule p)).2
    (quasiIso_chainComplexMap_toSSet_wielandPowerAttachment_intAwayModule p hp _)

/-- **Exact `ModuleCat.{0} ℤ` augmentation `QuasiIso` with `ModuleCat.of ℤ (IntAway p)`.** -/
theorem quasiIso_chainComplexMap_toSSet_wielandPowerAttachment_intMod
    (p : ℕ) (hp : 1 ≤ p)
    (f : TopCat.toSSet.obj (WielandPowerAttachment.space p) ⟶ (Δ[0] : SSet.{0})) :
    QuasiIso (SSet.chainComplexMap f (ModuleCat.of ℤ (IntAway p))) :=
  (quasiIso_chainComplexMap_moduleCat_iff_addCommGrp (ModuleCat.of ℤ (IntAway p)) f).2
    (quasiIso_chainComplexMap_toSSet_wielandPowerAttachment_addCommGrp p hp f)

/-- Explicit degree-`0` statement: the literal augmentation induces an isomorphism on `H₀`
with `intAwayModule p`, commuting with `SSet.homology₀ε`. -/
theorem isIso_homologyMap_zero_toSSet_wielandPowerAttachment_intAwayModule
    (p : ℕ) (f : TopCat.toSSet.obj (WielandPowerAttachment.space p) ⟶ (Δ[0] : SSet.{0})) :
    IsIso (SSet.homologyMap f (intAwayModule p) 0) ∧
      SSet.homologyMap f (intAwayModule p) 0 ≫ (Δ[0] : SSet.{0}).homology₀ε (intAwayModule p) =
        (TopCat.toSSet.obj (WielandPowerAttachment.space p)).homology₀ε (intAwayModule p) :=
  ⟨isIso_homologyMap_zero_of_isConnected f (intAwayModule p),
    sSet_homologyMap_comp_homology₀ε f (intAwayModule p)⟩

/-- Explicit degree `n ≥ 1` statement: the literal augmentation induces an isomorphism on `H_n`
with `intAwayModule p` for every `n ≥ 1`, and both source and target vanish in `ModuleCat`. -/
theorem isIso_homologyMap_pos_toSSet_wielandPowerAttachment_intAwayModule
    (p : ℕ) (hp : 1 ≤ p)
    (f : TopCat.toSSet.obj (WielandPowerAttachment.space p) ⟶ (Δ[0] : SSet.{0}))
    (n : ℕ) (hn : 1 ≤ n) :
    IsIso (SSet.homologyMap f (intAwayModule p) n) ∧
      IsZero ((TopCat.toSSet.obj (WielandPowerAttachment.space p)).homology
        (intAwayModule p) n) ∧
      IsZero ((Δ[0] : SSet.{0}).homology (intAwayModule p) n) := by
  have : QuasiIso (SSet.chainComplexMap f (intAwayModule p)) :=
    quasiIso_chainComplexMap_toSSet_wielandPowerAttachment_intAwayModule p hp f
  have hIso : IsIso (SSet.homologyMap f (intAwayModule p) n) := inferInstance
  have hTgt : IsZero ((Δ[0] : SSet.{0}).homology (intAwayModule p) n) :=
    isZero_homology_stdSimplex_zero (intAwayModule p) n hn
  exact ⟨hIso, hTgt.of_iso (asIso (SSet.homologyMap f (intAwayModule p) n)), hTgt⟩

end WielandLocalizedAugmentation

/-! ### Section 4: Concrete `p = 2` consumer & non-vacuity contrasts -/

section ConcreteConsumerP2

/-- Helper: if `H_n(X; R)` is nontrivial (`n ≥ 1`), then `f : X ⟶ Δ[0]` is NOT a `QuasiIso`. -/
private theorem not_quasiIso_of_nontrivial_homology_pos
    {X : SSet.{0}} (f : X ⟶ (Δ[0] : SSet.{0})) (R : AddCommGrpCat.{0})
    {n : ℕ} (hn : 1 ≤ n) (hnt : Nontrivial ↥(X.homology R n)) :
    ¬ QuasiIso (SSet.chainComplexMap f R) := by
  intro hqi
  have : IsIso (SSet.homologyMap f R n) := inferInstance
  have hTgt : IsZero ((Δ[0] : SSet.{0}).homology R n) :=
    isZero_homology_stdSimplex_zero R n hn
  have hSrc : IsZero (X.homology R n) := hTgt.of_iso (asIso (SSet.homologyMap f R n))
  obtain ⟨x, y, hxy⟩ := exists_pair_ne ↥(X.homology R n)
  have h0 : ∀ z : ↥(X.homology R n), z = 0 := fun z => by
    have hid : (𝟙 (X.homology R n)) = 0 := hSrc.eq_of_src _ _
    have hz := ConcreteCategory.congr_hom hid z
    simpa using hz
  exact hxy ((h0 x).trans (h0 y).symm)

/-- **Concrete `p = 2` interoperability consumer:**
Checks simultaneously on the literal `WielandPowerAttachment.space 2` (with literal terminal
augmentations `f₂ : toSSet(space 2) ⟶ Δ[0]` and `t₂ : space 2 ⟶ TopCat.of PUnit`):
1. `QuasiIso (SSet.chainComplexMap f₂ (intAwayModule 2))` (`ModuleCat.{0} (IntAway 2)`),
2. `QuasiIso (((singularChainComplexFunctor _).obj (intAwayModule 2)).map t₂)` (topological),
3. `QuasiIso (SSet.chainComplexMap f₂ (AddCommGrpCat.of (IntAway 2)))` (`AddCommGrpCat.{0}`),
4. Exact `H₀` augmentation isomorphism and `homology₀ε` commutativity,
5. Exact `H_n(f₂)` isomorphism for every `n ≥ 1`,
6. `#4778`-shaped strict vertex-fiber compatibility: for any base `B : SSet.{0}` and vertex
   `b : Δ[0] ⟶ B`, the strict vertex fiber `pullback.snd (prod.snd : toSSet(space 2) ⨯ B ⟶ B) b`
   induces `QuasiIso (SSet.chainComplexMap _ (intAwayModule 2))`,
7. Non-vacuity over `ℤ`: `¬ QuasiIso (SSet.chainComplexMap f₂ (ModuleCat.of ℤ ℤ))`,
8. Non-vacuity at `k = 0`: `¬ QuasiIso (SSet.chainComplexMap f₀ (intAwayModule 2))`,
9. Coprime contrast: `QuasiIso (SSet.chainComplexMap f₂ (ModuleCat.of (ZMod 3) (ZMod 3)))`. -/
theorem consumer_p2_localized_augmentation :
    let X₂ := WielandPowerAttachment.space 2
    let f₂ : TopCat.toSSet.obj X₂ ⟶ (Δ[0] : SSet.{0}) := SSet.stdSimplex.isTerminalObj₀.from _
    let t₂ : X₂ ⟶ TopCat.of PUnit.{1} := TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
    let f₀ : TopCat.toSSet.obj (WielandPowerAttachment.space 0) ⟶ (Δ[0] : SSet.{0}) :=
      SSet.stdSimplex.isTerminalObj₀.from _
    QuasiIso (SSet.chainComplexMap f₂ (intAwayModule 2)) ∧
      QuasiIso (((singularChainComplexFunctor (ModuleCat.{0} (IntAway 2))).obj
        (intAwayModule 2)).map t₂) ∧
      QuasiIso (SSet.chainComplexMap f₂ (AddCommGrpCat.of (IntAway 2))) ∧
      (IsIso (SSet.homologyMap f₂ (intAwayModule 2) 0) ∧
        SSet.homologyMap f₂ (intAwayModule 2) 0 ≫ (Δ[0] : SSet.{0}).homology₀ε (intAwayModule 2) =
          (TopCat.toSSet.obj X₂).homology₀ε (intAwayModule 2)) ∧
      (∀ n : ℕ, 1 ≤ n → IsIso (SSet.homologyMap f₂ (intAwayModule 2) n)) ∧
      (∀ (B : SSet.{0}) (b : (Δ[0] : SSet.{0}) ⟶ B),
        QuasiIso (SSet.chainComplexMap
          (pullback.snd (prod.snd : TopCat.toSSet.obj X₂ ⨯ B ⟶ B) b)
          (intAwayModule 2))) ∧
      ¬ QuasiIso (SSet.chainComplexMap f₂ (ModuleCat.of ℤ ℤ)) ∧
      ¬ QuasiIso (SSet.chainComplexMap f₀ (intAwayModule 2)) ∧
      QuasiIso (SSet.chainComplexMap f₂ (ModuleCat.of (ZMod 3) (ZMod 3))) := by
  intro X₂ f₂ t₂ f₀
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact quasiIso_chainComplexMap_toSSet_wielandPowerAttachment_intAwayModule 2 (by decide) f₂
  · exact quasiIso_singularChainComplexMap_wielandPowerAttachment_intAwayModule 2 (by decide) t₂
  · exact quasiIso_chainComplexMap_toSSet_wielandPowerAttachment_addCommGrp 2 (by decide) f₂
  · exact isIso_homologyMap_zero_toSSet_wielandPowerAttachment_intAwayModule 2 f₂
  · intro n hn
    exact (isIso_homologyMap_pos_toSSet_wielandPowerAttachment_intAwayModule 2
      (by decide) f₂ n hn).1
  · intro B b
    -- Identify the strict vertex fiber `pullback prod.snd b` with `TopCat.toSSet.obj X₂` over `Δ[0]`.
    let e : pullback (prod.snd : TopCat.toSSet.obj X₂ ⨯ B ⟶ B) b ≅ TopCat.toSSet.obj X₂ :=
      { hom := pullback.fst _ _ ≫ prod.fst
        inv := pullback.lift (prod.lift (𝟙 _) (f₂ ≫ b)) f₂ (by simp)
        hom_inv_id := by
          apply pullback.hom_ext
          · apply prod.hom_ext
            · simp
            · simp only [Category.assoc, pullback.lift_fst, prod.lift_snd, Category.id_comp]
              have hfb : pullback.fst (prod.snd : TopCat.toSSet.obj X₂ ⨯ B ⟶ B) b ≫
                  prod.fst ≫ f₂ = pullback.snd _ b :=
                SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
              calc pullback.fst (prod.snd : TopCat.toSSet.obj X₂ ⨯ B ⟶ B) b ≫
                      (prod.fst ≫ f₂) ≫ b
                  = (pullback.fst (prod.snd : TopCat.toSSet.obj X₂ ⨯ B ⟶ B) b ≫
                      prod.fst ≫ f₂) ≫ b := by simp only [Category.assoc]
                _ = pullback.snd (prod.snd : TopCat.toSSet.obj X₂ ⨯ B ⟶ B) b ≫ b := by rw [hfb]
                _ = pullback.fst (prod.snd : TopCat.toSSet.obj X₂ ⨯ B ⟶ B) b ≫ prod.snd :=
                    (pullback.condition (f := prod.snd) (g := b)).symm
          · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
        inv_hom_id := by simp }
    have htri : e.hom ≫ f₂ = pullback.snd (prod.snd : TopCat.toSSet.obj X₂ ⨯ B ⟶ B) b :=
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    have : IsIso e.hom := Iso.isIso_hom e
    have : IsIso (SSet.chainComplexMap e.hom (intAwayModule 2)) :=
      ((SSet.chainComplexFunctor _).obj (intAwayModule 2)).map_isIso e.hom
    have : QuasiIso (SSet.chainComplexMap e.hom (intAwayModule 2)) := inferInstance
    have : QuasiIso (SSet.chainComplexMap f₂ (intAwayModule 2)) :=
      quasiIso_chainComplexMap_toSSet_wielandPowerAttachment_intAwayModule 2 (by decide) f₂
    rw [← htri]
    change QuasiIso ((((SSet.chainComplexFunctor _).obj (intAwayModule 2)).map (e.hom ≫ f₂)))
    rw [Functor.map_comp]
    infer_instance
  · -- Non-vacuity over `ℤ`: `H_2(space 2; ℤ) ≅ ZMod 2` is nontrivial.
    rw [quasiIso_chainComplexMap_moduleCat_iff_addCommGrp]
    have hnt : Nontrivial ↥((TopCat.toSSet.obj X₂).homology (AddCommGrpCat.of ℤ) 2) :=
      consumer_two_and_zero_contrast.2.1
    exact not_quasiIso_of_nontrivial_homology_pos f₂ (AddCommGrpCat.of ℤ) (n := 2) (by decide) hnt
  · -- Non-vacuity at `k = 0`: `H_3(space 0; IntAway 2) ≅ IntAway 2` is nontrivial.
    rw [quasiIso_chainComplexMap_moduleCat_iff_addCommGrp]
    obtain ⟨_, _, _, ⟨e3⟩, _⟩ :=
      wielandPowerAttachment_homology_universal 0 (AddCommGrpCat.of (IntAway 2))
    have h0 : (0 : ℕ) • 𝟙 (AddCommGrpCat.of (IntAway 2)) = 0 := zero_nsmul _
    have hker : IsIso (kernel.ι ((0 : ℕ) • 𝟙 (AddCommGrpCat.of (IntAway 2)))) :=
      KernelFork.IsLimit.isIso_ι
        (KernelFork.ofι (kernel.ι _) (kernel.condition _)) (kernelIsKernel _) h0
    let e3' : (TopCat.toSSet.obj (WielandPowerAttachment.space 0)).homology
        (AddCommGrpCat.of (IntAway 2)) 3 ≅ AddCommGrpCat.of (IntAway 2) :=
      e3 ≪≫ asIso (kernel.ι ((0 : ℕ) • 𝟙 (AddCommGrpCat.of (IntAway 2))))
    have hntS : Nontrivial (IntAway 2) := ⟨⟨0, 1, fun h => by
      have h1 : algebraMap ℤ (IntAway 2) 1 = 0 := by rw [map_one]; exact h.symm
      obtain ⟨⟨c, k, hk⟩, hc⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (2 : ℤ))
        (IntAway 2) 1).1 h1
      rw [mul_one] at hc
      exact pow_ne_zero k (by decide : (2 : ℤ) ≠ 0) (hk.trans hc)⟩⟩
    have hnt3 : Nontrivial ↥((TopCat.toSSet.obj (WielandPowerAttachment.space 0)).homology
        (AddCommGrpCat.of (IntAway 2)) 3) :=
      ⟨⟨e3'.inv 0, e3'.inv 1, fun h => by
        have := congrArg e3'.hom h
        simp only [Iso.inv_hom_id_apply] at this
        exact zero_ne_one this⟩⟩
    exact not_quasiIso_of_nontrivial_homology_pos f₀ (AddCommGrpCat.of (IntAway 2))
      (n := 3) (by decide) hnt3
  · -- Coprime contrast: `2` is a unit in `ZMod 3`.
    exact quasiIso_chainComplexMap_toSSet_wielandPowerAttachment_of_isUnit 2
      (ModuleCat.of (ZMod 3) (ZMod 3))
      ⟨ZMod.unitOfCoprime 2 (by decide), ZMod.coe_unitOfCoprime 2 (by decide)⟩ f₂

end ConcreteConsumerP2

end

end LocalizedAugmentationProbe
