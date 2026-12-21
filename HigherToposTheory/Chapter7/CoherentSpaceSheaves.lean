module

public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter4.PushoutPasting
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.Spectral.Basic

import all HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
import all HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.FilteredDiagramSimplices
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
import HigherToposTheory.Chapter4.PointwiseKanExtensionRestriction
import HigherToposTheory.Chapter4.PointwiseKanExtensionSection
import HigherToposTheory.Chapter4.PointwiseKanExtensionTransitivity
import HigherToposTheory.Chapter4.RelativeColimits
import HigherToposTheory.Chapter6.UniversalColimits
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import LeanFormalizations.Quasicategories.FunctionSpaceVertices
import LeanFormalizations.Quasicategories.MappingSpaceDuality
import LeanFormalizations.Quasicategories.NerveJoin
import LeanFormalizations.Quasicategories.SectionSpaceRestriction
import LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks
import LeanFormalizations.Quasicategories.TriangleSectionFamilies
import Mathlib.CategoryTheory.Monoidal.Closed.Functor

/-!
# Sheaves on Coherent Topological Spaces (HTT Definition 7.3.3.1, Lemma 7.3.5.1, Theorem 7.3.5.2)

Formalization of **HTT Definition 7.3.3.1**, **HTT Lemma 7.3.5.1**, and **HTT Theorem 7.3.5.2**
(April 9, 2017, [PDF pp. 781, 795–798](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=795),
printed pp. 763, 777–780) in the original quasicategory setting:

1. **Section 1 (Pointwise right Kan extensions & poset-nerve outgoing comma cones)**:
   - `IsPointwiseRightKanExtension`: unrelative pointwise right Kan extension (over `⊤_ SSet`).
   - `isPointwiseRightKanExtension_iff_of_middleExtension`: transitivity of pointwise right Kan
     extensions (dual of HTT Proposition `4.3.2.8`).
   - `trivialKanFibrations_pointwiseRightRestriction`: restriction from pointwise right Kan
     extensions in `(ihom B).obj C` to diagrams admitting outgoing comma limits is a trivial Kan
     fibration (dual of HTT Proposition `4.3.2.15`).
   - `posetCone`, `posetRightCommaIso`, `isLimitDiagram_inducedRightCommaCone_iff_posetCone`:
     identifies outgoing comma simplicial sets in `nerve Pᵒᵖ` with nerves of subposets below `u`.
   - `posetSquare` and `isLimitDiagram_posetCone_union_iff_isPullbackSquare`: reduces limit
     diagrams on binary-cover sieves `{x ≤ u ∨ x ≤ v}` to pullback squares `IsPullbackSquare`.
2. **Section 2 (HTT Definition `7.3.3.1`: `Shv(X; C)`)**:
   - `IsCoveringSieve`, `IsSheaf`, `sheafObjects`, and `sheavesOfSpace X C` as the full simplicial
     subcategory of `(ihom (nerve (Opens X)ᵒᵖ)).obj C` spanned by sheaves.
3. **Section 3 (HTT Lemma `7.3.5.1`: right Kan descent on compact-open covers)**:
   - `CompactOpen X` (`U₀(X)`) and `IsCompactOpenSheaf` (sending `∅` to a final object and binary
     compact-open union/intersection squares `F(U ∪ V) → F(U), F(V) → F(U ∩ V)` to pullback squares;
     note the printed arrow-reversal erratum in HTT 7.3.5.1(2) and 7.3.5.2(2), recorded in Hub
     `#3322`).
   - `isPointwiseRightKanExtension_of_compactOpenCover`: for a quasi-separated space (in particular
     any coherent or locally coherent space, `[QuasiSeparatedSpace X]`) and any compact-open cover
     `W` of `X`, every `IsCompactOpenSheaf` `F : nerve (CompactOpen X)ᵒᵖ ⟶ C` is a pointwise right
     Kan extension of its restriction to compact opens subordinate to `W`.
4. **Section 4 (HTT Theorem `7.3.5.2`: characterization of `Shv(X; C)` on coherent spaces)**:
   - `isSheaf_iff_rightKanExtension_and_isCompactOpenSheaf`: for any locally coherent space
     (`[QuasiSeparatedSpace X] [PrespectralSpace X]`) and any quasicategory `C`, a presheaf
     `F : nerve (Opens X)ᵒᵖ ⟶ C` is a sheaf iff it is a pointwise right Kan extension of its
     restriction to `CompactOpen X` and that restriction satisfies `IsCompactOpenSheaf`.
   - `trivialKanFibrations_coherentSheafRestriction` and
     `categoricalEquivalences_coherentSheafRestriction`: when `C` admits small limits, restriction
     `sheavesOfSpace X C ⟶ compactOpenSheaves X C` is a trivial Kan fibration, and in particular a
     categorical equivalence (fully faithful with essential image `compactOpenSheaves X C`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open TopologicalSpace Topology
open HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories
  (IsFinal nerveJoinIso nerveJoinIso_inl nerveJoinIso_inr opFunctor_map_const_vertex sectionSpace
   sectionSpaceHomEquiv sectionSpaceHomEquiv_comp_restriction sectionSpaceRestriction)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Pointwise Right Kan Extensions & Poset-Nerve Outgoing Comma Cones -/

/-- Unrelative pointwise right Kan extension (over the terminal simplicial set `⊤_ SSet.{u}`):
`F : B ⟶ C` is a pointwise right Kan extension of `F₀` along `(fullSubcategory B P).ι`. -/
@[expose]
def IsPointwiseRightKanExtension {B C : SSet.{u}} (P : ObjectProperty B.HomotopyCategory)
    (F₀ : (fullSubcategory B P : SSet.{u}) ⟶ C) (F : B ⟶ C) : Prop :=
  IsPointwiseRelativeRightKanExtension P F₀ (terminal.from C) (terminal.from B) F

private abbrev O := SSet.opFunctor.{u}

private local instance : O.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor

private local instance : PreservesLimits O.{u} :=
  SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits

private local instance : MonoidalClosedFunctor O.{u} :=
  cartesianClosedFunctorOfLeftAdjointPreservesBinaryProducts O SSet.opEquivalence.toAdjunction

private local instance terminalSSetQuasicategory : (⊤_ SSet.{u}).Quasicategory :=
  (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩

private def isTerminal_op_terminal : IsTerminal (⊤_ SSet.{u}).op :=
  IsTerminal.ofUniqueHom
    (fun X ↦ (SSet.opFunctorCompOpFunctorIso.app X).inv ≫ O.map (terminal.from X.op))
    (fun _ _ ↦ SSet.opEquivalence.functor.map_injective
      ((terminalIsTerminal.ofIso (SSet.opFunctorCompOpFunctorIso.app (⊤_ SSet.{u})).symm).hom_ext _ _))

private theorem terminal_categoricalFibration (C : SSet.{u}) [C.Quasicategory] :
    SSet.categoricalFibrations (terminal.from C) :=
  (quasicategory_iff_categoricalFibrations_terminal_from C).1 inferInstance

/-- Over the terminal simplicial set `⊤_ SSet`, a relative limit diagram is precisely an ordinary
limit diagram (`IsLimitDiagram`). -/
theorem isRelativeLimitDiagram_terminal_iff {K C : SSet.{u}}
    (c : simplicialLeftCone K ⟶ C) :
    IsRelativeLimitDiagram (terminal.from C) c ↔ IsLimitDiagram c :=
  (isRelativeColimitDiagram_iff_rlp (O.map (terminal.from C))
      (oppositeLimitConeDiagram c)).trans
    ((HigherToposTheory.isRelativeColimitDiagram_iff_shared (O.map (terminal.from C))
      (oppositeLimitConeDiagram c)).symm.trans
    ((isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal isTerminal_op_terminal
      (O.map (terminal.from C)) (oppositeLimitConeDiagram c)).trans
      (isLimitDiagram_iff_isColimitDiagram_opposite c).symm))

/-- Characterization of `IsPointwiseRightKanExtension` directly in terms of `IsLimitDiagram` on
outgoing comma cones. -/
theorem isPointwiseRightKanExtension_iff {B C : SSet.{u}}
    {P : ObjectProperty B.HomotopyCategory}
    {F₀ : (fullSubcategory B P : SSet.{u}) ⟶ C} {F : B ⟶ C} :
    IsPointwiseRightKanExtension P F₀ F ↔
      (fullSubcategory B P).ι ≫ F = F₀ ∧
        ∀ x : B _⦋0⦌, IsLimitDiagram (inducedRightCommaCone P F x) := by
  constructor
  · intro h
    exact ⟨h.prefix_eq, fun x ↦ (isRelativeLimitDiagram_terminal_iff _).1 (h.pointwise x)⟩
  · rintro ⟨hpre, hpt⟩
    exact ⟨hpre, terminal.hom_ext _ _, fun x ↦ (isRelativeLimitDiagram_terminal_iff _).2 (hpt x)⟩

/-- Left-cofinal reindexing preserves and reflects limit diagrams (`IsLimitDiagram`): if
`opFunctor.map g : K'.op ⟶ K.op` is right cofinal (`IsCofinal`), then `c : K◁ ⟶ C` is a limit
diagram iff `(𝟙 Δ[0] ⋆ g) ≫ c` is a limit diagram. -/
theorem isLimitDiagram_restrict_iff_of_op_cofinal {K' K C : SSet.{u}} [C.Quasicategory]
    {g : K' ⟶ K} (hg : IsCofinal (SSet.opFunctor.map g)) (c : simplicialLeftCone K ⟶ C) :
    IsLimitDiagram c ↔
      IsLimitDiagram (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ g) ≫ c) := by
  let : C.op.Quasicategory := quasicategory_op
  let f : simplicialJoin (Δ[0] : SSet.{u}) K' ⟶ simplicialJoin (Δ[0] : SSet.{u}) K :=
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ g)
  let c0 : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C := c
  let c' : simplicialJoin (Δ[0] : SSet.{u}) K' ⟶ C := f ≫ c0
  have hcomp : oppositeLimitConeDiagram c' =
      simplicialJoinBifunctor.map (O.map g ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        oppositeLimitConeDiagram c0 := by
    have hnat' : (LeanFormalizations.Quasicategories.simplicialJoinOpIso (Δ[0] : SSet.{u}) K').inv ≫
          O.map f =
        simplicialJoinBifunctor.map (O.map g ×ₘ 𝟙 (Δ[0] : SSet.{u}).op) ≫
          (LeanFormalizations.Quasicategories.simplicialJoinOpIso (Δ[0] : SSet.{u}) K).inv := by
      have h := HigherToposTheory.PointwiseKanExtension.joinOpInv_naturality (𝟙 (Δ[0] : SSet.{u})) g
      rw [O.map_id] at h
      exact h.symm
    have hSwap : simplicialJoinBifunctor.map (𝟙 K'.op ×ₘ (stdSimplex.opIso.{u} ⦋0⦌).inv) ≫
          simplicialJoinBifunctor.map (O.map g ×ₘ 𝟙 (Δ[0] : SSet.{u}).op) =
        simplicialJoinBifunctor.map (O.map g ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          simplicialJoinBifunctor.map (𝟙 K.op ×ₘ (stdSimplex.opIso.{u} ⦋0⦌).inv) := by
      rw [← Functor.map_comp, ← Functor.map_comp, prod_comp, prod_comp,
        Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id]
    have hOpC' : O.map c' = O.map f ≫ O.map c0 := O.map_comp f c0
    let s1 : simplicialJoin K'.op (Δ[0] : SSet.{u}) ⟶ simplicialJoin K'.op (Δ[0] : SSet.{u}).op :=
      simplicialJoinBifunctor.map (𝟙 K'.op ×ₘ (stdSimplex.opIso.{u} ⦋0⦌).inv)
    let s2 : simplicialJoin K'.op (Δ[0] : SSet.{u}).op ⟶ (simplicialJoin (Δ[0] : SSet.{u}) K').op :=
      (LeanFormalizations.Quasicategories.simplicialJoinOpIso (Δ[0] : SSet.{u}) K').inv
    let s3 : simplicialJoin K.op (Δ[0] : SSet.{u}) ⟶ simplicialJoin K.op (Δ[0] : SSet.{u}).op :=
      simplicialJoinBifunctor.map (𝟙 K.op ×ₘ (stdSimplex.opIso.{u} ⦋0⦌).inv)
    let s4 : simplicialJoin K.op (Δ[0] : SSet.{u}).op ⟶ (simplicialJoin (Δ[0] : SSet.{u}) K).op :=
      (LeanFormalizations.Quasicategories.simplicialJoinOpIso (Δ[0] : SSet.{u}) K).inv
    let m0 : simplicialJoin K'.op (Δ[0] : SSet.{u}).op ⟶ simplicialJoin K.op (Δ[0] : SSet.{u}).op :=
      simplicialJoinBifunctor.map (O.map g ×ₘ 𝟙 (Δ[0] : SSet.{u}).op)
    let m1 : simplicialJoin K'.op (Δ[0] : SSet.{u}) ⟶ simplicialJoin K.op (Δ[0] : SSet.{u}) :=
      simplicialJoinBifunctor.map (O.map g ×ₘ 𝟙 (Δ[0] : SSet.{u}))
    have hnat'' : s2 ≫ O.map f = m0 ≫ s4 := hnat'
    have hSwap' : s1 ≫ m0 = m1 ≫ s3 := hSwap
    calc
      (s1 ≫ s2) ≫ O.map c' = s1 ≫ (s2 ≫ O.map f) ≫ O.map c0 := by
        rw [hOpC', Category.assoc, Category.assoc]
      _ = (s1 ≫ m0) ≫ s4 ≫ O.map c0 := by rw [hnat'', Category.assoc, Category.assoc]
      _ = m1 ≫ (s3 ≫ s4) ≫ O.map c0 := by rw [hSwap', Category.assoc, Category.assoc]
  refine (isLimitDiagram_iff_isColimitDiagram_opposite c).trans ?_
  refine (isColimitDiagram_restrict_iff hg (oppositeLimitConeDiagram c)).trans ?_
  have hEq : IsColimitDiagram
      (simplicialJoinBifunctor.map (O.map g ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ oppositeLimitConeDiagram c0) ↔
      IsColimitDiagram (oppositeLimitConeDiagram c') := by
    rw [hcomp]
  exact hEq.trans (isLimitDiagram_iff_isColimitDiagram_opposite c').symm

/-- Reindexing a pointwise relative left Kan extension along an isomorphism of domain
simplicial sets. -/
private theorem isPointwiseRelativeLeftKanExtension_of_iso {A A' D E : SSet.{u}}
    [D.Quasicategory] [E.Quasicategory] (e : A ≅ A') (P : ObjectProperty A.HomotopyCategory)
    (P' : ObjectProperty A'.HomotopyCategory)
    (hP : ∀ x : A _⦋0⦌, P (HomotopyCategory.mk x) ↔ P' (HomotopyCategory.mk (e.hom.app (op ⦋0⦌) x)))
    (p : D ⟶ E) [SSet.InnerFibration p] (G : A ⟶ E) (F : A ⟶ D) (hF : F ≫ p = G)
    (hExt : IsPointwiseRelativeLeftKanExtension P ((fullSubcategory A P).ι ≫ F) p G F) :
    IsPointwiseRelativeLeftKanExtension P' ((fullSubcategory A' P').ι ≫ e.inv ≫ F) p
      (e.inv ≫ G) (e.inv ≫ F) := by
  have hPre : fullSubcategory A P = (fullSubcategory A' P').preimage e.hom := by
    ext d x
    simp only [Subcomplex.preimage_obj, Set.mem_preimage, mem_fullSubcategory_obj]
    refine forall_congr' fun v ↦ ?_
    rw [← NatTrans.naturality_apply]
    exact hP _
  let eSub : (fullSubcategory A P : SSet.{u}) ≅ (fullSubcategory A' P' : SSet.{u}) :=
    let : IsIso ((fullSubcategory A' P').fromPreimage e.hom) :=
      ((fullSubcategory A' P').isPullback_fromPreimage e.hom).isIso_fst_of_isIso
    Subcomplex.eqToIso hPre ≪≫ asIso ((fullSubcategory A' P').fromPreimage e.hom)
  have heSub : eSub.hom ≫ (fullSubcategory A' P').ι = (fullSubcategory A P).ι ≫ e.hom := by
    dsimp only [eSub, Iso.trans_hom, asIso_hom]
    rw [Category.assoc, Subcomplex.fromPreimage_ι]
    rfl
  refine ⟨rfl, by rw [Category.assoc, hF], fun y ↦ ?_⟩
  let x : A _⦋0⦌ := e.inv.app (op ⦋0⦌) y
  have hxy : e.hom.app (op ⦋0⦌) x = y := ConcreteCategory.congr_hom (congr_app e.inv_hom_id _) y
  have hy_eq : SSet.yonedaEquiv.symm x ≫ e.hom = SSet.yonedaEquiv.symm y := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hxy]
  have hy_eq_inv : SSet.yonedaEquiv.symm y ≫ e.inv = SSet.yonedaEquiv.symm x := by
    rw [← hy_eq, Category.assoc, e.hom_inv_id, Category.comp_id]
  let overIso : simplicialOvercategory (SSet.yonedaEquiv.symm x) ≅
      simplicialOvercategory (SSet.yonedaEquiv.symm y) :=
    { hom := simplicialOvercategoryChange (r := SSet.yonedaEquiv.symm y)
        (SSet.yonedaEquiv.symm x) (𝟙 Δ[0]) e.hom (by rw [Category.id_comp]; exact hy_eq)
      inv := simplicialOvercategoryChange (r := SSet.yonedaEquiv.symm x)
        (SSet.yonedaEquiv.symm y) (𝟙 Δ[0]) e.inv (by rw [Category.id_comp]; exact hy_eq_inv)
      hom_inv_id := by
        apply (simplicialOvercategoryHomEquiv _ _).injective
        apply Subtype.ext
        have he := simplicialOvercategoryHomEquiv_change (r := SSet.yonedaEquiv.symm y)
          (SSet.yonedaEquiv.symm x) (𝟙 Δ[0]) e.hom (by rw [Category.id_comp]; exact hy_eq)
          (𝟙 (simplicialOvercategory (SSet.yonedaEquiv.symm x)))
        rw [Category.id_comp] at he
        rw [simplicialOvercategoryHomEquiv_change, he]
        simp [← prod_id, Category.assoc]
      inv_hom_id := by
        apply (simplicialOvercategoryHomEquiv _ _).injective
        apply Subtype.ext
        have he := simplicialOvercategoryHomEquiv_change (r := SSet.yonedaEquiv.symm x)
          (SSet.yonedaEquiv.symm y) (𝟙 Δ[0]) e.inv (by rw [Category.id_comp]; exact hy_eq_inv)
          (𝟙 (simplicialOvercategory (SSet.yonedaEquiv.symm y)))
        rw [Category.id_comp] at he
        rw [simplicialOvercategoryHomEquiv_change, he]
        simp [← prod_id, Category.assoc] }
  have hPb : IsPullback
      (pullback.fst (simplicialOvercategoryProjection (SSet.yonedaEquiv.symm x))
        (fullSubcategory A P).ι ≫ overIso.hom)
      (pullback.snd (simplicialOvercategoryProjection (SSet.yonedaEquiv.symm x))
        (fullSubcategory A P).ι ≫ eSub.hom)
      (simplicialOvercategoryProjection (SSet.yonedaEquiv.symm y))
      (fullSubcategory A' P').ι :=
    (IsPullback.of_hasPullback _ _).of_iso (Iso.refl _) overIso eSub e
      (Category.id_comp _).symm (Category.id_comp _).symm
      (by simp [overIso, simplicialOvercategoryChange_projection])
      (by simp [heSub])
  let linkIso : commaLink P x ≅ commaLink P' y := hPb.isoPullback
  have hCone : simplicialJoinBifunctor.map (linkIso.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      inducedCommaCone P' (e.inv ≫ F) y = inducedCommaCone P F x := by
    simp only [inducedCommaCone, ← Category.assoc]
    have hEval : simplicialJoinBifunctor.map (linkIso.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        linkEvaluation (fullSubcategory A' P').ι (SSet.yonedaEquiv.symm y) =
        linkEvaluation (fullSubcategory A P).ι (SSet.yonedaEquiv.symm x) ≫ e.hom := by
      dsimp only [linkIso]
      rw [linkEvaluation_on_probe, hPb.isoPullback_hom_fst]
      have hId := linkEvaluation_on_probe (fullSubcategory A P).ι (SSet.yonedaEquiv.symm x)
        (𝟙 (commaLink P x))
      rw [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp] at hId
      rw [simplicialOvercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
        Category.id_comp, ← hId]
    simp only [hEval, Category.assoc, Iso.hom_inv_id_assoc]
  rw [isRelativeColimitDiagram_iff_rlp]
  have hx := (isRelativeColimitDiagram_iff_rlp _ _).1 (hExt.pointwise x)
  rw [← hCone] at hx
  exact (trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_shared _ _ p).1
    ((trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCofinal p
      (isCofinal_of_isIso linkIso.hom) (inducedCommaCone P' (e.inv ≫ F) y)).2
      ((trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_shared _ _ p).2 hx))

/-- **Transitivity of pointwise right Kan extensions (dual of HTT Proposition 4.3.2.8).**
If `P₀ ≤ P₁` and `F | P₁` is a pointwise right Kan extension of its restriction to `P₀`, then
`F` is a pointwise right Kan extension from `P₁` iff it is one from `P₀`. -/
theorem isPointwiseRightKanExtension_iff_of_middleExtension {B C : SSet.{u}}
    [B.Quasicategory] [C.Quasicategory]
    {P₀ P₁ : ObjectProperty B.HomotopyCategory} (h : P₀ ≤ P₁) (F : B ⟶ C)
    (h₁ : IsPointwiseRightKanExtension
      (P₀.inverseImage (SSet.mapHomotopyCategory (fullSubcategory B P₁).ι))
      ((fullSubcategory (fullSubcategory B P₁ : SSet.{u})
        (P₀.inverseImage (SSet.mapHomotopyCategory (fullSubcategory B P₁).ι))).ι ≫
          ((fullSubcategory B P₁).ι ≫ F))
      ((fullSubcategory B P₁).ι ≫ F)) :
    IsPointwiseRightKanExtension P₁ ((fullSubcategory B P₁).ι ≫ F) F ↔
      IsPointwiseRightKanExtension P₀ ((fullSubcategory B P₀).ι ≫ F) F := by
  let : B.op.Quasicategory := quasicategory_op
  let : C.op.Quasicategory := quasicategory_op
  let : (⊤_ SSet.{u}).op.Quasicategory := quasicategory_op
  let : SSet.InnerFibration (terminal.from C) :=
    ((SSet.quasicategoryIsofibrations_iff _).1
      (SSet.categoricalFibrations_le_quasicategoryIsofibrations _
        (terminal_categoricalFibration C))).1
  let : SSet.InnerFibration (O.map (terminal.from C)) := (SSet.innerFibration_iff _).2
    ((LeanFormalizations.Quasicategories.innerFibrations_iff_op_innerFibrations _).1
      (SSet.mem_innerFibrations _))
  rw [IsPointwiseRightKanExtension, IsPointwiseRightKanExtension,
    isPointwiseRelativeRightKanExtension_iff_opposite,
    isPointwiseRelativeRightKanExtension_iff_opposite]
  have hop : oppositeObjectProperty P₀ ≤ oppositeObjectProperty P₁ := fun x hx ↦ h _ hx
  have hmid_op := (isPointwiseRelativeRightKanExtension_iff_opposite
    (P₀.inverseImage (SSet.mapHomotopyCategory (fullSubcategory B P₁).ι))
    _ (terminal.from C) (terminal.from _) ((fullSubcategory B P₁).ι ≫ F)).1 h₁
  let e₁ := fullSubcategoryOppositeIso P₁
  have hmid_tr := isPointwiseRelativeLeftKanExtension_of_iso e₁
    (oppositeObjectProperty (P₀.inverseImage (SSet.mapHomotopyCategory (fullSubcategory B P₁).ι)))
    ((oppositeObjectProperty P₀).inverseImage
      (SSet.mapHomotopyCategory (fullSubcategory B.op (oppositeObjectProperty P₁)).ι))
    (fun x ↦ by
      obtain ⟨y, rfl⟩ := SSet.opObjEquiv.symm.surjective x
      have hy : e₁.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm y) =
          ⟨SSet.opObjEquiv.symm y.val, (mem_fullSubcategory_obj_zero _ _).2
            ((oppositeObjectProperty_mk P₁ y.val).2
              ((mem_fullSubcategory_obj_zero P₁ y.val).1 y.property))⟩ := by
        apply Subtype.ext
        have h := ConcreteCategory.congr_hom (congr_app (fullSubcategoryOppositeIso_hom_ι P₁) (op ⦋0⦌))
          (SSet.opObjEquiv.symm y)
        exact h
      rw [hy, ObjectProperty.prop_inverseImage_iff, SSet.mapHomotopyCategory_obj_mk]
      change P₀ (SSet.HomotopyCategory.mk y.val) ↔
        oppositeObjectProperty P₀ (SSet.HomotopyCategory.mk (SSet.opObjEquiv.symm y.val))
      exact (oppositeObjectProperty_mk P₀ y.val).symm)
    (O.map (terminal.from C))
    (O.map (terminal.from (fullSubcategory B P₁ : SSet.{u})))
    (O.map ((fullSubcategory B P₁).ι ≫ F))
    (by rw [← O.map_comp]; exact congrArg O.map (terminal.hom_ext _ _))
    (by
      have hpreMid : oppositeFullSubcategoryDiagram
          (P₀.inverseImage (SSet.mapHomotopyCategory (fullSubcategory B P₁).ι))
          ((fullSubcategory (fullSubcategory B P₁ : SSet.{u})
            (P₀.inverseImage (SSet.mapHomotopyCategory (fullSubcategory B P₁).ι))).ι ≫
              ((fullSubcategory B P₁).ι ≫ F)) =
          (fullSubcategory (fullSubcategory B P₁ : SSet.{u}).op
            (oppositeObjectProperty (P₀.inverseImage
              (SSet.mapHomotopyCategory (fullSubcategory B P₁).ι)))).ι ≫
            O.map ((fullSubcategory B P₁).ι ≫ F) := by
        rw [oppositeFullSubcategoryDiagram, O.map_comp, ← fullSubcategoryOppositeIso_hom_ι,
          Category.assoc, Iso.inv_hom_id_assoc]
      rwa [hpreMid] at hmid_op)
  have heqF : e₁.inv ≫ O.map ((fullSubcategory B P₁).ι ≫ F) =
      (fullSubcategory B.op (oppositeObjectProperty P₁)).ι ≫ O.map F := by
    rw [O.map_comp, ← fullSubcategoryOppositeIso_hom_ι P₁, Category.assoc, Iso.inv_hom_id_assoc]
  have heqG : e₁.inv ≫ O.map (terminal.from (fullSubcategory B P₁ : SSet.{u})) =
      (fullSubcategory B.op (oppositeObjectProperty P₁)).ι ≫ O.map (terminal.from B) := by
    exact isTerminal_op_terminal.hom_ext _ _
  rw [heqF, heqG] at hmid_tr
  have htr := isPointwiseRelativeLeftKanExtension_iff_of_middleExtension hop (O.map F)
    (O.map (terminal.from C)) (O.map (terminal.from B)) hmid_tr
  have hpre₁ : oppositeFullSubcategoryDiagram P₁ ((fullSubcategory B P₁).ι ≫ F) =
      (fullSubcategory B.op (oppositeObjectProperty P₁)).ι ≫ O.map F := by
    rw [oppositeFullSubcategoryDiagram, O.map_comp, ← fullSubcategoryOppositeIso_hom_ι P₁,
      Category.assoc, Iso.inv_hom_id_assoc]
  have hpre₀ : oppositeFullSubcategoryDiagram P₀ ((fullSubcategory B P₀).ι ≫ F) =
      (fullSubcategory B.op (oppositeObjectProperty P₀)).ι ≫ O.map F := by
    rw [oppositeFullSubcategoryDiagram, O.map_comp, ← fullSubcategoryOppositeIso_hom_ι P₀,
      Category.assoc, Iso.inv_hom_id_assoc]
  rw [hpre₁, hpre₀]
  exact htr

/-! #### Dual of HTT Proposition 4.3.2.15 for Pointwise Right Kan Extensions in `(ihom B).obj C` -/

/-- Vertex predicate of pointwise right Kan extensions from `P` inside `(ihom B).obj C`. -/
@[expose]
def pointwiseRightExtensionObjects (B : SSet.{u}) (P : ObjectProperty B.HomotopyCategory)
    (C : SSet.{u}) : ObjectProperty ((ihom B).obj C).HomotopyCategory :=
  fun x ↦
    let F := (functionSpaceVertexEquiv B C).symm (HomotopyCategory.objEquiv x)
    IsPointwiseRightKanExtension P ((fullSubcategory B P).ι ≫ F) F

/-- Vertex predicate of diagrams `F₀ : fullSubcategory B P ⟶ C` admitting outgoing comma limits
at every vertex of `B`. -/
@[expose]
def commaLimitObjects (B : SSet.{u}) (P : ObjectProperty B.HomotopyCategory) (C : SSet.{u}) :
    ObjectProperty ((ihom (fullSubcategory B P : SSet.{u})).obj C).HomotopyCategory :=
  fun x ↦
    HasRelativeCommaLimits P
      ((functionSpaceVertexEquiv (fullSubcategory B P : SSet.{u}) C).symm
        (HomotopyCategory.objEquiv x))
      (terminal.from C) (terminal.from B)

/-- The full simplicial subcategory of `(ihom B).obj C` spanned by pointwise right Kan extensions
from `fullSubcategory B P`. -/
abbrev pointwiseRightExtensions (B : SSet.{u}) (P : ObjectProperty B.HomotopyCategory)
    (C : SSet.{u}) : ((ihom B).obj C).Subcomplex :=
  fullSubcategory ((ihom B).obj C) (pointwiseRightExtensionObjects B P C)

/-- The full simplicial subcategory of `(ihom (fullSubcategory B P)).obj C` spanned by diagrams
admitting all outgoing comma limits in `C`. -/
abbrev commaLimitDiagrams (B : SSet.{u}) (P : ObjectProperty B.HomotopyCategory)
    (C : SSet.{u}) : ((ihom (fullSubcategory B P : SSet.{u})).obj C).Subcomplex :=
  fullSubcategory ((ihom (fullSubcategory B P : SSet.{u})).obj C) (commaLimitObjects B P C)

/-- The restriction map from `pointwiseRightExtensions B P C` to `commaLimitDiagrams B P C`. -/
def pointwiseRightRestriction (B : SSet.{u}) (P : ObjectProperty B.HomotopyCategory)
    (C : SSet.{u}) :
    (pointwiseRightExtensions B P C : SSet.{u}) ⟶ (commaLimitDiagrams B P C : SSet.{u}) :=
  Subcomplex.lift ((pointwiseRightExtensions B P C).ι ≫ (pre (fullSubcategory B P).ι).app C) (by
    apply range_le_fullSubcategory_of_vertices
    intro x
    let F := (functionSpaceVertexEquiv B C).symm x.val
    have hx : functionSpaceVertexEquiv B C F = x.val := Equiv.apply_symm_apply _ _
    have hF : IsPointwiseRightKanExtension P ((fullSubcategory B P).ι ≫ F) F :=
      (mem_fullSubcategory_obj_zero (pointwiseRightExtensionObjects B P C) x.val).1 x.property
    change HasRelativeCommaLimits P
      ((functionSpaceVertexEquiv _ C).symm
        (((pre (fullSubcategory B P).ι).app C).app (op ⦋0⦌) x.val))
      (terminal.from C) (terminal.from B)
    rw [← hx, functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
    exact hF.hasRelativeCommaLimits)

@[reassoc (attr := simp)]
theorem pointwiseRightRestriction_ι (B : SSet.{u}) (P : ObjectProperty B.HomotopyCategory)
    (C : SSet.{u}) :
    pointwiseRightRestriction B P C ≫ (commaLimitDiagrams B P C).ι =
      (pointwiseRightExtensions B P C).ι ≫ (pre (fullSubcategory B P).ι).app C :=
  Subcomplex.lift_ι _ _

private def functionSpaceOpIso (B D : SSet.{u}) :
    ((ihom B).obj D).op ≅ (ihom B.op).obj D.op :=
  asIso ((expComparison O B).app D)

private theorem functionSpaceOpIso_uncurry {B D T : SSet.{u}} (f : T ⟶ (ihom B).obj D) :
    uncurry (O.map f ≫ (functionSpaceOpIso B D).hom) =
      inv (CartesianMonoidalCategory.prodComparison O B T) ≫ O.map (uncurry f) := by
  rw [uncurry_natural_left]
  change B.op ◁ O.map f ≫ uncurry ((expComparison O B).app D) = _
  rw [uncurry_expComparison, ← CartesianMonoidalCategory.prodComparison_inv_natural_whiskerLeft_assoc,
    ← Functor.map_comp, ← uncurry_eq]

private theorem uncurry_functionSpaceVertex {A B : SSet.{u}} (f : A ⟶ B) :
    uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A B f)) =
      CartesianMonoidalCategory.fst A (Δ[0] : SSet.{u}) ≫ f := by
  have h : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  simpa only [h, Category.id_comp] using
    LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint f Δ[0]

private theorem functionSpaceOpIso_vertex {B D : SSet.{u}} (f : B ⟶ D) :
    (functionSpaceOpIso B D).hom.app (op ⦋0⦌)
      (SSet.opObjEquiv.symm (functionSpaceVertexEquiv B D f)) =
        functionSpaceVertexEquiv B.op D.op (O.map f) := by
  let v := functionSpaceVertexEquiv B D f
  let q : (Δ[0] : SSet.{u}) ⟶ (ihom B).obj D := SSet.yonedaEquiv.symm v
  let E := functionSpaceOpIso B D
  let j := stdSimplex.opIso.{u} ⦋0⦌
  apply SSet.yonedaEquiv.symm.injective
  have hv : SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm v) = j.inv ≫ O.map q := by
    rw [SSet.yonedaEquiv_symm_zero]
    change _ = j.inv ≫ O.map (SSet.yonedaEquiv.symm v)
    rw [SSet.yonedaEquiv_symm_zero, opFunctor_map_const_vertex, Iso.inv_hom_id_assoc]
  have ha : SSet.yonedaEquiv.symm (E.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm v)) =
      SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm v) ≫ E.hom := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  change SSet.yonedaEquiv.symm (E.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm v)) = _
  rw [ha, hv, Category.assoc]
  apply uncurry_injective
  rw [uncurry_natural_left, functionSpaceOpIso_uncurry, uncurry_functionSpaceVertex]
  change B.op ◁ j.inv ≫ inv (CartesianMonoidalCategory.prodComparison O B Δ[0]) ≫ O.map (uncurry q) = _
  have hq : uncurry q = CartesianMonoidalCategory.fst B Δ[0] ≫ f := uncurry_functionSpaceVertex f
  have hf : inv (CartesianMonoidalCategory.prodComparison O B Δ[0]) ≫
      O.map (CartesianMonoidalCategory.fst B Δ[0]) =
      CartesianMonoidalCategory.fst B.op (Δ[0] : SSet.{u}).op := by
    rw [IsIso.inv_comp_eq]
    exact (CartesianMonoidalCategory.prodComparison_fst O B Δ[0]).symm
  rw [hq, Functor.map_comp,
    ← Category.assoc (inv (CartesianMonoidalCategory.prodComparison O B Δ[0])),
    hf, CartesianMonoidalCategory.whiskerLeft_fst_assoc, uncurry_functionSpaceVertex]

private theorem functionSpaceOpIso_pre {A B D : SSet.{u}} (i : A ⟶ B) :
    O.map ((pre i).app D) ≫ (functionSpaceOpIso A D).hom =
      (functionSpaceOpIso B D).hom ≫ (pre (O.map i)).app D.op :=
  (congrArg (fun t ↦ t.app D) (expComparison_whiskerLeft O i)).symm

private def terminalSectionIso {C E B : SSet.{u}} (hE : IsTerminal E) (p : C ⟶ E) (G : B ⟶ E) :
    sectionSpace p G ≅ (ihom B).obj C where
  hom := pullback.fst _ _
  inv := pullback.lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _)
    ((hE.isTerminalObj (ihom B)).hom_ext _ _)
  hom_inv_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.id_comp]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := pullback.lift_fst _ _ _

private theorem terminalSectionIso_vertex {C E B : SSet.{u}} (hE : IsTerminal E)
    (p : C ⟶ E) (G : B ⟶ E) (x : (sectionSpace p G) _⦋0⦌) :
    (terminalSectionIso hE p G).hom.app (op ⦋0⦌) x =
      functionSpaceVertexEquiv B C (strictSectionVertexEquiv p G x).val :=
  (strictSectionVertex_projection p G x).symm

private theorem terminalSectionIso_restriction {C E A B : SSet.{u}} (hE : IsTerminal E)
    (i : A ⟶ B) (p : C ⟶ E) (G : B ⟶ E) :
    sectionSpaceRestriction i p G ≫ (terminalSectionIso hE p (i ≫ G)).hom =
      (terminalSectionIso hE p G).hom ≫ (pre i).app C := by
  apply SSet.hom_ext
  rintro ⟨n⟩
  apply ConcreteCategory.hom_ext
  intro x
  let r := sectionSpaceRestriction i p G
  let y := (terminalSectionIso hE p G).hom.app (op n) x
  have hSimplex : ∀ {K : SSet.{u}} (H : K ⟶ E) (z : (sectionSpace p H).obj (op n)),
      functorSimplicialSetSimplexEquiv K C n ((terminalSectionIso hE p H).hom.app (op n) z) =
        (sectionSpaceHomEquiv p H (SSet.stdSimplex.obj n) (SSet.yonedaEquiv.symm z)).val := by
    intro K H z
    let f : sectionSpace p H ⟶ (ihom K).obj C := pullback.fst _ _
    change uncurry (SSet.yonedaEquiv.symm (f.app (op n) z)) = uncurry (SSet.yonedaEquiv.symm z ≫ f)
    congr 1
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply (functorSimplicialSetSimplexEquiv A C n).injective
  change functorSimplicialSetSimplexEquiv A C n
      ((terminalSectionIso hE p (i ≫ G)).hom.app (op n) (r.app (op n) x)) =
    functorSimplicialSetSimplexEquiv A C n (((pre i).app C).app (op n) y)
  have h := hSimplex G x
  change uncurry (SSet.yonedaEquiv.symm y) = _ at h
  rw [hSimplex]
  change _ = uncurry (SSet.yonedaEquiv.symm (((pre i).app C).app (op n) y))
  simp only [← SSet.yonedaEquiv_symm_comp, uncurry_pre_app, h]
  exact sectionSpaceHomEquiv_comp_restriction p G i (SSet.yonedaEquiv.symm x)

private theorem trivialKanFibrations_of_op {X Y : SSet.{u}} (f : X ⟶ Y)
    (hf : trivialKanFibrations (O.map f)) : trivialKanFibrations f := by
  have hf2 : trivialKanFibrations (SSet.opEquivalence.inverse.map (O.map f)) := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hf ⊢
    intro A B i hi
    let : Mono i := hi
    exact (SSet.opEquivalence.toAdjunction.hasLiftingProperty_iff i (O.map f)).1
      (hf _ (inferInstanceAs (Mono (SSet.opEquivalence.functor.map i))))
  exact (trivialKanFibrations.arrow_mk_iso_iff
    (Arrow.isoMk (SSet.opEquivalence.unitIso.app X) (SSet.opEquivalence.unitIso.app Y)
      (SSet.opEquivalence.unitIso.hom.naturality f).symm)).2 hf2

/-- **Dual of HTT Proposition 4.3.2.15 for pointwise right Kan extensions.**
For any quasicategories `B, C` and object property `P` on `B`, restriction from the full
subcategory of pointwise right Kan extensions `pointwiseRightExtensions B P C` to
`commaLimitDiagrams B P C` is a trivial Kan fibration. -/
theorem trivialKanFibrations_pointwiseRightRestriction (B : SSet.{u})
    (P : ObjectProperty B.HomotopyCategory) (C : SSet.{u}) [B.Quasicategory] [C.Quasicategory] :
    trivialKanFibrations (pointwiseRightRestriction B P C) := by
  let : B.op.Quasicategory := quasicategory_op
  let : C.op.Quasicategory := quasicategory_op
  let : (⊤_ SSet.{u}).op.Quasicategory := quasicategory_op
  let p := O.map (terminal.from C)
  let G := O.map (terminal.from B)
  let P' := oppositeObjectProperty P
  have hp : SSet.categoricalFibrations p := by
    let : SSet.categoricalFibrations (terminal.from C) := terminal_categoricalFibration C
    intro A₁ B₁ i hi
    let : Mono i := hi.1
    exact (SSet.opEquivalence.toAdjunction.hasLiftingProperty_iff i (terminal.from C)).1
      (terminal_categoricalFibration C _
        ⟨inferInstanceAs (Mono (SSet.opEquivalence.functor.map i)),
         (SSet.categoricalEquivalences_op_iff i).2 hi.2⟩)
  let : SSet.InnerFibration (terminal.from C) :=
    ((SSet.quasicategoryIsofibrations_iff _).1
      (SSet.categoricalFibrations_le_quasicategoryIsofibrations _
        (terminal_categoricalFibration C))).1
  have hTriv := trivialKanFibrations_pointwiseRestriction P' p G hp
  apply trivialKanFibrations_of_op
  -- Identify `O.map (pointwiseRightRestriction B P C)` with `pointwiseRestriction P' p G` via isos:
  let eTop : ((ihom B).obj C).op ≅ sectionSpace p G :=
    functionSpaceOpIso B C ≪≫ (terminalSectionIso isTerminal_op_terminal p G).symm
  let eSub := fullSubcategoryOppositeIso P
  let eSubPre : (ihom (fullSubcategory B P : SSet.{u}).op).obj C.op ≅
      (ihom (fullSubcategory B.op P' : SSet.{u})).obj C.op :=
    { hom := (pre eSub.inv).app C.op
      inv := (pre eSub.hom).app C.op
      hom_inv_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id]; rfl
      inv_hom_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id]; rfl }
  let eBot : ((ihom (fullSubcategory B P : SSet.{u})).obj C).op ≅
      sectionSpace p ((fullSubcategory B.op P').ι ≫ G) :=
    functionSpaceOpIso (fullSubcategory B P : SSet.{u}) C ≪≫ eSubPre ≪≫
      (terminalSectionIso isTerminal_op_terminal p ((fullSubcategory B.op P').ι ≫ G)).symm
  have hCommAmb : O.map ((pre (fullSubcategory B P).ι).app C) ≫ eBot.hom =
      eTop.hom ≫ sectionSpaceRestriction (fullSubcategory B.op P').ι p G := by
    have hPreSub : (pre (O.map (fullSubcategory B P).ι)).app C.op ≫ eSubPre.hom =
        (pre (fullSubcategory B.op P').ι).app C.op := by
      change (pre (O.map (fullSubcategory B P).ι)).app C.op ≫ (pre eSub.inv).app C.op = _
      rw [← NatTrans.comp_app, ← pre_map]
      have hInv : eSub.inv ≫ O.map (fullSubcategory B P).ι = (fullSubcategory B.op P').ι := by
        rw [← fullSubcategoryOppositeIso_hom_ι P, Iso.inv_hom_id_assoc]
      rw [hInv]
    dsimp only [eTop, eBot, Iso.trans_hom, Iso.symm_hom]
    rw [← Category.assoc, functionSpaceOpIso_pre, Category.assoc,
      ← Category.assoc ((pre _).app C.op), hPreSub]
    apply (cancel_mono (terminalSectionIso isTerminal_op_terminal p
      ((fullSubcategory B.op P').ι ≫ G)).hom).1
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, terminalSectionIso_restriction, ← Category.assoc,
      Category.assoc (functionSpaceOpIso B C).hom, Iso.inv_hom_id, Category.comp_id]
  -- Match the full subcategories on vertices:
  have hExtPre : fullSubcategory ((ihom B).obj C).op
        (oppositeObjectProperty (pointwiseRightExtensionObjects B P C)) =
      (pointwiseExtensions P' p G).preimage eTop.hom := by
    ext d x
    simp only [Subcomplex.preimage_obj, Set.mem_preimage, mem_fullSubcategory_obj]
    refine forall_congr' fun v ↦ ?_
    rw [← NatTrans.naturality_apply]
    generalize ((ihom B).obj C).op.map v.op x = y
    obtain ⟨z, rfl⟩ := SSet.opObjEquiv.symm.surjective y
    let F := (functionSpaceVertexEquiv B C).symm z
    have hz : functionSpaceVertexEquiv B C F = z := Equiv.apply_symm_apply _ _
    have hy' : (strictSectionVertexEquiv p G (eTop.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm z))).val =
        O.map F := by
      apply (functionSpaceVertexEquiv B.op C.op).injective
      rw [← terminalSectionIso_vertex isTerminal_op_terminal p G]
      have hIsoEq : eTop.hom ≫ (terminalSectionIso isTerminal_op_terminal p G).hom =
          (functionSpaceOpIso B C).hom := by
        dsimp only [eTop, Iso.trans_hom, Iso.symm_hom]
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      change ((eTop.hom ≫ (terminalSectionIso isTerminal_op_terminal p G).hom).app (op ⦋0⦌))
        (SSet.opObjEquiv.symm z) = _
      rw [hIsoEq, ← hz, functionSpaceOpIso_vertex]
    rw [← mem_fullSubcategory_obj_zero (pointwiseExtensionObjects P' p G),
      mem_pointwiseExtensions_vertex, hy', oppositeObjectProperty_mk]
    change IsPointwiseRightKanExtension P ((fullSubcategory B P).ι ≫ F) F ↔ _
    rw [IsPointwiseRightKanExtension, isPointwiseRelativeRightKanExtension_iff_opposite]
    have hpreEq : oppositeFullSubcategoryDiagram P ((fullSubcategory B P).ι ≫ F) =
        (fullSubcategory B.op P').ι ≫ O.map F := by
      rw [oppositeFullSubcategoryDiagram, O.map_comp, ← fullSubcategoryOppositeIso_hom_ι P,
        Category.assoc, Iso.inv_hom_id_assoc]
    rw [hpreEq]
  have hLimPre : fullSubcategory ((ihom (fullSubcategory B P : SSet.{u})).obj C).op
        (oppositeObjectProperty (commaLimitObjects B P C)) =
      (commaColimitDiagrams P' p G).preimage eBot.hom := by
    ext d x
    simp only [Subcomplex.preimage_obj, Set.mem_preimage, mem_fullSubcategory_obj]
    refine forall_congr' fun v ↦ ?_
    rw [← NatTrans.naturality_apply]
    generalize ((ihom (fullSubcategory B P : SSet.{u})).obj C).op.map v.op x = y
    obtain ⟨z, rfl⟩ := SSet.opObjEquiv.symm.surjective y
    let F₀ := (functionSpaceVertexEquiv (fullSubcategory B P : SSet.{u}) C).symm z
    have hz : functionSpaceVertexEquiv (fullSubcategory B P : SSet.{u}) C F₀ = z :=
      Equiv.apply_symm_apply _ _
    have hy' : (strictSectionVertexEquiv p ((fullSubcategory B.op P').ι ≫ G)
          (eBot.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm z))).val =
        oppositeFullSubcategoryDiagram P F₀ := by
      apply (functionSpaceVertexEquiv (fullSubcategory B.op P' : SSet.{u}) C.op).injective
      rw [← terminalSectionIso_vertex isTerminal_op_terminal p _]
      have hIsoEq : eBot.hom ≫
          (terminalSectionIso isTerminal_op_terminal p ((fullSubcategory B.op P').ι ≫ G)).hom =
          (functionSpaceOpIso (fullSubcategory B P : SSet.{u}) C).hom ≫ eSubPre.hom := by
        dsimp only [eBot, Iso.trans_hom, Iso.symm_hom]
        rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      change ((eBot.hom ≫ (terminalSectionIso isTerminal_op_terminal p _).hom).app (op ⦋0⦌))
        (SSet.opObjEquiv.symm z) = _
      rw [hIsoEq, NatTrans.comp_app]
      change ((pre eSub.inv).app C.op).app (op ⦋0⦌)
        ((functionSpaceOpIso _ C).hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm z)) = _
      rw [← hz, functionSpaceOpIso_vertex, functionSpaceVertexEquiv_pre]
      rfl
    rw [← mem_fullSubcategory_obj_zero (commaColimitObjects P' p G),
      mem_commaColimitDiagrams_vertex, hy', oppositeObjectProperty_mk]
    change HasRelativeCommaLimits P F₀ (terminal.from C) (terminal.from B) ↔ _
    exact hasRelativeCommaLimits_iff_opposite P F₀ (terminal.from C) (terminal.from B)
  let iTop : (pointwiseRightExtensions B P C : SSet.{u}).op ≅
      (pointwiseExtensions P' p G : SSet.{u}) :=
    let : IsIso ((pointwiseExtensions P' p G).fromPreimage eTop.hom) :=
      ((pointwiseExtensions P' p G).isPullback_fromPreimage eTop.hom).isIso_fst_of_isIso
    fullSubcategoryOppositeIso (pointwiseRightExtensionObjects B P C) ≪≫
      Subcomplex.eqToIso hExtPre ≪≫ asIso ((pointwiseExtensions P' p G).fromPreimage eTop.hom)
  let iBot : (commaLimitDiagrams B P C : SSet.{u}).op ≅
      (commaColimitDiagrams P' p G : SSet.{u}) :=
    let : IsIso ((commaColimitDiagrams P' p G).fromPreimage eBot.hom) :=
      ((commaColimitDiagrams P' p G).isPullback_fromPreimage eBot.hom).isIso_fst_of_isIso
    fullSubcategoryOppositeIso (commaLimitObjects B P C) ≪≫
      Subcomplex.eqToIso hLimPre ≪≫ asIso ((commaColimitDiagrams P' p G).fromPreimage eBot.hom)
  have hSq : O.map (pointwiseRightRestriction B P C) ≫ iBot.hom =
      iTop.hom ≫ pointwiseRestriction P' p G := by
    apply (cancel_mono (commaColimitDiagrams P' p G).ι).1
    have hiBot : iBot.hom ≫ (commaColimitDiagrams P' p G).ι =
        O.map (commaLimitDiagrams B P C).ι ≫ eBot.hom := by
      dsimp only [iBot, Iso.trans_hom, asIso_hom]
      rw [Category.assoc, Category.assoc, Subcomplex.fromPreimage_ι,
        ← Category.assoc (Subcomplex.eqToIso _).hom]
      change (fullSubcategoryOppositeIso _).hom ≫ (fullSubcategory _ _).ι ≫ eBot.hom = _
      rw [← Category.assoc, fullSubcategoryOppositeIso_hom_ι]
    have hiTop : iTop.hom ≫ (pointwiseExtensions P' p G).ι =
        O.map (pointwiseRightExtensions B P C).ι ≫ eTop.hom := by
      dsimp only [iTop, Iso.trans_hom, asIso_hom]
      rw [Category.assoc, Category.assoc, Subcomplex.fromPreimage_ι,
        ← Category.assoc (Subcomplex.eqToIso _).hom]
      change (fullSubcategoryOppositeIso _).hom ≫ (fullSubcategory _ _).ι ≫ eTop.hom = _
      rw [← Category.assoc, fullSubcategoryOppositeIso_hom_ι]
    rw [Category.assoc, hiBot, ← Category.assoc, ← O.map_comp, pointwiseRightRestriction_ι,
      O.map_comp, Category.assoc, hCommAmb, ← Category.assoc, ← hiTop, Category.assoc,
      Category.assoc iTop.hom, pointwiseRestriction_ι]
  exact (trivialKanFibrations.arrow_mk_iso_iff (Arrow.isoMk iTop iBot hSq.symm)).2 hTriv

/-! #### Poset-Nerve Outgoing Comma Cones, Empty Limits, and Pullback Squares -/

/-- Two morphisms into the nerve of a thin category (such as a poset or its opposite) are equal
iff they agree on 0-simplices. -/
private theorem nerve_poset_hom_ext {A : Type u} [SmallCategory A]
    [∀ x y : A, Subsingleton (x ⟶ y)] {X : SSet.{u}}
    {f g : X ⟶ nerve A} (h0 : ∀ x : X _⦋0⦌, f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) x) : f = g := by
  ext d x i
  cases d with | op d =>
  cases d with | mk n =>
  let v : ⦋0⦌ ⟶ ⦋n⦌ := SimplexCategory.const ⦋0⦌ ⦋n⦌ i
  have hf : f.app (op ⦋0⦌) (X.map v.op x) = (nerve A).map v.op (f.app (op ⦋n⦌) x) :=
    ConcreteCategory.congr_hom (f.naturality v.op) x
  have hg : g.app (op ⦋0⦌) (X.map v.op x) = (nerve A).map v.op (g.app (op ⦋n⦌) x) :=
    ConcreteCategory.congr_hom (g.naturality v.op) x
  have hEq : (nerve A).map v.op (f.app (op ⦋n⦌) x) = (nerve A).map v.op (g.app (op ⦋n⦌) x) :=
    hf.symm.trans ((h0 _).trans hg)
  exact congrArg (fun c : ComposableArrows A 0 ↦ c.obj 0) hEq

private theorem nerve_join_hom_ext {A : Type u} [SmallCategory A]
    [∀ x y : A, Subsingleton (x ⟶ y)] {X Y : SSet.{u}}
    {f g : simplicialJoin X Y ⟶ nerve A}
    (hl : ∀ x : X _⦋0⦌, (simplicialJoinInl X Y ≫ f).app (op ⦋0⦌) x =
      (simplicialJoinInl X Y ≫ g).app (op ⦋0⦌) x)
    (hr : ∀ y : Y _⦋0⦌, (simplicialJoinInr X Y ≫ f).app (op ⦋0⦌) y =
      (simplicialJoinInr X Y ≫ g).app (op ⦋0⦌) y) : f = g := by
  apply nerve_poset_hom_ext
  intro z
  rcases simplicialJoin_vertex_mem_range X Y z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · exact hl x
  · exact hr y

/-- The vertex of `nerve Pᵒᵖ` corresponding to `op u`. -/
abbrev posetOpVertex {P : Type u} [PartialOrder P] (u : P) : (nerve Pᵒᵖ) _⦋0⦌ :=
  nerveVertex (op u)

/-- The `ObjectProperty` on `(nerve Pᵒᵖ).HomotopyCategory` corresponding to a predicate
`Q : P → Prop`. -/
@[expose]
def posetObjProp {P : Type u} [PartialOrder P] (Q : P → Prop) :
    ObjectProperty (nerve Pᵒᵖ).HomotopyCategory :=
  fun x ↦ Q ((HomotopyCategory.objEquiv x : ComposableArrows Pᵒᵖ 0).obj 0).unop

@[simp]
theorem posetObjProp_vertex {P : Type u} [PartialOrder P] (Q : P → Prop) (u : P) :
    posetObjProp Q (HomotopyCategory.mk (posetOpVertex u)) ↔ Q u :=
  Iff.rfl

/-- The subposet `{ v : P // Q v }`. -/
abbrev posetSub {P : Type u} [PartialOrder P] (Q : P → Prop) : Type u :=
  { v : P // Q v }

/-- The subposet `{ v : P // v ≤ u ∧ Q v }` of elements below `u` satisfying `Q`. -/
abbrev posetSubBelow {P : Type u} [PartialOrder P] (Q : P → Prop) (u : P) : Type u :=
  { v : P // v ≤ u ∧ Q v }

/-- The canonical inclusion functor `(posetSub Q)ᵒᵖ ⥤ Pᵒᵖ`. -/
@[expose]
def posetSubIncl {P : Type u} [PartialOrder P] (Q : P → Prop) :
    (posetSub Q)ᵒᵖ ⥤ Pᵒᵖ where
  obj v := op v.unop.1
  map f := (homOfLE (leOfHom f.unop)).op

/-- Canonical isomorphism `nerve (posetSub Q)ᵒᵖ ≅ fullSubcategory (nerve Pᵒᵖ) (posetObjProp Q)`. -/
def posetFullIso {P : Type u} [PartialOrder P] (Q : P → Prop) :
    nerve (posetSub Q)ᵒᵖ ≅ (fullSubcategory (nerve Pᵒᵖ) (posetObjProp Q) : SSet.{u}) where
  hom := Subcomplex.lift (nerveMap (posetSubIncl Q)) (by
    apply range_le_fullSubcategory_of_vertices
    intro x
    exact (x.obj 0).unop.2)
  inv :=
    { app := fun n ↦ TypeCat.ofHom fun ⟨c, hc⟩ ↦
        let c' : ComposableArrows Pᵒᵖ n.unop.len := c
        { obj := fun i ↦ op ⟨(c'.obj i).unop, by
            have h0 := (mem_fullSubcategory_obj (posetObjProp Q) c).1 hc
              (SimplexCategory.const ⦋0⦌ n.unop i)
            exact h0⟩
          map := fun {i j} hij ↦ (homOfLE (leOfHom (c'.map hij).unop)).op }
      naturality := fun _ _ _ ↦ by
        apply ConcreteCategory.hom_ext
        intro ⟨c, hc⟩
        exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _) }
  hom_inv_id := by
    apply nerve_poset_hom_ext
    intro x
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
  inv_hom_id := by
    apply (cancel_mono (fullSubcategory (nerve Pᵒᵖ) (posetObjProp Q)).ι).1
    apply nerve_poset_hom_ext
    intro ⟨x, hx⟩
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)

@[reassoc (attr := simp)]
theorem posetFullIso_hom_ι {P : Type u} [PartialOrder P] (Q : P → Prop) :
    (posetFullIso Q).hom ≫ (fullSubcategory (nerve Pᵒᵖ) (posetObjProp Q)).ι =
      nerveMap (posetSubIncl Q) := by
  dsimp only [posetFullIso]
  exact Subcomplex.lift_ι _ _

/-- The canonical left-cone functor `Join (Discrete PUnit) (posetSubBelow Q u)ᵒᵖ ⥤ Pᵒᵖ` sending
the cone point to `op u` and `op v` to `op v.1`. -/
def posetConeFunctor {P : Type u} [PartialOrder P] (Q : P → Prop) (u : P) :
    Join (Discrete PUnit.{u + 1}) (posetSubBelow Q u)ᵒᵖ ⥤ Pᵒᵖ where
  obj := fun x ↦ match x with
    | .left _ => op u
    | .right v => op v.unop.1
  map := fun {x y} f ↦
    match x, y, f with
    | .left _, .left _, _ => 𝟙 (op u)
    | .left _, .right v, _ => (homOfLE v.unop.2.1).op
    | .right _, .left _, f => f.elim
    | .right _, .right _, f => (homOfLE (leOfHom f.down.unop)).op
  map_id := fun x ↦ by cases x <;> exact Subsingleton.elim _ _
  map_comp := fun _ _ ↦ Subsingleton.elim _ _

private def stdZeroIsoNervePUnit : (Δ[0] : SSet.{u}) ≅ nerve (Discrete PUnit.{u + 1}) :=
  stdSimplex.isoNerve 0 ≪≫
    { hom := nerveMap { obj := fun _ ↦ ⟨PUnit.unit⟩, map := fun _ ↦ 𝟙 _ }
      inv := nerveMap { obj := fun _ ↦ ⟨0⟩, map := fun _ ↦ 𝟙 _ }
      hom_inv_id := by
        ext d x
        exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
      inv_hom_id := by ext d x }

private theorem joinInl_map {X Y X' Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    simplicialJoinInl X Y ≫
      (simplicialJoinBifunctor.map (f ×ₘ g) : simplicialJoin X Y ⟶ simplicialJoin X' Y') =
      f ≫ simplicialJoinInl X' Y' :=
  LeanFormalizations.Quasicategories.simplicialJoinInl_naturality f g

private theorem joinInr_map {X Y X' Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    simplicialJoinInr X Y ≫
      (simplicialJoinBifunctor.map (f ×ₘ g) : simplicialJoin X Y ⟶ simplicialJoin X' Y') =
      g ≫ simplicialJoinInr X' Y' :=
  LeanFormalizations.Quasicategories.simplicialJoinInr_naturality f g

/-- The canonical left cone `Δ[0] ⋆ N((posetSubBelow Q u)ᵒᵖ) ⟶ N(Pᵒᵖ)` with apex `op u` and
base `posetSubBelow Q u`. -/
def posetCone {P : Type u} [PartialOrder P] (Q : P → Prop) (u : P) :
    simplicialJoin (Δ[0] : SSet.{u}) (nerve (posetSubBelow Q u)ᵒᵖ) ⟶ nerve Pᵒᵖ :=
  simplicialJoinBifunctor.map (stdZeroIsoNervePUnit.hom ×ₘ 𝟙 _) ≫
    (nerveJoinIso (Discrete PUnit.{u + 1}) (posetSubBelow Q u)ᵒᵖ).inv ≫
    nerveMap (posetConeFunctor Q u)

/-- The canonical inclusion functor `(posetSubBelow Q u)ᵒᵖ ⥤ Pᵒᵖ`. -/
@[expose]
def posetSubBelowIncl {P : Type u} [PartialOrder P] (Q : P → Prop) (u : P) :
    (posetSubBelow Q u)ᵒᵖ ⥤ Pᵒᵖ where
  obj v := op v.unop.1
  map f := (homOfLE (leOfHom f.unop)).op

private theorem nerveMap_comp {A B C : Type u} [SmallCategory A] [SmallCategory B] [SmallCategory C]
    (F : A ⥤ B) (G : B ⥤ C) :
    nerveMap F ≫ nerveMap G = nerveMap (F ⋙ G) := by
  ext n c
  rfl

@[reassoc (attr := simp)]
theorem posetCone_inl {P : Type u} [PartialOrder P] (Q : P → Prop) (u : P) :
    simplicialJoinInl (Δ[0] : SSet.{u}) (nerve (posetSubBelow Q u)ᵒᵖ) ≫ posetCone Q u =
      SSet.const (posetOpVertex u) := by
  apply nerve_poset_hom_ext
  intro y
  have hJoinInl : simplicialJoinInl (nerve (Discrete PUnit.{u + 1})) (nerve (posetSubBelow Q u)ᵒᵖ) ≫
      (nerveJoinIso (Discrete PUnit.{u + 1}) (posetSubBelow Q u)ᵒᵖ).inv =
      nerveMap (Join.inclLeft (Discrete PUnit.{u + 1}) (posetSubBelow Q u)ᵒᵖ) :=
    nerveJoinIso_inl _ _
  have h1 : simplicialJoinInl (Δ[0] : SSet.{u}) (nerve (posetSubBelow Q u)ᵒᵖ) ≫ posetCone Q u =
      stdZeroIsoNervePUnit.hom ≫ nerveMap (Join.inclLeft _ _ ⋙ posetConeFunctor Q u) := by
    dsimp only [posetCone]
    rw [← Category.assoc, joinInl_map, Category.assoc, ← Category.assoc (simplicialJoinInl _ _),
      hJoinInl, nerveMap_comp]
  rw [h1]
  exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)

@[reassoc (attr := simp)]
theorem posetCone_inr {P : Type u} [PartialOrder P] (Q : P → Prop) (u : P) :
    simplicialJoinInr (Δ[0] : SSet.{u}) (nerve (posetSubBelow Q u)ᵒᵖ) ≫ posetCone Q u =
      nerveMap (posetSubBelowIncl Q u) := by
  have hJoinInr : simplicialJoinInr (nerve (Discrete PUnit.{u + 1})) (nerve (posetSubBelow Q u)ᵒᵖ) ≫
      (nerveJoinIso (Discrete PUnit.{u + 1}) (posetSubBelow Q u)ᵒᵖ).inv =
      nerveMap (Join.inclRight (Discrete PUnit.{u + 1}) (posetSubBelow Q u)ᵒᵖ) :=
    nerveJoinIso_inr _ _
  dsimp only [posetCone]
  rw [← Category.assoc, joinInr_map, Category.id_comp, ← Category.assoc, hJoinInr, nerveMap_comp]
  rfl

/-- Category isomorphism between `(posetSubBelow Q u)ᵒᵖ` and `StructuredArrow (op u) (posetSubIncl Q)`. -/
private def posetSubBelowIsoStructuredArrow {P : Type u} [PartialOrder P] (Q : P → Prop) (u : P) :
    nerve (posetSubBelow Q u)ᵒᵖ ≅ nerve (StructuredArrow (op u) (posetSubIncl Q)) where
  hom := nerveMap
    { obj := fun v ↦ StructuredArrow.mk (T := posetSubIncl Q)
        (Y := op (⟨v.unop.1, v.unop.2.2⟩ : posetSub Q)) (homOfLE v.unop.2.1).op
      map := fun {v w} f ↦ StructuredArrow.homMk ((homOfLE (leOfHom f.unop)).op)
        (Subsingleton.elim _ _) }
  inv := nerveMap
    { obj := fun s ↦ op ⟨s.right.unop.1, leOfHom s.hom.unop, s.right.unop.2⟩
      map := fun {s t} f ↦ (homOfLE (leOfHom f.right.unop)).op }
  hom_inv_id := by
    apply nerve_poset_hom_ext
    intro x
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
  inv_hom_id := by
    let : ∀ x y : StructuredArrow (op u) (posetSubIncl Q), Subsingleton (x ⟶ y) :=
      fun _ _ ↦ ⟨fun f g ↦ StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)⟩
    apply nerve_poset_hom_ext
    intro x
    refine CategoryTheory.Functor.ext (fun _ ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    cases x.obj 0 with | mk l r h =>
    cases l with | mk l =>
    cases l
    rfl

private theorem eqToIso_undercategoryProjection {K B : SSet.{u}} {f g : K ⟶ B} (h : f = g) :
    simplicialUndercategoryProjection f =
      (eqToIso (congrArg simplicialUndercategory h)).hom ≫ simplicialUndercategoryProjection g := by
  subst h; simp

/-- Canonical isomorphism `N((posetSubBelow Q u)ᵒᵖ) ≅ rightCommaLink (posetObjProp Q) (posetOpVertex u)`. -/
def posetRightCommaIso {P : Type u} [PartialOrder P] (Q : P → Prop) (u : P) :
    nerve (posetSubBelow Q u)ᵒᵖ ≅ rightCommaLink (posetObjProp Q) (posetOpVertex u) :=
  let e1 := posetSubBelowIsoStructuredArrow Q u
  let e2 := nerveStructuredArrowIso (posetSubIncl Q) (op u)
  let hPt : SSet.const (posetOpVertex u) = SSet.yonedaEquiv.symm (posetOpVertex u) :=
    (SSet.yonedaEquiv_symm_zero (posetOpVertex u)).symm
  let eUnder : simplicialUndercategory (SSet.const (posetOpVertex u)) ≅
      simplicialUndercategory (SSet.yonedaEquiv.symm (posetOpVertex u)) :=
    eqToIso (congrArg simplicialUndercategory hPt)
  let hFlip : IsPullback
      (pullback.snd (nerveMap (posetSubIncl Q))
        (simplicialUndercategoryProjection (SSet.const (posetOpVertex u))) ≫ eUnder.hom)
      (pullback.fst (nerveMap (posetSubIncl Q))
        (simplicialUndercategoryProjection (SSet.const (posetOpVertex u))) ≫ (posetFullIso Q).hom)
      (simplicialUndercategoryProjection (SSet.yonedaEquiv.symm (posetOpVertex u)))
      (fullSubcategory (nerve Pᵒᵖ) (posetObjProp Q)).ι := by
    refine ((IsPullback.of_hasPullback (nerveMap (posetSubIncl Q))
      (simplicialUndercategoryProjection (SSet.const (posetOpVertex u)))).flip).of_iso
      (Iso.refl _) eUnder (posetFullIso Q) (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · simp
    · exact (eqToIso_undercategoryProjection hPt).symm.symm
    · simp [posetFullIso_hom_ι]
  e1 ≪≫ e2 ≪≫ hFlip.isoPullback

/-- Under `posetRightCommaIso Q u`, the outgoing comma evaluation cone `coLinkEvaluation` agrees
strictly with `posetCone Q u`. -/
theorem posetRightCommaIso_evaluation {P : Type u} [PartialOrder P] (Q : P → Prop) (u : P) :
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (posetRightCommaIso Q u).hom) ≫
      coLinkEvaluation (fullSubcategory (nerve Pᵒᵖ) (posetObjProp Q)).ι
        (SSet.yonedaEquiv.symm (posetOpVertex u)) =
      posetCone Q u := by
  apply nerve_join_hom_ext
  · intro y
    have hL : simplicialJoinInl (Δ[0] : SSet.{u}) (nerve (posetSubBelow Q u)ᵒᵖ) ≫
        (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (posetRightCommaIso Q u).hom) :
          simplicialJoin _ _ ⟶ simplicialJoin _ _) ≫
        coLinkEvaluation (fullSubcategory (nerve Pᵒᵖ) (posetObjProp Q)).ι
          (SSet.yonedaEquiv.symm (posetOpVertex u)) = SSet.const (posetOpVertex u) := by
      rw [← Category.assoc, joinInl_map, Category.id_comp, coLinkEvaluation_inl,
        SSet.yonedaEquiv_symm_zero]
    rw [hL, posetCone_inl]
  · intro y
    have hProj : (posetRightCommaIso Q u).hom ≫
        coLinkProjection (fullSubcategory (nerve Pᵒᵖ) (posetObjProp Q)).ι
          (SSet.yonedaEquiv.symm (posetOpVertex u)) ≫
        (fullSubcategory (nerve Pᵒᵖ) (posetObjProp Q)).ι =
        nerveMap (posetSubBelowIncl Q u) := by
      dsimp only [posetRightCommaIso, Iso.trans_hom]
      rw [Category.assoc, Category.assoc, IsPullback.isoPullback_hom_snd_assoc,
        Category.assoc, posetFullIso_hom_ι, ← Category.assoc]
      have hFst : (nerveStructuredArrowIso (posetSubIncl Q) (op u)).hom ≫
          pullback.fst (nerveMap (posetSubIncl Q))
            (simplicialUndercategoryProjection (SSet.const (posetOpVertex u))) =
          nerveMap (StructuredArrow.proj (op u) (posetSubIncl Q)) :=
        nerveStructuredArrowToPullback_fst (posetSubIncl Q) (op u)
      rw [Category.assoc (posetSubBelowIsoStructuredArrow Q u).hom,
        ← Category.assoc _ (pullback.fst _ _), hFst]
      dsimp only [posetSubBelowIsoStructuredArrow]
      rw [nerveMap_comp, nerveMap_comp]
      rfl
    have hL : simplicialJoinInr (Δ[0] : SSet.{u}) (nerve (posetSubBelow Q u)ᵒᵖ) ≫
        (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (posetRightCommaIso Q u).hom) :
          simplicialJoin _ _ ⟶ simplicialJoin _ _) ≫
        coLinkEvaluation (fullSubcategory (nerve Pᵒᵖ) (posetObjProp Q)).ι
          (SSet.yonedaEquiv.symm (posetOpVertex u)) = nerveMap (posetSubBelowIncl Q u) := by
      rw [← Category.assoc, joinInr_map, Category.assoc, coLinkEvaluation_inr, hProj]
    rw [hL, posetCone_inr]

/-- For any functor `F : nerve Pᵒᵖ ⟶ C` into a quasicategory `C`, the outgoing comma cone of
`F` at `u` is a limit diagram iff `posetCone Q u ≫ F` is a limit diagram. -/
theorem isLimitDiagram_inducedRightCommaCone_iff_posetCone {P : Type u} [PartialOrder P]
    {C : SSet.{u}} [C.Quasicategory] (Q : P → Prop) (F : nerve Pᵒᵖ ⟶ C) (u : P) :
    IsLimitDiagram (inducedRightCommaCone (posetObjProp Q) F (posetOpVertex u)) ↔
      IsLimitDiagram (posetCone Q u ≫ F) := by
  let c₁ : simplicialLeftCone (rightCommaLink (posetObjProp Q) (posetOpVertex u)) ⟶ C :=
    inducedRightCommaCone (posetObjProp Q) F (posetOpVertex u)
  let c₂ : simplicialLeftCone (nerve (posetSubBelow Q u)ᵒᵖ) ⟶ C :=
    posetCone Q u ≫ F
  have h : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (posetRightCommaIso Q u).hom) ≫
      c₁ = c₂ :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ F) (posetRightCommaIso_evaluation Q u))
  have hiff := isLimitDiagram_restrict_iff_of_op_cofinal
    (isCofinal_of_isIso (O.map (posetRightCommaIso Q u).hom)) c₁
  exact hiff.trans (Eq.mp (congrArg (fun d ↦ IsLimitDiagram _ ↔ IsLimitDiagram d) h) Iff.rfl)

private def isInitial_of_isEmpty {X : SSet.{u}} (h : ∀ n, IsEmpty (X.obj n)) : IsInitial X :=
  IsInitial.ofUniqueHom
    (fun Y ↦
      { app := fun n ↦ TypeCat.ofHom fun x ↦ (h n).elim x
        naturality := fun _ _ _ ↦ by
          apply ConcreteCategory.hom_ext; intro x; exact (h _).elim x })
    (fun Y m ↦ by
      ext n x
      exact (h n).elim x)

/-- **Empty outgoing comma limit = final object.** When `posetSubBelow Q u` is empty,
`posetCone Q u ≫ F` is a limit diagram iff `F(u)` is a final object of `C`. -/
theorem isFinal_iff_isLimitDiagram_posetCone_empty {P : Type u} [PartialOrder P]
    {C : SSet.{u}} [C.Quasicategory] (Q : P → Prop) (F : nerve Pᵒᵖ ⟶ C) (u : P)
    [IsEmpty (posetSubBelow Q u)] :
    IsFinal C (F.app (op ⦋0⦌) (posetOpVertex u)) ↔ IsLimitDiagram (posetCone Q u ≫ F) := by
  let : IsEmpty (posetSubBelow Q u)ᵒᵖ := ⟨fun x ↦ IsEmpty.false x.unop⟩
  have hInitOp : IsInitial (nerve (posetSubBelow Q u)ᵒᵖ).op :=
    isInitial_of_isEmpty (fun n ↦ ⟨fun c ↦ IsEmpty.false ((SSet.opObjEquiv c).obj 0)⟩)
  let : C.op.Quasicategory := quasicategory_op
  have hInitC : IsFinal C (F.app (op ⦋0⦌) (posetOpVertex u)) ↔
      LeanFormalizations.Quasicategories.IsInitial C.op
        (SSet.opObjEquiv.symm (F.app (op ⦋0⦌) (posetOpVertex u))) := by
    let e := (SSet.opFunctorCompOpFunctorIso.app C).symm
    change IsFinal C _ ↔ IsFinal C.op.op (SSet.opObjEquiv.symm (SSet.opObjEquiv.symm _))
    refine ⟨fun hx ↦ hx.map_iso e, fun hx ↦ ?_⟩
    have hx' := hx.map_iso e.symm
    change IsFinal C (e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) (F.app (op ⦋0⦌) (posetOpVertex u)))) at hx'
    rwa [Iso.hom_inv_id_app_apply] at hx'
  let eOp : (⊥_ SSet.{u}) ≅ (nerve (posetSubBelow Q u)ᵒᵖ).op :=
    initialIsInitial.uniqueUpToIso hInitOp
  have hEq : simplicialJoinBifunctor.map (eOp.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      oppositeLimitConeDiagram (posetCone Q u ≫ F) =
      (simplicialJoinLeftUnitIso (initialIsInitial (C := SSet.{u})) (Δ[0] : SSet.{u})).inv ≫
        (SSet.const (SSet.opObjEquiv.symm (F.app (op ⦋0⦌) (posetOpVertex u))) :
          (Δ[0] : SSet.{u}) ⟶ C.op) := by
    apply (cancel_epi (simplicialJoinLeftUnitIso (initialIsInitial (C := SSet.{u}))
      (Δ[0] : SSet.{u})).hom).1
    rw [Iso.hom_inv_id_assoc]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    have hInr : (simplicialJoinLeftUnitIso (initialIsInitial (C := SSet.{u}))
        (Δ[0] : SSet.{u})).hom = simplicialJoinInr (⊥_ SSet.{u}) (Δ[0] : SSet.{u}) := rfl
    rw [hInr]
    have hInrNat : simplicialJoinInr (⊥_ SSet.{u}) (Δ[0] : SSet.{u}) ≫
        (simplicialJoinBifunctor.map (eOp.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) :
          simplicialJoin _ _ ⟶ simplicialJoin _ _) =
        simplicialJoinInr (nerve (posetSubBelow Q u)ᵒᵖ).op (Δ[0] : SSet.{u}) := by
      rw [joinInr_map, Category.id_comp]
    have hPt : simplicialJoinInr (nerve (posetSubBelow Q u)ᵒᵖ).op (Δ[0] : SSet.{u}) ≫
        oppositeLimitConeDiagram (posetCone Q u ≫ F) =
        SSet.const (SSet.opObjEquiv.symm (F.app (op ⦋0⦌) (posetOpVertex u))) := by
      let coneIso : (simplicialJoin (Δ[0] : SSet.{u}) (nerve (posetSubBelow Q u)ᵒᵖ)).op ≅
          simplicialJoin (nerve (posetSubBelow Q u)ᵒᵖ).op (Δ[0] : SSet.{u}) :=
        simplicialLeftConeOpIso (nerve (posetSubBelow Q u)ᵒᵖ)
      have hInrIso : simplicialJoinInr (nerve (posetSubBelow Q u)ᵒᵖ).op (Δ[0] : SSet.{u}) ≫
          coneIso.inv =
          (stdSimplex.opIso.{u} ⦋0⦌).inv ≫
            O.map (simplicialJoinInl (Δ[0] : SSet.{u}) (nerve (posetSubBelow Q u)ᵒᵖ)) := by
        apply (cancel_mono coneIso.hom).1
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        let f1 : (simplicialJoin (Δ[0] : SSet.{u}) (nerve (posetSubBelow Q u)ᵒᵖ)).op ⟶
            simplicialJoin (nerve (posetSubBelow Q u)ᵒᵖ).op (Δ[0] : SSet.{u}).op :=
          (LeanFormalizations.Quasicategories.simplicialJoinOpIso (Δ[0] : SSet.{u}) _).hom
        let f2 : simplicialJoin (nerve (posetSubBelow Q u)ᵒᵖ).op (Δ[0] : SSet.{u}).op ⟶
            simplicialJoin (nerve (posetSubBelow Q u)ᵒᵖ).op (Δ[0] : SSet.{u}) :=
          simplicialJoinBifunctor.map (𝟙 _ ×ₘ (stdSimplex.opIso.{u} ⦋0⦌).hom)
        have h1 : O.map (simplicialJoinInl (Δ[0] : SSet.{u}) (nerve (posetSubBelow Q u)ᵒᵖ)) ≫ f1 =
            simplicialJoinInr (nerve (posetSubBelow Q u)ᵒᵖ).op (Δ[0] : SSet.{u}).op :=
          LeanFormalizations.Quasicategories.simplicialJoinOpIso_inl _ _
        have h2 : simplicialJoinInr (nerve (posetSubBelow Q u)ᵒᵖ).op (Δ[0] : SSet.{u}).op ≫ f2 =
            (stdSimplex.opIso.{u} ⦋0⦌).hom ≫
              simplicialJoinInr (nerve (posetSubBelow Q u)ᵒᵖ).op (Δ[0] : SSet.{u}) :=
          joinInr_map _ _
        calc
          simplicialJoinInr (nerve (posetSubBelow Q u)ᵒᵖ).op (Δ[0] : SSet.{u}) =
              ((stdSimplex.opIso.{u} ⦋0⦌).inv ≫ (stdSimplex.opIso.{u} ⦋0⦌).hom) ≫
                simplicialJoinInr (nerve (posetSubBelow Q u)ᵒᵖ).op (Δ[0] : SSet.{u}) := by
            rw [Iso.inv_hom_id, Category.id_comp]
          _ = (stdSimplex.opIso.{u} ⦋0⦌).inv ≫
              (simplicialJoinInr (nerve (posetSubBelow Q u)ᵒᵖ).op (Δ[0] : SSet.{u}).op ≫ f2) := by
            rw [Category.assoc, ← h2]
          _ = (stdSimplex.opIso.{u} ⦋0⦌).inv ≫
              (O.map (simplicialJoinInl (Δ[0] : SSet.{u}) (nerve (posetSubBelow Q u)ᵒᵖ)) ≫ f1) ≫ f2 := by
            rw [h1]
          _ = (stdSimplex.opIso.{u} ⦋0⦌).inv ≫
              O.map (simplicialJoinInl (Δ[0] : SSet.{u}) (nerve (posetSubBelow Q u)ᵒᵖ)) ≫ f1 ≫ f2 := by
            rw [Category.assoc]
          _ = ((stdSimplex.opIso.{u} ⦋0⦌).inv ≫
              O.map (simplicialJoinInl (Δ[0] : SSet.{u}) (nerve (posetSubBelow Q u)ᵒᵖ))) ≫ coneIso.hom := by
            rw [Category.assoc]
            rfl
      have hF : simplicialJoinInl (Δ[0] : SSet.{u}) (nerve (posetSubBelow Q u)ᵒᵖ) ≫
          (posetCone Q u ≫ F) = SSet.const (F.app (op ⦋0⦌) (posetOpVertex u)) := by
        rw [← Category.assoc, posetCone_inl, SSet.const_comp]
      calc
        simplicialJoinInr (nerve (posetSubBelow Q u)ᵒᵖ).op (Δ[0] : SSet.{u}) ≫
            coneIso.inv ≫ O.map (posetCone Q u ≫ F) =
            (simplicialJoinInr (nerve (posetSubBelow Q u)ᵒᵖ).op (Δ[0] : SSet.{u}) ≫ coneIso.inv) ≫
              O.map (posetCone Q u ≫ F) := (Category.assoc _ _ _).symm
        _ = (stdSimplex.opIso.{u} ⦋0⦌).inv ≫
              (O.map (simplicialJoinInl (Δ[0] : SSet.{u}) (nerve (posetSubBelow Q u)ᵒᵖ)) ≫
                O.map (posetCone Q u ≫ F)) := by rw [hInrIso, Category.assoc]
        _ = (stdSimplex.opIso.{u} ⦋0⦌).inv ≫
              O.map (SSet.const (F.app (op ⦋0⦌) (posetOpVertex u))) := by rw [← O.map_comp, hF]
        _ = SSet.const (SSet.opObjEquiv.symm (F.app (op ⦋0⦌) (posetOpVertex u))) := by
          rw [opFunctor_map_const_vertex, Iso.inv_hom_id_assoc]
    have hComp : simplicialJoinInr (⊥_ SSet.{u}) (Δ[0] : SSet.{u}) ≫
        simplicialJoinBifunctor.map (eOp.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        oppositeLimitConeDiagram (posetCone Q u ≫ F) =
        SSet.const (SSet.opObjEquiv.symm (F.app (op ⦋0⦌) (posetOpVertex u))) :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hInrNat).trans hPt)
    rw [hComp, SSet.yonedaEquiv_const]
  refine hInitC.trans ?_
  refine (isInitial_iff_isColimitDiagram_empty _).trans ?_
  have h1 : IsColimitDiagram
      ((simplicialJoinLeftUnitIso (initialIsInitial (C := SSet.{u})) (Δ[0] : SSet.{u})).inv ≫
        (SSet.const (SSet.opObjEquiv.symm (F.app (op ⦋0⦌) (posetOpVertex u))) :
          (Δ[0] : SSet.{u}) ⟶ C.op)) ↔
      IsColimitDiagram (oppositeLimitConeDiagram (posetCone Q u ≫ F)) := by
    rw [← hEq]
    exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso eOp.hom) _).symm
  exact h1.trans (isLimitDiagram_iff_isColimitDiagram_opposite (posetCone Q u ≫ F)).symm

/-- Canonical square functor `SquarePoset ⥤ Pᵒᵖ` for `t ≤ u, v ≤ w` sending
`(0, 0) ↦ op w`, `(1, 0) ↦ op u`, `(0, 1) ↦ op v`, `(1, 1) ↦ op t`. -/
def posetSquareFunctor {P : Type u} [PartialOrder P] {w u v t : P}
    (hu : u ≤ w) (hv : v ≤ w) (htu : t ≤ u) (htv : t ≤ v) :
    SquarePoset.{u} ⥤ Pᵒᵖ where
  obj p :=
    match p.down with
    | (0, 0) => op w
    | (1, 0) => op u
    | (0, 1) => op v
    | (1, 1) => op t
  map {p q} f := (homOfLE (by
    have hle : p.down ≤ q.down := ULift.up_le.1 (leOfHom f)
    obtain ⟨⟨a, b⟩⟩ := p
    obtain ⟨⟨c, d⟩⟩ := q
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      first
      | exact le_rfl
      | exact hu
      | exact hv
      | exact htu
      | exact htv
      | exact htu.trans hu
      | (exfalso; exact absurd hle (by decide)))).op
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The canonical square `Δ[1] ⊗ Δ[1] ⟶ N(Pᵒᵖ)` associated to `t ≤ u, v ≤ w`:
```
  op w ⟶ op u
   ↓       ↓
  op v ⟶ op t
```
-/
def posetSquare {P : Type u} [PartialOrder P] {w u v t : P}
    (hu : u ≤ w) (hv : v ≤ w) (htu : t ≤ u) (htv : t ≤ v) :
    ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ nerve Pᵒᵖ :=
  squareIsoNerve.hom ≫ nerveMap (posetSquareFunctor hu hv htu htv)

/-- Functor `CospanPoset ⥤ (posetSubBelow Q w)ᵒᵖ` sending `(1, 0) ↦ u`, `(0, 1) ↦ v`,
`(1, 1) ↦ t`. -/
private def cospanToSubBelow {P : Type u} [PartialOrder P] (Q : P → Prop)
    {w u v t : P} (hu : u ≤ w) (hv : v ≤ w) (htu : t ≤ u) (htv : t ≤ v)
    (hQu : Q u) (hQv : Q v) (hQt : Q t) :
    CospanPoset.{u} ⥤ (posetSubBelow Q w)ᵒᵖ where
  obj p :=
    match hp : p.down.1 with
    | (1, 0) => op ⟨u, hu, hQu⟩
    | (0, 1) => op ⟨v, hv, hQv⟩
    | (1, 1) => op ⟨t, htu.trans hu, hQt⟩
    | (0, 0) => (p.down.2 hp).elim
  map {p q} f := (homOfLE (by
    obtain ⟨⟨⟨a, b⟩, hp⟩⟩ := p
    obtain ⟨⟨⟨c, d⟩, hq⟩⟩ := q
    have hle : (a, b) ≤ (c, d) := ULift.up_le.1 (leOfHom f)
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      first
      | exact (hp rfl).elim
      | exact (hq rfl).elim
      | exact le_rfl
      | exact htu
      | exact htv
      | (exfalso; exact absurd hle (by decide)))).op
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private theorem isCofinal_op_nerveMap_of_isCofinal_op {A B : Type u}
    [SmallCategory A] [SmallCategory B] (G : A ⥤ B)
    (h : IsCofinal (nerveMap G.op)) : IsCofinal (O.map (nerveMap G)) := by
  have hcomp : O.map (nerveMap G) =
      (nerveOpIso A).inv ≫ nerveMap G.op ≫ (nerveOpIso B).hom := by
    rw [nerveMap_op_comp_nerveOpIso_hom, Iso.inv_hom_id_assoc]
  rw [hcomp]
  exact (isCofinal_of_isIso (nerveOpIso A).inv).comp (h.comp (isCofinal_of_isIso (nerveOpIso B).hom))

/-- **Binary-cover reduction to a pullback square (`WalkingCospan` cofinality).**
Suppose `u, v ≤ w` and `t` is the greatest lower bound of `u` and `v` in `P` (i.e. `x ≤ t ↔ x ≤ u ∧ x ≤ v`),
and `Q : P → Prop` satisfies `∀ x ≤ w, Q x ↔ x ≤ u ∨ x ≤ v`. Then for any `F : nerve Pᵒᵖ ⟶ C`
into a quasicategory `C`, `posetCone Q w ≫ F` is a limit diagram iff `posetSquare hu hv htu htv ≫ F`
is a pullback square (`IsPullbackSquare`). No comparability assumption on `u, v` is needed. -/
theorem isLimitDiagram_posetCone_union_iff_isPullbackSquare {P : Type u} [PartialOrder P]
    {C : SSet.{u}} [C.Quasicategory] (Q : P → Prop) (F : nerve Pᵒᵖ ⟶ C)
    {w u v t : P} (hu : u ≤ w) (hv : v ≤ w) (htu : t ≤ u) (htv : t ≤ v)
    (hInf : ∀ x : P, x ≤ u → x ≤ v → x ≤ t)
    (hQ : ∀ x : P, x ≤ w → (Q x ↔ x ≤ u ∨ x ≤ v)) :
    IsLimitDiagram (posetCone Q w ≫ F) ↔
      IsPullbackSquare (posetSquare hu hv htu htv ≫ F) := by
  have hQu : Q u := (hQ u hu).2 (Or.inl le_rfl)
  have hQv : Q v := (hQ v hv).2 (Or.inr le_rfl)
  have hQt : Q t := (hQ t (htu.trans hu)).2 (Or.inl htu)
  let G := cospanToSubBelow Q hu hv htu htv hQu hQv hQt
  -- Show `G.op : CospanPosetᵒᵖ ⥤ (posetSubBelow Q w)ᵒᵖᵒᵖ` is cofinal via `isCofinal_nerveMap_iff`:
  have hCofOp : IsCofinal (nerveMap G.op) := by
    rw [isCofinal_nerveMap_iff]
    intro d
    -- `d : (posetSubBelow Q w)ᵒᵖᵒᵖ`; let `x := d.unop.unop`.
    let x := d.unop.unop
    have hx : x.1 ≤ u ∨ x.1 ≤ v := (hQ x.1 x.2.1).1 x.2.2
    by_cases hxu : x.1 ≤ u
    · by_cases hxv : x.1 ≤ v
      · -- `x ≤ t`, so `op ⟨(1, 1), _⟩` is initial in `StructuredArrow d G.op`:
        have hxt : x.1 ≤ t := hInf x.1 hxu hxv
        let p11 : CospanPoset.{u} := ⟨⟨(1, 1), by decide⟩⟩
        let c₀ : StructuredArrow d G.op :=
          StructuredArrow.mk (Y := op p11)
            (homOfLE (x := d.unop.unop) (y := (G.obj p11).unop) hxt).op.op
        refine isWeaklyContractible_nerve_of_isInitial (c := c₀) (IsInitial.ofUniqueHom (fun s ↦
          StructuredArrow.homMk (homOfLE (x := s.right.unop) (y := p11) (by
            rcases s.right.unop with ⟨⟨⟨a, b⟩, _⟩⟩
            change (a, b) ≤ (1, 1)
            fin_cases a <;> fin_cases b <;> decide)).op (Subsingleton.elim _ _))
          (fun _ _ ↦ by apply StructuredArrow.hom_ext; exact Subsingleton.elim _ _))
      · -- `x ≤ u` and `¬ x ≤ v`, so `op ⟨(1, 0), _⟩` is the unique (hence initial) object:
        let p10 : CospanPoset.{u} := ⟨⟨(1, 0), by decide⟩⟩
        let c₀ : StructuredArrow d G.op :=
          StructuredArrow.mk (Y := op p10)
            (homOfLE (x := d.unop.unop) (y := (G.obj p10).unop) hxu).op.op
        refine isWeaklyContractible_nerve_of_isInitial (c := c₀) (IsInitial.ofUniqueHom (fun s ↦
          StructuredArrow.homMk (homOfLE (x := s.right.unop) (y := p10) (by
            have hle : x.1 ≤ (G.obj s.right.unop).unop.1 := leOfHom s.hom.unop.unop
            cases hr : s.right.unop with
            | up r =>
              rcases r with ⟨⟨a, b⟩, hs⟩
              rw [hr] at hle
              change (a, b) ≤ (1, 0)
              fin_cases a <;> fin_cases b
              · exact (hs rfl).elim
              · exact absurd hle hxv
              · exact le_rfl
              · exact absurd (hle.trans htv) hxv)).op (Subsingleton.elim _ _))
          (fun _ _ ↦ by apply StructuredArrow.hom_ext; exact Subsingleton.elim _ _))
    · have hxv : x.1 ≤ v := hx.resolve_left hxu
      -- `¬ x ≤ u` and `x ≤ v`, so `op ⟨(0, 1), _⟩` is the unique (hence initial) object:
      let p01 : CospanPoset.{u} := ⟨⟨(0, 1), by decide⟩⟩
      let c₀ : StructuredArrow d G.op :=
        StructuredArrow.mk (Y := op p01)
          (homOfLE (x := d.unop.unop) (y := (G.obj p01).unop) hxv).op.op
      refine isWeaklyContractible_nerve_of_isInitial (c := c₀) (IsInitial.ofUniqueHom (fun s ↦
        StructuredArrow.homMk (homOfLE (x := s.right.unop) (y := p01) (by
          have hle : x.1 ≤ (G.obj s.right.unop).unop.1 := leOfHom s.hom.unop.unop
          cases hr : s.right.unop with
          | up r =>
            rcases r with ⟨⟨a, b⟩, hs⟩
            rw [hr] at hle
            change (a, b) ≤ (0, 1)
            fin_cases a <;> fin_cases b
            · exact (hs rfl).elim
            · exact le_rfl
            · exact absurd hle hxu
            · exact absurd (hle.trans htu) hxu)).op (Subsingleton.elim _ _))
        (fun _ _ ↦ by apply StructuredArrow.hom_ext; exact Subsingleton.elim _ _))
  have hCof : IsCofinal (O.map (horn22IsoNerveCospan.hom ≫ nerveMap G)) := by
    rw [O.map_comp]
    exact (isCofinal_of_isIso (O.map horn22IsoNerveCospan.hom)).comp
      (isCofinal_op_nerveMap_of_isCofinal_op G hCofOp)
  have hConeEq : (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        (horn22IsoNerveCospan.hom ≫ nerveMap G)) : simplicialJoin _ _ ⟶ simplicialJoin _ _) ≫
        posetCone Q w =
      horn22LeftConeIsoSquare.hom ≫ posetSquare hu hv htu htv := by
    apply nerve_join_hom_ext
    · intro y
      have hL : simplicialJoinInl (Δ[0] : SSet.{u}) (horn 2 (2 : Fin 3) : SSet.{u}) ≫
          (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
            (horn22IsoNerveCospan.hom ≫ nerveMap G)) : simplicialJoin _ _ ⟶ simplicialJoin _ _) ≫
            posetCone Q w = SSet.const (posetOpVertex w) := by
        rw [← Category.assoc, joinInl_map, Category.id_comp, posetCone_inl]
      have hR : (simplicialJoinInl (Δ[0] : SSet.{u}) (horn 2 (2 : Fin 3) : SSet.{u}) ≫
          horn22LeftConeIsoSquare.hom ≫ posetSquare hu hv htu htv).app (op ⦋0⦌) y =
          posetOpVertex w := by
        have hJoinInl : simplicialJoinInl (nerve (Discrete PUnit.{u + 1})) (nerve CospanPoset.{u}) ≫
            (nerveJoinIso (Discrete PUnit.{u + 1}) CospanPoset.{u}).inv =
            nerveMap (Join.inclLeft (Discrete PUnit.{u + 1}) CospanPoset.{u}) :=
          nerveJoinIso_inl _ _
        have hsq : simplicialJoinInl (Δ[0] : SSet.{u}) (horn 2 (2 : Fin 3) : SSet.{u}) ≫
            horn22LeftConeIsoSquare.hom ≫ posetSquare hu hv htu htv =
            stdZeroIsoNerveDiscretePUnit.hom ≫
              nerveMap (Join.inclLeft (Discrete PUnit.{u + 1}) CospanPoset.{u}) ≫
              joinCospanNerveIsoSquare.hom ≫ nerveMap (posetSquareFunctor hu hv htu htv) := by
          dsimp only [posetSquare, horn22LeftConeIsoSquare, Iso.trans_hom, Iso.symm_hom,
            Functor.mapIso_hom]
          rw [Iso.prod_hom, Category.assoc, Category.assoc, Category.assoc,
            Iso.inv_hom_id_assoc, ← Category.assoc, joinInl_map,
            Category.assoc, ← Category.assoc (simplicialJoinInl _ _), hJoinInl]
        rw [hsq]
        exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
      exact (ConcreteCategory.congr_hom (congr_app hL (op ⦋0⦌)) y).trans hR.symm
    · intro y
      have hL : simplicialJoinInr (Δ[0] : SSet.{u}) (horn 2 (2 : Fin 3) : SSet.{u}) ≫
          (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
            (horn22IsoNerveCospan.hom ≫ nerveMap G)) : simplicialJoin _ _ ⟶ simplicialJoin _ _) ≫
            posetCone Q w =
          horn22IsoNerveCospan.hom ≫ nerveMap (G ⋙ posetSubBelowIncl Q w) := by
        rw [← Category.assoc, joinInr_map, Category.assoc, posetCone_inr, Category.assoc,
          nerveMap_comp]
      have hR : (simplicialJoinInr (Δ[0] : SSet.{u}) (horn 2 (2 : Fin 3) : SSet.{u}) ≫
          horn22LeftConeIsoSquare.hom ≫ posetSquare hu hv htu htv).app (op ⦋0⦌) y =
          (horn22IsoNerveCospan.hom ≫ nerveMap (G ⋙ posetSubBelowIncl Q w)).app (op ⦋0⦌) y := by
        have hJoinInr : simplicialJoinInr (nerve (Discrete PUnit.{u + 1})) (nerve CospanPoset.{u}) ≫
            (nerveJoinIso (Discrete PUnit.{u + 1}) CospanPoset.{u}).inv =
            nerveMap (Join.inclRight (Discrete PUnit.{u + 1}) CospanPoset.{u}) :=
          nerveJoinIso_inr _ _
        have hsq : simplicialJoinInr (Δ[0] : SSet.{u}) (horn 2 (2 : Fin 3) : SSet.{u}) ≫
            horn22LeftConeIsoSquare.hom ≫ posetSquare hu hv htu htv =
            horn22IsoNerveCospan.hom ≫
              nerveMap (Join.inclRight (Discrete PUnit.{u + 1}) CospanPoset.{u}) ≫
              joinCospanNerveIsoSquare.hom ≫ nerveMap (posetSquareFunctor hu hv htu htv) := by
          dsimp only [posetSquare, horn22LeftConeIsoSquare, Iso.trans_hom, Iso.symm_hom,
            Functor.mapIso_hom]
          rw [Iso.prod_hom, Category.assoc, Category.assoc, Category.assoc,
            Iso.inv_hom_id_assoc, ← Category.assoc, joinInr_map,
            Category.assoc, ← Category.assoc (simplicialJoinInr _ _), hJoinInr]
        rw [hsq]
        change (nerveMap _ ≫ joinCospanNerveIsoSquare.hom ≫ nerveMap _).app (op ⦋0⦌)
            (horn22IsoNerveCospan.hom.app (op ⦋0⦌) y) =
          (nerveMap (G ⋙ posetSubBelowIncl Q w)).app (op ⦋0⦌)
            (horn22IsoNerveCospan.hom.app (op ⦋0⦌) y)
        generalize horn22IsoNerveCospan.hom.app (op ⦋0⦌) y = z
        refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
        rw [Fin.eq_zero i]
        change (posetSquareFunctor hu hv htu htv).obj ⟨(z.obj 0).down.1⟩ =
          (posetSubBelowIncl Q w).obj (G.obj (z.obj 0))
        cases hz0 : z.obj 0 with
        | up p =>
          rcases p with ⟨⟨a, b⟩, hz⟩
          fin_cases a <;> fin_cases b
          · exact (hz rfl).elim
          · rfl
          · rfl
          · rfl
      exact (ConcreteCategory.congr_hom (congr_app hL (op ⦋0⦌)) y).trans hR.symm
  have hIff := isLimitDiagram_restrict_iff_of_op_cofinal hCof (posetCone Q w ≫ F)
  refine hIff.trans ?_
  have hConeF : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        (horn22IsoNerveCospan.hom ≫ nerveMap G)) ≫ (posetCone Q w ≫ F) =
      horn22LeftConeIsoSquare.hom ≫ (posetSquare hu hv htu htv ≫ F) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F) hConeEq).trans (Category.assoc _ _ _))
  exact Eq.mp (congrArg (fun d ↦ IsLimitDiagram _ ↔ IsLimitDiagram d) hConeF) Iff.rfl

/-! ### Section 2: HTT Definition 7.3.3.1 — Sheaves `Shv(X; C)` on a Topological Space -/

/-- A covering sieve `S` on an open subset `U : Opens X` is a downward-closed subset of `Opens X`
contained in `Set.Iic U` whose union covers `U`. -/
@[expose]
def IsCoveringSieve {X : Type u} [TopologicalSpace X] (U : Opens X) (S : Set (Opens X)) : Prop :=
  IsLowerSet S ∧ (∀ V ∈ S, V ≤ U) ∧ (U : Set X) ⊆ ⋃ V ∈ S, (V : Set X)

/-- **HTT Definition 7.3.3.1.** A presheaf `F : nerve (Opens X)ᵒᵖ ⟶ C` with values in a
quasicategory `C` is a *sheaf* if for every open subset `U : Opens X` and every covering sieve `S`
on `U`, the canonical cone `posetCone (· ∈ S) U ≫ F` is a limit diagram in `C`. -/
@[expose]
def IsSheaf {X : Type u} [TopologicalSpace X] {C : SSet.{u}}
    (F : nerve (Opens X)ᵒᵖ ⟶ C) : Prop :=
  ∀ (U : Opens X) (S : Set (Opens X)), IsCoveringSieve U S →
    IsLimitDiagram (posetCone (· ∈ S) U ≫ F)

/-- Equivalent formulation of `IsSheaf` in terms of outgoing comma cones `inducedRightCommaCone`. -/
theorem isSheaf_iff_rightCommaCone {X : Type u} [TopologicalSpace X] {C : SSet.{u}}
    [C.Quasicategory] (F : nerve (Opens X)ᵒᵖ ⟶ C) :
    IsSheaf F ↔
      ∀ (U : Opens X) (S : Set (Opens X)), IsCoveringSieve U S →
        IsLimitDiagram (inducedRightCommaCone (posetObjProp (· ∈ S)) F (posetOpVertex U)) :=
  forall₃_congr fun U S _ ↦ (isLimitDiagram_inducedRightCommaCone_iff_posetCone (· ∈ S) F U).symm

/-- The vertex predicate of sheaves inside `(ihom (nerve (Opens X)ᵒᵖ)).obj C`. -/
@[expose]
def sheafObjects (X : Type u) [TopologicalSpace X] (C : SSet.{u}) :
    ObjectProperty ((ihom (nerve (Opens X)ᵒᵖ)).obj C).HomotopyCategory :=
  fun x ↦ IsSheaf ((functionSpaceVertexEquiv (nerve (Opens X)ᵒᵖ) C).symm
    (HomotopyCategory.objEquiv x))

/-- **HTT Definition 7.3.3.1 (`Shv(X; C)`).** The full simplicial subcategory of
`P(X; C) = (ihom (nerve (Opens X)ᵒᵖ)).obj C` spanned by sheaves on `X` with values in `C`. -/
abbrev sheavesOfSpace (X : Type u) [TopologicalSpace X] (C : SSet.{u}) :
    ((ihom (nerve (Opens X)ᵒᵖ)).obj C).Subcomplex :=
  fullSubcategory ((ihom (nerve (Opens X)ᵒᵖ)).obj C) (sheafObjects X C)

@[simp]
theorem mem_sheavesOfSpace_vertex {X : Type u} [TopologicalSpace X] {C : SSet.{u}}
    (F : nerve (Opens X)ᵒᵖ ⟶ C) :
    functionSpaceVertexEquiv (nerve (Opens X)ᵒᵖ) C F ∈ (sheavesOfSpace X C).obj (op ⦋0⦌) ↔
      IsSheaf F := by
  rw [mem_fullSubcategory_obj_zero]
  change IsSheaf ((functionSpaceVertexEquiv _ C).symm (functionSpaceVertexEquiv _ C F)) ↔ _
  rw [Equiv.symm_apply_apply]

/-! ### Section 3: Compact Opens & HTT Lemma 7.3.5.1 -/

/-- The poset `U₀(X)` of compact open subsets of a topological space `X`. -/
abbrev CompactOpen (X : Type u) [TopologicalSpace X] : Type u :=
  { U : Opens X // IsCompact (U : Set X) }

namespace CompactOpen

variable {X : Type u} [TopologicalSpace X]

instance : PartialOrder (CompactOpen X) := Subtype.partialOrder _

@[ext]
theorem ext {U V : CompactOpen X} (h : U.1 = V.1) : U = V := Subtype.ext h

instance : OrderBot (CompactOpen X) where
  bot := ⟨⊥, isCompact_empty⟩
  bot_le U := OrderBot.bot_le U.1

instance : SemilatticeSup (CompactOpen X) where
  toPartialOrder := CompactOpen.instPartialOrder
  sup U V := ⟨U.1 ⊔ V.1, U.2.union V.2⟩
  le_sup_left _ _ := le_sup_left (α := Opens X)
  le_sup_right _ _ := le_sup_right (α := Opens X)
  sup_le _ _ _ h1 h2 := sup_le (α := Opens X) h1 h2

instance [QuasiSeparatedSpace X] : SemilatticeInf (CompactOpen X) where
  toPartialOrder := CompactOpen.instPartialOrder
  inf U V := ⟨U.1 ⊓ V.1, QuasiSeparatedSpace.inter_isCompact U.1.1 V.1.1 U.1.isOpen U.2 V.1.isOpen V.2⟩
  inf_le_left _ _ := inf_le_left (α := Opens X)
  inf_le_right _ _ := inf_le_right (α := Opens X)
  le_inf _ _ _ h1 h2 := le_inf (α := Opens X) h1 h2

instance [CompactSpace X] : OrderTop (CompactOpen X) where
  top := ⟨⊤, isCompact_univ⟩
  le_top U := OrderTop.le_top U.1

@[simp] theorem coe_bot : ((⊥ : CompactOpen X).1 : Set X) = ∅ := rfl
@[simp] theorem coe_sup (U V : CompactOpen X) : ((U ⊔ V).1 : Set X) = (U.1 : Set X) ∪ (V.1 : Set X) := rfl
@[simp] theorem coe_inf [QuasiSeparatedSpace X] (U V : CompactOpen X) :
    ((U ⊓ V).1 : Set X) = (U.1 : Set X) ∩ (V.1 : Set X) := rfl
@[simp] theorem coe_top [CompactSpace X] : ((⊤ : CompactOpen X).1 : Set X) = Set.univ := rfl

end CompactOpen

/-- **Conditions (1)–(2) of HTT Lemma 7.3.5.1 and Theorem 7.3.5.2** (with the corrected contravariant
pullback square direction documented in Hub `#3322`):
1. `F₀(∅)` is a final object of `C`;
2. for every pair of compact opens `U, V : CompactOpen X`, the restriction square
   `F₀(U ∪ V) → F₀(U), F₀(V) → F₀(U ∩ V)` is a pullback square in `C`. -/
structure IsCompactOpenSheaf {X : Type u} [TopologicalSpace X] [QuasiSeparatedSpace X]
    {C : SSet.{u}} (F₀ : nerve (CompactOpen X)ᵒᵖ ⟶ C) : Prop where
  isFinal_empty : IsFinal C (F₀.app (op ⦋0⦌) (posetOpVertex (⊥ : CompactOpen X)))
  isPullback_union : ∀ U V : CompactOpen X,
    IsPullbackSquare
      (posetSquare (w := U ⊔ V) (u := U) (v := V) (t := U ⊓ V)
        le_sup_left le_sup_right inf_le_left inf_le_right ≫ F₀)

private def posetBelowIncl {P : Type u} [PartialOrder P] (T : P) :
    ({ V : P // V ≤ T })ᵒᵖ ⥤ Pᵒᵖ where
  obj v := op v.unop.1
  map f := (homOfLE (leOfHom f.unop)).op

/-- Helper: passing from a `posetCone` in the subposet `{ V : P // V ≤ T }` to `posetCone` in `P`. -/
private theorem isLimitDiagram_posetCone_sub_iff {P : Type u} [PartialOrder P]
    {C : SSet.{u}} [C.Quasicategory] (T : P) (Q : P → Prop) (F : nerve Pᵒᵖ ⟶ C)
    (u : { V : P // V ≤ T }) :
    IsLimitDiagram (posetCone (fun v : { V : P // V ≤ T } ↦ Q v.1) u ≫
        (nerveMap (posetBelowIncl T) ≫ F)) ↔
      IsLimitDiagram (posetCone Q u.1 ≫ F) := by
  let eCat : nerve (posetSubBelow (fun v : { V : P // V ≤ T } ↦ Q v.1) u)ᵒᵖ ≅
      nerve (posetSubBelow Q u.1)ᵒᵖ :=
    { hom := nerveMap
        { obj := fun v ↦ op ⟨v.unop.1.1, v.unop.2.1, v.unop.2.2⟩
          map := fun f ↦ (homOfLE (leOfHom f.unop)).op }
      inv := nerveMap
        { obj := fun v ↦ op ⟨⟨v.unop.1, v.unop.2.1.trans u.2⟩, v.unop.2.1, v.unop.2.2⟩
          map := fun f ↦ (homOfLE (leOfHom f.unop)).op }
      hom_inv_id := by
        apply nerve_poset_hom_ext
        intro x
        exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
      inv_hom_id := by
        apply nerve_poset_hom_ext
        intro x
        exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _) }
  have hCone : (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ eCat.hom) :
        simplicialJoin _ _ ⟶ simplicialJoin _ _) ≫ posetCone Q u.1 =
      posetCone (fun v : { V : P // V ≤ T } ↦ Q v.1) u ≫ nerveMap (posetBelowIncl T) := by
    apply nerve_join_hom_ext
    · intro y
      rw [← Category.assoc, joinInl_map, Category.id_comp, posetCone_inl, ← Category.assoc,
        posetCone_inl, SSet.const_comp]
      rfl
    · intro y
      rw [← Category.assoc, joinInr_map, Category.assoc, posetCone_inr, ← Category.assoc,
        posetCone_inr]
      rfl
  have hConeF : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ eCat.hom) ≫
      (posetCone Q u.1 ≫ F) =
      posetCone (fun v : { V : P // V ≤ T } ↦ Q v.1) u ≫ (nerveMap (posetBelowIncl T) ≫ F) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F) hCone).trans (Category.assoc _ _ _))
  refine Eq.mp (congrArg (fun d ↦ IsLimitDiagram d ↔ IsLimitDiagram (posetCone Q u.1 ≫ F)) hConeF)
    (isLimitDiagram_restrict_iff_of_op_cofinal (isCofinal_of_isIso (O.mapIso eCat).hom)
      (posetCone Q u.1 ≫ F)).symm

/-- Transitivity of `posetCone` limit diagrams for nested predicates `Q₀ ≤ Q₁` on a poset `P`
(direct specialization of `isPointwiseRightKanExtension_iff_of_middleExtension`). -/
private theorem isLimitDiagram_posetCone_of_middle {P : Type u} [PartialOrder P]
    {C : SSet.{u}} [C.Quasicategory] {Q₀ Q₁ : P → Prop} (hQ : ∀ x, Q₀ x → Q₁ x)
    (F : nerve Pᵒᵖ ⟶ C)
    (hMid : ∀ x : P, Q₁ x → IsLimitDiagram (posetCone Q₀ x ≫ F)) :
    (∀ x : P, IsLimitDiagram (posetCone Q₁ x ≫ F)) ↔
      (∀ x : P, IsLimitDiagram (posetCone Q₀ x ≫ F)) := by
  have hP : posetObjProp Q₀ ≤ posetObjProp Q₁ := fun x hx ↦ hQ _ hx
  have hMidRKE : IsPointwiseRightKanExtension
      ((posetObjProp Q₀).inverseImage
        (SSet.mapHomotopyCategory (fullSubcategory (nerve Pᵒᵖ) (posetObjProp Q₁)).ι))
      ((fullSubcategory _ _).ι ≫ ((fullSubcategory (nerve Pᵒᵖ) (posetObjProp Q₁)).ι ≫ F))
      ((fullSubcategory (nerve Pᵒᵖ) (posetObjProp Q₁)).ι ≫ F) := by
    -- Transport along `posetFullIso Q₁ : nerve (posetSub Q₁)ᵒᵖ ≅ fullSubcategory (nerve Pᵒᵖ) (posetObjProp Q₁)`:
    let e := posetFullIso Q₁
    have hSub : IsPointwiseRightKanExtension (posetObjProp (fun v : posetSub Q₁ ↦ Q₀ v.1))
        ((fullSubcategory _ _).ι ≫ (nerveMap (posetSubIncl Q₁) ≫ F))
        (nerveMap (posetSubIncl Q₁) ≫ F) := by
      rw [isPointwiseRightKanExtension_iff]
      refine ⟨rfl, fun x ↦ ?_⟩
      obtain ⟨v, rfl⟩ := nerveVertex_surjective x
      rw [isLimitDiagram_inducedRightCommaCone_iff_posetCone]
      let eSub : nerve (posetSubBelow (fun w : posetSub Q₁ ↦ Q₀ w.1) v.unop)ᵒᵖ ≅
          nerve (posetSubBelow Q₀ v.unop.1)ᵒᵖ :=
        { hom := nerveMap
            { obj := fun w ↦ op ⟨w.unop.1.1, w.unop.2.1, w.unop.2.2⟩
              map := fun f ↦ (homOfLE (leOfHom f.unop)).op }
          inv := nerveMap
            { obj := fun w ↦ op ⟨⟨w.unop.1, hQ _ w.unop.2.2⟩, w.unop.2.1, w.unop.2.2⟩
              map := fun f ↦ (homOfLE (leOfHom f.unop)).op }
          hom_inv_id := by
            apply nerve_poset_hom_ext; intro _
            exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
          inv_hom_id := by
            apply nerve_poset_hom_ext; intro _
            exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _) }
      have hEq : (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ eSub.hom) :
            simplicialJoin _ _ ⟶ simplicialJoin _ _) ≫ posetCone Q₀ v.unop.1 =
          posetCone (fun w : posetSub Q₁ ↦ Q₀ w.1) v.unop ≫ nerveMap (posetSubIncl Q₁) := by
        apply nerve_join_hom_ext
        · intro y
          rw [← Category.assoc, joinInl_map, Category.id_comp, posetCone_inl, ← Category.assoc,
            posetCone_inl, SSet.const_comp]
          rfl
        · intro y
          rw [← Category.assoc, joinInr_map, Category.assoc, posetCone_inr, ← Category.assoc,
            posetCone_inr]
          rfl
      have hEqF : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ eSub.hom) ≫
            (posetCone Q₀ v.unop.1 ≫ F) =
          posetCone (fun w : posetSub Q₁ ↦ Q₀ w.1) v.unop ≫ (nerveMap (posetSubIncl Q₁) ≫ F) :=
        (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F) hEq).trans (Category.assoc _ _ _))
      exact Eq.mp (congrArg IsLimitDiagram hEqF)
        ((isLimitDiagram_restrict_iff_of_op_cofinal (isCofinal_of_isIso (O.mapIso eSub).hom)
          (posetCone Q₀ v.unop.1 ≫ F)).1 (hMid v.unop.1 v.unop.2))
    -- Transport `hSub` across `e : nerve (posetSub Q₁)ᵒᵖ ≅ fullSubcategory (nerve Pᵒᵖ) (posetObjProp Q₁)` via `opFunctor`:
    let : SSet.InnerFibration (terminal.from C) :=
      ((SSet.quasicategoryIsofibrations_iff _).1
        (SSet.categoricalFibrations_le_quasicategoryIsofibrations _
          (terminal_categoricalFibration C))).1
    let : SSet.InnerFibration (O.map (terminal.from C)) := (SSet.innerFibration_iff _).2
      ((LeanFormalizations.Quasicategories.innerFibrations_iff_op_innerFibrations _).1
        (SSet.mem_innerFibrations _))
    let : C.op.Quasicategory := quasicategory_op
    let : (⊤_ SSet.{u}).op.Quasicategory := quasicategory_op
    rw [IsPointwiseRightKanExtension, isPointwiseRelativeRightKanExtension_iff_opposite]
    have hSubOp := (isPointwiseRelativeRightKanExtension_iff_opposite _ _ (terminal.from C)
      (terminal.from _) _).1 hSub
    have hSubPre : oppositeFullSubcategoryDiagram (posetObjProp (fun v : posetSub Q₁ ↦ Q₀ v.1))
        ((fullSubcategory _ _).ι ≫ (nerveMap (posetSubIncl Q₁) ≫ F)) =
        (fullSubcategory _ _).ι ≫ O.map (nerveMap (posetSubIncl Q₁) ≫ F) := by
      rw [oppositeFullSubcategoryDiagram, O.map_comp, ← fullSubcategoryOppositeIso_hom_ι,
        Category.assoc, Iso.inv_hom_id_assoc]
    rw [hSubPre] at hSubOp
    have hTr := isPointwiseRelativeLeftKanExtension_of_iso (O.mapIso e)
      (oppositeObjectProperty (posetObjProp (fun v : posetSub Q₁ ↦ Q₀ v.1)))
      (oppositeObjectProperty ((posetObjProp Q₀).inverseImage
        (SSet.mapHomotopyCategory (fullSubcategory (nerve Pᵒᵖ) (posetObjProp Q₁)).ι)))
      (fun x ↦ by
        obtain ⟨y, rfl⟩ := SSet.opObjEquiv.symm.surjective x
        have hy : (O.mapIso e).hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm y) =
            SSet.opObjEquiv.symm (e.hom.app (op ⦋0⦌) y) := rfl
        rw [hy, oppositeObjectProperty_mk, oppositeObjectProperty_mk]
        rfl)
      (O.map (terminal.from C))
      (O.map (terminal.from _))
      (O.map (nerveMap (posetSubIncl Q₁) ≫ F))
      (by rw [← O.map_comp]; exact congrArg O.map (terminal.hom_ext _ _))
      hSubOp
    have hF_eq : (O.mapIso e).inv ≫ O.map (nerveMap (posetSubIncl Q₁) ≫ F) =
        O.map ((fullSubcategory (nerve Pᵒᵖ) (posetObjProp Q₁)).ι ≫ F) := by
      rw [Functor.mapIso_inv, ← O.map_comp, ← posetFullIso_hom_ι Q₁, Category.assoc,
        Iso.inv_hom_id_assoc]
    have hG_eq : (O.mapIso e).inv ≫ O.map (terminal.from (nerve (posetSub Q₁)ᵒᵖ)) =
        O.map (terminal.from (fullSubcategory (nerve Pᵒᵖ) (posetObjProp Q₁) : SSet.{u})) :=
      isTerminal_op_terminal.hom_ext _ _
    rw [hF_eq, hG_eq] at hTr
    have hpre_eq : oppositeFullSubcategoryDiagram
        ((posetObjProp Q₀).inverseImage
          (SSet.mapHomotopyCategory (fullSubcategory (nerve Pᵒᵖ) (posetObjProp Q₁)).ι))
        ((fullSubcategory _ _).ι ≫ (fullSubcategory (nerve Pᵒᵖ) (posetObjProp Q₁)).ι ≫ F) =
        (fullSubcategory _ _).ι ≫ O.map ((fullSubcategory (nerve Pᵒᵖ) (posetObjProp Q₁)).ι ≫ F) := by
      rw [oppositeFullSubcategoryDiagram, O.map_comp, ← fullSubcategoryOppositeIso_hom_ι,
        Category.assoc, Iso.inv_hom_id_assoc]
    rw [hpre_eq]
    exact hTr
  have hIff := isPointwiseRightKanExtension_iff_of_middleExtension hP F hMidRKE
  rw [isPointwiseRightKanExtension_iff, isPointwiseRightKanExtension_iff] at hIff
  constructor
  · intro h1 x
    have h1' : ∀ y : (nerve Pᵒᵖ) _⦋0⦌,
        IsLimitDiagram (inducedRightCommaCone (posetObjProp Q₁) F y) := fun y ↦ by
      obtain ⟨v, rfl⟩ := nerveVertex_surjective y
      exact (isLimitDiagram_inducedRightCommaCone_iff_posetCone Q₁ F v.unop).2 (h1 v.unop)
    exact (isLimitDiagram_inducedRightCommaCone_iff_posetCone Q₀ F x).1
      ((hIff.1 ⟨rfl, h1'⟩).2 (posetOpVertex x))
  · intro h0 x
    have h0' : ∀ y : (nerve Pᵒᵖ) _⦋0⦌,
        IsLimitDiagram (inducedRightCommaCone (posetObjProp Q₀) F y) := fun y ↦ by
      obtain ⟨v, rfl⟩ := nerveVertex_surjective y
      exact (isLimitDiagram_inducedRightCommaCone_iff_posetCone Q₀ F v.unop).2 (h0 v.unop)
    exact (isLimitDiagram_inducedRightCommaCone_iff_posetCone Q₁ F x).1
      ((hIff.2 ⟨rfl, h0'⟩).2 (posetOpVertex x))

/-- Included-vertex limit diagram: if `Q u` holds, then `posetCone Q u ≫ F` is automatically a
limit diagram. -/
private theorem isLimitDiagram_posetCone_of_mem {P : Type u} [PartialOrder P]
    {C : SSet.{u}} [C.Quasicategory] {Q : P → Prop} (F : nerve Pᵒᵖ ⟶ C)
    {u : P} (hu : Q u) : IsLimitDiagram (posetCone Q u ≫ F) := by
  let : SSet.InnerFibration (terminal.from C) :=
    ((SSet.quasicategoryIsofibrations_iff _).1
      (SSet.categoricalFibrations_le_quasicategoryIsofibrations _
        (terminal_categoricalFibration C))).1
  exact (isLimitDiagram_inducedRightCommaCone_iff_posetCone Q F u).1
    ((isRelativeLimitDiagram_terminal_iff
      (inducedRightCommaCone (posetObjProp Q) F (posetOpVertex u))).1
      (isRelativeLimitDiagram_inducedRightCommaCone_of_included (posetObjProp Q) (terminal.from C) F
        (posetOpVertex u) (by change Q u; exact hu)))

/-- Inductive core of **HTT Lemma 7.3.5.1**: for any `n : ℕ`, any compact open `T`, and any
family `W` of compact opens containing `n` elements covering `T`, every `IsCompactOpenSheaf`
satisfies the right Kan limit condition for `{ V | ∃ w ∈ W, V ≤ w }` at `T`. -/
private theorem isLimitDiagram_of_compactOpenCover_fin {X : Type u} [TopologicalSpace X]
    [QuasiSeparatedSpace X] {C : SSet.{u}} [C.Quasicategory]
    (F : nerve (CompactOpen X)ᵒᵖ ⟶ C) (hF : IsCompactOpenSheaf F) :
    ∀ (n : ℕ) (T : CompactOpen X) (W : Set (CompactOpen X))
      (s : Fin n → CompactOpen X), (∀ i, s i ∈ W) →
      (T.1 : Set X) ⊆ ⋃ i : Fin n, ((s i).1 : Set X) →
      IsLimitDiagram (posetCone (fun V : CompactOpen X ↦ ∃ w ∈ W, V ≤ w) T ≫ F) := by
  intro n
  induction n with
  | zero =>
    intro T W s _ hCov
    have hT : T = ⊥ := by
      apply CompactOpen.ext; apply Opens.ext; apply Set.Subset.antisymm _ (Set.empty_subset _)
      intro x hx
      have hmem := hCov hx
      simp at hmem
    subst hT
    by_cases hW : W.Nonempty
    · obtain ⟨w, hw⟩ := hW
      exact isLimitDiagram_posetCone_of_mem F ⟨w, hw, bot_le⟩
    · have : IsEmpty (posetSubBelow (fun V : CompactOpen X ↦ ∃ w ∈ W, V ≤ w) ⊥) :=
        ⟨fun ⟨_, _, w, hw, _⟩ ↦ hW ⟨w, hw⟩⟩
      exact (isFinal_iff_isLimitDiagram_posetCone_empty _ F ⊥).1 hF.isFinal_empty
  | succ n ih =>
    intro T W s hs hCov
    cases n with
    | zero =>
      -- `T ≤ s 0 ∈ W`: included vertex!
      have hle : T ≤ s 0 := fun x hx ↦ by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hCov hx)
        rwa [Fin.eq_zero i] at hi
      exact isLimitDiagram_posetCone_of_mem F ⟨s 0, hs 0, hle⟩
    | succ m =>
      -- Split `s 0` and `V := s 1 ⊔ ... ⊔ s (m + 1)` inside the poset `P_T := { A : CompactOpen X // A ≤ T }`:
      let V : CompactOpen X := Finset.univ.sup (fun j : Fin (m + 1) ↦ s j.succ)
      have hVCov : (V.1 : Set X) ⊆ ⋃ j : Fin (m + 1), ((s j.succ).1 : Set X) := by
        intro x hx
        have hVeq : (V.1 : Set X) = ⋃ j : Fin (m + 1), ((s j.succ).1 : Set X) := by
          change ((Finset.univ.sup (fun j : Fin (m + 1) ↦ s j.succ)).1 : Set X) = _
          have hAux : ∀ (fs : Finset (Fin (m + 1))),
              ((fs.sup (fun j ↦ s j.succ)).1 : Set X) = ⋃ j ∈ fs, ((s j.succ).1 : Set X) := by
            intro fs
            classical
            induction fs using Finset.induction_on with
            | empty => simp
            | insert a fs' _ ihfs =>
              rw [Finset.sup_insert, CompactOpen.coe_sup, ihfs]
              ext y; simp [Finset.mem_insert]
          rw [hAux Finset.univ]
          simp
        rw [hVeq] at hx
        exact hx
      let P_T := { A : CompactOpen X // A ≤ T }
      let F_T : nerve P_Tᵒᵖ ⟶ C := nerveMap (posetBelowIncl T) ≫ F
      let Q_pair : P_T → Prop := fun A ↦ A.1 ≤ s 0 ∨ A.1 ≤ V
      let Q_W : P_T → Prop := fun A ↦ ∃ w ∈ W, A.1 ≤ w
      let Q_aug : P_T → Prop := fun A ↦ Q_W A ∨ A.1 ≤ V
      have hPairCov (A : P_T) : A.1 = (A.1 ⊓ s 0) ⊔ (A.1 ⊓ V) := by
        apply CompactOpen.ext; apply Opens.ext
        ext x
        simp only [CompactOpen.coe_sup, CompactOpen.coe_inf, Set.mem_union, Set.mem_inter_iff]
        constructor
        · intro hx
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hCov (A.2 hx))
          refine i.cases (fun hi ↦ Or.inl ⟨hx, hi⟩) (fun j hj ↦ Or.inr ⟨hx, ?_⟩) hi
          exact (Finset.le_sup (f := fun k : Fin (m + 1) ↦ s k.succ) (Finset.mem_univ j)) hj
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      -- Step 1: For EVERY `A : P_T`, `posetCone Q_pair A ≫ F_T` is a limit diagram (binary pullback)!
      have hPairAll : ∀ A : P_T, IsLimitDiagram (posetCone Q_pair A ≫ F_T) := by
        intro A
        apply (isLimitDiagram_posetCone_sub_iff T (fun B ↦ B ≤ s 0 ∨ B ≤ V) F A).2
        have hEqA : A.1 = (A.1 ⊓ s 0) ⊔ (A.1 ⊓ V) := hPairCov A
        have hInf : ∀ B : CompactOpen X, B ≤ A.1 ⊓ s 0 → B ≤ A.1 ⊓ V →
            B ≤ (A.1 ⊓ s 0) ⊓ (A.1 ⊓ V) := fun _ h1 h2 ↦ le_inf h1 h2
        have hQiff : ∀ B : CompactOpen X, B ≤ A.1 →
            ((B ≤ s 0 ∨ B ≤ V) ↔ B ≤ A.1 ⊓ s 0 ∨ B ≤ A.1 ⊓ V) := fun B hBA ↦ by
          constructor
          · rintro (h | h)
            · exact Or.inl (le_inf hBA h)
            · exact Or.inr (le_inf hBA h)
          · rintro (h | h)
            · exact Or.inl (h.trans inf_le_right)
            · exact Or.inr (h.trans inf_le_right)
        rw [isLimitDiagram_posetCone_union_iff_isPullbackSquare (fun B ↦ B ≤ s 0 ∨ B ≤ V) F
          (w := A.1) (u := A.1 ⊓ s 0) (v := A.1 ⊓ V) (t := (A.1 ⊓ s 0) ⊓ (A.1 ⊓ V))
          inf_le_left inf_le_left inf_le_left inf_le_right hInf hQiff]
        have hPb := hF.isPullback_union (A.1 ⊓ s 0) (A.1 ⊓ V)
        have hSqEq : posetSquare (w := A.1) (u := A.1 ⊓ s 0) (v := A.1 ⊓ V)
            (t := (A.1 ⊓ s 0) ⊓ (A.1 ⊓ V)) inf_le_left inf_le_left inf_le_left inf_le_right =
            posetSquare (w := (A.1 ⊓ s 0) ⊔ (A.1 ⊓ V)) (u := A.1 ⊓ s 0) (v := A.1 ⊓ V)
            (t := (A.1 ⊓ s 0) ⊓ (A.1 ⊓ V)) le_sup_left le_sup_right inf_le_left inf_le_right := by
          apply nerve_poset_hom_ext
          intro p
          dsimp only [posetSquare]
          change (nerveMap _).app (op ⦋0⦌) (squareIsoNerve.hom.app (op ⦋0⦌) p) =
            (nerveMap _).app (op ⦋0⦌) (squareIsoNerve.hom.app (op ⦋0⦌) p)
          generalize squareIsoNerve.hom.app (op ⦋0⦌) p = q
          refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
          rw [Fin.eq_zero i]
          change (posetSquareFunctor (w := A.1) (u := A.1 ⊓ s 0) (v := A.1 ⊓ V)
              (t := (A.1 ⊓ s 0) ⊓ (A.1 ⊓ V)) inf_le_left inf_le_left inf_le_left inf_le_right).obj
              (q.obj 0) =
            (posetSquareFunctor (w := (A.1 ⊓ s 0) ⊔ (A.1 ⊓ V)) (u := A.1 ⊓ s 0) (v := A.1 ⊓ V)
              (t := (A.1 ⊓ s 0) ⊓ (A.1 ⊓ V)) le_sup_left le_sup_right inf_le_left inf_le_right).obj
              (q.obj 0)
          cases hq0 : q.obj 0 with
          | up ab =>
            rcases ab with ⟨a, b⟩
            fin_cases a <;> fin_cases b
            · exact congrArg op hEqA
            · rfl
            · rfl
            · rfl
        rw [hSqEq]
        exact hPb
      -- Step 2: By transitivity on `Q_pair ≤ Q_aug`, `posetCone Q_aug A ≫ F_T` holds for all `A`!
      have hPairLeAug : ∀ A, Q_pair A → Q_aug A := fun A hA ↦
        hA.imp (fun h0 ↦ ⟨s 0, hs 0, h0⟩) id
      have hAugAll : ∀ A : P_T, IsLimitDiagram (posetCone Q_aug A ≫ F_T) :=
        (isLimitDiagram_posetCone_of_middle hPairLeAug F_T (fun A _ ↦ hPairAll A)).2 hPairAll
      -- Step 3: For every `A` with `Q_aug A`, `posetCone Q_W A ≫ F_T` holds by IH (`m + 1` sets)!
      have hMidW : ∀ A : P_T, Q_aug A → IsLimitDiagram (posetCone Q_W A ≫ F_T) := by
        intro A hA
        rcases hA with hW | hV
        · exact isLimitDiagram_posetCone_of_mem F_T hW
        · apply (isLimitDiagram_posetCone_sub_iff T (fun B ↦ ∃ w ∈ W, B ≤ w) F A).2
          exact ih A.1 W (fun j ↦ s j.succ) (fun j ↦ hs j.succ) (fun x hx ↦ hVCov (hV hx))
      -- Step 4: By transitivity on `Q_W ≤ Q_aug`, `posetCone Q_W A ≫ F_T` holds for all `A`, in particular `T`!
      have hWAll : ∀ A : P_T, IsLimitDiagram (posetCone Q_W A ≫ F_T) :=
        (isLimitDiagram_posetCone_of_middle (fun _ h ↦ Or.inl h) F_T hMidW).1 hAugAll
      exact (isLimitDiagram_posetCone_sub_iff T (fun B ↦ ∃ w ∈ W, B ≤ w) F ⟨T, le_rfl⟩).1
        (hWAll ⟨T, le_rfl⟩)

/-- Local version of **HTT Lemma 7.3.5.1**: on any quasi-separated space `X`, if a family `W` of
compact opens covers a compact open `T`, then `F` satisfies the right Kan limit condition for
`{ V | ∃ w ∈ W, V ≤ w }` at `T`. -/
theorem isLimitDiagram_of_compactOpenCover_at {X : Type u} [TopologicalSpace X]
    [QuasiSeparatedSpace X] {C : SSet.{u}} [C.Quasicategory]
    (F : nerve (CompactOpen X)ᵒᵖ ⟶ C) (hF : IsCompactOpenSheaf F)
    (W : Set (CompactOpen X)) (T : CompactOpen X)
    (hCov : (T.1 : Set X) ⊆ ⋃ w ∈ W, (w.1 : Set X)) :
    IsLimitDiagram (posetCone (fun V : CompactOpen X ↦ ∃ w ∈ W, V ≤ w) T ≫ F) := by
  classical
  obtain ⟨fs, hfsSub, hfsFin, hfsCov⟩ := T.2.elim_finite_subcover_image
    (c := fun w : CompactOpen X ↦ (w.1 : Set X)) (fun w _ ↦ w.1.isOpen) hCov
  let : Fintype fs := hfsFin.fintype
  let n := Fintype.card fs
  let e : Fin n ≃ fs := (Fintype.equivFin fs).symm
  refine isLimitDiagram_of_compactOpenCover_fin F hF n T W (fun i ↦ (e i).1)
    (fun i ↦ hfsSub (e i).2) ?_
  intro x hx
  obtain ⟨w, hwfs, hxw⟩ := Set.mem_iUnion₂.mp (hfsCov hx)
  exact Set.mem_iUnion.mpr ⟨e.symm ⟨w, hwfs⟩, by simpa using hxw⟩

/-- **HTT Lemma 7.3.5.1.** Let `X` be a quasi-separated (in particular any coherent or locally
coherent, `[QuasiSeparatedSpace X]`) topological space, let `C` be a quasicategory, let
`F : nerve (CompactOpen X)ᵒᵖ ⟶ C` satisfy `IsCompactOpenSheaf F` (conditions (1)–(2)), and let
`W` be a covering of `X` by compact open subsets. Then `F` is a pointwise right Kan extension of
its restriction to the full subcategory `U₁(X) = { V : CompactOpen X | ∃ w ∈ W, V ≤ w }`. -/
theorem isPointwiseRightKanExtension_of_compactOpenCover {X : Type u} [TopologicalSpace X]
    [QuasiSeparatedSpace X] {C : SSet.{u}} [C.Quasicategory]
    (F : nerve (CompactOpen X)ᵒᵖ ⟶ C) (hF : IsCompactOpenSheaf F)
    (W : Set (CompactOpen X)) (hCov : (⋃ w ∈ W, (w.1 : Set X)) = Set.univ) :
    let U₁ : CompactOpen X → Prop := fun V ↦ ∃ w ∈ W, V ≤ w
    IsPointwiseRightKanExtension (posetObjProp U₁)
      ((fullSubcategory (nerve (CompactOpen X)ᵒᵖ) (posetObjProp U₁)).ι ≫ F) F := by
  intro U₁
  rw [isPointwiseRightKanExtension_iff]
  refine ⟨rfl, fun x ↦ ?_⟩
  obtain ⟨T, rfl⟩ := nerveVertex_surjective x
  rw [isLimitDiagram_inducedRightCommaCone_iff_posetCone]
  exact isLimitDiagram_of_compactOpenCover_at F hF W T.unop (by rw [hCov]; exact Set.subset_univ _)

/-! ### Section 4: HTT Theorem 7.3.5.2 — Characterization of `Shv(X; C)` on Coherent Spaces -/

/-- The full inclusion functor `(CompactOpen X)ᵒᵖ ⥤ (Opens X)ᵒᵖ`. -/
def compactOpensFunctor (X : Type u) [TopologicalSpace X] :
    (CompactOpen X)ᵒᵖ ⥤ (Opens X)ᵒᵖ where
  obj U := op U.unop.1
  map f := (homOfLE (leOfHom f.unop)).op

/-- The nerve inclusion `N(U₀(X)ᵒᵖ) ⟶ N(U(X)ᵒᵖ)`. -/
def compactOpensInclusion (X : Type u) [TopologicalSpace X] :
    nerve (CompactOpen X)ᵒᵖ ⟶ nerve (Opens X)ᵒᵖ :=
  nerveMap (compactOpensFunctor X)

/-- Object property on `(nerve (Opens X)ᵒᵖ).HomotopyCategory` singling out compact open subsets. -/
abbrev compactOpenProperty (X : Type u) [TopologicalSpace X] :
    ObjectProperty (nerve (Opens X)ᵒᵖ).HomotopyCategory :=
  posetObjProp (fun U : Opens X ↦ IsCompact (U : Set X))

/-- Canonical isomorphism `N(U₀(X)ᵒᵖ) ≅ fullSubcategory (N(U(X)ᵒᵖ)) (compactOpenProperty X)`. -/
def compactOpensFullIso (X : Type u) [TopologicalSpace X] :
    nerve (CompactOpen X)ᵒᵖ ≅
      (fullSubcategory (nerve (Opens X)ᵒᵖ) (compactOpenProperty X) : SSet.{u}) :=
  posetFullIso (fun U : Opens X ↦ IsCompact (U : Set X))

@[reassoc (attr := simp)]
theorem compactOpensFullIso_hom_ι (X : Type u) [TopologicalSpace X] :
    (compactOpensFullIso X).hom ≫
      (fullSubcategory (nerve (Opens X)ᵒᵖ) (compactOpenProperty X)).ι =
      compactOpensInclusion X :=
  posetFullIso_hom_ι (fun U : Opens X ↦ IsCompact (U : Set X))

/-- **Core characterization of HTT Theorem 7.3.5.2 (object level, without small-limit hypothesis).**
For any locally coherent space (`[QuasiSeparatedSpace X] [PrespectralSpace X]`) and any
quasicategory `C`, a presheaf `F : nerve (Opens X)ᵒᵖ ⟶ C` is a sheaf (`IsSheaf F`) iff:
1. `F` is a pointwise right Kan extension of its restriction to `compactOpenProperty X`, and
2. `compactOpensInclusion X ≫ F : nerve (CompactOpen X)ᵒᵖ ⟶ C` satisfies `IsCompactOpenSheaf`. -/
theorem isSheaf_iff_rightKanExtension_and_isCompactOpenSheaf {X : Type u} [TopologicalSpace X]
    [QuasiSeparatedSpace X] [PrespectralSpace X] {C : SSet.{u}} [C.Quasicategory]
    (F : nerve (Opens X)ᵒᵖ ⟶ C) :
    IsSheaf F ↔
      IsPointwiseRightKanExtension (compactOpenProperty X)
        ((fullSubcategory (nerve (Opens X)ᵒᵖ) (compactOpenProperty X)).ι ≫ F) F ∧
      IsCompactOpenSheaf (compactOpensInclusion X ≫ F) := by
  constructor
  · intro hSheaf
    constructor
    · -- (a) `F` is a pointwise right Kan extension of `F | compactOpenProperty X`:
      rw [isPointwiseRightKanExtension_iff]
      refine ⟨rfl, fun x ↦ ?_⟩
      obtain ⟨U, rfl⟩ := nerveVertex_surjective x
      rw [isLimitDiagram_inducedRightCommaCone_iff_posetCone]
      let U₀ := U.unop
      let S₁ : Set (Opens X) := { V | ∃ W : CompactOpen X, V ≤ W.1 ∧ W.1 ≤ U₀ }
      have hS₁Cov : IsCoveringSieve U₀ S₁ := by
        refine ⟨fun V₁ V₂ hle ⟨W, hVW, hWU⟩ ↦ ⟨W, hle.trans hVW, hWU⟩,
          fun V ⟨W, hVW, hWU⟩ ↦ hVW.trans hWU, ?_⟩
        intro p hp
        obtain ⟨B, ⟨hBo, hBc⟩, hpB, hBU⟩ :=
          PrespectralSpace.isTopologicalBasis.exists_subset_of_mem_open hp U₀.isOpen
        exact Set.mem_iUnion₂.mpr ⟨⟨B, hBo⟩, ⟨⟨⟨B, hBo⟩, hBc⟩, le_rfl, hBU⟩, hpB⟩
      have hLimS₁ : IsLimitDiagram (posetCone (· ∈ S₁) U₀ ≫ F) := hSheaf U₀ S₁ hS₁Cov
      let G : (posetSubBelow (fun W : Opens X ↦ IsCompact (W : Set X)) U₀)ᵒᵖ ⥤
          (posetSubBelow (· ∈ S₁) U₀)ᵒᵖ :=
        { obj := fun W ↦ op ⟨W.unop.1, W.unop.2.1, ⟨⟨W.unop.1, W.unop.2.2⟩, le_rfl, W.unop.2.1⟩⟩
          map := fun f ↦ (homOfLE (leOfHom f.unop)).op }
      -- Show `G.op` is cofinal: for each `V ∈ S₁`, `(StructuredArrow V G.op)ᵒᵖ` is filtered
      -- (nonempty by definition of `S₁`, and closed under binary `⊓` by `[QuasiSeparatedSpace X]`):
      have hCofOp : IsCofinal (nerveMap G.op) := by
        rw [isCofinal_nerveMap_iff]
        intro d
        let V := d.unop.unop
        let A := (StructuredArrow d G.op)ᵒᵖ
        have hFilt : CategoryTheory.IsFiltered A :=
          { toIsFilteredOrEmpty :=
              { cocone_objs := fun a b ↦ by
                  let Wa : Opens X := a.unop.right.unop.unop.1
                  let Wb : Opens X := b.unop.right.unop.unop.1
                  have hWaC : IsCompact (Wa : Set X) := a.unop.right.unop.unop.2.2
                  have hWbC : IsCompact (Wb : Set X) := b.unop.right.unop.unop.2.2
                  have hWaU : Wa ≤ U₀ := a.unop.right.unop.unop.2.1
                  have hVWa : V.1 ≤ Wa := leOfHom a.unop.hom.unop.unop
                  have hVWb : V.1 ≤ Wb := leOfHom b.unop.hom.unop.unop
                  let Wab : Opens X := Wa ⊓ Wb
                  have hWabC : IsCompact (Wab : Set X) :=
                    QuasiSeparatedSpace.inter_isCompact Wa.1 Wb.1 Wa.isOpen hWaC Wb.isOpen hWbC
                  let objWab : (posetSubBelow (fun W : Opens X ↦ IsCompact (W : Set X)) U₀)ᵒᵖᵒᵖ :=
                    Opposite.op (Opposite.op ⟨Wab, inf_le_left.trans hWaU, hWabC⟩)
                  let c : A := Opposite.op (StructuredArrow.mk (T := G.op) (Y := objWab)
                    (homOfLE (x := d.unop.unop) (y := (G.obj objWab.unop).unop)
                      (le_inf hVWa hVWb)).op.op)
                  exact ⟨c, (StructuredArrow.homMk (homOfLE (x := objWab.unop.unop)
                      (y := a.unop.right.unop.unop) (show Wab ≤ Wa from inf_le_left)).op.op
                      (Subsingleton.elim _ _)).op,
                    (StructuredArrow.homMk (homOfLE (x := objWab.unop.unop)
                      (y := b.unop.right.unop.unop) (show Wab ≤ Wb from inf_le_right)).op.op
                      (Subsingleton.elim _ _)).op,
                    trivial⟩
                cocone_maps := fun a b f g ↦ by
                  have hfg : f = g := Quiver.Hom.unop_inj
                    (StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _))
                  exact ⟨b, 𝟙 b, by simp [hfg]⟩ }
            nonempty := by
              obtain ⟨W, hVW, hWU⟩ := V.2.2
              let objW : (posetSubBelow (fun W : Opens X ↦ IsCompact (W : Set X)) U₀)ᵒᵖᵒᵖ :=
                Opposite.op (Opposite.op ⟨W.1, hWU, W.2⟩)
              exact ⟨Opposite.op (StructuredArrow.mk (T := G.op) (Y := objW)
                (homOfLE (x := d.unop.unop) (y := (G.obj objW.unop).unop) hVW).op.op)⟩ }
        exact (isWeaklyContractible_nerve_op_iff (StructuredArrow d G.op)).1
          isWeaklyContractible_nerve_of_isFiltered
      have hConeEq : (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ nerveMap G) :
            simplicialJoin _ _ ⟶ simplicialJoin _ _) ≫ posetCone (· ∈ S₁) U₀ =
          posetCone (fun W : Opens X ↦ IsCompact (W : Set X)) U₀ := by
        apply nerve_join_hom_ext
        · intro y
          rw [← Category.assoc, joinInl_map, Category.id_comp, posetCone_inl, posetCone_inl]
        · intro y
          rw [← Category.assoc, joinInr_map, Category.assoc, posetCone_inr, posetCone_inr]
          rfl
      have hConeF : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ nerveMap G) ≫
            (posetCone (· ∈ S₁) U₀ ≫ F) =
          posetCone (fun W : Opens X ↦ IsCompact (W : Set X)) U₀ ≫ F :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ F) hConeEq)
      exact Eq.mp (congrArg IsLimitDiagram hConeF)
        ((isLimitDiagram_restrict_iff_of_op_cofinal
          (isCofinal_op_nerveMap_of_isCofinal_op G hCofOp) (posetCone (· ∈ S₁) U₀ ≫ F)).1 hLimS₁)
    · -- (b) `compactOpensInclusion X ≫ F` satisfies `IsCompactOpenSheaf`:
      refine ⟨?_, ?_⟩
      · -- (1) `F(⊥)` is final (apply sheaf condition to `U = ⊥`, `S = ∅`):
        have hCovEmpty : IsCoveringSieve (⊥ : Opens X) (∅ : Set (Opens X)) :=
          ⟨isLowerSet_empty, fun _ h ↦ h.elim, Set.empty_subset _⟩
        have hLimEmpty := hSheaf ⊥ ∅ hCovEmpty
        have : IsEmpty (posetSubBelow (· ∈ (∅ : Set (Opens X))) (⊥ : Opens X)) :=
          ⟨fun ⟨_, _, h⟩ ↦ h⟩
        exact (isFinal_iff_isLimitDiagram_posetCone_empty _ F ⊥).2 hLimEmpty
      · -- (2) Binary union/intersection pullback square for `U, V : CompactOpen X`:
        intro U V
        let S : Set (Opens X) := { W | W ≤ U.1 ∨ W ≤ V.1 }
        have hSCov : IsCoveringSieve (U.1 ⊔ V.1) S := by
          refine ⟨fun W₁ W₂ hle h ↦ h.imp hle.trans hle.trans,
            fun W h ↦ h.elim (fun h1 ↦ h1.trans le_sup_left) (fun h2 ↦ h2.trans le_sup_right), ?_⟩
          intro p hp
          rcases hp with hpU | hpV
          · exact Set.mem_iUnion₂.mpr ⟨U.1, Or.inl le_rfl, hpU⟩
          · exact Set.mem_iUnion₂.mpr ⟨V.1, Or.inr le_rfl, hpV⟩
        have hLimS := hSheaf (U.1 ⊔ V.1) S hSCov
        have hPb : IsPullbackSquare (posetSquare (w := U.1 ⊔ V.1) (u := U.1) (v := V.1)
            (t := U.1 ⊓ V.1) le_sup_left le_sup_right inf_le_left inf_le_right ≫ F) :=
          (isLimitDiagram_posetCone_union_iff_isPullbackSquare (· ∈ S) F
            le_sup_left le_sup_right inf_le_left inf_le_right (fun _ h1 h2 ↦ le_inf h1 h2)
            (fun _ _ ↦ Iff.rfl)).1 hLimS
        have hSqEq : posetSquare (w := U ⊔ V) (u := U) (v := V) (t := U ⊓ V)
              le_sup_left le_sup_right inf_le_left inf_le_right ≫ compactOpensInclusion X =
            posetSquare (w := U.1 ⊔ V.1) (u := U.1) (v := V.1) (t := U.1 ⊓ V.1)
              le_sup_left le_sup_right inf_le_left inf_le_right := by
          apply nerve_poset_hom_ext
          intro p
          dsimp only [posetSquare, compactOpensInclusion]
          rw [Category.assoc, nerveMap_comp]
          change (nerveMap _).app (op ⦋0⦌) (squareIsoNerve.hom.app (op ⦋0⦌) p) =
            (nerveMap _).app (op ⦋0⦌) (squareIsoNerve.hom.app (op ⦋0⦌) p)
          generalize squareIsoNerve.hom.app (op ⦋0⦌) p = q
          refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
          rw [Fin.eq_zero i]
          change (compactOpensFunctor X).obj ((posetSquareFunctor (w := U ⊔ V) (u := U) (v := V)
              (t := U ⊓ V) le_sup_left le_sup_right inf_le_left inf_le_right).obj (q.obj 0)) =
            (posetSquareFunctor (w := U.1 ⊔ V.1) (u := U.1) (v := V.1) (t := U.1 ⊓ V.1)
              le_sup_left le_sup_right inf_le_left inf_le_right).obj (q.obj 0)
          cases hq0 : q.obj 0 with
          | up ab =>
            rcases ab with ⟨a, b⟩
            fin_cases a <;> fin_cases b <;> rfl
        rw [← Category.assoc, hSqEq]
        exact hPb
  · -- Converse `←`: `F` is RKE of `F | compactOpenProperty X` and `F₀ := compactOpensInclusion ≫ F`
    -- satisfies `IsCompactOpenSheaf` ⇒ `IsSheaf F`!
    rintro ⟨hRKE, hF₀⟩ U S hSCov
    have hRKE_pt : ∀ V : Opens X,
        IsLimitDiagram (posetCone (fun W : Opens X ↦ IsCompact (W : Set X)) V ≫ F) := fun V ↦
      (isLimitDiagram_inducedRightCommaCone_iff_posetCone _ F V).1
        ((isPointwiseRightKanExtension_iff.1 hRKE).2 (posetOpVertex V))
    -- Work inside `P_U := { V : Opens X // V ≤ U }`:
    let P_U := { V : Opens X // V ≤ U }
    let F_U : nerve P_Uᵒᵖ ⟶ C := nerveMap (posetBelowIncl U) ≫ F
    let A₀ : P_U → Prop := fun V ↦ V.1 ∈ S ∧ IsCompact (V.1 : Set X)
    let A₁ : P_U → Prop := fun V ↦ IsCompact (V.1 : Set X)
    let B₀ : P_U → Prop := fun V ↦ V.1 ∈ S
    -- (1) `F_U` is RKE from `A₁`:
    have hA₁All : ∀ V : P_U, IsLimitDiagram (posetCone A₁ V ≫ F_U) := fun V ↦
      (isLimitDiagram_posetCone_sub_iff U (fun W : Opens X ↦ IsCompact (W : Set X)) F V).2
        (hRKE_pt V.1)
    -- (2) `F_U | A₁` is RKE from `A₀` (by Lemma 7.3.5.1!):
    have hA₁MidA₀ : ∀ V : P_U, A₁ V → IsLimitDiagram (posetCone A₀ V ≫ F_U) := by
      intro V hVc
      apply (isLimitDiagram_posetCone_sub_iff U (fun W : Opens X ↦ W ∈ S ∧ IsCompact (W : Set X)) F V).2
      let Wfam : Set (CompactOpen X) := { T | T.1 ∈ S }
      have hWCov : (V.1 : Set X) ⊆ ⋃ w ∈ Wfam, (w.1 : Set X) := by
        intro p hp
        obtain ⟨W, hWS, hpW⟩ := Set.mem_iUnion₂.mp (hSCov.2.2 (V.2 hp))
        obtain ⟨B, ⟨hBo, hBc⟩, hpB, hBW⟩ :=
          PrespectralSpace.isTopologicalBasis.exists_subset_of_mem_open hpW W.isOpen
        exact Set.mem_iUnion₂.mpr ⟨⟨⟨B, hBo⟩, hBc⟩, hSCov.1 hBW hWS, hpB⟩
      have hLimC := isLimitDiagram_of_compactOpenCover_at (compactOpensInclusion X ≫ F) hF₀
        Wfam ⟨V.1, hVc⟩ hWCov
      -- Compare `posetCone (∃ w ∈ Wfam, · ≤ w) ⟨V.1, hVc⟩` in `CompactOpen X` with `posetCone (· ∈ S ∧ IsCompact ·) V.1` in `Opens X`:
      let eSub : nerve (posetSubBelow (fun T : CompactOpen X ↦ ∃ w ∈ Wfam, T ≤ w) ⟨V.1, hVc⟩)ᵒᵖ ≅
          nerve (posetSubBelow (fun W : Opens X ↦ W ∈ S ∧ IsCompact (W : Set X)) V.1)ᵒᵖ :=
        { hom := nerveMap
            { obj := fun t ↦ op ⟨t.unop.1.1, t.unop.2.1,
                let ⟨w, hw, htw⟩ := t.unop.2.2; ⟨hSCov.1 htw hw, t.unop.1.2⟩⟩
              map := fun f ↦ (homOfLE (leOfHom f.unop)).op }
          inv := nerveMap
            { obj := fun w ↦ op ⟨⟨w.unop.1, w.unop.2.2.2⟩, w.unop.2.1,
                ⟨⟨w.unop.1, w.unop.2.2.2⟩, w.unop.2.2.1, le_rfl⟩⟩
              map := fun f ↦ (homOfLE (leOfHom f.unop)).op }
          hom_inv_id := by
            apply nerve_poset_hom_ext; intro _
            exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
          inv_hom_id := by
            apply nerve_poset_hom_ext; intro _
            exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _) }
      have hConeEq : (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ eSub.hom) :
            simplicialJoin _ _ ⟶ simplicialJoin _ _) ≫
            posetCone (fun W : Opens X ↦ W ∈ S ∧ IsCompact (W : Set X)) V.1 =
          posetCone (fun T : CompactOpen X ↦ ∃ w ∈ Wfam, T ≤ w) ⟨V.1, hVc⟩ ≫
            compactOpensInclusion X := by
        apply nerve_join_hom_ext
        · intro y
          rw [← Category.assoc, joinInl_map, Category.id_comp, posetCone_inl, ← Category.assoc,
            posetCone_inl, SSet.const_comp]
          rfl
        · intro y
          rw [← Category.assoc, joinInr_map, Category.assoc, posetCone_inr, ← Category.assoc,
            posetCone_inr]
          rfl
      have hConeF : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ eSub.hom) ≫
            (posetCone (fun W : Opens X ↦ W ∈ S ∧ IsCompact (W : Set X)) V.1 ≫ F) =
          posetCone (fun T : CompactOpen X ↦ ∃ w ∈ Wfam, T ≤ w) ⟨V.1, hVc⟩ ≫
            (compactOpensInclusion X ≫ F) :=
        (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F) hConeEq).trans (Category.assoc _ _ _))
      exact (isLimitDiagram_restrict_iff_of_op_cofinal (isCofinal_of_isIso (O.mapIso eSub).hom) _).2
        (Eq.mpr (congrArg IsLimitDiagram hConeF) hLimC)
    -- (3) By transitivity on `A₀ ≤ A₁`, `F_U` is RKE from `A₀`:
    have hA₀All : ∀ V : P_U, IsLimitDiagram (posetCone A₀ V ≫ F_U) :=
      (isLimitDiagram_posetCone_of_middle (fun _ h ↦ h.2) F_U hA₁MidA₀).1 hA₁All
    -- (4) `F_U | B₀` is RKE from `A₀` (since `S` is downward-closed, `{ W ≤ V | W ∈ S ∧ IsCompact W } = { W ≤ V | IsCompact W }`):
    have hB₀MidA₀ : ∀ V : P_U, B₀ V → IsLimitDiagram (posetCone A₀ V ≫ F_U) := fun V _ ↦ hA₀All V
    -- (5) By transitivity on `A₀ ≤ B₀`, `F_U` is RKE from `B₀`, hence at `⟨U, le_rfl⟩`:
    have hB₀All : ∀ V : P_U, IsLimitDiagram (posetCone B₀ V ≫ F_U) :=
      (isLimitDiagram_posetCone_of_middle (fun _ h ↦ h.1) F_U hB₀MidA₀).2 hA₀All
    exact (isLimitDiagram_posetCone_sub_iff U (· ∈ S) F ⟨U, le_rfl⟩).1 (hB₀All ⟨U, le_rfl⟩)

/-- Vertex predicate of compact-open sheaves inside `(ihom (nerve (CompactOpen X)ᵒᵖ)).obj C`. -/
@[expose]
def compactOpenSheafObjects (X : Type u) [TopologicalSpace X] [QuasiSeparatedSpace X]
    (C : SSet.{u}) : ObjectProperty ((ihom (nerve (CompactOpen X)ᵒᵖ)).obj C).HomotopyCategory :=
  fun x ↦ IsCompactOpenSheaf ((functionSpaceVertexEquiv (nerve (CompactOpen X)ᵒᵖ) C).symm
    (HomotopyCategory.objEquiv x))

/-- The full simplicial subcategory of `Fun(N(U₀(X)ᵒᵖ), C)` spanned by functors satisfying
conditions (1)–(2) of HTT Theorem 7.3.5.2. -/
abbrev compactOpenSheaves (X : Type u) [TopologicalSpace X] [QuasiSeparatedSpace X]
    (C : SSet.{u}) : ((ihom (nerve (CompactOpen X)ᵒᵖ)).obj C).Subcomplex :=
  fullSubcategory ((ihom (nerve (CompactOpen X)ᵒᵖ)).obj C) (compactOpenSheafObjects X C)

@[simp]
theorem mem_compactOpenSheaves_vertex {X : Type u} [TopologicalSpace X] [QuasiSeparatedSpace X]
    {C : SSet.{u}} (F₀ : nerve (CompactOpen X)ᵒᵖ ⟶ C) :
    functionSpaceVertexEquiv (nerve (CompactOpen X)ᵒᵖ) C F₀ ∈
        (compactOpenSheaves X C).obj (op ⦋0⦌) ↔
      IsCompactOpenSheaf F₀ := by
  rw [mem_fullSubcategory_obj_zero]
  change IsCompactOpenSheaf
    ((functionSpaceVertexEquiv _ C).symm (functionSpaceVertexEquiv _ C F₀)) ↔ _
  rw [Equiv.symm_apply_apply]

/-- The restriction map `Shv(X; C) ⟶ compactOpenSheaves X C` of **HTT Theorem 7.3.5.2**. -/
def coherentSheafRestriction (X : Type u) [TopologicalSpace X] [QuasiSeparatedSpace X]
    [PrespectralSpace X] (C : SSet.{u}) [C.Quasicategory] :
    (sheavesOfSpace X C : SSet.{u}) ⟶ (compactOpenSheaves X C : SSet.{u}) :=
  Subcomplex.lift ((sheavesOfSpace X C).ι ≫ (pre (compactOpensInclusion X)).app C) (by
    apply range_le_fullSubcategory_of_vertices
    intro x
    let F := (functionSpaceVertexEquiv (nerve (Opens X)ᵒᵖ) C).symm x.val
    have hx : functionSpaceVertexEquiv (nerve (Opens X)ᵒᵖ) C F = x.val := Equiv.apply_symm_apply _ _
    have hF : IsSheaf F :=
      (mem_sheavesOfSpace_vertex F).1 (hx ▸ x.property)
    change IsCompactOpenSheaf ((functionSpaceVertexEquiv _ C).symm
      (((pre (compactOpensInclusion X)).app C).app (op ⦋0⦌) x.val))
    rw [← hx, functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
    exact ((isSheaf_iff_rightKanExtension_and_isCompactOpenSheaf F).1 hF).2)

@[reassoc (attr := simp)]
theorem coherentSheafRestriction_ι (X : Type u) [TopologicalSpace X] [QuasiSeparatedSpace X]
    [PrespectralSpace X] (C : SSet.{u}) [C.Quasicategory] :
    coherentSheafRestriction X C ≫ (compactOpenSheaves X C).ι =
      (sheavesOfSpace X C).ι ≫ (pre (compactOpensInclusion X)).app C :=
  Subcomplex.lift_ι _ _

private theorem sset_naturality_apply {X Y : SSet.{u}} (g : X ⟶ Y) {d : SimplexCategory}
    (v : ⦋0⦌ ⟶ d) (x : X.obj (op d)) :
    Y.map v.op (g.app (op d) x) = g.app (op ⦋0⦌) (X.map v.op x) :=
  (ConcreteCategory.congr_hom (g.naturality v.op) x).symm

private theorem pre_map_apply {A B C : SSet.{u}} (f : A ⟶ B) {d : SimplexCategory}
    (v : ⦋0⦌ ⟶ d) (x : ((ihom B).obj C).obj (op d)) :
    ((ihom A).obj C).map v.op (((pre f).app C).app (op d) x) =
      functionSpaceVertexEquiv A C
        (f ≫ (functionSpaceVertexEquiv B C).symm (((ihom B).obj C).map v.op x)) := by
  rw [sset_naturality_apply ((pre f).app C) v x]
  have hF : functionSpaceVertexEquiv B C
      ((functionSpaceVertexEquiv B C).symm (((ihom B).obj C).map v.op x)) =
      ((ihom B).obj C).map v.op x := Equiv.apply_symm_apply _ _
  rw [← hF]
  exact functionSpaceVertexEquiv_pre f _

/-- **HTT Theorem 7.3.5.2 (trivial Kan fibration).** Let `X` be a coherent (more generally locally
coherent: `[QuasiSeparatedSpace X] [PrespectralSpace X]`) topological space and let `C` be a
quasicategory admitting limits of diagrams indexed by the outgoing compact-open comma shapes
`rightCommaLink (compactOpenProperty X) y` (in particular, any quasicategory admitting small limits
when `Opens X` is small, such as `spaces.{u}` for a lifted small coherent space `ULift.{u + 1} X₀`).
Then the restriction map `coherentSheafRestriction X C : sheavesOfSpace X C ⟶ compactOpenSheaves X C`
is a trivial Kan fibration. -/
theorem trivialKanFibrations_coherentSheafRestriction (X : Type u) [TopologicalSpace X]
    [QuasiSeparatedSpace X] [PrespectralSpace X] (C : SSet.{u}) [C.Quasicategory]
    (hLim : ∀ (y : (nerve (Opens X)ᵒᵖ) _⦋0⦌)
      (d : rightCommaLink (compactOpenProperty X) y ⟶ C),
      ∃ c : (simplicialOvercategory d) _⦋0⦌, IsInfinityLimit d c) :
    trivialKanFibrations (coherentSheafRestriction X C) := by
  let B := nerve (Opens X)ᵒᵖ
  let P := compactOpenProperty X
  let eF := compactOpensFullIso X
  -- Under `hLim`, every `F₀ : fullSubcategory B P ⟶ C` admits all outgoing comma limits:
  have hCommaTop : commaLimitDiagrams B P C = ⊤ := by
    apply top_unique
    intro d x _
    apply (mem_fullSubcategory_obj (commaLimitObjects B P C) x).2
    intro v
    let F₀ := (functionSpaceVertexEquiv (fullSubcategory B P : SSet.{u}) C).symm
      (((ihom (fullSubcategory B P : SSet.{u})).obj C).map v.op x)
    intro y
    let diag : rightCommaLink P y ⟶ C :=
      coLinkProjection (fullSubcategory B P).ι (SSet.yonedaEquiv.symm y) ≫ F₀
    obtain ⟨c, hc⟩ := hLim y diag
    let q := (simplicialOvercategoryVertexEquiv diag c).val
    refine ⟨q, (simplicialOvercategoryVertexEquiv diag c).property, terminal.hom_ext _ _, ?_⟩
    exact (isRelativeLimitDiagram_terminal_iff q).2 ((isInfinityLimit_iff_isLimitDiagram diag c).1 hc)
  -- Identify `r := pointwiseRightRestriction B P C` with restriction to `(ihom (nerve (CompactOpen X)ᵒᵖ)).obj C`:
  let ePre : (ihom (fullSubcategory B P : SSet.{u})).obj C ≅
      (ihom (nerve (CompactOpen X)ᵒᵖ)).obj C :=
    { hom := (pre eF.hom).app C
      inv := (pre eF.inv).app C
      hom_inv_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id]; rfl
      inv_hom_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id]; rfl }
  let eCod : (commaLimitDiagrams B P C : SSet.{u}) ≅ (ihom (nerve (CompactOpen X)ᵒᵖ)).obj C :=
    Subcomplex.eqToIso hCommaTop ≪≫ Subcomplex.topIso _ ≪≫ ePre
  let r' : (pointwiseRightExtensions B P C : SSet.{u}) ⟶ (ihom (nerve (CompactOpen X)ᵒᵖ)).obj C :=
    pointwiseRightRestriction B P C ≫ eCod.hom
  have hr'_eq : r' = (pointwiseRightExtensions B P C).ι ≫ (pre (compactOpensInclusion X)).app C := by
    have h1 : pointwiseRightRestriction B P C ≫
        (Subcomplex.eqToIso hCommaTop).hom ≫ (Subcomplex.topIso _).hom =
        (pointwiseRightExtensions B P C).ι ≫ (pre (fullSubcategory B P).ι).app C := by
      rw [← Category.assoc]
      change pointwiseRightRestriction B P C ≫ (commaLimitDiagrams B P C).ι = _
      exact pointwiseRightRestriction_ι B P C
    have h2 : (pre (fullSubcategory B P).ι).app C ≫ ePre.hom =
        (pre (compactOpensInclusion X)).app C := by
      change (pre (fullSubcategory B P).ι).app C ≫ (pre eF.hom).app C = _
      rw [← NatTrans.comp_app, ← pre_map, compactOpensFullIso_hom_ι]
    dsimp only [r', eCod, Iso.trans_hom]
    rw [← Category.assoc, ← Category.assoc, Category.assoc (pointwiseRightRestriction B P C),
      h1, Category.assoc, h2]
  have hr'_triv : trivialKanFibrations r' :=
    trivialKanFibrations.comp_mem _ _ (trivialKanFibrations_pointwiseRightRestriction B P C)
      (MorphismProperty.of_isIso _ _)
  let r₀ : (pointwiseRightExtensions B P C : SSet.{u}) ⟶ (ihom (nerve (CompactOpen X)ᵒᵖ)).obj C :=
    (pointwiseRightExtensions B P C).ι ≫ (pre (compactOpensInclusion X)).app C
  have hr₀_triv : trivialKanFibrations r₀ := by rwa [hr'_eq] at hr'_triv
  -- The preimage of `compactOpenSheaves X C` along `r₀` is isomorphic to `sheavesOfSpace X C`!
  let preShv := (compactOpenSheaves X C).preimage r₀
  have hPb : IsPullback ((compactOpenSheaves X C).fromPreimage r₀) preShv.ι
      (compactOpenSheaves X C).ι r₀ :=
    (compactOpenSheaves X C).isPullback_fromPreimage r₀
  have hFromPreTriv : trivialKanFibrations ((compactOpenSheaves X C).fromPreimage r₀) :=
    trivialKanFibrations.of_isPullback hPb.flip hr₀_triv
  -- Identify `preShv` with `sheavesOfSpace X C`:
  have hShvSub : sheavesOfSpace X C ≤ pointwiseRightExtensions B P C := by
    intro d x hx
    rw [mem_fullSubcategory_obj] at hx ⊢
    intro v
    let F := (functionSpaceVertexEquiv B C).symm (((ihom B).obj C).map v.op x)
    exact ((isSheaf_iff_rightKanExtension_and_isCompactOpenSheaf F).1 (hx v)).1
  let toExt : (sheavesOfSpace X C : SSet.{u}) ⟶ (pointwiseRightExtensions B P C : SSet.{u}) :=
    Subcomplex.homOfLE hShvSub
  have hPreEq : Subcomplex.range toExt = preShv := by
    ext d x
    cases d with | op d =>
    constructor
    · rintro ⟨⟨y, hy⟩, rfl⟩
      change ((pre (compactOpensInclusion X)).app C).app (op d) y ∈ (compactOpenSheaves X C).obj (op d)
      rw [mem_fullSubcategory_obj]
      intro v
      have hv := (mem_fullSubcategory_obj (sheafObjects X C) y).1 hy v
      change IsCompactOpenSheaf ((functionSpaceVertexEquiv _ C).symm
        (((ihom _).obj C).map v.op (((pre (compactOpensInclusion X)).app C).app (op d) y)))
      rw [pre_map_apply (compactOpensInclusion X) v y, Equiv.symm_apply_apply]
      exact ((isSheaf_iff_rightKanExtension_and_isCompactOpenSheaf _).1 hv).2
    · intro hx
      refine ⟨⟨x.1, ?_⟩, rfl⟩
      rw [mem_fullSubcategory_obj]
      intro v
      have hRKEv : IsPointwiseRightKanExtension P
          ((fullSubcategory B P).ι ≫ (functionSpaceVertexEquiv B C).symm
            (((ihom B).obj C).map v.op x.1))
          ((functionSpaceVertexEquiv B C).symm (((ihom B).obj C).map v.op x.1)) :=
        (mem_fullSubcategory_obj (pointwiseRightExtensionObjects B P C) x.1).1 x.2 v
      have hShv0 : IsCompactOpenSheaf
          (compactOpensInclusion X ≫ (functionSpaceVertexEquiv B C).symm
            (((ihom B).obj C).map v.op x.1)) := by
        have hmem := (mem_fullSubcategory_obj (compactOpenSheafObjects X C) (r₀.app (op d) x)).1 hx v
        change IsCompactOpenSheaf ((functionSpaceVertexEquiv _ C).symm
          (((ihom _).obj C).map v.op (((pre (compactOpensInclusion X)).app C).app (op d) x.1))) at hmem
        rw [pre_map_apply (compactOpensInclusion X) v x.1, Equiv.symm_apply_apply] at hmem
        exact hmem
      exact (isSheaf_iff_rightKanExtension_and_isCompactOpenSheaf _).2 ⟨hRKEv, hShv0⟩
  let eShv : (sheavesOfSpace X C : SSet.{u}) ≅ (preShv : SSet.{u}) :=
    asIso (Subcomplex.toRange toExt) ≪≫ Subcomplex.eqToIso hPreEq
  have hFactor : coherentSheafRestriction X C =
      eShv.hom ≫ (compactOpenSheaves X C).fromPreimage r₀ := by
    apply (cancel_mono (compactOpenSheaves X C).ι).1
    rw [coherentSheafRestriction_ι, Category.assoc, Subcomplex.fromPreimage_ι]
    have h1 : eShv.hom ≫ preShv.ι = toExt := by
      dsimp only [eShv, Iso.trans_hom, asIso_hom]
      rw [Category.assoc]
      change Subcomplex.toRange toExt ≫ (Subcomplex.range toExt).ι = toExt
      exact Subcomplex.toRange_ι toExt
    rw [← Category.assoc, h1]
    rfl
  rw [hFactor]
  exact trivialKanFibrations.comp_mem _ _ (MorphismProperty.of_isIso _ _) hFromPreTriv

/-- **HTT Theorem 7.3.5.2 (categorical equivalence).** Under the same hypotheses as
`trivialKanFibrations_coherentSheafRestriction`, the restriction map
`coherentSheafRestriction X C : sheavesOfSpace X C ⟶ compactOpenSheaves X C` is a categorical
equivalence of quasicategories (so `Shv(X; C) ⟶ Fun(N(U₀(X)ᵒᵖ), C)` is fully faithful with
essential image `compactOpenSheaves X C`). -/
theorem categoricalEquivalences_coherentSheafRestriction (X : Type u) [TopologicalSpace X]
    [QuasiSeparatedSpace X] [PrespectralSpace X] (C : SSet.{u}) [C.Quasicategory]
    (hLim : ∀ (y : (nerve (Opens X)ᵒᵖ) _⦋0⦌)
      (d : rightCommaLink (compactOpenProperty X) y ⟶ C),
      ∃ c : (simplicialOvercategory d) _⦋0⦌, IsInfinityLimit d c) :
    SSet.categoricalEquivalences (coherentSheafRestriction X C) := by
  have hTriv := trivialKanFibrations_coherentSheafRestriction X C hLim
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hTriv
  exact SSet.categoricalEquivalence_of_rlp_monomorphisms hTriv

private theorem isCompactOpenSheaf_iff_of_areHomotopic {X : Type u} [TopologicalSpace X]
    [QuasiSeparatedSpace X] {C : SSet.{u}} [C.Quasicategory]
    {F₀ F₀' : nerve (CompactOpen X)ᵒᵖ ⟶ C} (h : AreHomotopic F₀ F₀') :
    IsCompactOpenSheaf F₀ ↔ IsCompactOpenSheaf F₀' := by
  have hEmpty : IsEmpty (posetSubBelow (fun _ : CompactOpen X ↦ False) (⊥ : CompactOpen X)) :=
    ⟨fun ⟨_, _, hf⟩ ↦ hf⟩
  constructor <;> intro hS
  · refine ⟨?_, fun U V ↦ ?_⟩
    · exact (isFinal_iff_isLimitDiagram_posetCone_empty (fun _ : CompactOpen X ↦ False) F₀' ⊥).2
        ((isLimitDiagram_iff_of_areHomotopic (h.comp_left _)).1
          ((isFinal_iff_isLimitDiagram_posetCone_empty (fun _ : CompactOpen X ↦ False) F₀ ⊥).1
            hS.isFinal_empty))
    · have hPb := hS.isPullback_union U V
      rw [IsPullbackSquare] at hPb ⊢
      have hH : AreHomotopic
          (horn22LeftConeIsoSquare.hom ≫ posetSquare (w := U ⊔ V) (u := U) (v := V) (t := U ⊓ V)
            le_sup_left le_sup_right inf_le_left inf_le_right ≫ F₀)
          (horn22LeftConeIsoSquare.hom ≫ posetSquare (w := U ⊔ V) (u := U) (v := V) (t := U ⊓ V)
            le_sup_left le_sup_right inf_le_left inf_le_right ≫ F₀') := by
        simpa only [Category.assoc] using h.comp_left
          (horn22LeftConeIsoSquare.hom ≫ posetSquare (w := U ⊔ V) (u := U) (v := V) (t := U ⊓ V)
            le_sup_left le_sup_right inf_le_left inf_le_right)
      exact (isLimitDiagram_iff_of_areHomotopic hH).1 hPb
  · refine ⟨?_, fun U V ↦ ?_⟩
    · exact (isFinal_iff_isLimitDiagram_posetCone_empty (fun _ : CompactOpen X ↦ False) F₀ ⊥).2
        ((isLimitDiagram_iff_of_areHomotopic (h.comp_left _)).2
          ((isFinal_iff_isLimitDiagram_posetCone_empty (fun _ : CompactOpen X ↦ False) F₀' ⊥).1
            hS.isFinal_empty))
    · have hPb := hS.isPullback_union U V
      rw [IsPullbackSquare] at hPb ⊢
      have hH : AreHomotopic
          (horn22LeftConeIsoSquare.hom ≫ posetSquare (w := U ⊔ V) (u := U) (v := V) (t := U ⊓ V)
            le_sup_left le_sup_right inf_le_left inf_le_right ≫ F₀)
          (horn22LeftConeIsoSquare.hom ≫ posetSquare (w := U ⊔ V) (u := U) (v := V) (t := U ⊓ V)
            le_sup_left le_sup_right inf_le_left inf_le_right ≫ F₀') := by
        simpa only [Category.assoc] using h.comp_left
          (horn22LeftConeIsoSquare.hom ≫ posetSquare (w := U ⊔ V) (u := U) (v := V) (t := U ⊓ V)
            le_sup_left le_sup_right inf_le_left inf_le_right)
      exact (isLimitDiagram_iff_of_areHomotopic hH).2 hPb

/-- Surjectivity on vertices of `coherentSheafRestriction X C` (every compact-open sheaf extends
strictly to a sheaf on `X`). -/
theorem surjective_coherentSheafRestriction_vertices (X : Type u) [TopologicalSpace X]
    [QuasiSeparatedSpace X] [PrespectralSpace X] (C : SSet.{u}) [C.Quasicategory]
    (hLim : ∀ (y : (nerve (Opens X)ᵒᵖ) _⦋0⦌)
      (d : rightCommaLink (compactOpenProperty X) y ⟶ C),
      ∃ c : (simplicialOvercategory d) _⦋0⦌, IsInfinityLimit d c) :
    Function.Surjective ((coherentSheafRestriction X C).app (op ⦋0⦌)) := by
  intro y
  have hTriv := trivialKanFibrations_coherentSheafRestriction X C hLim
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hTriv
  let bot0 : (Δ[0] : SSet.{u}).Subcomplex := ⊥
  have hMono : monomorphisms SSet bot0.ι := inferInstanceAs (Mono bot0.ι)
  have : HasLiftingProperty bot0.ι (coherentSheafRestriction X C) := hTriv _ hMono
  let fromBot : (bot0 : SSet.{u}) ⟶ (sheavesOfSpace X C : SSet.{u}) :=
    { app := fun _ ↦ TypeCat.ofHom fun x ↦ x.2.elim
      naturality := fun _ _ _ ↦ by
        apply ConcreteCategory.hom_ext; intro x; exact x.2.elim }
  have hSq : CommSq fromBot bot0.ι (coherentSheafRestriction X C) (SSet.yonedaEquiv.symm y) :=
    ⟨by ext n x; exact x.2.elim⟩
  let l : (Δ[0] : SSet.{u}) ⟶ (sheavesOfSpace X C : SSet.{u}) := hSq.lift
  refine ⟨SSet.yonedaEquiv l, ?_⟩
  rw [← SSet.yonedaEquiv_comp, CommSq.fac_right, Equiv.apply_symm_apply]

/-- **HTT Theorem 7.3.5.2 (full faithfulness).** The restriction map
`Shv(X; C) ⟶ Fun(N(U₀(X)ᵒᵖ), C)` is fully faithful in the quasicategory sense
(`SimplicialMap.IsFullyFaithful`). -/
theorem isFullyFaithful_coherentSheafRestriction_comp_ι (X : Type u) [TopologicalSpace X]
    [QuasiSeparatedSpace X] [PrespectralSpace X] (C : SSet.{u}) [C.Quasicategory]
    (hLim : ∀ (y : (nerve (Opens X)ᵒᵖ) _⦋0⦌)
      (d : rightCommaLink (compactOpenProperty X) y ⟶ C),
      ∃ c : (simplicialOvercategory d) _⦋0⦌, IsInfinityLimit d c) :
    SimplicialMap.IsFullyFaithful
      ((sheavesOfSpace X C).ι ≫ (pre (compactOpensInclusion X)).app C) := by
  let f : (sheavesOfSpace X C : SSet.{u}) ⟶ (ihom (nerve (CompactOpen X)ᵒᵖ)).obj C :=
    (sheavesOfSpace X C).ι ≫ (pre (compactOpensInclusion X)).app C
  have hSubEq : fullVertexImage f = compactOpenSheaves X C := by
    ext d x
    rw [mem_fullSubcategory_obj, mem_fullSubcategory_obj]
    refine forall_congr' fun v ↦ ?_
    change ((ihom (nerve (CompactOpen X)ᵒᵖ)).obj C).map v.op x ∈ Set.range (f.app (op ⦋0⦌)) ↔
      compactOpenSheafObjects X C (HomotopyCategory.mk (((ihom _).obj C).map v.op x))
    rw [← mem_fullSubcategory_obj_zero (compactOpenSheafObjects X C)]
    constructor
    · rintro ⟨a, ha⟩
      rw [← ha]
      have hfac := ConcreteCategory.congr_hom
        (congr_app (coherentSheafRestriction_ι X C) (op ⦋0⦌)) a
      change ((coherentSheafRestriction X C).app (op ⦋0⦌) a).1 = f.app (op ⦋0⦌) a at hfac
      rw [← hfac]
      exact ((coherentSheafRestriction X C).app (op ⦋0⦌) a).2
    · intro hx
      obtain ⟨a, ha⟩ := surjective_coherentSheafRestriction_vertices X C hLim ⟨_, hx⟩
      refine ⟨a, ?_⟩
      have hfac := ConcreteCategory.congr_hom
        (congr_app (coherentSheafRestriction_ι X C) (op ⦋0⦌)) a
      change ((coherentSheafRestriction X C).app (op ⦋0⦌) a).1 = f.app (op ⦋0⦌) a at hfac
      rw [← hfac, ha]
  have hFactor : toFullVertexImage f ≫ (Subcomplex.eqToIso hSubEq).hom =
      coherentSheafRestriction X C := by
    apply (cancel_mono (compactOpenSheaves X C).ι).1
    rw [coherentSheafRestriction_ι, Category.assoc]
    change toFullVertexImage f ≫ (fullVertexImage f).ι = f
    exact toFullVertexImage_ι f
  have hCat : SSet.categoricalEquivalences (toFullVertexImage f) := by
    have hCE := categoricalEquivalences_coherentSheafRestriction X C hLim
    rw [← hFactor] at hCE
    exact (SSet.categoricalEquivalences.cancel_right_of_respectsIso _ _).1 hCE
  have : ((ihom (nerve (Opens X)ᵒᵖ)).obj C).Quasicategory := inferInstance
  have : ((ihom (nerve (CompactOpen X)ᵒᵖ)).obj C).Quasicategory := inferInstance
  exact (isCategoricalEquivalence_toFullVertexImage_iff f).1
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2 hCat)

/-- **HTT Theorem 7.3.5.2 (essential image).** The essential image of the restriction functor
`Shv(X; C) ⟶ Fun(N(U₀(X)ᵒᵖ), C)` consists precisely of those functors `F₀ : N(U₀(X)ᵒᵖ) ⟶ C`
satisfying `IsCompactOpenSheaf F₀` (conditions (1)–(2)). -/
theorem mem_essImage_coherentSheafRestriction_iff (X : Type u) [TopologicalSpace X]
    [QuasiSeparatedSpace X] [PrespectralSpace X] (C : SSet.{u}) [C.Quasicategory]
    (hLim : ∀ (y : (nerve (Opens X)ᵒᵖ) _⦋0⦌)
      (d : rightCommaLink (compactOpenProperty X) y ⟶ C),
      ∃ c : (simplicialOvercategory d) _⦋0⦌, IsInfinityLimit d c)
    (F₀ : nerve (CompactOpen X)ᵒᵖ ⟶ C) :
    (SSet.mapHomotopyCategory
        ((sheavesOfSpace X C).ι ≫ (pre (compactOpensInclusion X)).app C)).essImage
        (HomotopyCategory.mk (functionSpaceVertexEquiv (nerve (CompactOpen X)ᵒᵖ) C F₀)) ↔
      IsCompactOpenSheaf F₀ := by
  let f : (sheavesOfSpace X C : SSet.{u}) ⟶ (ihom (nerve (CompactOpen X)ᵒᵖ)).obj C :=
    (sheavesOfSpace X C).ι ≫ (pre (compactOpensInclusion X)).app C
  constructor
  · rintro ⟨G, ⟨e⟩⟩
    let vG : (sheavesOfSpace X C : SSet.{u}) _⦋0⦌ := HomotopyCategory.objEquiv G
    let F : nerve (Opens X)ᵒᵖ ⟶ C := (functionSpaceVertexEquiv (nerve (Opens X)ᵒᵖ) C).symm vG.1
    have hF : IsSheaf F := (mem_sheavesOfSpace_vertex F).1
      (by rw [Equiv.apply_symm_apply]; exact vG.2)
    have hF₀' : IsCompactOpenSheaf (compactOpensInclusion X ≫ F) :=
      ((isSheaf_iff_rightKanExtension_and_isCompactOpenSheaf F).1 hF).2
    have hObjEq : (SSet.mapHomotopyCategory f).obj G =
        HomotopyCategory.mk
          (functionSpaceVertexEquiv (nerve (CompactOpen X)ᵒᵖ) C (compactOpensInclusion X ≫ F)) := by
      have h1 : f.app (op ⦋0⦌) vG =
          functionSpaceVertexEquiv (nerve (CompactOpen X)ᵒᵖ) C (compactOpensInclusion X ≫ F) := by
        change ((pre (compactOpensInclusion X)).app C).app (op ⦋0⦌) vG.1 = _
        have hv : functionSpaceVertexEquiv (nerve (Opens X)ᵒᵖ) C F = vG.1 :=
          Equiv.apply_symm_apply _ _
        rw [← hv, functionSpaceVertexEquiv_pre]
      rw [← h1]
      rfl
    have hIso : (HomotopyCategory.mk
        (functionSpaceVertexEquiv (nerve (CompactOpen X)ᵒᵖ) C (compactOpensInclusion X ≫ F)) ≅
        HomotopyCategory.mk
          (functionSpaceVertexEquiv (nerve (CompactOpen X)ᵒᵖ) C F₀)) :=
      eqToIso hObjEq.symm ≪≫ e
    have hHom : AreHomotopic (compactOpensInclusion X ≫ F) F₀ :=
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 (Quotient.sound ⟨hIso⟩)
    exact (isCompactOpenSheaf_iff_of_areHomotopic hHom).1 hF₀'
  · intro hF₀
    let y : (compactOpenSheaves X C : SSet.{u}) _⦋0⦌ :=
      ⟨functionSpaceVertexEquiv (nerve (CompactOpen X)ᵒᵖ) C F₀,
        (mem_compactOpenSheaves_vertex F₀).2 hF₀⟩
    obtain ⟨x, hx⟩ := surjective_coherentSheafRestriction_vertices X C hLim y
    refine ⟨HomotopyCategory.mk x, ⟨eqToIso ?_⟩⟩
    have hfac := ConcreteCategory.congr_hom
      (congr_app (coherentSheafRestriction_ι X C) (op ⦋0⦌)) x
    change ((coherentSheafRestriction X C).app (op ⦋0⦌) x).1 = f.app (op ⦋0⦌) x at hfac
    have hEq : f.app (op ⦋0⦌) x = functionSpaceVertexEquiv (nerve (CompactOpen X)ᵒᵖ) C F₀ := by
      rw [← hfac, hx]
    exact congrArg HomotopyCategory.mk hEq

end

end HigherToposTheory
