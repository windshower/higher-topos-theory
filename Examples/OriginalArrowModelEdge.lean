module

import HigherToposTheory.Chapter6.SpacesDescent.OriginalArrowModelEdge
import HigherToposTheory.Chapter6.SpacesDescent.OriginalArrowModelApex
import HigherToposTheory.Chapter1.KanModelStructure
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter1.WeakContractibility

/-!
A model Cartesian edge whose square has a nontrivial contractible corner.
The canonical map from the walking isomorphism to a point is a Kan weak
equivalence. The two distinct vertices witness that the square fails the
ordinary pullback test.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed SSet HomotopicalAlgebra
open HigherToposTheory
open LeanFormalizations.Quasicategories (arrowEndpoint kanComplex_standardPoint initialVertexHornIso initialVertexHornIso_hom_ι)
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory
local instance : (SSet.coherentIso.{0}).KanComplex := coherentIso_kanComplex
set_option backward.isDefEq.respectTransparency false

private abbrev X := SSet.coherentIso.{0}
private abbrev Y := (Δ[0] : SSet.{0})
local instance : Y.KanComplex := kanComplex_standardPoint
private abbrev p : X ⟶ Y := stdSimplex.isTerminalObj₀.from X
local instance : (Arrow.mk p).left.KanComplex := coherentIso_kanComplex
local instance : (Arrow.mk p).right.KanComplex := inferInstanceAs Y.KanComplex
local instance : (Arrow.mk (𝟙 Y)).left.KanComplex := inferInstanceAs Y.KanComplex
local instance : (Arrow.mk (𝟙 Y)).right.KanComplex := inferInstanceAs Y.KanComplex

private abbrev f : Arrow.mk p ⟶ Arrow.mk (𝟙 Y) :=
  Arrow.homMk p (𝟙 Y) rfl

private abbrev chart : (Δ[1] : SSet.{1}) ⟶ (ihom (Δ[1] : SSet.{1})).obj spaces.{0} :=
  horizontalArrowDiagram (strictKanSquareNerve f.left p (𝟙 Y) f.right (Arrow.w f))

private theorem f_modelCartesian : IsKanHomotopyCartesian f := by
  have w : (𝟙 Y) ≫ (𝟙 Y) = 𝟙 Y := Category.id_comp _
  let : WeakEquivalence p := (weakEquivalence_iff p).2 coherentIso_isWeaklyContractible
  let : WeakEquivalence (𝟙 Y) := (weakEquivalence_iff _).2 ((weakEquivalences _).id_mem _)
  have hg : arrowGap f (𝟙 Y) w ≫ pullback.fst (𝟙 Y) (𝟙 Y) = p := by
    exact (arrowGap_fst f (𝟙 Y) w).trans (Category.comp_id p)
  exact (isKanHomotopyCartesian_iff_gap f (𝟙 Y) w).2 (weakEquivalence_of_postcomp_of_fac hg)

example : HigherToposTheory.IsCartesianEdge (arrowEndpoint spaces.{0} 1) chart ∧
    ¬ IsPullback f.left p (𝟙 Y) f.right := by
  have he : AreHomotopic ((β_ (Δ[1] : SSet.{1}) Δ[1]).hom ≫ uncurry chart)
      (strictKanSquareNerve f.left p (𝟙 Y) f.right (Arrow.w f)) := by
    rw [show chart = horizontalArrowDiagram _ from rfl, uncurry_horizontalArrowDiagram]
    exact AreHomotopic.refl _
  have hEdge := originalArrowCartesian_iff_isKanHomotopyCartesian f chart he
  refine ⟨hEdge.2 f_modelCartesian, fun h ↦ ?_⟩
  let : IsIso f.right := inferInstanceAs (IsIso (𝟙 Y))
  have : IsIso f.left := h.isIso_fst_of_isIso
  let : Mono p := inferInstanceAs (Mono f.left)
  have e : (SSet.const SSet.coherentIso.x₀ : Y ⟶ X) = SSet.const SSet.coherentIso.x₁ :=
    (cancel_mono p).1 (stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact coherentIso_x₀_ne_x₁
    ((SSet.yonedaEquiv_const SSet.coherentIso.x₀).symm.trans
      ((congrArg (SSet.yonedaEquiv (X := X) (n := ⦋0⦌)) e).trans
        (SSet.yonedaEquiv_const SSet.coherentIso.x₁)))

private abbrev q : Y ⟶ X := SSet.const SSet.coherentIso.x₀
local instance : (Arrow.mk q).left.KanComplex := inferInstanceAs Y.KanComplex
local instance : (Arrow.mk q).right.KanComplex := coherentIso_kanComplex

private theorem q_not_fibration : ¬ Fibration q := by
  intro hq
  let : Fibration q := hq
  let δ₀ : Y ⟶ (Δ[1] : SSet.{0}) := stdSimplex.δ (1 : Fin 2)
  let δ₁ : Y ⟶ (Δ[1] : SSet.{0}) := stdSimplex.δ (0 : Fin 2)
  let e : (Δ[1] : SSet.{0}) ⟶ X := SSet.yonedaEquiv.symm SSet.coherentIso.hom.edge
  have h₀ : δ₀ ≫ e = q := by
    change stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm SSet.coherentIso.hom.edge = _
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, SSet.coherentIso.hom.src_eq]
    exact SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm
  have h₁ : δ₁ ≫ e = SSet.const SSet.coherentIso.x₁ := by
    change stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm SSet.coherentIso.hom.edge = _
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, SSet.coherentIso.hom.tgt_eq]
    exact SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm
  let i := initialVertexHornIso.{0}
  have sq : CommSq i.inv (SSet.horn 1 0).ι q e := by
    constructor
    apply (cancel_epi i.hom).1
    rw [Iso.hom_inv_id_assoc, ← Category.assoc, initialVertexHornIso_hom_ι]
    exact h₀.symm
  have hl : HasLiftingProperty (SSet.horn 1 0).ι q :=
    (SSet.anodyneExtensions.horn_ι (0 : Fin 2)) q (mem_fibrations q)
  obtain ⟨l⟩ := (hl.sq_hasLift sq).exists_lift
  have h : q = SSet.const SSet.coherentIso.x₁ := calc
    q = (δ₁ ≫ l.l) ≫ q := by
      rw [stdSimplex.isTerminalObj₀.hom_ext (δ₁ ≫ l.l) (𝟙 Y), Category.id_comp]
    _ = δ₁ ≫ e := by rw [Category.assoc, l.fac_right]
    _ = _ := h₁
  exact coherentIso_x₀_ne_x₁ ((SSet.yonedaEquiv_const _).symm.trans
    ((congrArg (SSet.yonedaEquiv (X := X) (n := ⦋0⦌)) h).trans (SSet.yonedaEquiv_const _)))

private abbrev g : Arrow.mk (𝟙 Y) ⟶ Arrow.mk q :=
  Arrow.homMk (𝟙 Y) q (Category.id_comp q |>.trans (Category.id_comp q).symm)

private abbrev chartNonfibrational : (Δ[1] : SSet.{1}) ⟶ (ihom (Δ[1] : SSet.{1})).obj spaces.{0} :=
  horizontalArrowDiagram (strictKanSquareNerve (f ≫ g).left p q (f ≫ g).right (Arrow.w (f ≫ g)))

/-- The reverse edge test also applies to a model square whose target
structure map fails the Kan lifting property. -/
example : HigherToposTheory.IsCartesianEdge (arrowEndpoint spaces.{0} 1) chartNonfibrational ∧
    ¬ Fibration q := by
  let : WeakEquivalence p := (weakEquivalence_iff p).2 coherentIso_isWeaklyContractible
  let : WeakEquivalence (𝟙 Y) := (weakEquivalence_iff _).2 ((weakEquivalences _).id_mem _)
  let : WeakEquivalence q := weakEquivalence_of_postcomp_of_fac
    (stdSimplex.isTerminalObj₀.hom_ext (q ≫ p) (𝟙 Y))
  let : WeakEquivalence g.left := inferInstanceAs (WeakEquivalence (𝟙 Y))
  let : WeakEquivalence g.right := inferInstanceAs (WeakEquivalence q)
  have hm := (isKanHomotopyCartesian_iff_postcomp_weakEquivalence KanModelStructure.rightProper f g).1
    f_modelCartesian
  have he : AreHomotopic ((β_ (Δ[1] : SSet.{1}) Δ[1]).hom ≫ uncurry chartNonfibrational)
      (strictKanSquareNerve (f ≫ g).left p q (f ≫ g).right (Arrow.w (f ≫ g))) := by
    rw [show chartNonfibrational = horizontalArrowDiagram _ from rfl, uncurry_horizontalArrowDiagram]
    exact AreHomotopic.refl _
  exact ⟨(originalArrowCartesian_iff_isKanHomotopyCartesian (f ≫ g) chartNonfibrational he).2 hm, q_not_fibration⟩
