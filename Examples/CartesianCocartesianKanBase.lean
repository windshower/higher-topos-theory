module

import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter2.Bifibrations
import HigherToposTheory.Chapter2.MinimalInnerFibrations
import HigherToposTheory.Chapter3.CartesianModelOppositeKanBase
import HigherToposTheory.Chapter4.CategoricalEquivalenceApplications
import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty

open CategoryTheory CartesianMonoidalCategory HomotopicalAlgebra MonoidalCategory
  MorphismProperty Opposite SSet
open HigherToposTheory HigherToposTheory.MarkedSSet
open scoped Simplicial SSet.modelCategoryQuillen

namespace CartesianCocartesianKanBaseExamples

noncomputable section

private abbrev I : SSet.{0} := Δ[1]
private abbrev J : SSet.{0} := coherentIso

local instance : I.Quasicategory := quasicategory_stdSimplex 1
local instance : J.KanComplex :=
  (isFibrant_iff _).2 ((SSet.modelCategoryQuillen.fibration_iff _).2
    (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ coherentIso.rlp_terminal_from))

private def projection : I ⊗ J ⟶ J := snd _ _

private theorem productBifibration : IsBifibration (𝟙 (I ⊗ J)) :=
  ⟨⟨innerFibrations.of_isIso _⟩, fun _ _ _ _ _ ↦ inferInstance, fun _ _ _ _ _ ↦ inferInstance⟩

private theorem projection_cartesian : IsCartesianFibration projection := by
  simpa only [projection, Category.id_comp] using productBifibration.isCartesianFibration_snd

private def baseEdge : I ⟶ J := yonedaEquiv.symm coherentIso.hom.edge
private def horizontalEdge : I ⟶ I ⊗ J := lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) baseEdge
private def fiberEdge : I ⟶ I ⊗ J := lift (𝟙 I) (SSet.const coherentIso.x₀)

private theorem horizontalEdge_cartesian : IsCartesianEdge projection horizontalEdge := by
  simpa only [projection, Category.id_comp] using
    (productBifibration.isCartesianEdge_of_isDegenerateEdge horizontalEdge
      ⟨stdSimplex.obj₀Equiv.symm 0, by simp [horizontalEdge]⟩)

private theorem baseEdge_not_degenerate : ¬ IsDegenerateEdge baseEdge := by
  rintro ⟨x, hx⟩
  have hEndpoints : (stdSimplex.δ 1 : (Δ[0] : SSet.{0}) ⟶ I) ≫ baseEdge =
      stdSimplex.δ 0 ≫ baseEdge := by
    rw [hx, SSet.comp_const, SSet.comp_const]
  apply coherentIso_x₀_ne_x₁
  simpa only [baseEdge, stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.src_eq,
    coherentIso.hom.tgt_eq, Equiv.apply_symm_apply] using congrArg yonedaEquiv hEndpoints

private theorem fiberEdge_not_equivalence : ¬ Nonempty (Edge.mk' (yonedaEquiv fiberEdge)).InvStruct := by
  rintro ⟨s⟩
  let e := Edge.mk' (yonedaEquiv (𝟙 I))
  have hinv : Nonempty e.InvStruct := ⟨(s.map (fst I J)).ofEq (by
    change ((Edge.mk' (yonedaEquiv fiberEdge)).map (fst I J)).edge = yonedaEquiv (𝟙 I)
    rw [Edge.map_edge, Edge.mk'_edge, ← yonedaEquiv_comp, fiberEdge, lift_fst])⟩
  have : IsIso (HomotopyCategory.homMk e) := (isIso_homMk_iff_nonempty_invStruct e).2 hinv
  exact absurd (le_of_hom_homotopyCategory_stdSimplex (inv (HomotopyCategory.homMk e))) (by decide)

-- The three fibration conditions hold even though the total simplicial set is not Kan.
example : categoricalFibrations projection ∧ IsCartesianFibration projection ∧
    IsCocartesianFibration projection ∧ ¬ (I ⊗ J).KanComplex := by
  have hCat := projection_cartesian.categoricalFibrations
  refine ⟨hCat, isCartesianFibration_iff_categoricalFibrations_of_kanComplex.2 hCat,
    isCocartesianFibration_iff_categoricalFibrations_of_kanComplex.2 hCat, ?_⟩
  intro hKan
  let : (I ⊗ J).KanComplex := hKan
  exact fiberEdge_not_equivalence (edge_mem_equivalenceCore_iff.1
    (range_le_equivalenceCore_of_kanComplex (𝟙 (I ⊗ J)) (op ⦋1⦌) ⟨yonedaEquiv fiberEdge, rfl⟩))

-- The projection to the walking isomorphism is a coCartesian fibration.
-- The edge above its nondegenerate base edge is in the natural marking.
example : IsCocartesianFibration projection ∧
    horizontalEdge ≫ projection = baseEdge ∧ ¬ IsDegenerateEdge baseEdge ∧
    horizontalEdge ∈ (natural projection projection_cartesian).marked ∧
    IsCocartesianEdge projection horizontalEdge :=
  ⟨isCartesianFibration_iff_isCocartesianFibration_of_kanComplex.1 projection_cartesian,
    lift_snd _ _, baseEdge_not_degenerate, horizontalEdge_cartesian,
    (mem_natural_iff_isCocartesianEdge_of_kanBase projection_cartesian _).1 horizontalEdge_cartesian⟩

-- The noninvertible fiber edge has degenerate image and is unmarked.
example : fiberEdge ≫ projection = SSet.const coherentIso.x₀ ∧
    fiberEdge ∉ (natural projection projection_cartesian).marked ∧
    ¬ IsCocartesianEdge projection fiberEdge := by
  let : InnerFibration projection := projection_cartesian.innerFibration
  have h : fiberEdge ∉ (natural projection projection_cartesian).marked :=
    fun hm ↦ fiberEdge_not_equivalence ((isCartesianEdge_iff_invStruct_of_kanBase projection _).1 hm)
  exact ⟨lift_snd _ _, h, fun hc ↦ h
    ((mem_natural_iff_isCocartesianEdge_of_kanBase projection_cartesian _).2 hc)⟩

private abbrev markedBaseEdge : MarkedSSetOver J :=
  Over.mk ((sharpHomEquiv _ _).symm baseEdge : stdSimplexFinalEdgeMarked 0 ⟶ sharp.obj J)

private abbrev markedEndpoint : MarkedSSetOver J :=
  Over.mk (lastHornInclusion 0 ≫ markedBaseEdge.hom)

private def markedEndpointInclusion : markedEndpoint ⟶ markedBaseEdge :=
  Over.homMk (lastHornInclusion 0) rfl

private abbrev finalHornVertex :
    (Δ[0] : SSet.{0}) ⟶ (Λ[1, (1 : Fin 2)] : SSet.{0}) :=
  SSet.horn.ι (1 : Fin 2) 0 (by decide)

-- The original marked endpoint map is a weak equivalence after opposition
-- over the nonterminal Kan base. The actual opposite map fails the marked
-- anodyne test, and its source lies over the specified opposed endpoint.
example :
    IsCartesianEquivalence ((oppositeOver J).map markedEndpointInclusion) ∧
      ¬ markedAnodyne (((oppositeOver J).map markedEndpointInclusion).left) ∧
      SSet.opFunctor.map finalHornVertex ≫ ((oppositeOver J).obj markedEndpoint).hom.hom =
        SSet.opFunctor.map (SSet.const coherentIso.x₁) := by
  refine ⟨(isCartesianEquivalence_oppositeOver_iff_of_kanComplex markedEndpointInclusion).2
    (isCartesianEquivalence_of_markedAnodyne _ (markedAnodyne_lastHornInclusion 0)),
    not_markedAnodyne_oppositeFunctor_map_lastHornInclusion_zero, ?_⟩
  change SSet.opFunctor.map finalHornVertex ≫
    (SSet.opFunctor.map (Λ[1, (1 : Fin 2)].ι ≫ baseEdge) ≫ 𝟙 J.op) = _
  rw [Category.comp_id, ← SSet.opFunctor.map_comp, ← Category.assoc, SSet.horn.ι_ι]
  congr 1
  apply SSet.yonedaEquiv.injective
  rw [baseEdge, stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.tgt_eq,
    SSet.yonedaEquiv_const, Equiv.apply_symm_apply]

end

end CartesianCocartesianKanBaseExamples
