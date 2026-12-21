module

import HigherToposTheory.Chapter5.SpaceTensorInput
import HigherToposTheory.Chapter5.SpaceTensorRepresentingIso
import HigherToposTheory.Chapter1.WeakContractibility

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.SpaceTensors

noncomputable section

private abbrev intervalCategory := nerve Bool

private abbrev topVertex : intervalCategory _⦋0⦌ := nerveEquiv.symm true

private abbrev bottomVertex : intervalCategory _⦋0⦌ := nerveEquiv.symm false

private theorem intervalColimits : HasSmallColimits intervalCategory :=
  hasSmallColimits_nerve_iff.2 (fun s ↦ ⟨sSup s, isLUB_sSup s⟩)

private abbrev pointTensor := SpaceTensor.ofSmallColimits intervalColimits topVertex Δ[0]

private abbrev intervalTensor := SpaceTensor.ofSmallColimits intervalColimits topVertex Δ[1]

private abbrev emptyShape := ((⊥ : (Δ[0] : SSet.{0}).Subcomplex) : SSet.{0})

private abbrev emptyTensor :=
  SpaceTensor.ofSmallColimits intervalColimits topVertex emptyShape

private abbrev firstPoint : (Δ[0] : SSet.{0}) ⟶ Δ[1] := stdSimplex.δ (1 : Fin 2)

private abbrev lastPoint : (Δ[0] : SSet.{0}) ⟶ Δ[1] := stdSimplex.δ (0 : Fin 2)

private theorem pointInclusion_isWeakEquivalence (k : (Δ[0] : SSet.{0}) ⟶ Δ[1]) :
    simplicialGeometricWeakEquivalences k := by
  let L := toKanHomotopyCategory.{0}
  let t := SSet.stdSimplex.isTerminalObj₀
  let : IsIso (L.map (t.from (Δ[1] : SSet.{0}))) :=
    (isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map _).1
      (isWeaklyContractible_stdSimplex ⦋1⦌)
  have h : k ≫ t.from (Δ[1] : SSet.{0}) = 𝟙 _ := t.hom_ext _ _
  let : IsIso (L.map k ≫ L.map (t.from (Δ[1] : SSet.{0}))) := by
    rw [← L.map_comp, h, L.map_id]
    infer_instance
  exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map k).2
    (IsIso.of_isIso_comp_right _ (L.map (t.from (Δ[1] : SSet.{0}))))

/-- The two distinct endpoint inclusions act by invertible maps between
the same actual point and interval tensors. -/
example :
    firstPoint ≠ lastPoint ∧
      IsIso (pointTensor.map intervalTensor firstPoint) ∧
      IsIso (pointTensor.map intervalTensor lastPoint) :=
  ⟨by decide,
    pointTensor.isIso_map_of_weakEquivalence intervalTensor firstPoint
      (pointInclusion_isWeakEquivalence firstPoint),
    pointTensor.isIso_map_of_weakEquivalence intervalTensor lastPoint
      (pointInclusion_isWeakEquivalence lastPoint)⟩

private theorem vertexOrder_apex {K : SSet.{0}} (t : SpaceTensor intervalCategory topVertex K) :
    nerveEquiv t.apex = rightConeApex t.cone := by
  have h := SSet.yonedaEquiv_comp (𝟙 (Δ[0] : SSet.{0}))
    (simplicialJoinInr K Δ[0] ≫ t.cone)
  have hz : SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{0})) = stdSimplex.obj₀Equiv.symm 0 :=
    by
      apply stdSimplex.obj₀Equiv.injective
      rw [Equiv.apply_symm_apply]
      exact Fin.eq_zero _
  rw [Category.id_comp, hz] at h
  exact congrArg nerveEquiv h

/-- Tensoring the top of the walking arrow by the empty space gives the
bottom. Tensoring it by a nonempty contractible shape gives the top. -/
example : emptyTensor.apex = bottomVertex ∧ intervalTensor.apex = topVertex := by
  constructor
  · apply nerveEquiv.injective
    have h := (isColimitDiagram_nerve_iff emptyTensor.cone).1 emptyTensor.isColimit
    have hRange : Set.range (posetNerveEval
        (simplicialJoinInl emptyShape Δ[0] ≫ emptyTensor.cone)) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro _ ⟨a, _⟩
      exact (Set.notMem_empty _ a.property).elim
    rw [hRange] at h
    rw [vertexOrder_apex, Equiv.apply_symm_apply]
    exact h.unique isLUB_empty
  · apply nerveEquiv.injective
    have h := (isColimitDiagram_nerve_iff intervalTensor.cone).1 intervalTensor.isColimit
    change IsLUB (Set.range (posetNerveEval (colimitConeDiagram intervalTensor.cone))) _ at h
    rw [intervalTensor.diagram] at h
    have hRange : Set.range (posetNerveEval (SSet.const topVertex : Δ[1] ⟶ intervalCategory)) =
        {true} := by
      ext t
      constructor
      · rintro ⟨a, rfl⟩
        rfl
      · rintro rfl
        exact ⟨stdSimplex.obj₀Equiv.symm 1, rfl⟩
    rw [hRange] at h
    rw [vertexOrder_apex, Equiv.apply_symm_apply]
    exact h.unique isLUB_singleton

private abbrev inputEdge : intervalCategory.Edge bottomVertex topVertex :=
  nerve.edgeMk (homOfLE (by decide : false ≤ true))

private abbrev bottomIntervalTensor :=
  SpaceTensor.ofSmallColimits intervalColimits bottomVertex Δ[1]

/-- The nonidentity input edge induces a morphism of actual interval tensors. -/
noncomputable def movingInput :
    SSet.HomotopyCategory.mk bottomIntervalTensor.apex ⟶
      SSet.HomotopyCategory.mk intervalTensor.apex :=
  bottomIntervalTensor.mapInput intervalTensor inputEdge

/-- The comparison can be pulled back over the nonconstant testing edge of
the walking arrow, keeping both endpoint fibers in one family. -/
noncomputable def movingTarget :=
  (Over.pullback (SSet.yonedaEquiv.symm inputEdge.edge)).map
    (constantConeToCotensor (K := (Δ[1] : SSet.{0})) bottomVertex)

/-- The actual tensor cone gives the comparison with the same moving cotensor. -/
noncomputable def movingTensorComparison := bottomIntervalTensor.covariantCotensorComparison

private noncomputable def intervalInput : intervalCategory.HomotopyCategory ⥤
    intervalCategory.HomotopyCategory :=
  SpaceTensor.inputFunctor (fun x ↦ SpaceTensor.ofSmallColimits intervalColimits x Δ[1])

/-- The tensor functor acts on the nonidentity arrow by its original cone map. -/
example :
    intervalInput.map (SSet.HomotopyCategory.homMk inputEdge) = movingInput :=
  SpaceTensor.inputFunctor_map_homMk _ inputEdge

/-- The input map and a nontrivial shape restriction form the actual
naturality square on the four chosen colimits. -/
example :
    (SpaceTensor.ofSmallColimits intervalColimits bottomVertex Δ[0]).map
        bottomIntervalTensor firstPoint ≫ movingInput =
      (SpaceTensor.ofSmallColimits intervalColimits bottomVertex Δ[0]).mapInput pointTensor inputEdge ≫
        pointTensor.map intervalTensor firstPoint :=
  SpaceTensor.map_input_naturality _ _ _ _ firstPoint inputEdge

/-- Restrict the indexing interval at its first endpoint while the tests
range over both whole mapping objects of the walking arrow. -/
example :
    cotensorPostcomposition Δ[1] bottomVertex bottomVertex topVertex ≫
        (pre firstPoint).app (cylinderMappingFiber bottomVertex topVertex) =
      ((pre firstPoint).app (cylinderMappingFiber bottomVertex bottomVertex) ⊗ₘ
          𝟙 (cylinderMappingFiber bottomVertex topVertex)) ≫
        cotensorPostcomposition Δ[0] bottomVertex bottomVertex topVertex :=
  cotensorPostcomposition_restrictShape firstPoint _ _ _

/-- The original nonconstant pair of testing vertices acts through the
whole enriched Hom from bottom to top. -/
example :
    eComp SimplicialGeometricHomotopyCategory
      (SimplicialMap.homotopyEnrichmentVertex intervalCategory bottomIntervalTensor.apex)
      (SimplicialMap.homotopyEnrichmentVertex intervalCategory bottomVertex)
      (SimplicialMap.homotopyEnrichmentVertex intervalCategory topVertex) ≫
        (bottomIntervalTensor.enrichedMappingSpaceIso topVertex).hom =
      ((bottomIntervalTensor.enrichedMappingSpaceIso bottomVertex).hom ⊗ₘ
        (ambientEnrichedHomIso bottomVertex topVertex).hom) ≫
          Functor.LaxMonoidal.μ toSimplicialGeometricHomotopyCategory _ _ ≫
          toSimplicialGeometricHomotopyCategory.map
            (cotensorPostcomposition Δ[1] bottomVertex bottomVertex topVertex) :=
  bottomIntervalTensor.enrichedMappingSpaceIso_comp bottomVertex topVertex

end

end HigherToposTheory.Examples.SpaceTensors
