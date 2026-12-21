module

import HigherToposTheory

/-! The original simplicial zero-sphere acts on the moving arrow `false ⟶ true`
in the nerve of the two-element order. Both colimit evaluations retain their labels. -/

open CategoryTheory MonoidalClosed Opposite SSet HigherToposTheory
open HigherToposTheory.LocalEquivalences LeanFormalizations.Quasicategories
open scoped Simplicial

private abbrev sphere : SSet.{0} := boundary 1

private def movingEdge : (Δ[1] : SSet.{0}) ⟶ nerve Bool :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE (by decide : false ≤ true)))

private theorem movingEdge_endpoints : edgeSource movingEdge = nerveVertex false ∧
    edgeTarget movingEdge = nerveVertex true := by
  constructor <;> rfl

private theorem smallSphere : FunctorToTypes.Small.{0} sphere := fun _ ↦ inferInstance

private theorem constantColimitLabel (x : (nerve Bool) _⦋0⦌)
    {c : simplicialRightCone sphere ⟶ nerve Bool}
    (hc : simplicialRightConeDiagram.app sphere ≫ c = SSet.const x)
    (hcolimit : IsColimitDiagram c) :
    c.app (op ⦋0⦌) (simplicialRightConeVertex sphere) = x := by
  have h : IsLUB (Set.range (posetNerveEval (SSet.const x : sphere ⟶ nerve Bool)))
      (rightConeApex c) := by
    have h' := (isColimitDiagram_nerve_iff c).1 hcolimit
    change IsLUB (Set.range (posetNerveEval (simplicialRightConeDiagram.app sphere ≫ c)))
      (rightConeApex c) at h'
    rwa [hc] at h'
  have hv : Nonempty (sphere _⦋0⦌) :=
    ⟨(boundary.ι (0 : Fin 2)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)⟩
  have hs : Set.range (posetNerveEval (SSet.const x : sphere ⟶ nerve Bool)) = {nerveEquiv x} := by
    let := hv
    exact Set.range_const
  rw [hs] at h
  apply nerveEquiv.injective
  have hid : SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{0})) = stdSimplex.obj₀Equiv.symm 0 := by
    apply stdSimplex.obj₀Equiv.injective
    rw [Equiv.apply_symm_apply]
    exact Fin.eq_zero _
  have hvertex : simplicialRightConeVertex sphere =
      (simplicialRightConePoint.app sphere).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
    unfold simplicialRightConeVertex
    rw [← hid]
    simpa only [Category.id_comp] using
      SSet.yonedaEquiv_comp (𝟙 (Δ[0] : SSet.{0})) (simplicialRightConePoint.app sphere)
  rw [hvertex]
  exact h.unique isLUB_singleton

example {S : Set ((Δ[1] : SSet.{0}) ⟶ nerve Bool)}
    (hS : IsStronglySaturated.{0,0} S) (hf : movingEdge ∈ S) :
    ∃ q : simplicialRightCone sphere ⟶ (ihom (Δ[1] : SSet.{0})).obj (nerve Bool),
      spaceTensorEdge q ∈ S ∧
      edgeSource (spaceTensorEdge q) = nerveVertex false ∧
      edgeTarget (spaceTensorEdge q) = nerveVertex true := by
  have hC : HasSmallColimits (nerve Bool) :=
    hasSmallColimits_nerve_iff.2 (fun s ↦ ⟨sSup s, isLUB_sSup s⟩)
  obtain ⟨q, hq, _, hcolimit, hmem⟩ :=
    hS.exists_spaceTensorEdge smallSphere (hC sphere) hf
  refine ⟨q, hmem, ?_, ?_⟩
  · rw [← movingEdge_endpoints.1]
    exact (spaceTensorEdge_endpoint q 0).symm.trans
      (constantColimitLabel _ (spaceTensorEdge_endpoint_base hq 0) (hcolimit 0))
  · rw [← movingEdge_endpoints.2]
    exact (spaceTensorEdge_endpoint q 1).symm.trans
      (constantColimitLabel _ (spaceTensorEdge_endpoint_base hq 1) (hcolimit 1))
