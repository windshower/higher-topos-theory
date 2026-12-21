module

import HigherToposTheory

open CategoryTheory HomotopicalAlgebra SSet
open HigherToposTheory HigherToposTheory.MarkedSSet
open scoped Simplicial

universe u

noncomputable section

private abbrev endpoint := stdSimplex.δ.{u} (0 : Fin 2)

private abbrev overEndpoint :
    Over.mk endpoint.{u} ⟶ Over.mk (𝟙 (Δ[1] : SSet.{u})) :=
  Over.homMk endpoint.{u} (Category.comp_id _)

-- Each Quillen projection uses the preceding model's actual image. The first
-- nonidentity input is a vertex inclusion over the walking arrow.
example :
    ∃ Q : MarkedSliceQuillenChain (Δ[1] : SSet.{u}),
      let i := (flatOver (Δ[1] : SSet.{u})).map overEndpoint.{u}
      let j := (forgetOver (Δ[1] : SSet.{u})).map i
      @HomotopicalAlgebra.cofibrations _ _ Q.cartesianModel.categoryWithCofibrations _ _ i ∧
        @HomotopicalAlgebra.cofibrations _ _ Q.maximalMarkingModel.categoryWithCofibrations _ _ i ∧
        @HomotopicalAlgebra.cofibrations _ _ Q.contravariantModel.categoryWithCofibrations _ _ j ∧
        @HomotopicalAlgebra.cofibrations _ _
          (kanQuillenSliceModel (Δ[1] : SSet.{u})).categoryWithCofibrations _ _ j ∧
        i.left.hom = endpoint.{u} ∧ j.left = endpoint.{u} := by
  obtain ⟨Q⟩ := exists_markedSliceQuillenChain (Δ[1] : SSet.{u})
  refine ⟨Q, ?_⟩
  have h : @HomotopicalAlgebra.cofibrations _ _
      (joyalSliceModel (Δ[1] : SSet.{u})).categoryWithCofibrations _ _ overEndpoint.{u} :=
    (joyalSliceModelClasses (Δ[1] : SSet.{u})).1.symm ▸
      (contravariantCofibrations_iff overEndpoint.{u}).2 (by
        change Mono endpoint.{u}
        infer_instance)
  have h₁ := @IsQuillenAdjunction.map_cofibration _ _ _ _
    (joyalSliceModel (Δ[1] : SSet.{u})) Q.cartesianModel _ _ _ Q.flatMarking _ _ _ h
  have h₂ := @IsQuillenAdjunction.map_cofibration _ _ _ _
    Q.cartesianModel Q.maximalMarkingModel _ _ _ Q.markedIdentity _ _ _ h₁
  have h₃ := @IsQuillenAdjunction.map_cofibration _ _ _ _
    Q.maximalMarkingModel Q.contravariantModel _ _ _ Q.forgetMarking _ _ _ h₂
  have h₄ := @IsQuillenAdjunction.map_cofibration _ _ _ _
    Q.contravariantModel (kanQuillenSliceModel (Δ[1] : SSet.{u})) _ _ _ Q.sliceIdentity _ _ _ h₃
  exact ⟨h₁, h₂, h₃, h₄, rfl, rfl⟩

-- A nonterminal Kan base exercises the three equivalence assertions of the
-- same chosen chain, including the two conditional assertions.
example :
    ∃ Q : MarkedSliceQuillenChain coherentIso.{u},
      (@IsQuillenAdjunction.leftDerived _ _ _ _ (joyalSliceModel coherentIso.{u})
        Q.cartesianModel _ _ _ Q.flatMarking).IsEquivalence ∧
      (@IsQuillenAdjunction.leftDerived _ _ _ _ Q.maximalMarkingModel
        Q.contravariantModel _ _ _ Q.forgetMarking).IsEquivalence ∧
      (@IsQuillenAdjunction.leftDerived _ _ _ _ Q.contravariantModel
        (kanQuillenSliceModel coherentIso.{u}) _ _ _ Q.sliceIdentity).IsEquivalence := by
  obtain ⟨Q⟩ := exists_markedSliceQuillenChain coherentIso.{u}
  exact ⟨Q, (Q.flatMarkingEquivalence coherentIso_kanComplex).1, Q.forgetMarkingEquivalence.1,
    (Q.sliceIdentityEquivalence coherentIso_kanComplex).1⟩
