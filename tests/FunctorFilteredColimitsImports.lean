module

import HigherToposTheory

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.FunctorFilteredColimits

noncomputable section

private abbrev point : SSet.{0} := Δ[0]

private abbrev pointVertex : point _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

private abbrev target : SSet.{0} := nerve Bool

private def boolOppositeNerveIso : target.op ≅ nerve Boolᵒᵈ := by
  let F : Boolᵒᵖ ⥤ Boolᵒᵈ :=
    { obj := fun b ↦ OrderDual.toDual b.unop
      map := fun f ↦ homOfLE (leOfHom f.unop) }
  let G : Boolᵒᵈ ⥤ Boolᵒᵖ :=
    { obj := fun b ↦ op (OrderDual.ofDual b)
      map := fun f ↦ (homOfLE (leOfHom f)).op }
  refine (nerveOpIso Bool).symm ≪≫
    { hom := nerveMap F
      inv := nerveMap G
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · rfl
  · rfl

private theorem finiteLimits_target : AdmitsFiniteColimits target.op := by
  intro K _ p
  let e := boolOppositeNerveIso
  have h : HasSmallColimits (nerve Boolᵒᵈ) :=
    hasSmallColimits_nerve_iff.2 (fun s ↦ ⟨sSup s, isLUB_sSup s⟩)
  obtain ⟨q, hq, hCol⟩ := h K (p ≫ e.hom)
  let : target.op.Quasicategory := quasicategory_op
  refine ⟨q ≫ e.inv, ?_,
    (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv) q).2 hCol⟩
  rw [← Category.assoc, hq, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private def pointIndex : simplicialRightCone point ⟶ point :=
  stdSimplex.isTerminalObj₀.from _

set_option backward.isDefEq.respectTransparency false in
private theorem pointVertex_cone (v : (functorSimplicialSet point target) _⦋0⦌) :
    IsColimitDiagram (functorSimplicialSetVertexEquiv _ _ (((pre pointIndex).app target).app
      (op ⦋0⦌) v)) := by
  let g := functorSimplicialSetVertexEquiv point target v
  have hv : v = functionSpaceVertexEquiv point target g :=
    ((functorSimplicialSetVertexEquiv point target).symm_apply_apply v).symm.trans
      (functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv point target g)
  rw [hv, functionSpaceVertexEquiv_pre,
    ← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  change IsColimitDiagram ((functorSimplicialSetVertexEquiv (simplicialRightCone point) target)
    ((functorSimplicialSetVertexEquiv (simplicialRightCone point) target).symm (pointIndex ≫ g)))
  rw [Equiv.apply_symm_apply]
  have h : pointIndex = SSet.const pointVertex := stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [h, SSet.const_comp]
  exact isColimitDiagram_const_of_isWeaklyContractible (isWeaklyContractible_stdSimplex ⦋0⦌) _

set_option backward.isDefEq.respectTransparency false in
private def pointCones : functorSimplicialSet point target ⟶
    (colimitDiagrams point target : SSet.{0}) :=
  Subcomplex.lift ((pre pointIndex).app target) (by
    rintro ⟨n⟩ _ ⟨v, rfl⟩
    apply (mem_colimitDiagrams _).2
    intro j
    change IsColimitDiagram (functorSimplicialSetVertexEquiv (simplicialRightCone point) target
      (((ihom (simplicialRightCone point)).obj target).map j.op
        (((pre pointIndex).app target).app (op n) v)))
    rw [← NatTrans.naturality_apply]
    exact pointVertex_cone _)

set_option backward.isDefEq.respectTransparency false in
private theorem pointCones_colimit :
    colimitFunctorFromSection pointCones = evalAtVertex pointVertex target := by
  rw [colimitFunctor_eq_apex]
  change pointCones ≫ ((colimitDiagrams point target).ι : _ ⟶
    (ihom (simplicialRightCone point)).obj target) ≫ evalAtVertex (coneApex point) target = _
  rw [← Category.assoc]
  change (Subcomplex.lift _ _ ≫ _) ≫ evalAtVertex (coneApex point) target = _
  rw [Subcomplex.lift_ι]
  have h : evalAtVertex pointVertex target =
      lift (SSet.const pointVertex) (𝟙 _) ≫ (ihom.ev point).app target := by
    rw [← Category.id_comp (evalAtVertex pointVertex target), comp_evalAtVertex, uncurry_id_eq_ev]
  change (pre pointIndex).app target ≫ evalAtVertex (coneApex point) target = _
  rw [h, comp_evalAtVertex, ← Category.id_comp ((pre pointIndex).app target),
    uncurry_pre_app, uncurry_id_eq_ev, ← Category.assoc]
  congr 1

private theorem pointEval_isIso : IsIso (evalAtVertex pointVertex target) := by
  have h : evalAtVertex pointVertex target = pointCotensorNatIso.hom.app target := by
    rw [pointCotensorNatIso_hom_app, ← uncurry_id_eq_ev, ← comp_evalAtVertex, Category.id_comp]
    rfl
  rw [h]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private def pointChoice : LeftExactColimit point target where
  chooseCone := pointCones
  restrict_chooseCone := by
    have h : simplicialJoinInl point (Δ[0] : SSet.{0}) ≫ pointIndex = 𝟙 _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [colimitDiagramRestriction_eq, ← Category.assoc]
    change (Subcomplex.lift _ _ ≫ _) ≫ _ = _
    rw [Subcomplex.lift_ι]
    change (pre pointIndex).app target ≫ (pre (simplicialJoinInl point (Δ[0] : SSet.{0}))).app target =
      𝟙 ((ihom point).obj target)
    rw [← NatTrans.comp_app, ← pre_map, h, pre_id, NatTrans.id_app]
  leftExact := by
    rw [pointCones_colimit]
    change IsKappaLeftExact (evalAtVertex pointVertex target) Cardinal.aleph0.{0}
    rw [isKappaLeftExact_iff_op]
    let : ((ihom point).obj target).Quasicategory := functorSimplicialSet_quasicategory _ _
    let : ((ihom point).obj target).op.Quasicategory := quasicategory_op
    let : target.op.Quasicategory := quasicategory_op
    let : IsIso (evalAtVertex pointVertex target) := pointEval_isIso
    exact isKappaRightExact_of_isIso Cardinal.isRegular_aleph0 _

private def boolArrow : (Δ[1] : SSet.{0}) ⟶ target :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE (by decide : false ≤ true)))

private def intervalMaximum : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ (Δ[1] : SSet.{0}) where
  app d := TypeCat.ofHom fun v ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i ↦ max ((stdSimplex.objEquiv v.1).toOrderHom i) ((stdSimplex.objEquiv v.2).toOrderHom i),
      fun _ _ h ↦ max_le_max ((stdSimplex.objEquiv v.1).toOrderHom.monotone h)
        ((stdSimplex.objEquiv v.2).toOrderHom.monotone h)⟩)
  naturality _ _ _ := by
    ext v
    apply stdSimplex.objEquiv.injective
    rfl

private def family :
    (Δ[1] : SSet.{0}) ⟶ (ihom point).obj ((ihom (Δ[1] : SSet.{0})).obj target) :=
  curry (snd _ _ ≫ curry (intervalMaximum ≫ boolArrow))

set_option backward.isDefEq.respectTransparency false in
/-- The same chosen colimit sends the family to false → true at the initial
vertex and to the constant true edge at the final vertex. -/
example :
    ∃ Q : LeftExactColimit point ((ihom (Δ[1] : SSet.{0})).obj target),
      (family ≫ colimitFunctorFromSection Q.chooseCone ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0)
          target = boolArrow) ∧
      (family ≫ colimitFunctorFromSection Q.chooseCone ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1)
          target = SSet.const (ComposableArrows.mk₀ true)) := by
  obtain ⟨Q, hQ⟩ := pointChoice.exists_functorCategory Δ[1] finiteLimits_target
  have hEval (i : Fin 2) :
      family ≫ colimitFunctorFromSection Q.chooseCone ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm i) target =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ intervalMaximum ≫ boolArrow := by
    rw [hQ]
    change family ≫ (ihom point).map (evalAtVertex (stdSimplex.obj₀Equiv.symm i) target) ≫
      colimitFunctorFromSection pointCones = _
    rw [pointCones_colimit, ← Category.assoc family, family, ← curry_natural_right,
      Category.assoc, comp_evalAtVertex, uncurry_curry, lift_snd_assoc, Category.id_comp,
      comp_evalAtVertex, uncurry_curry]
  refine ⟨Q, ?_, ?_⟩
  · rw [hEval, ← Category.assoc]
    have h : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ intervalMaximum =
        (𝟙 (Δ[1] : SSet.{0})) := by
      apply SSet.hom_ext
      intro n
      apply ConcreteCategory.hom_ext
      intro v
      apply stdSimplex.objEquiv.injective
      ext j
      exact bot_sup_eq _
    rw [h, Category.id_comp]
  · rw [hEval, ← Category.assoc]
    have h : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ intervalMaximum =
        (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{0}) ⟶ _) := by
      apply SSet.hom_ext
      intro n
      apply ConcreteCategory.hom_ext
      intro v
      apply stdSimplex.objEquiv.injective
      ext j
      change (max (1 : Fin 2) _).val = 1
      exact congrArg Fin.val (top_sup_eq _)
    rw [h, SSet.const_comp]
    rfl

end

end HigherToposTheory.FunctorFilteredColimits
