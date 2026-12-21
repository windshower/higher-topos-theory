module

public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredPosetConeChart
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredPosetConeChart
import all LeanFormalizations.Quasicategories.OvercategoryOpposite
public import LeanFormalizations.Quasicategories.SimplicialJoinAssociativity

public section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory.EndpointChain

noncomputable section

private abbrev D := (Δ[0] : SSet.{u})

/-- A coherent comparison of cones is the two successive left cones
reassociated along their actual joined interval. -/
def leftConeIntervalChart (K : SSet.{u}) :
    simplicialJoin (Δ[1] : SSet.{u}) K ≅ simplicialLeftCone (simplicialLeftCone K) :=
  simplicialJoinBifunctor.mapIso ((simplicialJoinStdIso 0 0).symm.prod (Iso.refl K)) ≪≫
    simplicialJoinAssociator D D K

private theorem leftConeIntervalChart_point (i : Fin 2) :
    stdSimplex.δ i ≫ (simplicialJoinStdIso.{u} 0 0).inv =
      if i = 0 then simplicialJoinInr D D else simplicialJoinInl D D := by
  apply (Iso.comp_inv_eq _).2
  fin_cases i
  · change stdSimplex.δ (0 : Fin 2) =
      (if (0 : Fin 2) = 0 then simplicialJoinInr D D else simplicialJoinInl D D) ≫ _
    rw [ite_eq_left rfl, simplicialJoinStdIso_inr]
    change stdSimplex.map (SimplexCategory.δ 0) = _
    exact congrArg (SSet.stdSimplex.{u}).map (by decide)
  · rw [ite_eq_right (by decide), simplicialJoinStdIso_inl]
    change stdSimplex.map (SimplexCategory.δ 1) = _
    exact congrArg (SSet.stdSimplex.{u}).map (by decide)

set_option backward.isDefEq.respectTransparency false in
theorem leftConeIntervalChart_face₀ (K : SSet.{u}) :
    simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 K) ≫
      (leftConeIntervalChart K).hom = simplicialLeftConeDiagram.app (simplicialLeftCone K) := by
  simp only [leftConeIntervalChart, Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom,
    Iso.symm_hom, Iso.refl_hom, ← Category.assoc, ← Functor.map_comp, prod_comp,
    Category.comp_id, leftConeIntervalChart_point]
  exact simplicialJoinMapInr_comp_associator D D K

set_option backward.isDefEq.respectTransparency false in
theorem leftConeIntervalChart_face₁ (K : SSet.{u}) :
    simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 K) ≫
      (leftConeIntervalChart K).hom =
        simplicialLeftConeFunctor.map (simplicialLeftConeDiagram.app K) := by
  simp only [leftConeIntervalChart, Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom,
    Iso.symm_hom, Iso.refl_hom, ← Category.assoc, ← Functor.map_comp, prod_comp,
    Category.comp_id, leftConeIntervalChart_point, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
  exact simplicialJoinMapInl_comp_associator D D K

/-- The opposite nerve of the original poset with two new tops is the
actual domain of a comparison between coherent cones on the original nerve. -/
def topFlagTwoTipChart (P : Type u) [PartialOrder P] :
    simplicialJoin (Δ[1] : SSet.{u}) (nerve P).op ≅ (nerve (WithTop (WithTop P))).op :=
  leftConeIntervalChart (nerve P).op ≪≫
    simplicialLeftConeFunctor.mapIso (topFlagLeftConeChart P) ≪≫ topFlagLeftConeChart (WithTop P)

def withTopInclusion (P : Type u) [PartialOrder P] : P ⥤ WithTop P :=
  (show Monotone (fun p : P ↦ (p : WithTop P)) from fun _ _ h ↦ WithTop.coe_le_coe.2 h).functor

set_option backward.isDefEq.respectTransparency false in
theorem topFlagLeftConeChart_base (P : Type u) [PartialOrder P] :
    simplicialLeftConeDiagram.app (nerve P).op ≫ (topFlagLeftConeChart P).hom =
      SSet.opFunctor.map (nerveMap (withTopInclusion P)) := by
  have h : simplicialLeftConeDiagram.app (nerve P).op ≫ (oppositeUnderJoinSimplexIso (nerve P) ⦋0⦌).inv =
      SSet.opFunctor.map (simplicialRightConeDiagram.app (nerve P)) := by
    apply (Iso.comp_inv_eq _).2
    exact (oppositeUnderJoinSimplexIso_fixed (nerve P) ⦋0⦌).symm
  simp only [topFlagLeftConeChart, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, ← Category.assoc, h,
    ← Functor.map_comp, topFlagRightConeChart_base]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem topFlagTwoTipChart_face₀ (P : Type u) [PartialOrder P] :
    simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (nerve P).op) ≫
      (topFlagTwoTipChart P).hom =
        (topFlagLeftConeChart P).hom ≫ SSet.opFunctor.map (nerveMap (withTopInclusion (WithTop P))) := by
  simp only [topFlagTwoTipChart, Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc]
  rw [leftConeIntervalChart_face₀, ← simplicialLeftConeDiagram.naturality, Category.assoc,
    topFlagLeftConeChart_base]
  rfl


private theorem homToThinNerve_ext {X : SSet.{u}} {P : Type u} [PartialOrder P]
    (f g : X ⟶ nerve P) (h : f.app (op ⦋0⦌) = g.app (op ⦋0⦌)) : f = g := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro s
  apply nerve.ext_of_isThin
  funext k
  let θ := SimplexCategory.const ⦋0⦌ n.unop k
  have hf := f.naturality_apply θ.op s
  have hg := g.naturality_apply θ.op s
  rw [h] at hf
  exact congrArg (fun t : nerve P _⦋0⦌ ↦ t.obj 0) (hf.symm.trans hg)

private def mapNewTop {P Q : Type u} [PartialOrder P] [PartialOrder Q] (f : P →o Q) : WithTop P →o WithTop Q :=
  ⟨WithTop.map f, by
    intro x y h
    cases x <;> cases y <;> simp_all
    exact f.monotone h⟩

set_option backward.isDefEq.respectTransparency false in
private theorem topFlagRightConeChart_naturality {P Q : Type u} [PartialOrder P] [PartialOrder Q]
    (f : P →o Q) :
    simplicialRightConeFunctor.map (nerveMap f.monotone.functor) ≫ (topFlagRightConeChart Q).hom =
      (topFlagRightConeChart P).hom ≫ nerveMap (mapNewTop f).monotone.functor := by
  apply homToThinNerve_ext
  apply ConcreteCategory.hom_ext
  intro s
  let z := (topFlagRightConeChart P).hom.app (op ⦋0⦌) s
  cases hp : z.obj 0 with
  | top =>
    have hz : z = ComposableArrows.mk₀ (⊤ : WithTop P) := ComposableArrows.ext₀ hp
    let v := SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))
    have hpre : s = (simplicialRightConePoint.app (nerve P)).app (op ⦋0⦌) v := by
      apply (isIso_iff_bijective _).1 (inferInstance : IsIso ((topFlagRightConeChart P).hom.app (op ⦋0⦌))) |>.1
      change z = _
      rw [hz, ← NatTrans.comp_app_apply, topFlagRightConeChart_apex]
      rfl
    conv_rhs => rw [hpre, ← NatTrans.comp_app_apply, ← Category.assoc, topFlagRightConeChart_apex]
    rw [hpre, ← NatTrans.comp_app_apply, ← Category.assoc, ← simplicialRightConePoint.naturality,
      Category.assoc, topFlagRightConeChart_apex]
    rfl
  | coe p =>
    have hz : z = ComposableArrows.mk₀ (↑p : WithTop P) := ComposableArrows.ext₀ hp
    let v : nerve P _⦋0⦌ := ComposableArrows.mk₀ p
    have hpre : s = (simplicialRightConeDiagram.app (nerve P)).app (op ⦋0⦌) v := by
      apply (isIso_iff_bijective _).1 (inferInstance : IsIso ((topFlagRightConeChart P).hom.app (op ⦋0⦌))) |>.1
      change z = _
      rw [hz, ← NatTrans.comp_app_apply, topFlagRightConeChart_base]
      rfl
    conv_rhs => rw [hpre, ← NatTrans.comp_app_apply, ← Category.assoc, topFlagRightConeChart_base]
    rw [hpre, ← NatTrans.comp_app_apply, ← Category.assoc, ← simplicialRightConeDiagram.naturality,
      Category.assoc, topFlagRightConeChart_base]
    rfl


set_option backward.isDefEq.respectTransparency false in
private theorem topFlagLeftConeChart_naturality {P Q : Type u} [PartialOrder P] [PartialOrder Q]
    (f : P →o Q) :
    simplicialLeftConeFunctor.map (SSet.opFunctor.map (nerveMap f.monotone.functor)) ≫
        (topFlagLeftConeChart Q).hom =
      (topFlagLeftConeChart P).hom ≫
        SSet.opFunctor.map (nerveMap (mapNewTop f).monotone.functor) := by
  let b := nerveMap f.monotone.functor
  have h := (oppositeUnderJoinSimplexIso_inv_diagram_naturality b ⦋0⦌).symm
  change (oppositeUnderJoinSimplexIso (nerve P) ⦋0⦌).inv ≫ SSet.opFunctor.map
    (simplicialRightConeFunctor.map b) =
      simplicialLeftConeFunctor.map (SSet.opFunctor.map b) ≫
        (oppositeUnderJoinSimplexIso (nerve Q) ⦋0⦌).inv at h
  simp only [topFlagLeftConeChart, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  rw [← Category.assoc (simplicialLeftConeFunctor.map _), ← h, Category.assoc,
    ← Functor.map_comp, topFlagRightConeChart_naturality, Functor.map_comp]

/-- Skip the old tip, preserving the original stages and using the new
outer tip as the sole tip of the other face. -/
def skipInnerTip (P : Type u) [PartialOrder P] : WithTop P →o WithTop (WithTop P) :=
  mapNewTop ⟨fun p ↦ ↑p, fun _ _ h ↦ WithTop.coe_le_coe.2 h⟩

set_option backward.isDefEq.respectTransparency false in
theorem topFlagTwoTipChart_face₁ (P : Type u) [PartialOrder P] :
    simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (nerve P).op) ≫
      (topFlagTwoTipChart P).hom =
        (topFlagLeftConeChart P).hom ≫ SSet.opFunctor.map (nerveMap (skipInnerTip P).monotone.functor) := by
  simp only [topFlagTwoTipChart, Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc]
  rw [leftConeIntervalChart_face₁, ← Functor.map_comp, topFlagLeftConeChart_base]
  exact topFlagLeftConeChart_naturality (⟨fun p ↦ ↑p, fun _ _ h ↦ WithTop.coe_le_coe.2 h⟩ : P →o WithTop P)

end

end HigherToposTheory.EndpointChain
