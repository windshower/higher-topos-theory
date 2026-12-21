module

public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter4.OppositeLimitDiagrams
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices

import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter4.InfinityColimitComparison
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import all HigherToposTheory.Chapter5.PrintedYonedaLimits
import HigherToposTheory.Chapter5.RelativeColimitProductCones

/-!
# Limits in functor quasicategories and limits of limits

The Book proves the following two results for colimits. This file passes to opposites to state them
for limits, in the generality needed for sheaves.

* [HTT Corollary 5.1.2.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=337): if the
  diagrams of values of a diagram in `Fun(A, C)` have limits, then a cone over it is a limit cone
  exactly when its value at each vertex of `A` is one. The diagram can have any shape.
* [HTT Lemma 5.5.2.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=481): in a diagram on
  a product of two left cones, the two orders of taking limits agree.

Together they show that a pointwise limit of functors sends a given cone to a limit cone as soon
as every functor in the diagram does (`isLimitDiagram_comp_of_pointwise`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open Opposite SSet
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-- A vertex of the base of a left cone. -/
abbrev leftConeBaseVertex {K : SSet.{u}} (k : K _⦋0⦌) : (simplicialLeftCone K) _⦋0⦌ :=
  (simplicialJoinInr (Δ[0] : SSet.{u}) K).app (op ⦋0⦌) k

/-- The cone point of a left cone is the image of the vertex of the point. -/
theorem simplicialLeftConeVertex_eq (K : SSet.{u}) :
    simplicialLeftConeVertex K = (simplicialJoinInl (Δ[0] : SSet.{u}) K).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0) := by
  rw [show stdSimplex.obj₀Equiv.symm 0 = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) from
    stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)]
  rfl

private abbrev O := SSet.opFunctor.{u}

private local instance : O.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor

private local instance : PreservesLimits O.{u} :=
  SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits

/-! ### Interchange of limits -/

section Interchange

variable {X Y C : SSet.{u}}

/-- The opposite of a diagram on a product of two left cones, as a diagram on the product of the
two right cones. -/
private def oppositeProductDiagram (p : simplicialLeftCone X ⊗ simplicialLeftCone Y ⟶ C) :
    simplicialRightCone X.op ⊗ simplicialRightCone Y.op ⟶ C.op :=
  ((simplicialLeftConeOpIso X).inv ⊗ₘ (simplicialLeftConeOpIso Y).inv) ≫
    (prodComparisonIso O (simplicialLeftCone X) (simplicialLeftCone Y)).inv ≫ O.map p

private theorem lift_oppositeProductDiagram {T : SSet.{u}}
    (p : simplicialLeftCone X ⊗ simplicialLeftCone Y ⟶ C)
    {Z : SSet.{u}} (t : T ⟶ Z.op) (a : Z ⟶ simplicialLeftCone X) (b : Z ⟶ simplicialLeftCone Y)
    (a' : T ⟶ simplicialRightCone X.op) (b' : T ⟶ simplicialRightCone Y.op)
    (ha : a' ≫ (simplicialLeftConeOpIso X).inv = t ≫ O.map a)
    (hb : b' ≫ (simplicialLeftConeOpIso Y).inv = t ≫ O.map b) :
    lift a' b' ≫ oppositeProductDiagram p = t ≫ O.map (lift a b ≫ p) := by
  have h : lift a' b' ≫ ((simplicialLeftConeOpIso X).inv ⊗ₘ (simplicialLeftConeOpIso Y).inv) =
      (t ≫ O.map (lift a b)) ≫
        (prodComparisonIso O (simplicialLeftCone X) (simplicialLeftCone Y)).hom := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [prodComparisonIso_hom, Category.assoc,
        CartesianMonoidalCategory.prodComparison_fst, ← Functor.map_comp, lift_fst, tensorHom_fst,
        lift_fst_assoc, ha]
    · simp only [prodComparisonIso_hom, Category.assoc,
        CartesianMonoidalCategory.prodComparison_snd, ← Functor.map_comp, lift_snd, tensorHom_snd,
        lift_snd_assoc, hb]
  rw [oppositeProductDiagram, ← Category.assoc, h, Category.assoc, Iso.hom_inv_id_assoc,
    Category.assoc, ← Functor.map_comp]

private theorem opFunctor_map_const {A B : SSet.{u}} (b : B _⦋0⦌) :
    O.map (SSet.const b : A ⟶ B) = SSet.const (opObjEquiv.symm b) := by
  ext n x
  rfl

private theorem toPoint_comp_eq_const {A B : SSet.{u}} (y : (Δ[0] : SSet.{u}) ⟶ B) :
    stdSimplex.isTerminalObj₀.from A ≫ y = SSet.const (SSet.yonedaEquiv y) := by
  rw [show SSet.const (SSet.yonedaEquiv y) =
    stdSimplex.isTerminalObj₀.from A ≫ SSet.const (SSet.yonedaEquiv y) from
      (SSet.comp_const _ _).symm, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

private theorem quasicategory_point : (Δ[0] : SSet.{u}).Quasicategory :=
  (quasicategory_iff_of_isTerminal (𝟙 _) stdSimplex.isTerminalObj₀).2
    ⟨innerFibrations.of_isIso _⟩

private theorem oppositeCone_baseVertex (y : Y.op _⦋0⦌) :
    opObjEquiv ((simplicialLeftConeOpIso Y).inv.app (op ⦋0⦌)
      ((simplicialRightConeDiagram.app Y.op).app (op ⦋0⦌) y)) =
        leftConeBaseVertex (opObjEquiv y) :=
  congrArg opObjEquiv (ConcreteCategory.congr_hom
    (congr_app (simplicialLeftConeOpIso_inv_diagram Y) (op ⦋0⦌)) y)

private theorem oppositeCone_apex :
    opObjEquiv ((simplicialLeftConeOpIso Y).inv.app (op ⦋0⦌)
      (SSet.yonedaEquiv (simplicialRightConePoint.app Y.op))) = simplicialLeftConeVertex Y := by
  have h : simplicialRightConePoint.app Y.op ≫ (simplicialLeftConeOpIso Y).inv =
      (stdSimplex.opIso.{u} ⦋0⦌).inv ≫ O.map (simplicialLeftConePoint.app Y) := by
    rw [Iso.comp_inv_eq]
    change simplicialJoinInr Y.op Δ[0] = ((stdSimplex.opIso ⦋0⦌).inv ≫
      O.map (LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] Y)) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinOpIso Δ[0] Y).hom ≫
          simplicialJoinBifunctor.map (𝟙 Y.op ×ₘ (stdSimplex.opIso ⦋0⦌).hom)
    refine Eq.trans ?_ (congrArg (fun f : O.obj (Δ[0] : SSet.{u}) ⟶ simplicialRightCone Y.op ↦
      (stdSimplex.opIso.{u} ⦋0⦌).inv ≫ f) (Eq.trans (Category.assoc _ _ _).symm (congrArg (fun
        f : O.obj (Δ[0] : SSet.{u}) ⟶ simplicialJoin Y.op (O.obj Δ[0]) ↦ f ≫
          simplicialJoinBifunctor.map (𝟙 Y.op ×ₘ (stdSimplex.opIso.{u} ⦋0⦌).hom))
            (LeanFormalizations.Quasicategories.simplicialJoinOpIso_inl Δ[0] Y))).symm)
    exact ((Iso.inv_comp_eq _).2
      (simplicialJoinInr_naturality (𝟙 Y.op) (stdSimplex.opIso.{u} ⦋0⦌).hom)).symm
  rw [← SSet.yonedaEquiv_comp, h, SSet.yonedaEquiv_comp]
  exact congrArg (fun v ↦ opObjEquiv ((O.map (simplicialLeftConePoint.app Y)).app (op ⦋0⦌) v))
    (show SSet.yonedaEquiv (stdSimplex.opIso.{u} ⦋0⦌).inv =
      opObjEquiv.symm (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) from
        (opObjEquiv.trans stdSimplex.obj₀Equiv).injective (Subsingleton.elim (α := Fin 1) _ _))

/-- **Limits commute with limits.** Let `p` be a diagram on a product of two left cones. Suppose
that it restricts to a limit cone on the second factor at each vertex of the first cone, and to a
limit cone on the first factor at each vertex of the base of the second cone. Then it restricts
to a limit cone on the first factor at the second cone point. This is the dual of
HTT Lemma 5.5.2.3 over a point. -/
theorem isLimitDiagram_productLeftCones [C.Quasicategory]
    (p : simplicialLeftCone X ⊗ simplicialLeftCone Y ⟶ C)
    (h₁ : ∀ x : (simplicialLeftCone X) _⦋0⦌, IsLimitDiagram (K := Y)
      (lift (SSet.const x) (𝟙 (simplicialLeftCone Y)) ≫ p))
    (h₂ : ∀ y : Y _⦋0⦌, IsLimitDiagram (K := X)
      (lift (𝟙 (simplicialLeftCone X)) (SSet.const (leftConeBaseVertex y)) ≫ p)) :
    IsLimitDiagram (K := X)
      (lift (𝟙 (simplicialLeftCone X)) (SSet.const (simplicialLeftConeVertex Y)) ≫ p) := by
  let : C.op.Quasicategory := quasicategory_op
  let : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_point
  let T := stdSimplex.isTerminalObj₀.{u}
  let P := oppositeProductDiagram p
  have hq : SimplicialMap.IsCategoricalFibration (T.from C.op) :=
    (SimplicialMap.isCategoricalFibration_iff_innerFibration_of_isTerminal _ T).2
      ((quasicategory_iff_of_isTerminal _ T).1 inferInstance)
  have hrel {K : SSet.{u}} (c : simplicialRightCone K ⟶ C.op) :=
    isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal T (T.from C.op) c
  -- A slice of the opposite diagram is the opposite of a slice.
  have hfirst (x : (simplicialRightCone X.op) _⦋0⦌) :
      lift (SSet.const x) (𝟙 _) ≫ P = oppositeLimitConeDiagram (K := Y) (lift (SSet.const
        (opObjEquiv ((simplicialLeftConeOpIso X).inv.app _ x))) (𝟙 _) ≫ p) := by
    apply lift_oppositeProductDiagram
    · rw [opFunctor_map_const, SSet.const_comp, SSet.comp_const, Equiv.symm_apply_apply]
    · rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  have hsecond (y : (simplicialRightCone Y.op) _⦋0⦌) :
      lift (𝟙 _) (SSet.const y) ≫ P = oppositeLimitConeDiagram (K := X) (lift (𝟙 _) (SSet.const
        (opObjEquiv ((simplicialLeftConeOpIso Y).inv.app _ y))) ≫ p) := by
    apply lift_oppositeProductDiagram
    · rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    · rw [opFunctor_map_const, SSet.const_comp, SSet.comp_const, Equiv.symm_apply_apply]
  have h := isRelativeColimitDiagram_productRightCones (X := X.op) (Y := Y.op) (T.from C.op) hq P
    (fun (x : Δ[0] ⟶ simplicialRightCone X.op) ↦ (hrel (K := Y.op)
        (lift (T.from (simplicialRightCone Y.op) ≫ x) (𝟙 (simplicialRightCone Y.op)) ≫ P)).2 (by
      rw [toPoint_comp_eq_const (A := simplicialRightCone Y.op) x, hfirst]
      exact (isLimitDiagram_iff_isColimitDiagram_opposite _).1 (h₁ _)))
    (fun y ↦ (hrel (K := X.op) (lift (𝟙 (simplicialRightCone X.op))
        (T.from (simplicialRightCone X.op) ≫ y ≫ simplicialRightConeDiagram.app Y.op) ≫ P)).2 (by
      rw [toPoint_comp_eq_const (A := simplicialRightCone X.op)
        (y ≫ simplicialRightConeDiagram.app Y.op), hsecond, SSet.yonedaEquiv_comp]
      exact (congrArg (fun v ↦ IsColimitDiagram (oppositeLimitConeDiagram (K := X)
        (lift (𝟙 _) (SSet.const v) ≫ p))) (oppositeCone_baseVertex _)).mpr
          ((isLimitDiagram_iff_isColimitDiagram_opposite _).1 (h₂ _))))
  have h' := (hrel (K := X.op) (lift (𝟙 (simplicialRightCone X.op))
    (T.from (simplicialRightCone X.op) ≫ simplicialRightConePoint.app Y.op) ≫ P)).1 h
  rw [toPoint_comp_eq_const (A := simplicialRightCone X.op) (simplicialRightConePoint.app Y.op),
    hsecond, oppositeCone_apex] at h'
  exact (isLimitDiagram_iff_isColimitDiagram_opposite _).2 h'

end Interchange

/-! ### Preservation of one limit cone -/

/-- If a functor preserves one limit cone over a diagram, then it preserves every limit cone over
that diagram. -/
theorem isLimitDiagram_comp_of_base_eq {K C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (F : C ⟶ D) {q r : simplicialLeftCone K ⟶ C}
    (h : simplicialLeftConeDiagram.app K ≫ q = simplicialLeftConeDiagram.app K ≫ r)
    (hq : IsLimitDiagram q) (hr : IsLimitDiagram r) (hF : IsLimitDiagram (r ≫ F)) :
    IsLimitDiagram (q ≫ F) := by
  let p := simplicialLeftConeDiagram.app K ≫ r
  let P := simplicialOvercategoryPostcomp p F
  let : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory p
  let : (simplicialOvercategory (p ≫ F)).Quasicategory := quasicategory_simplicialOvercategory _
  -- A cone over `p` is a vertex of the overcategory, and postcomposition acts on such vertices.
  let v (c : simplicialLeftCone K ⟶ C) (hc : simplicialLeftConeDiagram.app K ≫ c = p) :
      (simplicialOvercategory p) _⦋0⦌ := (simplicialOvercategoryVertexEquiv p).symm ⟨c, hc⟩
  have hv (c : simplicialLeftCone K ⟶ C) (hc) :
      IsLimitDiagram c ↔ SimplicialMap.IsHFinal (v c hc) := by
    rw [← isInfinityLimit_iff_isHFinal, isInfinityLimit_iff_isLimitDiagram]
    simp only [v, Equiv.apply_symm_apply]
  have hP (c : simplicialLeftCone K ⟶ C) (hc) :
      IsLimitDiagram (c ≫ F) ↔ SimplicialMap.IsHFinal (P.app (op ⦋0⦌) (v c hc)) := by
    rw [← isInfinityLimit_iff_isHFinal, isInfinityLimit_iff_isLimitDiagram]
    have e : (simplicialOvercategoryVertexEquiv (p ≫ F) (P.app (op ⦋0⦌) (v c hc))).val = c ≫ F := by
      rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
        simplicialOvercategoryHomEquiv_postcomp, ← simplicialOvercategoryVertexEquiv_apply_val]
      exact congrArg (fun d ↦ d.val ≫ F)
        ((simplicialOvercategoryVertexEquiv p).apply_symm_apply ⟨c, hc⟩)
    exact (Iff.of_eq (congrArg (fun d ↦ IsLimitDiagram (K := K) d) e)).symm
  obtain ⟨tq⟩ := ((hv q h).1 hq).isTerminal_homotopyCategory
  obtain ⟨tr⟩ := ((hv r rfl).1 hr).isTerminal_homotopyCategory
  have e : HomotopyCategory.mk (P.app (op ⦋0⦌) (v r rfl)) ≅
      HomotopyCategory.mk (P.app (op ⦋0⦌) (v q h)) :=
    (SSet.mapHomotopyCategory P).mapIso (tr.uniqueUpToIso tq)
  exact (hP q h).2
    ((SimplicialMap.isHFinal_iff_of_homotopyCategoryIso e).1 ((hP r rfl).1 hF))

/-! ### Limits in functor quasicategories -/

section Functors

variable {A K C : SSet.{u}}

set_option backward.isDefEq.respectTransparency false in
private theorem oppositeCone_evaluation (c : simplicialLeftCone K ⟶ (ihom A).obj C)
    (a : A _⦋0⦌) :
    (oppositeLimitConeDiagram c ≫ (functorOppositeIso A C).hom) ≫
        evalAtVertex (opObjEquiv.symm a) C.op =
      oppositeLimitConeDiagram (c ≫ evalAtVertex a C) := by
  rw [Category.assoc, functorOppositeIso_evaluation]
  simp only [oppositeLimitConeDiagram, Category.assoc, CategoryTheory.Functor.map_comp]

/-- Limits of the diagrams of values give colimits of the values of the opposite diagram. -/
private theorem opposite_valueColimits (q : K ⟶ (ihom A).obj C)
    (h : ∀ a : A _⦋0⦌, ∃ c : simplicialLeftCone K ⟶ C,
      simplicialLeftConeDiagram.app K ≫ c = q ≫ evalAtVertex a C ∧ IsLimitDiagram c)
    (a : A.op _⦋0⦌) :
    ∃ c : simplicialRightCone K.op ⟶ C.op, simplicialRightConeDiagram.app K.op ≫ c =
      (O.map q ≫ (functorOppositeIso A C).hom) ≫ evalAtVertex a C.op ∧ IsColimitDiagram c := by
  obtain ⟨c, hc, hlim⟩ := h (opObjEquiv a)
  refine ⟨oppositeLimitConeDiagram c, ?_,
    (isLimitDiagram_iff_isColimitDiagram_opposite c).1 hlim⟩
  have ha := functorOppositeIso_evaluation (D := C) (opObjEquiv a)
  rw [Equiv.symm_apply_apply] at ha
  rw [oppositeLimitConeDiagram, ← Category.assoc, simplicialLeftConeOpIso_inv_diagram,
    ← Functor.map_comp, hc, Functor.map_comp, Category.assoc, ha]

set_option backward.isDefEq.respectTransparency false in
/-- **Limits in functor quasicategories are pointwise.** A cone in `Fun(A, C)` whose diagrams of
values have limits is a limit cone exactly when all its values are limit cones. -/
theorem isLimitDiagram_functor_iff [C.Quasicategory]
    (c : simplicialLeftCone K ⟶ (ihom A).obj C)
    (h : ∀ a : A _⦋0⦌, ∃ c' : simplicialLeftCone K ⟶ C,
      simplicialLeftConeDiagram.app K ≫ c' =
        (simplicialLeftConeDiagram.app K ≫ c) ≫ evalAtVertex a C ∧ IsLimitDiagram c') :
    IsLimitDiagram c ↔ ∀ a : A _⦋0⦌, IsLimitDiagram (c ≫ evalAtVertex a C) := by
  let I := functorOppositeIso A C
  let : C.op.Quasicategory := quasicategory_op
  let : ((ihom A).obj C).Quasicategory := functorSimplicialSet_quasicategory A C
  let : ((ihom A).obj C).op.Quasicategory := quasicategory_op
  let : ((ihom A.op).obj C.op).Quasicategory := functorSimplicialSet_quasicategory A.op C.op
  have hbase : simplicialRightConeDiagram.app K.op ≫ oppositeLimitConeDiagram c ≫ I.hom =
      O.map (simplicialLeftConeDiagram.app K ≫ c) ≫ I.hom := by
    rw [oppositeLimitConeDiagram, ← Category.assoc, ← Category.assoc,
      simplicialLeftConeOpIso_inv_diagram, ← Functor.map_comp]
  have hiff := isColimitDiagram_functorSimplicialSet_iff (oppositeLimitConeDiagram c ≫ I.hom)
    (fun a ↦ by
      obtain ⟨d, hd, hcolim⟩ := opposite_valueColimits _ h a
      exact ⟨d, hd.trans (congrArg (· ≫ evalAtVertex a C.op) hbase.symm), hcolim⟩)
  rw [isLimitDiagram_iff_isColimitDiagram_opposite,
    ← isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso I.hom)]
  refine hiff.trans (opObjEquiv.forall_congr fun a ↦ ?_)
  obtain ⟨a, rfl⟩ := opObjEquiv.symm.surjective a
  rw [Equiv.apply_symm_apply, isLimitDiagram_iff_isColimitDiagram_opposite,
    ← oppositeCone_evaluation]

set_option backward.isDefEq.respectTransparency false in
/-- A diagram in `Fun(A, C)` whose diagrams of values have limits has a limit cone, and the values
of that cone are limit cones. -/
theorem exists_pointwiseLimitDiagram [C.Quasicategory] (q : K ⟶ (ihom A).obj C)
    (h : ∀ a : A _⦋0⦌, ∃ c : simplicialLeftCone K ⟶ C,
      simplicialLeftConeDiagram.app K ≫ c = q ≫ evalAtVertex a C ∧ IsLimitDiagram c) :
    ∃ c : simplicialLeftCone K ⟶ (ihom A).obj C,
      simplicialLeftConeDiagram.app K ≫ c = q ∧ IsLimitDiagram c ∧
        ∀ a : A _⦋0⦌, IsLimitDiagram (c ≫ evalAtVertex a C) := by
  let I := functorOppositeIso A C
  let : C.op.Quasicategory := quasicategory_op
  let : ((ihom A).obj C).Quasicategory := functorSimplicialSet_quasicategory A C
  let : ((ihom A).obj C).op.Quasicategory := quasicategory_op
  let : ((ihom A.op).obj C.op).Quasicategory := functorSimplicialSet_quasicategory A.op C.op
  obtain ⟨d, hd, hcolim⟩ := exists_colimitDiagram_functorSimplicialSet (O.map q ≫ I.hom)
    (opposite_valueColimits q h)
  let c : simplicialLeftCone K ⟶ (ihom A).obj C :=
    O.preimage ((simplicialLeftConeOpIso K).hom ≫ d ≫ I.inv)
  have hc : oppositeLimitConeDiagram c = d ≫ I.inv := by
    rw [oppositeLimitConeDiagram, Functor.map_preimage, Iso.inv_hom_id_assoc]
  have hbase : simplicialLeftConeDiagram.app K ≫ c = q := by
    apply O.map_injective
    rw [Functor.map_comp, ← simplicialLeftConeOpIso_inv_diagram, Category.assoc]
    change simplicialRightConeDiagram.app K.op ≫ oppositeLimitConeDiagram c = _
    rw [hc, ← Category.assoc]
    exact (congrArg (· ≫ I.inv) hd).trans (by rw [Category.assoc, I.hom_inv_id, Category.comp_id])
  have hlim : IsLimitDiagram c := by
    rw [isLimitDiagram_iff_isColimitDiagram_opposite, hc]
    exact (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso I.inv) d).2 hcolim
  exact ⟨c, hbase, hlim, (isLimitDiagram_functor_iff c (by rwa [hbase])).1 hlim⟩

/-- A cone in `Fun(A, C)` is a limit cone if all its values are. No existence of limits is
assumed. -/
theorem isLimitDiagram_functor_of_pointwise [C.Quasicategory]
    (c : simplicialLeftCone K ⟶ (ihom A).obj C)
    (h : ∀ a : A _⦋0⦌, IsLimitDiagram (c ≫ evalAtVertex a C)) : IsLimitDiagram c :=
  limitDiagram_of_pointwise c h

private theorem uncurry_functionSpaceVertex (F : A ⟶ C) :
    uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A C F)) =
      fst A (Δ[0] : SSet.{u}) ≫ F := by
  have h : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  simpa only [h, Category.id_comp] using
    LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint F Δ[0]

/-- The value at `a` of the vertex of `Fun(A, C)` given by a map `F` is the value of `F`. -/
theorem evalAtVertex_app_functionSpaceVertexEquiv (F : A ⟶ C) (a : A _⦋0⦌) :
    (evalAtVertex a C).app (op ⦋0⦌) (functionSpaceVertexEquiv A C F) = F.app (op ⦋0⦌) a := by
  have h : SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A C F) ≫ evalAtVertex a C =
      SSet.const (F.app (op ⦋0⦌) a) := by
    rw [comp_evalAtVertex, uncurry_functionSpaceVertex, lift_fst_assoc, SSet.const_comp]
  have h' := congrArg SSet.yonedaEquiv h
  rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const] at h'

private theorem slice_uncurry (q : K ⟶ (ihom A).obj C) (k : K _⦋0⦌) :
    lift (𝟙 A) (SSet.const k) ≫ uncurry q =
      (functionSpaceVertexEquiv A C).symm (q.app (op ⦋0⦌) k) := by
  obtain ⟨F, hF⟩ := (functionSpaceVertexEquiv A C).surjective (q.app (op ⦋0⦌) k)
  have hk : SSet.yonedaEquiv.symm k ≫ q =
      SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A C F) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hF]
  have hs : lift (𝟙 A) (SSet.const k) =
      lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A) ≫ A ◁ SSet.yonedaEquiv.symm k := by
    rw [lift_whiskerLeft, toPoint_comp_eq_const, Equiv.apply_symm_apply]
  rw [← hF, Equiv.symm_apply_apply, hs, Category.assoc, ← uncurry_natural_left, hk,
    uncurry_functionSpaceVertex, lift_fst_assoc, Category.id_comp]

/-- **A pointwise limit of functors preserves the limit cones that all the functors preserve.**
Let `c` be a cone in `A`, and let `q` be a cone of functors `A ⟶ C` whose values are limit cones.
If every functor in the base of `q` sends `c` to a limit cone, then so does the functor at the
cone point of `q`. -/
theorem isLimitDiagram_comp_of_pointwise {L : SSet.{u}} [C.Quasicategory]
    (c : simplicialLeftCone L ⟶ A) (q : simplicialLeftCone K ⟶ (ihom A).obj C)
    (hq : ∀ x : (simplicialLeftCone L) _⦋0⦌,
      IsLimitDiagram (q ≫ evalAtVertex (c.app (op ⦋0⦌) x) C))
    (hc : ∀ k : K _⦋0⦌, IsLimitDiagram (c ≫ (functionSpaceVertexEquiv A C).symm
      (q.app (op ⦋0⦌) (leftConeBaseVertex k)))) :
    IsLimitDiagram (c ≫ (functionSpaceVertexEquiv A C).symm
      (q.app (op ⦋0⦌) (simplicialLeftConeVertex K))) := by
  have hfirst (x : (simplicialLeftCone L) _⦋0⦌) :
      lift (SSet.const x) (𝟙 (simplicialLeftCone K)) ≫ c ▷ simplicialLeftCone K ≫ uncurry q =
        q ≫ evalAtVertex (c.app (op ⦋0⦌) x) C := by
    rw [comp_evalAtVertex, lift_whiskerRight_assoc, SSet.const_comp]
  have hsecond (y : (simplicialLeftCone K) _⦋0⦌) :
      lift (𝟙 (simplicialLeftCone L)) (SSet.const y) ≫ c ▷ simplicialLeftCone K ≫ uncurry q =
        c ≫ (functionSpaceVertexEquiv A C).symm (q.app (op ⦋0⦌) y) := by
    rw [← slice_uncurry, lift_whiskerRight_assoc, comp_lift_assoc, Category.id_comp,
      Category.comp_id, SSet.comp_const]
  have h := isLimitDiagram_productLeftCones (c ▷ simplicialLeftCone K ≫ uncurry q)
    (fun x ↦ (hfirst x).symm ▸ hq x) (fun y ↦ (hsecond _).symm ▸ hc y)
  exact (hsecond _) ▸ h

end Functors

end

end HigherToposTheory
