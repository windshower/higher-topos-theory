module

public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter4.PushoutPasting
public import HigherToposTheory.Chapter5.ColimitDiagramRestriction
public import HigherToposTheory.Chapter5.ColimitFunctorLimitDiagrams
public import HigherToposTheory.Chapter5.Filtered
public import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward

import all HigherToposTheory.Chapter5.ColimitDiagramRestriction
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter5.TruncatedMorphisms
import all HigherToposTheory.Chapter5.PrintedYonedaLimits

/-!
# Left exact filtered colimits in functor categories

[HTT Example 7.3.4.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=787)
forms filtered colimits and finite limits in the actual functor category.

Let colimits of shape `I` in `C` be left exact. If the functors `F_i : A ⟶ C` all send a finite
cone in `A` to a limit cone, then so does their pointwise colimit
(`LeftExactColimit.isLimitDiagram_comp_of_pointwise_colimitDiagram`). In particular a pointwise
colimit of pullback squares is a pullback square
(`LeftExactColimit.isPullbackSquare_colimitConeApex`).
-/

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

namespace FunctorFilteredColimits

/-- Exchange the first two factors, retaining the parameter as the last factor. -/
private def factorExchange (A B T : SSet.{u}) : A ⊗ (B ⊗ T) ⟶ B ⊗ (A ⊗ T) :=
  lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _))

private def exchange (A B C : SSet.{u}) :
    (ihom A).obj ((ihom B).obj C) ⟶ (ihom B).obj ((ihom A).obj C) :=
  curry (curry (factorExchange A B _ ≫ uncurry (uncurry (𝟙 _))))

set_option backward.isDefEq.respectTransparency false in
private theorem exchange_uncurry {A B C T : SSet.{u}}
    (f : T ⟶ (ihom A).obj ((ihom B).obj C)) :
    uncurry (uncurry (f ≫ exchange A B C)) =
      factorExchange A B T ≫ uncurry (uncurry f) := by
  let D := (ihom A).obj ((ihom B).obj C)
  have h :
      (A ◁ (B ◁ f)) ≫ factorExchange A B D =
        factorExchange A B T ≫ (B ◁ (A ◁ f)) := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro p
    rfl
  have hf : (A ◁ f) ≫ uncurry (𝟙 D) = uncurry f := by
    rw [← uncurry_natural_left, Category.comp_id]
  rw [uncurry_natural_left, exchange, uncurry_curry, uncurry_natural_left, uncurry_curry,
    ← Category.assoc, h, Category.assoc, ← uncurry_natural_left, hf]

set_option backward.isDefEq.respectTransparency false in
private theorem exchange_inverse (A B C : SSet.{u}) :
    exchange A B C ≫ exchange B A C = 𝟙 _ := by
  apply uncurry_injective
  apply uncurry_injective
  rw [exchange_uncurry, exchange, uncurry_curry, uncurry_curry, ← Category.assoc]
  have he : factorExchange B A _ ≫ factorExchange A B _ =
      (𝟙 (B ⊗ (A ⊗ (ihom A).obj ((ihom B).obj C)))) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [factorExchange]
    · apply CartesianMonoidalCategory.hom_ext <;> simp [factorExchange]
  rw [he, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem exchange_eval {A B C : SSet.{u}} (b : B _⦋0⦌) :
    exchange A B C ≫ evalAtVertex b ((ihom A).obj C) = (ihom A).map (evalAtVertex b C) := by
  apply uncurry_injective
  rw [comp_evalAtVertex, uncurry_natural_left, exchange, uncurry_curry, uncurry_curry,
    ← Category.id_comp ((ihom A).map (evalAtVertex b C)), uncurry_natural_right,
    comp_evalAtVertex, ← Category.assoc]
  congr 1
set_option backward.isDefEq.respectTransparency false in
private theorem exchange_pre {A B B' C : SSet.{u}} (i : B' ⟶ B) :
    exchange A B C ≫ (pre i).app ((ihom A).obj C) =
      (ihom A).map ((pre i).app C) ≫ exchange A B' C := by
  apply uncurry_injective
  apply uncurry_injective
  let D := (ihom A).obj ((ihom B).obj C)
  have h :
      (A ◁ (i ▷ D)) ≫ factorExchange A B D =
        factorExchange A B' D ≫ (i ▷ (A ⊗ D)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [factorExchange]
    · apply CartesianMonoidalCategory.hom_ext <;> simp [factorExchange]
  have hRight : uncurry ((ihom A).map ((pre i).app C)) =
      uncurry (𝟙 D) ≫ (pre i).app C := by
    rw [← uncurry_natural_right, Category.id_comp]
  have hLeft :
      uncurry (uncurry (exchange A B C ≫ (pre i).app ((ihom A).obj C))) =
        (A ◁ (i ▷ D)) ≫ factorExchange A B D ≫ uncurry (uncurry (𝟙 D)) := by
    rw [uncurry_pre_app, uncurry_natural_left, exchange, uncurry_curry, uncurry_curry]
  rw [hLeft, exchange_uncurry, hRight, uncurry_pre_app, ← Category.assoc, h, Category.assoc]

private theorem finite_op {K : SSet.{u}} [K.Finite] : K.op.Finite :=
  ⟨Finite.of_injective _ (SSet.N.opEquiv (X := K)).injective⟩

set_option backward.isDefEq.respectTransparency false in
private theorem admitsFiniteLimits_functor (S C : SSet.{u}) [C.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) : AdmitsFiniteColimits ((ihom S).obj C).op := by
  apply (admitsFiniteColimits_iff_exists_isInfinityColimit _).2
  intro K _ p
  let D := (ihom S).obj C
  let e := functorOppositeIso S C
  let : C.op.Quasicategory := quasicategory_op
  let : D.Quasicategory := functorSimplicialSet_quasicategory S C
  let : D.op.Quasicategory := quasicategory_op
  let : ((ihom S.op).obj C.op).Quasicategory := functorSimplicialSet_quasicategory S.op C.op
  obtain ⟨q, hq, hColim⟩ := exists_colimitDiagram_functorSimplicialSet (p ≫ e.hom)
    (fun v ↦ hC K ((p ≫ e.hom) ≫ evalAtVertex v C.op))
  refine ⟨(simplicialUndercategoryVertexEquiv p).symm ⟨q ≫ e.inv, ?_⟩,
    (isInfinityColimit_iff_isColimitDiagram _ _).2 ?_⟩
  · change (simplicialRightConeDiagram.app K) ≫ (q ≫ e.inv) = p
    rw [← Category.assoc, hq, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · rw [Equiv.apply_symm_apply]
    exact (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv) q).2 hColim

set_option backward.isDefEq.respectTransparency false in
private theorem isFiniteLimitDiagram_functor_iff {S C K : SSet.{u}} [C.Quasicategory]
    [K.Finite] (hC : AdmitsFiniteColimits C.op) (q : simplicialLeftCone K ⟶ (ihom S).obj C) :
    IsLimitDiagram q ↔ ∀ s : S _⦋0⦌, IsLimitDiagram (q ≫ evalAtVertex s C) := by
  refine ⟨?_, limitDiagram_of_pointwise q⟩
  intro hq s
  let D := (ihom S).obj C
  let e := functorOppositeIso S C
  let : C.op.Quasicategory := quasicategory_op
  let : D.Quasicategory := functorSimplicialSet_quasicategory S C
  let : D.op.Quasicategory := quasicategory_op
  let : ((ihom S.op).obj C.op).Quasicategory := functorSimplicialSet_quasicategory S.op C.op
  let : K.op.Finite := finite_op
  let q' := oppositeLimitConeDiagram q ≫ e.hom
  have hq' : IsColimitDiagram q' :=
    (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom) _).2
        ((isLimitDiagram_iff_isColimitDiagram_opposite q).1 hq)
  have hs := (isColimitDiagram_functorSimplicialSet_iff q'
      (fun v ↦ hC K.op _)).1 hq' (opObjEquiv.symm s)
  change IsColimitDiagram ((oppositeLimitConeDiagram q ≫ e.hom) ≫
    evalAtVertex (opObjEquiv.symm s) C.op) at hs
  rw [Category.assoc, functorOppositeIso_evaluation] at hs
  apply (isLimitDiagram_iff_isColimitDiagram_opposite _).2
  simpa only [oppositeLimitConeDiagram, Category.assoc, Functor.map_comp] using hs

/-- A left exact colimit functor, given by a simplicial section of the
restriction from the actual category of colimit cones. -/
structure LeftExactColimit (I C : SSet.{u}) where
  chooseCone : functorSimplicialSet I C ⟶ (colimitDiagrams I C : SSet.{u})
  restrict_chooseCone : chooseCone ≫ colimitDiagramRestriction I C = 𝟙 _
  leftExact : IsLeftExact (colimitFunctorFromSection chooseCone)

/-- **Left exact colimits of functors preserve the finite limit cones that all the functors
preserve.** Let `c` be a finite cone in `A`, and let `q : I▹ ⟶ Fun(A, C)` be a cone of functors
whose values at the objects of `c` are colimit cones. If every functor in the base of `q` sends `c`
to a limit cone, then so does the functor at the cone point of `q`. -/
theorem LeftExactColimit.isLimitDiagram_comp_of_pointwise_colimitDiagram
    {I C A K : SSet.{u}} [C.Quasicategory] [K.Finite] (L : LeftExactColimit I C)
    (c : simplicialLeftCone K ⟶ A) (q : simplicialRightCone I ⟶ (ihom A).obj C)
    (hq : ∀ x : (simplicialLeftCone K) _⦋0⦌,
      IsColimitDiagram (q ≫ evalAtVertex (c.app (op ⦋0⦌) x) C))
    (hc : ∀ i : I _⦋0⦌, IsLimitDiagram (c ≫ (functionSpaceVertexEquiv A C).symm
      ((simplicialRightConeDiagram.app I ≫ q).app (op ⦋0⦌) i))) :
    IsLimitDiagram (c ≫ (functionSpaceVertexEquiv A C).symm (colimitConeApex q)) :=
  isLimitDiagram_comp_of_colimitFunctorFromSection L.restrict_chooseCone
    (fun _ ht ↦ L.leftExact.isLimitDiagram_postcomp inferInstance ht) c q hq hc

/-- If colimits of shape `I` in `C` are left exact, then a pointwise colimit of shape `I` of
functors sends a square to a pullback square whenever all the functors do. -/
theorem LeftExactColimit.isPullbackSquare_comp_of_pointwise_colimitDiagram
    {I C A : SSet.{u}} [C.Quasicategory] (L : LeftExactColimit I C)
    (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ A) (q : simplicialRightCone I ⟶ (ihom A).obj C)
    (hq : ∀ x : ((Δ[1] : SSet.{u}) ⊗ Δ[1] : SSet.{u}) _⦋0⦌,
      IsColimitDiagram (q ≫ evalAtVertex (s.app (op ⦋0⦌) x) C))
    (hs : ∀ i : I _⦋0⦌, IsPullbackSquare (s ≫ (functionSpaceVertexEquiv A C).symm
      ((simplicialRightConeDiagram.app I ≫ q).app (op ⦋0⦌) i))) :
    IsPullbackSquare (s ≫ (functionSpaceVertexEquiv A C).symm (colimitConeApex q)) :=
  L.isLimitDiagram_comp_of_pointwise_colimitDiagram
    (K := (horn 2 (2 : Fin 3) : SSet.{u})) (horn22LeftConeIsoSquare.hom ≫ s) q
    (fun _ ↦ hq _) hs

/-- If colimits of shape `I` in `C` are left exact, then a pointwise colimit of shape `I` of
pullback squares is a pullback square. -/
theorem LeftExactColimit.isPullbackSquare_colimitConeApex
    {I C : SSet.{u}} [C.Quasicategory] (L : LeftExactColimit I C)
    (q : simplicialRightCone I ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C)
    (hq : ∀ x, IsColimitDiagram (q ≫ evalAtVertex x C))
    (hs : ∀ i : I _⦋0⦌, IsPullbackSquare ((functionSpaceVertexEquiv _ C).symm
      ((simplicialRightConeDiagram.app I ≫ q).app (op ⦋0⦌) i))) :
    IsPullbackSquare ((functionSpaceVertexEquiv _ C).symm (colimitConeApex q)) := by
  simpa only [Category.id_comp] using
    L.isPullbackSquare_comp_of_pointwise_colimitDiagram (𝟙 _) q (fun _ ↦ hq _)
      (by simpa only [Category.id_comp] using hs)

/-- Filtered colimits are left exact, with smallness measured in the
indexing universe. -/
@[expose] def HasLeftExactFilteredColimits (C : SSet.{u}) : Prop :=
  ∀ (I : SSet.{u}) [FunctorToTypes.Small.{v} I], IsFiltered I → Nonempty (LeftExactColimit I C)

set_option backward.isDefEq.respectTransparency false in
private theorem vertexEquiv_post {A C D : SSet.{u}}
    (v : (functorSimplicialSet A C) _⦋0⦌) (f : C ⟶ D) :
    functorSimplicialSetVertexEquiv A D (((ihom A).map f).app (op ⦋0⦌) v) =
      functorSimplicialSetVertexEquiv A C v ≫ f := by
  have h (T : SSet.{u}) (w : (functorSimplicialSet A T) _⦋0⦌) :
      functionSpaceVertexEquiv A T (functorSimplicialSetVertexEquiv A T w) = w :=
    (functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv A T _).symm.trans
      ((functorSimplicialSetVertexEquiv A T).symm_apply_apply w)
  apply (functionSpaceVertexEquiv A D).injective
  rw [h, ← functionSpaceVertexEquiv_post, h]

set_option backward.isDefEq.respectTransparency false in
/-- Applying the actual colimit functor pointwise carries the left exact
colimit of a given shape to the functor category. -/
theorem LeftExactColimit.exists_functorCategory {I C : SSet.{u}} [C.Quasicategory]
    (L : LeftExactColimit I C) (S : SSet.{u}) (hC : AdmitsFiniteColimits C.op) :
    ∃ M : LeftExactColimit I ((ihom S).obj C), ∀ s : S _⦋0⦌,
      colimitFunctorFromSection M.chooseCone ≫ evalAtVertex s C =
        (ihom I).map (evalAtVertex s C) ≫ colimitFunctorFromSection L.chooseCone := by
  let D := (ihom S).obj C
  let J := simplicialRightCone I
  let j : I ⟶ J := simplicialJoinInl I (Δ[0] : SSet.{u})
  let c : (ihom I).obj C ⟶ (ihom J).obj C := L.chooseCone ≫ (colimitDiagrams I C).ι
  let gamma : (ihom I).obj D ⟶ (ihom J).obj D :=
    exchange I S C ≫ (ihom S).map c ≫ exchange S J C
  let : D.Quasicategory := functorSimplicialSet_quasicategory S C
  let : ((ihom I).obj D).Quasicategory := functorSimplicialSet_quasicategory I D
  have hCSection : c ≫ (pre j).app C = 𝟙 _ := by
    rw [show c ≫ (pre j).app C = L.chooseCone ≫ colimitDiagramRestriction I C from
      Category.assoc _ _ _]
    exact L.restrict_chooseCone
  have hGamma : gamma ≫ (pre j).app D = 𝟙 _ := by
    change (exchange I S C ≫ (ihom S).map c ≫ exchange S J C) ≫ (pre j).app D = 𝟙 _
    rw [Category.assoc, Category.assoc, exchange_pre j, ← Category.assoc ((ihom S).map c),
      ← CategoryTheory.Functor.map_comp, hCSection, CategoryTheory.Functor.map_id,
      Category.id_comp, exchange_inverse]
  have hGammaEval (s : S _⦋0⦌) :
      gamma ≫ (ihom J).map (evalAtVertex s C) =
        (exchange I S C ≫ evalAtVertex s ((ihom I).obj C)) ≫ c := by
    change (exchange I S C ≫ (ihom S).map c ≫ exchange S J C) ≫
      (ihom J).map (evalAtVertex s C) = _
    have he : exchange S J C ≫ (ihom J).map (evalAtVertex s C) =
        evalAtVertex s ((ihom J).obj C) := by
      rw [← exchange_eval (A := J) s, ← Category.assoc, exchange_inverse, Category.id_comp]
    simp only [Category.assoc, he, ihom_map_comp_evalAtVertex]
  have hColimit : Subcomplex.range gamma ≤ colimitDiagrams I D := by
    apply range_le_fullSubcategory_of_vertices
    intro v
    change IsColimitDiagram (functorSimplicialSetVertexEquiv J D (gamma.app (op ⦋0⦌) v))
    apply colimitDiagram_of_pointwise
    intro s
    rw [← vertexEquiv_post (A := J) (C := D) (D := C)]
    have hs := ConcreteCategory.congr_hom (congr_app (hGammaEval s) (op ⦋0⦌)) v
    change (IsColimitDiagram (functorSimplicialSetVertexEquiv J C
      ((gamma ≫ (ihom J).map (evalAtVertex s C)).app (op ⦋0⦌) v)))
    rw [hs]
    exact (mem_colimitDiagrams_vertex _).1
      ((L.chooseCone.app (op ⦋0⦌) ((exchange I S C ≫ evalAtVertex s ((ihom I).obj C)).app
        (op ⦋0⦌) v)).property)
  let choice := Subcomplex.lift gamma hColimit
  have hApex :
      colimitFunctorFromSection choice =
        exchange I S C ≫ (ihom S).map (colimitFunctorFromSection L.chooseCone) := by
    rw [colimitFunctor_eq_apex, ← Category.assoc]
    change (choice ≫ (colimitDiagrams I D).ι) ≫ evalAtVertex (coneApex I) D = _
    rw [Subcomplex.lift_ι]
    change (exchange I S C ≫ (ihom S).map c ≫ exchange S J C) ≫
      evalAtVertex (coneApex I) D = _
    rw [Category.assoc, Category.assoc, exchange_eval (A := S) (coneApex I),
      ← CategoryTheory.Functor.map_comp, colimitFunctor_eq_apex, ← Category.assoc L.chooseCone]
  have hEval (s : S _⦋0⦌) :
      colimitFunctorFromSection choice ≫ evalAtVertex s C =
        (ihom I).map (evalAtVertex s C) ≫ colimitFunctorFromSection L.chooseCone := by
    rw [hApex, Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc, exchange_eval s]
  refine ⟨⟨choice, ?_, ?_⟩, hEval⟩
  · rw [colimitDiagramRestriction_eq, ← Category.assoc, Subcomplex.lift_ι]
    exact hGamma
  · have hD := admitsFiniteLimits_functor S C hC
    apply (isLeftExact_iff_preservesFiniteLimitDiagrams (admitsFiniteLimits_functor I D hD) _).2
    intro K _ q hq
    apply (isFiniteLimitDiagram_functor_iff hC _).2
    intro s
    rw [Category.assoc, hEval s, ← Category.assoc]
    apply IsLeftExact.isLimitDiagram_postcomp L.leftExact inferInstance
    apply (isFiniteLimitDiagram_functor_iff hC _).2
    intro i
    rw [Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc]
    exact (isFiniteLimitDiagram_functor_iff hC _).1
      ((isFiniteLimitDiagram_functor_iff hD q).1 hq i) s

/-- **HTT 7.3.4.5.** Left exact filtered colimits are inherited by
the functor category out of any simplicial set. Presentability is used
through the finite limits supplied by the target. -/
theorem hasLeftExactFilteredColimits_functorCategory (S C : SSet.{u}) [C.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) (h : HasLeftExactFilteredColimits.{u, v} C) :
    HasLeftExactFilteredColimits.{u, v} ((ihom S).obj C) := by
  intro I _ hI
  obtain ⟨L⟩ := h I hI
  obtain ⟨M, _⟩ := L.exists_functorCategory S hC
  exact ⟨M⟩

end FunctorFilteredColimits

end

end HigherToposTheory
