module

public import HigherToposTheory.Chapter3.CatInfinity
public import HigherToposTheory.Chapter3.MarkedModelTransport
public import HigherToposTheory.Chapter4.WeaklyContractibleColimits
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import LeanFormalizations.Quasicategories.OppositeCoconeFibers

/-!
# Absolute fibrancy of the naturally marked total space

[HTT Warning 3.3.4.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=237)
(April 2017, printed p. 219). The constant point diagram on the opposite
of the walking edge has the constant point as colimit. The naturally
marked total space of the classified Cartesian fibration is fibrant
over the walking edge. A Cartesian lift of its forward edge is marked
and is not an equivalence, so the total space fails absolute fibrancy.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories (opFunctor_map_const_vertex rightFibrations)
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSSet

private theorem isIso_homMk_of_edge_eq {C : SSet.{u}} [C.Quasicategory]
    {a b a' b' : C _⦋0⦌} (e : C.Edge a b) (e' : C.Edge a' b')
    (h : e.edge = e'.edge) (he : IsIso (HomotopyCategory.homMk e)) :
    IsIso (HomotopyCategory.homMk e') := by
  obtain ⟨i⟩ := (isIso_homMk_iff_nonempty_invStruct e).1 he
  exact (isIso_homMk_iff_nonempty_invStruct e').2 ⟨i.ofEq h⟩

/-- A Cartesian edge projecting to a non-equivalence obstructs absolute
fibrancy of the actual naturally marked total space. -/
theorem not_isFibrant_natural_of_noniso_projected_edge
    {X S : SSet.{u}} [S.Quasicategory] {p : X ⟶ S} (hp : IsCartesianFibration p)
    [ModelCategory MarkedSSet.{u}]
    (hF : fibrations MarkedSSet.{u} = (MarkedSSet.cofibrations ⊓ absoluteCartesianEquivalences).rlp)
    (e : (Δ[1] : SSet.{u}) ⟶ X) (he : IsCartesianEdge p e)
    (hne : ¬ IsIso (HomotopyCategory.homMk (Edge.mk' (yonedaEquiv (e ≫ p))))) :
    ¬ IsFibrant (natural p hp) := by
  have := hp.innerFibration
  intro hf
  have hterm : (MarkedSSet.cofibrations ⊓ absoluteCartesianEquivalences).rlp
      (terminal.from (natural p hp)) := by
    rwa [← hF, ← fibration_iff]
  obtain ⟨M, _, _, hF', hFib, _⟩ := exists_absoluteMarkedModelCategory.{u}
  let := M
  have hA : IsFibrant (natural p hp) := by
    rwa [isFibrant_iff, fibration_iff, hF']
  have : (natural p hp).obj.Quasicategory := ((hFib _).1 hA).1
  have hInv := ((hFib _).1 hA).2 e |>.1 ((mem_natural_marked_iff hp e).2 he)
  have hIso := (isIso_homMk_iff_nonempty_invStruct _).2 hInv
  have hImage := ((isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map p
    (Edge.mk' (yonedaEquiv e))).1 hIso).2
  apply hne
  apply isIso_homMk_of_edge_eq ((Edge.mk' (yonedaEquiv e)).map p)
  · rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, SSet.yonedaEquiv_comp]
  · exact hImage

namespace WalkingEdgeTerminalTotal

noncomputable section

abbrev Base : SSet.{u + 1} := Δ[1]
abbrev Point : SSet.{u + 1} := Δ[0]

/-- The constant terminal space label on the actual walking edge. -/
abbrev spaceLabel : Base.{u} ⟶ spaces.{u}.op :=
  SSet.const universalRightFibrationBasePoint.{u}

/-- The classifier of the total space, in the actual opposite ambient category. -/
abbrev classifier : Base.{u} ⟶ ambientOppositeCatInfinity.{u} :=
  spaceLabel.{u} ≫ spacesOppositeToAmbient.{u}

abbrev classifierVertex : ambientOppositeCatInfinity.{u} _⦋0⦌ :=
  spacesOppositeToAmbient.{u}.app (op ⦋0⦌) universalRightFibrationBasePoint.{u}

abbrev terminalCategoryVertex : catInfinity.{u} _⦋0⦌ :=
  SSet.opObjEquiv (catInfinity.oppositeIso.{u}.inv.app (op ⦋0⦌) classifierVertex.{u})

/-- The prescribed cone on the opposite walking edge in `Cat∞`. -/
abbrev terminalCone : simplicialJoin Base.{u}.op Point.{u} ⟶ catInfinity.{u} :=
  SSet.const terminalCategoryVertex.{u}

private theorem constant_edge_isIso {A C : SSet.{u + 1}} [C.Quasicategory] (x : C _⦋0⦌)
    (e : A _⦋1⦌) :
    IsIso (HomotopyCategory.homMk (Edge.mk' ((SSet.const x : A ⟶ C).app (op ⦋1⦌) e))) := by
  apply isIso_homMk_of_edge_eq (Edge.id x)
  · rw [Edge.mk'_edge, Edge.id_edge]
    change C.map (SimplexCategory.σ 0).op x =
      C.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x
    congr
    ext i
    exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
  · rw [HomotopyCategory.homMk_id]
    infer_instance

set_option maxHeartbeats 700000 in
/-- This literal constant cone is a colimit in the original `Cat∞`. -/
theorem terminalCone_isColimit : IsColimitDiagram terminalCone.{u} := by
  have hI := (isWeaklyContractible_op_iff Base.{u}).2 (isWeaklyContractible_stdSimplex ⦋1⦌)
  have hbase (e : Base.{u}.op _⦋1⦌) :
      IsIso (HomotopyCategory.homMk (Edge.mk'
        ((simplicialJoinInl _ _ ≫ terminalCone.{u}).app (op ⦋1⦌) e))) := by
    rw [SSet.comp_const]
    exact constant_edge_isIso _ e
  exact (isColimitDiagram_iff_forall_isIso_edge_of_isWeaklyContractible_of_inl
    hI terminalCone.{u} hbase).2 (constant_edge_isIso _)

set_option maxHeartbeats 700000 in
/-- The classifier is the literal opposite of the restriction of the colimit
cone, expressed in the ambient opposite category of naturally marked small
quasicategories. -/
theorem classifier_eq_op_terminalCone :
    classifier.{u} = (SSet.opFunctorCompOpFunctorIso.app Base.{u}).inv ≫
      SSet.opFunctor.map (simplicialJoinInl _ _ ≫ terminalCone.{u}) ≫
        catInfinity.oppositeIso.{u}.hom := by
  rw [SSet.comp_const]
  rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from Base.{u}.op) terminalCategoryVertex.{u},
    Functor.map_comp, opFunctor_map_const_vertex]
  simp only [SSet.comp_const, SSet.const_comp, classifier, spaceLabel]
  congr 1
  simp only [terminalCategoryVertex, Equiv.symm_apply_apply]
  exact congrFun (congrArg (fun f ↦ f.app (op ⦋0⦌)) catInfinity.oppositeIso.{u}.inv_hom_id) _ |>.symm

/-- The total is the iterated strict pullback along the inclusion of spaces and
the constant label on the walking edge. -/
abbrev Total : SSet.{u + 1} :=
  pullback ambientUniversalRestriction.{u}.hom spaceLabel.{u}

/-- The original projection to the walking edge. -/
abbrev projection : Total.{u} ⟶ Base.{u} :=
  pullback.snd ambientUniversalRestriction.{u}.hom spaceLabel.{u}

/-- The actual map from the chosen total to the original universal projection. -/
abbrev toAmbient : Total.{u} ⟶ ambientUniversalProjection.{u}.left :=
  pullback.fst ambientUniversalRestriction.{u}.hom spaceLabel.{u} ≫
    pullback.fst ambientUniversalProjection.{u}.hom spacesOppositeToAmbient.{u}

/-- The pasted square is the literal pullback for the classifier. -/
theorem isPullback_projection :
    IsPullback toAmbient.{u} projection.{u} ambientUniversalProjection.{u}.hom classifier.{u} :=
  (IsPullback.of_hasPullback _ _).paste_horiz (IsPullback.of_hasPullback _ _)

/-- The original projection is Cartesian, by its strict right-fibration restriction. -/
theorem isCartesianFibration_projection : IsCartesianFibration projection.{u} :=
  ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1
    ((isRightFibration_iff_rightFibrations _).2
      (rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
        rightFibrations_ambientUniversalRestriction.{u}))).1

/-- The point of the strict ambient restriction over the final vertex of the
walking edge. -/
def finalVertex : Point.{u} ⟶ Total.{u} :=
  pullback.lift (SSet.const ambientUniversalRestrictionPoint.{u}) (stdSimplex.δ (0 : Fin 2))
    (by rw [SSet.const_comp, ambientUniversalRestrictionPoint_projection, spaceLabel, SSet.comp_const])

/-- A selected lift of the original forward edge has precisely the prescribed
target vertex, original projection and Cartesian marking. -/
theorem exists_cartesianEdge :
    ∃ e : Base.{u} ⟶ Total.{u}, stdSimplex.δ (0 : Fin 2) ≫ e = finalVertex.{u} ∧
      e ≫ projection.{u} = 𝟙 Base.{u} ∧ IsCartesianEdge projection.{u} e := by
  apply isCartesianFibration_projection.{u}.2 (𝟙 Base.{u}) finalVertex.{u}
  rw [Category.comp_id]
  exact pullback.lift_snd _ _ _

private theorem forward_not_isIso :
    ¬ IsIso (HomotopyCategory.homMk (Edge.mk' (yonedaEquiv (𝟙 Base.{u})))) := by
  intro h
  have hBack := le_of_hom_homotopyCategory_stdSimplex
    (inv (HomotopyCategory.homMk (Edge.mk' (yonedaEquiv (𝟙 Base.{u})))))
  exact (by decide : ¬ ((1 : Fin 2) ≤ 0)) hBack

/-- **HTT Warning 3.3.4.4.** In the actual constant terminal colimit
example, the natural marking of the classified Cartesian fibration is
relatively fibrant but fails the absolute Cartesian model's fibrancy test. -/
theorem relative_fibrancy_and_absolute_failure :
    IsCartesianFibrant (MarkedSSetOver.mk (natural projection.{u} isCartesianFibration_projection) projection) ∧
      ∃ M : ModelCategory MarkedSSet.{u + 1}, letI := M
        HomotopicalAlgebra.cofibrations MarkedSSet.{u + 1} = MarkedSSet.cofibrations ∧
        weakEquivalences MarkedSSet.{u + 1} = absoluteCartesianEquivalences ∧
        fibrations MarkedSSet.{u + 1} =
          (MarkedSSet.cofibrations ⊓ absoluteCartesianEquivalences).rlp ∧
        ¬ IsFibrant (natural projection.{u} isCartesianFibration_projection) := by
  refine ⟨isCartesianFibrant_natural _ _, ?_⟩
  obtain ⟨M, hC, hW, hF, _, _⟩ := exists_absoluteMarkedModelCategory.{u + 1}
  let := M
  obtain ⟨e, _, he, hcart⟩ := exists_cartesianEdge.{u}
  have : Base.{u}.Quasicategory := quasicategory_stdSimplex 1
  exact ⟨M, hC, hW, hF, not_isFibrant_natural_of_noniso_projected_edge
    isCartesianFibration_projection hF e hcart (he.symm ▸ forward_not_isIso)⟩

end

end WalkingEdgeTerminalTotal

end HigherToposTheory.MarkedSSet
