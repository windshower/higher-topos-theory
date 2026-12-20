module

public import HigherToposTheory.Chapter3.CartesianMappingSimplexBaseChange
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
import all HigherToposTheory.Chapter3.CartesianMappingSimplexBaseChange

/-!
# Associated functors from Cartesian mapping simplices

The final-product cylinder of the printed Cartesian mapping simplex over
`Δ[1]` has its prescribed diagram transition at the source and the identity
at the target. A Cartesian quasi-equivalence carries this cylinder to a
right-associated cylinder in the actual target correspondence. Restricting
a comparison to an edge gives this identification for every transition of
the original ordinal diagram.

This is the comparison between HTT Definition 5.2.1.1 and the mapping-simplex
argument in Proposition 5.2.2.6 (April 2017, printed pp. 335 and 342,
[PDF p. 353](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=353) and
[PDF p. 360](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=360)).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private theorem intervalVertexMap_eq_const (i : Fin 2) :
    cartesianMappingSimplexVertexMap.{u} i =
      SSet.const (stdSimplex.obj₀Equiv.symm i) := by
  rw [← stdSimplex_δ_rev i]
  change stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) =
    stdSimplex.map (SimplexCategory.δ i.rev)
  congr 1
  apply SimplexCategory.Hom.ext _ _
  apply OrderHom.ext
  funext x
  fin_cases x
  fin_cases i <;> decide

private abbrev vertexInclusion {n : ℕ} (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u})
    (i : Fin (n + 1)) : D.obj (op i) ⟶ cartesianMappingSimplex D :=
  (cartesianMappingSimplexVertexFiberIso D i).inv ≫ pullback.fst _ _

private theorem finalProductMap_atVertex {n : ℕ} (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u})
    (i : Fin (n + 1)) :
    lift (𝟙 (D.obj (op (Fin.last n)))) (stdSimplex.isTerminalObj₀.from _ ≫
        cartesianMappingSimplexVertexMap i) ≫ cartesianMappingSimplexFinalProductMap D =
      D.map (homOfLE (Fin.le_last i)).op ≫ vertexInclusion D i := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  let k := SimplexCategory.const d.unop ⦋0⦌ (0 : Fin 1)
  let v := SimplexCategory.const ⦋0⦌ ⦋n⦌ i
  have h : (stdSimplex.isTerminalObj₀.from (D.obj (op (Fin.last n)))).app d x =
      stdSimplex.objEquiv.symm k :=
    stdSimplex.objEquiv.injective ((SimplexCategory.eq_const_to_zero _).trans
      (Equiv.apply_symm_apply _ _).symm)
  change (cartesianMappingSimplexFinalProductMap D).app d
      (x, (stdSimplex.map v).app d ((stdSimplex.isTerminalObj₀.from _).app d x)) =
      (vertexInclusion D i).app d ((D.map (homOfLE (Fin.le_last i)).op).app d x)
  rw [h, ← stdSimplex.objEquiv_symm_comp k v, SimplexCategory.const_comp,
    cartesianMappingSimplexFinalProductMap_app, Equiv.apply_symm_apply,
    cartesianMappingSimplexVertexFiberIso_inv_fst_app]
  rfl

variable {D : (Fin 2)ᵒᵖ ⥤ SSet.{u}} {X : SSet.{u}} {p : X ⟶ (Δ[1] : SSet.{u})}
  {q : cartesianMappingSimplex D ⟶ X}

/-- The standard vertex map and the constant vertex map present the same
strict endpoint fiber. -/
def cartesianMappingSimplexIntervalFiberIso (p : X ⟶ (Δ[1] : SSet.{u})) (i : Fin 2) :
    pullback p (cartesianMappingSimplexVertexMap i) ≅ correspondenceFiber p i :=
  pullback.congrHom rfl (intervalVertexMap_eq_const i)

/-- The interval correspondence presented by a mapping-simplex quasi-equivalence.
The endpoint comparisons are its specified categorical equivalences on the
strict vertex fibers. -/
@[expose] def IsCartesianMappingSimplexQuasiEquivalence.intervalCorrespondence
    (h : IsCartesianMappingSimplexQuasiEquivalence D p q) :
    IntervalCorrespondence (D.obj (op 0)) (D.obj (op 1)) where
  total := X
  projection := p
  source := cartesianMappingSimplexFiberComparison D p q h.overBase 0 ≫ (cartesianMappingSimplexIntervalFiberIso p 0).hom
  target := cartesianMappingSimplexFiberComparison D p q h.overBase 1 ≫ (cartesianMappingSimplexIntervalFiberIso p 1).hom
  sourceEquivalence := categoricalEquivalences.comp_mem _ _ (h.fiberwise 0) (MorphismProperty.of_isIso _ _)
  targetEquivalence := categoricalEquivalences.comp_mem _ _ (h.fiberwise 1) (MorphismProperty.of_isIso _ _)

@[reassoc]
theorem cartesianMappingSimplexIntervalFiberIso_hom_fst (p : X ⟶ (Δ[1] : SSet.{u})) (i : Fin 2) :
    (cartesianMappingSimplexIntervalFiberIso p i).hom ≫ pullback.fst p
        (SSet.const (stdSimplex.obj₀Equiv.symm i)) =
      pullback.fst p (cartesianMappingSimplexVertexMap i) := by
  simp [cartesianMappingSimplexIntervalFiberIso]

private theorem intervalCorrespondence_sourceInclusion (h : IsCartesianMappingSimplexQuasiEquivalence D p q) :
    h.intervalCorrespondence.sourceInclusion = vertexInclusion D 0 ≫ q := by
  change (cartesianMappingSimplexFiberComparison D p q h.overBase 0 ≫
      (cartesianMappingSimplexIntervalFiberIso p 0).hom) ≫
    pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) = _
  simp only [Category.assoc, cartesianMappingSimplexIntervalFiberIso_hom_fst,
    cartesianMappingSimplexFiberComparison_fst, vertexInclusion]

private theorem intervalCorrespondence_targetInclusion (h : IsCartesianMappingSimplexQuasiEquivalence D p q) :
    h.intervalCorrespondence.targetInclusion = vertexInclusion D 1 ≫ q := by
  change (cartesianMappingSimplexFiberComparison D p q h.overBase 1 ≫
      (cartesianMappingSimplexIntervalFiberIso p 1).hom) ≫
    pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) = _
  simp only [Category.assoc, cartesianMappingSimplexIntervalFiberIso_hom_fst,
    cartesianMappingSimplexFiberComparison_fst, vertexInclusion]

set_option backward.isDefEq.respectTransparency false in
/-- The final-product cylinder of an interval mapping simplex, transported
by the comparison, exhibits the original transition as the associated right functor. -/
theorem IsCartesianMappingSimplexQuasiEquivalence.intervalCorrespondence_isAssociatedRight
    (h : IsCartesianMappingSimplexQuasiEquivalence D p q) :
    h.intervalCorrespondence.IsAssociatedRight (D.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)).op) := by
  let P := cartesianMappingSimplexFinalProductMap D
  have face (i : Fin 2) :
      IntervalCorrespondence.intervalFace (D.obj (op 1)) i ≫ P =
        D.map (homOfLE (Fin.le_last i)).op ≫ vertexInclusion D i := by
    have hPoint : (stdSimplex.isTerminalObj₀.from (D.obj (op (Fin.last 1))) ≫
        cartesianMappingSimplexVertexMap i) =
        (SSet.const (stdSimplex.obj₀Equiv.symm i) : D.obj (op (Fin.last 1)) ⟶ Δ[1]) := by
      rw [intervalVertexMap_eq_const, SSet.comp_const]
    change lift (𝟙 (D.obj (op (Fin.last 1)))) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
      cartesianMappingSimplexFinalProductMap D = _
    rw [← hPoint]
    exact finalProductMap_atVertex D i
  refine ⟨⟨P ≫ q, ?_, ?_, ?_⟩, ?_⟩
  · change (P ≫ q) ≫ p = _
    rw [Category.assoc, h.overBase, cartesianMappingSimplexFinalProductMap_projection]
    rfl
  · rw [← Category.assoc, face, Category.assoc, intervalCorrespondence_sourceInclusion]
  · rw [← Category.assoc, face, intervalCorrespondence_targetInclusion]
    have hId : (homOfLE (Fin.le_last (1 : Fin 2))).op = 𝟙 (op (1 : Fin 2)) := Subsingleton.elim _ _
    rw [hId]
    change (D.map (𝟙 (op (1 : Fin 2))) ≫ vertexInclusion D 1) ≫ q = vertexInclusion D 1 ≫ q
    have hMap : D.map (𝟙 (op (1 : Fin 2))) = 𝟙 _ := D.map_id _
    rw [hMap, Category.id_comp]
  · intro y
    rw [← Category.assoc]
    apply h.carriesMarked
    exact (MarkedSSet.markedCartesianMappingSimplexFinalProductMap D).map_mem
      ⟨⟨y, (lift_fst _ _).symm⟩, trivial⟩

variable {n : ℕ} {A : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}} {Y : SSet.{u}}
  {r : Y ⟶ Δ[n]} {s : cartesianMappingSimplex A ⟶ Y}

/-- Pull the comparison back along an ordinal edge and use the strict
endpoint identifications of the restricted comparison. -/
@[expose] def IsCartesianMappingSimplexQuasiEquivalence.edgeCorrespondence
    (h : IsCartesianMappingSimplexQuasiEquivalence A r s) (e : ⦋1⦌ ⟶ ⦋n⦌) :
    IntervalCorrespondence (A.obj (op (e.toOrderHom 0))) (A.obj (op (e.toOrderHom 1))) :=
  (h.restriction e).intervalCorrespondence

private theorem restrictedVertexInclusion_fst
    (h : IsCartesianMappingSimplexQuasiEquivalence A r s) (e : ⦋1⦌ ⟶ ⦋n⦌) (i : Fin 2) :
    (vertexInclusion (e.toOrderHom.toFunctor.op ⋙ A) i ≫
        cartesianMappingSimplexComparisonRestriction A r s h.overBase e) ≫
      pullback.fst r (stdSimplex.map e) =
    cartesianMappingSimplexFiberComparison A r s h.overBase (e.toOrderHom i) ≫ pullback.fst _ _ := by
  rw [Category.assoc, cartesianMappingSimplexComparisonRestriction_fst, ← Category.assoc]
  rw [cartesianMappingSimplexVertexInclusion_map, cartesianMappingSimplexFiberComparison_fst]
  rfl

/-- The initial inclusion of the edge correspondence projects to the original
quasi-equivalence's comparison at the initial vertex. -/
theorem IsCartesianMappingSimplexQuasiEquivalence.edgeCorrespondence_sourceInclusion_fst
    (h : IsCartesianMappingSimplexQuasiEquivalence A r s) (e : ⦋1⦌ ⟶ ⦋n⦌) :
    (h.edgeCorrespondence e).sourceInclusion ≫ pullback.fst r (stdSimplex.map e) =
      cartesianMappingSimplexFiberComparison A r s h.overBase (e.toOrderHom 0) ≫ pullback.fst _ _ := by
  change (h.restriction e).intervalCorrespondence.sourceInclusion ≫ _ = _
  rw [intervalCorrespondence_sourceInclusion]
  exact restrictedVertexInclusion_fst h e 0

/-- The final inclusion of the edge correspondence projects to the original
quasi-equivalence's comparison at the final vertex. -/
theorem IsCartesianMappingSimplexQuasiEquivalence.edgeCorrespondence_targetInclusion_fst
    (h : IsCartesianMappingSimplexQuasiEquivalence A r s) (e : ⦋1⦌ ⟶ ⦋n⦌) :
    (h.edgeCorrespondence e).targetInclusion ≫ pullback.fst r (stdSimplex.map e) =
      cartesianMappingSimplexFiberComparison A r s h.overBase (e.toOrderHom 1) ≫ pullback.fst _ _ := by
  change (h.restriction e).intervalCorrespondence.targetInclusion ≫ _ = _
  rw [intervalCorrespondence_targetInclusion]
  exact restrictedVertexInclusion_fst h e 1

/-- The original diagram transition is associated to the actual correspondence
over each edge of a Cartesian mapping-simplex quasi-equivalence. -/
theorem IsCartesianMappingSimplexQuasiEquivalence.edgeCorrespondence_isAssociatedRight
    (h : IsCartesianMappingSimplexQuasiEquivalence A r s) (e : ⦋1⦌ ⟶ ⦋n⦌) :
    (h.edgeCorrespondence e).IsAssociatedRight
      (A.map (homOfLE (e.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide))).op) := by
  have hMap : ((e.toOrderHom.toFunctor.op ⋙ A).map
      (homOfLE (show (0 : Fin 2) ≤ 1 by decide)).op) =
      A.map (homOfLE (e.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide))).op := by
    change A.map _ = A.map _
    exact congrArg A.map (Subsingleton.elim _ _)
  rw [← hMap]
  exact (h.restriction e).intervalCorrespondence_isAssociatedRight

end

end HigherToposTheory
