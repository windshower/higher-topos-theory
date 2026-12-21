module

public import HigherToposTheory.Chapter3.CartesianCocartesianKanBase
public import HigherToposTheory.Chapter3.MarkedOppositeMappingSpaces
public import HigherToposTheory.Chapter3.MarkedModelTransport
import HigherToposTheory.Chapter3.CartesianEquivalenceBaseIso
import HigherToposTheory.Chapter3.OrdinaryOppositeMarkedPresheaf
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite

/-!
# The opposite of the Cartesian model over a Kan base

[HTT Remark 3.1.4.6, pp. 162–163](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=180).
Over a Kan base, the Cartesian and coCartesian markings agree. The opposite
comparison of flat mapping objects therefore identifies the original Cartesian
equivalence tests over the opposite bases. Over the point this gives the model
autoequivalence induced by taking the marked opposite.
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories (opEdgeMap)
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {S : SSet.{u}}

/-- The opposite of a naturally marked Cartesian fibration over a Kan base has
the natural Cartesian marking for the original opposite map. -/
theorem oppositeOver_natural_of_kanBase [S.KanComplex] {Z : SSet.{u}}
    (p : Z ⟶ S) (hp : IsCartesianFibration p) (hq : IsCartesianFibration (SSet.opFunctor.map p)) :
    (oppositeOver S).obj (MarkedSSetOver.mk (natural p hp) p) =
      MarkedSSetOver.mk (natural (SSet.opFunctor.map p) hq) (SSet.opFunctor.map p) := by
  let q := SSet.opFunctor.map p
  have hMark : (oppositeFunctor.obj (natural p hp)).marked = (natural q hq).marked := by
    ext e
    change unopEdge e ∈ (natural p hp).marked ↔ e ∈ (natural q hq).marked
    rw [mem_natural_iff_isCocartesianEdge_of_kanBase hp, mem_natural_marked_iff hq]
    change IsCartesianEdge q (opEdgeMap (unopEdge e)) ↔ IsCartesianEdge q e
    have he : opEdgeMap (unopEdge e) = e :=
      unopEdge_injective (unopEdge_opEdgeMap (unopEdge e))
    rw [he]
  have overEq (m n : Set ((Δ[1] : SSet.{u}) ⟶ Z.op))
      (hm : ∀ z, SSet.const z ∈ m) (hn : ∀ z, SSet.const z ∈ n) (h : m = n) :
      MarkedSSetOver.mk ⟨Z.op, m, hm⟩ q = MarkedSSetOver.mk ⟨Z.op, n, hn⟩ q := by
    subst n
    rfl
  calc
    _ = MarkedSSetOver.mk (oppositeFunctor.obj (natural p hp)) q := by
      apply congrArg Over.mk
      apply MarkedSSet.hom_ext
      change q ≫ 𝟙 S.op = q
      exact Category.comp_id _
    _ = _ := overEq _ _ _ _ hMark

private def oppositeOverCompIso (S : SSet.{u}) :
    oppositeOver S ⋙ oppositeOver S.op ⋙
      Over.map (sharp.map (SSet.opFunctorCompOpFunctorIso.hom.app S)) ≅ 𝟭 (MarkedSSetOver S) :=
  NatIso.ofComponents
    (fun X ↦ Over.isoMk (opOpIso X.left) (by
      apply MarkedSSet.hom_ext
      change SSet.opFunctorCompOpFunctorIso.hom.app X.left.obj ≫ X.hom.hom =
        (SSet.opFunctor.map (SSet.opFunctor.map X.hom.hom ≫ 𝟙 S.op) ≫ 𝟙 S.op.op) ≫
          SSet.opFunctorCompOpFunctorIso.hom.app S
      simp only [Category.comp_id]
      exact (SSet.opFunctorCompOpFunctorIso.hom.naturality X.hom.hom).symm))
    (by
      intro X Y f
      apply Over.OverMorphism.ext
      exact oppositeFunctorCompIso.hom.naturality f.left)

private theorem isCartesianEquivalence_of_oppositeOver_of_kanComplex [S.KanComplex]
    {X Y : MarkedSSetOver S} (f : X ⟶ Y)
    (hf : IsCartesianEquivalence ((oppositeOver S).map f)) : IsCartesianEquivalence f := by
  intro Z p hp
  have hq : IsCartesianFibration (SSet.opFunctor.map p) :=
    isCartesianFibration_iff_isCocartesianFibration_of_kanComplex.1 hp
  let E := MarkedSSetOver.mk (natural p hp) p
  have hTest := hf (SSet.opFunctor.map p) hq
  rw [← oppositeOver_natural_of_kanBase p hp hq] at hTest
  have hs := flatMapOverOppositeIso_precomp f E
  apply (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
  apply (categoricalEquivalences_op_iff _).1
  apply SSet.categoricalEquivalences.of_postcomp _ (flatMapOverOppositeIso X E).hom
    (SSet.categoricalEquivalences.of_isIso (flatMapOverOppositeIso X E).hom)
  rw [hs]
  exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
    hTest.categoricalEquivalences

/-- The literal opposite map preserves and reflects Cartesian equivalence over
Kan bases, using precomposition on the original flat mapping objects. -/
theorem isCartesianEquivalence_oppositeOver_iff_of_kanComplex [S.KanComplex]
    {X Y : MarkedSSetOver S} (f : X ⟶ Y) :
    IsCartesianEquivalence ((oppositeOver S).map f) ↔ IsCartesianEquivalence f := by
  refine ⟨isCartesianEquivalence_of_oppositeOver_of_kanComplex f, fun hf ↦ ?_⟩
  apply isCartesianEquivalence_of_oppositeOver_of_kanComplex
  let e := SSet.opFunctorCompOpFunctorIso.app S
  let i := oppositeOverCompIso S
  let T := oppositeOver S ⋙ oppositeOver S.op ⋙ Over.map (sharp.map e.hom)
  let W := cartesianEquivalences S
  have hN : T.map f ≫ i.hom.app Y = i.hom.app X ≫ f := i.hom.naturality f
  have hX : W (i.hom.app X) := isCartesianEquivalence_of_isIso _
  have hY : W (i.hom.app Y) := isCartesianEquivalence_of_isIso _
  have hT : W (T.map f) := W.of_postcomp _ _ hY (hN.symm ▸ W.comp_mem _ _ hX hf)
  exact (isCartesianEquivalence_map_baseIso_iff e
    ((oppositeOver S.op).map ((oppositeOver S).map f))).1 hT

/-- The coCartesian model transported by opposition has the very same weak
class as the Cartesian model over a Kan base. Their monomorphism cofibrations
and right lifting descriptions of fibrations then give the same model classes. -/
theorem cocartesianEquivalences_eq_cartesianEquivalences_of_kanComplex [S.KanComplex] :
    cocartesianEquivalences S = cartesianEquivalences S := by
  ext X Y f
  exact isCartesianEquivalence_oppositeOver_iff_of_kanComplex f

/-- Over a point, the absolute weak-equivalence class is invariant under
the actual marked opposite functor. -/
theorem absoluteCartesianEquivalences_iff_opposite {X Y : MarkedSSet.{u}} (f : X ⟶ Y) :
    absoluteCartesianEquivalences (oppositeFunctor.map f) ↔ absoluteCartesianEquivalences f := by
  refine ⟨absoluteCartesianEquivalences_of_opposite f, fun hf ↦ ?_⟩
  apply absoluteCartesianEquivalences_of_opposite
  let i := oppositeFunctorCompIso
  let W := absoluteCartesianEquivalences
  have hX : W (i.hom.app X) := isCartesianEquivalence_of_isIso (overPointFunctor.map _)
  have hY : W (i.hom.app Y) := isCartesianEquivalence_of_isIso (overPointFunctor.map _)
  have hN : oppositeFunctor.map (oppositeFunctor.map f) ≫ i.hom.app Y = i.hom.app X ≫ f :=
    i.hom.naturality f
  exact W.of_postcomp _ _ hY (hN.symm ▸ W.comp_mem _ _ hX hf)

private theorem monomorphismCofibrations_opposite_iff {X Y : MarkedSSet.{u}} (f : X ⟶ Y) :
    MarkedSSet.cofibrations (oppositeFunctor.map f) ↔ MarkedSSet.cofibrations f := by
  rw [MarkedSSet.cofibrations_iff, MarkedSSet.cofibrations_iff]
  change Mono (SSet.opFunctor.map f.hom) ↔ Mono f.hom
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  exact ⟨fun h ↦ SSet.opFunctor.mono_of_mono_map h, fun _ ↦ inferInstance⟩

/-- The marked opposite autoequivalence of the underlying category is an
autoequivalence of the original Cartesian model over the standard point:
it preserves and reflects all three model classes. -/
theorem oppositeFunctor_absoluteCartesianModelClasses [ModelCategory MarkedSSet.{u}]
    (hC : HomotopicalAlgebra.cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
    (hW : weakEquivalences MarkedSSet.{u} = absoluteCartesianEquivalences)
    {X Y : MarkedSSet.{u}} (f : X ⟶ Y) :
    (Cofibration (oppositeFunctor.map f) ↔ Cofibration f) ∧
    (WeakEquivalence (oppositeFunctor.map f) ↔ WeakEquivalence f) ∧
    (Fibration (oppositeFunctor.map f) ↔ Fibration f) := by
  have cof {A B : MarkedSSet.{u}} (i : A ⟶ B) :
      Cofibration (oppositeFunctor.map i) ↔ Cofibration i := by
    simpa only [cofibration_iff, hC] using monomorphismCofibrations_opposite_iff i
  have weq {A B : MarkedSSet.{u}} (i : A ⟶ B) :
      WeakEquivalence (oppositeFunctor.map i) ↔ WeakEquivalence i := by
    simpa only [weakEquivalence_iff, hW] using absoluteCartesianEquivalences_iff_opposite i
  have fib {A B : MarkedSSet.{u}} (p : A ⟶ B) (hp : Fibration p) :
      Fibration (oppositeFunctor.map p) := by
    let := hp
    rw [fibration_iff, ← trivialCofibrations_rlp]
    intro U V i hi
    obtain ⟨hc, hw⟩ := (mem_trivialCofibrations_iff i).1 hi
    have hP : (trivialCofibrations MarkedSSet.{u}).rlp p := by
      rw [trivialCofibrations_rlp]
      exact mem_fibrations p
    exact (hasLiftingProperty_oppositeFunctor_map_iff i p).1
      (hP _ ((mem_trivialCofibrations_iff _).2 ⟨(cof i).2 hc, (weq i).2 hw⟩))
  refine ⟨cof f, weq f, fun hp ↦ ?_, fib f⟩
  let i := oppositeFunctorCompIso
  let e : Arrow.mk (oppositeFunctor.map (oppositeFunctor.map f)) ≅ Arrow.mk f :=
    Arrow.isoMk (i.app X) (i.app Y) (i.hom.naturality f).symm
  exact (fibration_iff f).2 (((fibrations MarkedSSet.{u}).arrow_mk_iso_iff e).1
    ((fibration_iff _).1 (fib _ hp)))

end

end HigherToposTheory.MarkedSSet
