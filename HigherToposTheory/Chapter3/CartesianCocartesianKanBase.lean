module

public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter3.CartesianCategoricalFibrations
public import HigherToposTheory.Chapter3.MarkedCartesianFibrations

import LeanFormalizations.Quasicategories.CartesianInverseEdges
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.FibrationDuality
import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty
import all LeanFormalizations.Quasicategories.LastOuterHornFilling
import LeanFormalizations.Quasicategories.OneSidedFibrationsKanBase

/-!
# Cartesian and coCartesian edges over Kan bases

Over a Kan complex, Cartesian fibrations and coCartesian fibrations are both
characterized by the categorical fibration condition
([HTT Proposition 3.3.1.8, printed p. 210](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=228)).
Both classes of distinguished edges consist of the equivalences in the total
quasicategory, as used for the markings in
[HTT Remark 3.1.4.6, printed p. 162](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=180).
-/

@[expose] public section

open CategoryTheory MorphismProperty Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

variable {X S : SSet.{u}} {p : X ⟶ S}

private theorem categoricalAnodyneExtensions_op {A B : SSet.{u}} {i : A ⟶ B}
    (hi : categoricalAnodyneExtensions i) : categoricalAnodyneExtensions (opFunctor.map i) := by
  let : Mono i := hi.1
  exact ⟨inferInstanceAs (Mono (opEquivalence.functor.map i)), (categoricalEquivalences_op_iff i).2 hi.2⟩

/-- Categorical fibrations are preserved and reflected by simplicial opposition. -/
theorem categoricalFibrations_op_iff (p : X ⟶ S) :
    categoricalFibrations (opFunctor.map p) ↔ categoricalFibrations p := by
  constructor
  · intro hp A B i hi
    exact (opEquivalence.functor.hasLiftingProperty_iff_of_isEquivalence i p).1
      (hp _ (categoricalAnodyneExtensions_op hi))
  · intro hp A B i hi
    exact (opEquivalence.toAdjunction.hasLiftingProperty_iff i p).1
      (hp _ (categoricalAnodyneExtensions_op hi))

/-- The coCartesian dual of HTT Proposition 3.3.1.7 over a quasicategory base. -/
theorem IsCocartesianFibration.categoricalFibrations [S.Quasicategory]
    (hp : IsCocartesianFibration p) : categoricalFibrations p := by
  let : S.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  exact (categoricalFibrations_op_iff p).1
    (IsCartesianFibration.categoricalFibrations (show IsCartesianFibration (opFunctor.map p) from hp))

/-- **HTT Proposition 3.3.1.8(2)–(3).** Over a Kan complex, a coCartesian
fibration is precisely a categorical fibration. -/
theorem isCocartesianFibration_iff_categoricalFibrations_of_kanComplex [S.KanComplex] :
    IsCocartesianFibration p ↔ categoricalFibrations p := by
  change IsCartesianFibration (opFunctor.map p) ↔ categoricalFibrations p
  exact isCartesianFibration_iff_categoricalFibrations_of_kanComplex.trans
    (categoricalFibrations_op_iff p)

/-- Over a Kan complex, the Cartesian and coCartesian fibration conditions
coincide on the same simplicial map. -/
theorem isCartesianFibration_iff_isCocartesianFibration_of_kanComplex [S.KanComplex] :
    IsCartesianFibration p ↔ IsCocartesianFibration p :=
  isCartesianFibration_iff_categoricalFibrations_of_kanComplex.trans
    isCocartesianFibration_iff_categoricalFibrations_of_kanComplex.symm

/-- Over a Kan base, an edge of an inner fibration is Cartesian exactly when
it is an equivalence in the total quasicategory. -/
theorem isCartesianEdge_iff_invStruct_of_kanBase [S.KanComplex] (p : X ⟶ S) [InnerFibration p]
    (e : (Δ[1] : SSet.{u}) ⟶ X) :
    IsCartesianEdge p e ↔ Nonempty (Edge.mk' (yonedaEquiv e)).InvStruct := by
  let edge := Edge.mk' (yonedaEquiv e)
  have hbase : Nonempty (edge.map p).InvStruct :=
    ⟨(edge_mem_equivalenceCore_iff.1 (range_le_equivalenceCore_of_kanComplex (𝟙 S)
      (op ⦋1⦌) ⟨(edge.map p).edge, rfl⟩)).some.ofEq rfl⟩
  have h := LeanFormalizations.Quasicategories.invStruct_iff_isCartesianEdge_and_invStruct_map p edge
  have he : yonedaEquiv.symm edge.edge = e := Equiv.symm_apply_apply _ _
  rw [he] at h
  exact ⟨fun hCart ↦ h.2 ⟨(isCartesianEdge_iff_shared p e).1 hCart, hbase⟩,
    fun hInv ↦ (isCartesianEdge_iff_shared p e).2 (h.1 hInv).1⟩

/-- Over a Kan base, an edge of an inner fibration is coCartesian exactly when
it is an equivalence in the total quasicategory. -/
theorem isCocartesianEdge_iff_invStruct_of_kanBase [S.KanComplex] (p : X ⟶ S) [InnerFibration p]
    (e : (Δ[1] : SSet.{u}) ⟶ X) :
    IsCocartesianEdge p e ↔ Nonempty (Edge.mk' (yonedaEquiv e)).InvStruct := by
  let : InnerFibration (opFunctor.map p) := (innerFibration_iff _).2
    ((LeanFormalizations.Quasicategories.innerFibrations_iff_op_innerFibrations p).1
      (mem_innerFibrations p))
  change IsCartesianEdge (opFunctor.map p) (LeanFormalizations.Quasicategories.opEdgeMap e) ↔ _
  rw [isCartesianEdge_iff_invStruct_of_kanBase, LeanFormalizations.Quasicategories.opEdgeMap,
    LeanFormalizations.Quasicategories.yonedaEquiv_opEdgeMap]
  refine ⟨?_, LeanFormalizations.Quasicategories.nonempty_invStruct_op _⟩
  intro h
  obtain ⟨inv⟩ := LeanFormalizations.Quasicategories.nonempty_invStruct_op _ h
  exact ⟨(inv.map (opFunctorCompOpFunctorIso.hom.app X)).ofEq rfl⟩

/-- For a Cartesian fibration over a Kan base, the natural marking is also
the marking by the coCartesian edges of the same map. -/
theorem MarkedSSet.mem_natural_iff_isCocartesianEdge_of_kanBase [S.KanComplex]
    (hp : IsCartesianFibration p) (e : (Δ[1] : SSet.{u}) ⟶ X) :
    e ∈ (MarkedSSet.natural p hp).marked ↔ IsCocartesianEdge p e := by
  let : InnerFibration p := hp.innerFibration
  exact (MarkedSSet.mem_natural_marked_iff hp e).trans
    ((isCartesianEdge_iff_invStruct_of_kanBase p e).trans
      (isCocartesianEdge_iff_invStruct_of_kanBase p e).symm)

end HigherToposTheory
