module

public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

import LeanFormalizations.InfinityCosmos.LeibnizCotensor

/-!
# Cartesian Kan–Quillen monoidal model structure

[HTT Example A.3.1.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=869)
(April 9, 2017, printed p. 851). The Cartesian tensor of simplicial sets is
left Quillen in the Kan–Quillen model structure. The tensor unit is cofibrant
and the Cartesian monoidal structure has its usual internal hom.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed HomotopicalAlgebra SSet

namespace HigherToposTheory

universe u v w

/-- The original Cartesian pushout-product is a Kan–Quillen cofibration. It is
trivial if either of the supplied cofibrations is a weak equivalence. -/
theorem kanQuillen_cartesian_pushoutProduct {X X' Y Y' : SSet.{u}}
    {i : X ⟶ X'} {j : Y ⟶ Y'}
    (P : (curriedTensor SSet.{u}).PushoutObjObj i j) :
    letI := kanQuillenModelCategory.{u}
    Cofibration i → Cofibration j →
      Cofibration P.ι ∧
        (WeakEquivalence i ∨ WeakEquivalence j → trivialCofibrations SSet.{u} P.ι) := by
  let := kanQuillenModelCategory.{u}
  intro hi hj
  have mi : Mono i := (modelCategoryQuillen.cofibration_iff i).mp hi
  have mj : Mono j := (modelCategoryQuillen.cofibration_iff j).mp hj
  have hP : Cofibration P.ι :=
    (modelCategoryQuillen.cofibration_iff _).mpr (SSet.mono_pushoutProduct P)
  refine ⟨hP, fun h ↦ (mem_trivialCofibrations_iff _).mpr ⟨hP, (weakEquivalence_iff _).mpr ?_⟩⟩
  apply ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).mp ?_).2
  rcases h with h | h
  · exact anodyneExtensions_pushoutObjObjι' P
      ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences i).mpr
        ⟨mi, (weakEquivalence_iff _).mp h⟩)
  · exact anodyneExtensions_pushoutObjObjι P
      ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences j).mpr
        ⟨mj, (weakEquivalence_iff _).mp h⟩)

/-- HTT A.3.1.4. The original Kan–Quillen model of simplicial sets is monoidal
for the Cartesian product. The left Quillen tests hold on each supplied
pushout square, each tensor variable preserves colimits, the actual tensor
unit is cofibrant, and the Cartesian tensor is closed. -/
theorem kanQuillen_cartesian_monoidal_model :
    letI := kanQuillenModelCategory.{u}
    (∀ ⦃X X' Y Y' : SSet.{u}⦄ {i : X ⟶ X'} {j : Y ⟶ Y'}
      (P : (curriedTensor SSet.{u}).PushoutObjObj i j),
        Cofibration i → Cofibration j → Cofibration P.ι ∧
          (WeakEquivalence i ∨ WeakEquivalence j → trivialCofibrations SSet.{u} P.ι)) ∧
      (∀ X : SSet.{u}, PreservesColimitsOfSize.{v, w} ((curriedTensor SSet.{u}).obj X)) ∧
      (∀ Y : SSet.{u}, PreservesColimitsOfSize.{v, w} ((curriedTensor SSet.{u}).flip.obj Y)) ∧
      IsCofibrant (𝟙_ SSet.{u}) ∧ Nonempty (MonoidalClosed SSet.{u}) := by
  let := kanQuillenModelCategory.{u}
  refine ⟨fun {_ _ _ _ _ _} P ↦ kanQuillen_cartesian_pushoutProduct P,
    fun X ↦ (internalHomAdjunction₂.adj X).leftAdjoint_preservesColimits,
    fun Y ↦ ((internalHomAdjunction₂.adj Y).ofNatIsoLeft
      ((BraidedCategory.curriedBraidingNatIso SSet.{u}).app Y)).leftAdjoint_preservesColimits,
    (modelCategoryQuillen.cofibration_iff _).mpr inferInstance, ⟨inferInstance⟩⟩

end HigherToposTheory
