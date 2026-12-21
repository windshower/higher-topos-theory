module

public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
public import HigherToposTheory.Chapter5.SmoothRightFibrationSections
public import Mathlib.AlgebraicTopology.ModelCategory.Over
import HigherToposTheory.Chapter1.GeometricKanLifting
import HigherToposTheory.Chapter5.DerivedQuillenAdjunction
import LeanFormalizations.Quasicategories.KanFibrationAnodyneBaseChange

/-!
# Base change of Kan–Quillen slices

The two model adjunctions used in clause (1) of
[HTT Lemma 6.1.3.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=568)
have the same middle functor, the ordinary pullback along the given map.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty
open LeanFormalizations.Quasicategories
open scoped SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.KanSliceBaseChange

noncomputable section

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

variable {X Y : SSet.{u}} (f : X ⟶ Y)

/-- Postcomposition in the original slices is left Quillen. -/
theorem postcompose_isQuillen : IsQuillenAdjunction (Over.mapPullbackAdj f) where
  map_cofibration _ _ i hi :=
    (cofibration_iff _).1
      ((cofibrations_over_iff _ _).2 ((cofibrations_over_iff _ i).1 ((cofibration_iff _).2 hi)))
  map_trivialCofibration _ _ i hi := by
    obtain ⟨hc, hw⟩ := (mem_trivialCofibrations_iff i).1 hi
    exact (mem_trivialCofibrations_iff _).2
      ⟨(cofibrations_over_iff _ _).2 ((cofibrations_over_iff _ i).1 hc),
        (weakEquivalences_over_iff _ _).2 ((weakEquivalences_over_iff _ i).1 hw)⟩

private theorem mono_pullback_map {A B : Over Y} (i : A ⟶ B) [Mono i.left] :
    Mono ((Over.pullback f).map i).left := by
  let : Mono i := Over.mono_of_mono_left i
  let : Mono ((Over.pullback f).map i) := inferInstance
  infer_instance

/-- Along a Kan fibration, the original pullback is also left Quillen, with
right adjoint the dependent product along the same map. -/
theorem pullback_isQuillen [Fibration f] :
    IsQuillenAdjunction (dependentProductAdjunction f) where
  map_cofibration _ _ i hi := by
    let : Mono i.left := (SSet.modelCategoryQuillen.cofibration_iff _).1
      ((cofibrations_over_iff _ i).1 ((cofibration_iff _).2 hi))
    exact (cofibration_iff _).1 <| (cofibrations_over_iff _ _).2
      ((SSet.modelCategoryQuillen.cofibration_iff _).2 (mono_pullback_map f i))
  map_trivialCofibration _ _ i hi := by
    obtain ⟨hc, hw⟩ := (mem_trivialCofibrations_iff i).1 hi
    have ha : SSet.anodyneExtensions i.left :=
      (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).2
        ⟨(SSet.modelCategoryQuillen.cofibration_iff _).1 ((cofibrations_over_iff _ i).1 hc),
          (weakEquivalence_iff _).1 ((weakEquivalences_over_iff _ i).1 hw)⟩
    obtain ⟨hm, he⟩ :=
      (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1
        (anodyneExtensions_slicePullback_of_kanFibration f i ha)
    exact (mem_trivialCofibrations_iff _).2
      ⟨(cofibrations_over_iff _ _).2 ((SSet.modelCategoryQuillen.cofibration_iff _).2 hm),
        (weakEquivalences_over_iff _ _).2 ((weakEquivalence_iff _).2 he)⟩

private theorem fibration_of_slice_isFibrant {S : SSet.{u}} (A : Over S) [IsFibrant A] :
    Fibration A.hom := by
  let toTerminal : A ⟶ Over.mk (𝟙 S) := Over.homMk A.hom (Category.comp_id _)
  exact (fibrations_over_iff S toTerminal).1
    ((isFibrant_iff_of_isTerminal toTerminal Over.mkIdTerminal).1 inferInstance)

private theorem slice_isFibrant_of_fibration {S : SSet.{u}} (A : Over S) [Fibration A.hom] :
    IsFibrant A := by
  let toTerminal : A ⟶ Over.mk (𝟙 S) := Over.homMk A.hom (Category.comp_id _)
  exact (isFibrant_iff_of_isTerminal toTerminal Over.mkIdTerminal).2
    ((fibrations_over_iff S toTerminal).2 (show Fibration A.hom from inferInstance))

/-- The structure map after original base change is again a Kan fibration. -/
theorem pullback_fibration (A : Over Y) [Fibration A.hom] :
    Fibration ((Over.pullback f).obj A).hom := by
  change Fibration (pullback.snd A.hom f)
  exact (fibration_iff _).2 <| (fibrations SSet.{u}).of_isPullback (IsPullback.of_hasPullback A.hom f)
    (mem_fibrations A.hom)

/-- Postcomposition along a Kan fibration stays on Kan-fibred slice objects. -/
theorem postcompose_fibration [Fibration f] (A : Over X) [Fibration A.hom] :
    Fibration ((Over.map f).obj A).hom := by
  change Fibration (A.hom ≫ f)
  infer_instance

/-- The dependent product along a Kan fibration stays on Kan-fibred slice objects. -/
theorem dependentProduct_fibration [Fibration f] (A : Over X) [Fibration A.hom] :
    Fibration ((dependentProduct f).obj A).hom := by
  let : IsFibrant A := slice_isFibrant_of_fibration A
  let := DerivedQuillenAdjunction.quillenRight_isFibrant (pullback_isQuillen f) A
  exact fibration_of_slice_isFibrant _

end

end HigherToposTheory.KanSliceBaseChange
