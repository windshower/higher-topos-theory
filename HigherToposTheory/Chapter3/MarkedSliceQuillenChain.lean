module

public import HigherToposTheory.Chapter3.CartesianMaximalMarkingLocalization
public import HigherToposTheory.Chapter3.FlatMarkingQuillenEquivalence
public import HigherToposTheory.Chapter3.ContravariantKanSliceComparison
import all HigherToposTheory.Chapter3.FlatMarkingQuillenEquivalence
import all HigherToposTheory.Chapter3.ContravariantKanSliceComparison

/-!
# The four marked-slice Quillen adjunctions

[HTT Theorem 3.1.5.1, printed pp. 163–164](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=181).
The marked Cartesian, maximal-marking, and contravariant models at adjacent
adjunctions are the same witnesses. The outside models are the actual Joyal
and Kan–Quillen slice models.
-/

public section

open CategoryTheory HomotopicalAlgebra MorphismProperty SSet

universe u

namespace HigherToposTheory.MarkedSSet

noncomputable section

variable {S : SSet.{u}}

/-- The models and the original adjunctions in HTT Theorem 3.1.5.1, with a
single choice of each intermediate model structure. -/
structure MarkedSliceQuillenChain (S : SSet.{u}) where
  cartesianModel : ModelCategory (MarkedSSetOver S)
  maximalMarkingModel : ModelCategory (MarkedSSetOver S)
  contravariantModel : ModelCategory (Over S)
  cartesianClasses : letI := cartesianModel
    HomotopicalAlgebra.cofibrations (MarkedSSetOver S) = cofibrationsOver S ∧
    weakEquivalences (MarkedSSetOver S) = cartesianEquivalences S ∧
    fibrations (MarkedSSetOver S) = (cofibrationsOver S ⊓ cartesianEquivalences S).rlp
  maximalMarkingClasses : letI := maximalMarkingModel
    HomotopicalAlgebra.cofibrations (MarkedSSetOver S) = cofibrationsOver S ∧
    weakEquivalences (MarkedSSetOver S) = maximalMarkingEquivalences S ∧
    fibrations (MarkedSSetOver S) = (cofibrationsOver S ⊓ maximalMarkingEquivalences S).rlp
  contravariantClasses : letI := contravariantModel
    HomotopicalAlgebra.cofibrations (Over S) = contravariantCofibrations S ∧
    weakEquivalences (Over S) = contravariantHEquivalences S ∧
    fibrations (Over S) = contravariantHFibrations S
  flatMarking : @IsQuillenAdjunction (Over S) (MarkedSSetOver S) _ _
    (joyalSliceModel S) cartesianModel _ _ (flatOverAdjunction S)
  markedIdentity : @IsQuillenAdjunction (MarkedSSetOver S) (MarkedSSetOver S) _ _
    cartesianModel maximalMarkingModel _ _ Adjunction.id
  forgetMarking : @IsQuillenAdjunction (MarkedSSetOver S) (Over S) _ _
    maximalMarkingModel contravariantModel _ _ (sharpOverAdjunction S)
  sliceIdentity : @IsQuillenAdjunction (Over S) (Over S) _ _
    contravariantModel (kanQuillenSliceModel S) _ _ Adjunction.id
  flatMarkingEquivalence : ∀ (_ : S.KanComplex),
    (@IsQuillenAdjunction.leftDerived _ _ _ _ (joyalSliceModel S) cartesianModel _ _ _
      flatMarking).IsEquivalence ∧
    (@IsQuillenAdjunction.rightDerived _ _ _ _ (joyalSliceModel S) cartesianModel _ _ _
      flatMarking).IsEquivalence
  forgetMarkingEquivalence :
    (@IsQuillenAdjunction.leftDerived _ _ _ _ maximalMarkingModel contravariantModel _ _ _
      forgetMarking).IsEquivalence ∧
    (@IsQuillenAdjunction.rightDerived _ _ _ _ maximalMarkingModel contravariantModel _ _ _
      forgetMarking).IsEquivalence
  sliceIdentityEquivalence : ∀ (_ : S.KanComplex),
    (@IsQuillenAdjunction.leftDerived _ _ _ _ contravariantModel (kanQuillenSliceModel S) _ _ _
      sliceIdentity).IsEquivalence ∧
    (@IsQuillenAdjunction.rightDerived _ _ _ _ contravariantModel (kanQuillenSliceModel S) _ _ _
      sliceIdentity).IsEquivalence

/-- The initial model in the chain has the three original Joyal slice classes. -/
theorem joyalSliceModelClasses (S : SSet.{u}) : letI := joyalSliceModel S
    HomotopicalAlgebra.cofibrations (Over S) = contravariantCofibrations S ∧
      weakEquivalences (Over S) = MorphismProperty.over SSet.categoricalEquivalences ∧
      fibrations (Over S) = MorphismProperty.over SSet.categoricalFibrations := by
  let := joyalSliceModel S
  refine ⟨?_, ?_, ?_⟩
  · ext X Y f
    exact (joyalSlice_cofibrations f).trans (contravariantCofibrations_iff f).symm
  · ext X Y f
    exact joyalSlice_weakEquivalences f
  · ext X Y f
    exact joyalSlice_fibrations f

private theorem sliceIdentityDerivedEquivalences [M : ModelCategory (Over S)] [S.KanComplex]
    (hC : HomotopicalAlgebra.cofibrations (Over S) = contravariantCofibrations S)
    (hW : weakEquivalences (Over S) = contravariantHEquivalences S)
    (hF : fibrations (Over S) = contravariantHFibrations S)
    (h : @IsQuillenAdjunction (Over S) (Over S) _ _ M
      (kanQuillenSliceModel S) _ _ Adjunction.id) :
    (@IsQuillenAdjunction.leftDerived _ _ _ _ M (kanQuillenSliceModel S) _ _ _ h).IsEquivalence ∧
    (@IsQuillenAdjunction.rightDerived _ _ _ _ M (kanQuillenSliceModel S) _ _ _ h).IsEquivalence := by
  have eqW : weakEquivalences (Over S) =
      @weakEquivalences (Over S) _ (kanQuillenSliceModel S).categoryWithWeakEquivalences := by
    rw [kanQuillenSlice_weakEquivalences]
    ext X Y f
    exact ⟨fun hf ↦ simplicialGeometricWeakEquivalences_of_contravariantHEquivalences f (hW ▸ hf),
      contravariant_of_geometric_of_kanComplex hC hW hF f⟩
  have hLeft := (@IsQuillenAdjunction.left_isEquivalence_iff_criterion
    _ _ _ _ M (kanQuillenSliceModel S) _ _ _ h).2 (by
    intro X Y _ _ f
    have hid : (Adjunction.id.homEquiv X Y).symm f = f := by
      rw [Adjunction.homEquiv_counit]
      simp
    rw [weakEquivalence_iff, weakEquivalence_iff, eqW, hid])
  exact ⟨hLeft, (@IsQuillenAdjunction.left_isEquivalence_iff_right
    _ _ _ _ M (kanQuillenSliceModel S) _ _ _ h).1 hLeft⟩

/-- HTT Theorem 3.1.5.1. The same actual models appear in both adjacent
Quillen adjunctions, and the specified derived functors are equivalences. -/
theorem exists_markedSliceQuillenChain (S : SSet.{u}) : Nonempty (MarkedSliceQuillenChain S) := by
  obtain ⟨M₁, _, hC₁, hW₁, hF₁, _⟩ := exists_cartesianModelCategory S
  obtain ⟨M₂, M₃, hC₂, hW₂, hC₃, hW₃, hF₃, h₂, hL₂, hR₂⟩ :=
    exists_maximalMarkingQuillenEquivalence S
  let h₀ := @isQuillenAdjunction_flatOver S M₁ hC₁ hW₁
  let h₁ := isQuillenAdjunction_cartesianMaximalMarking M₁ M₂ hC₁ hW₁ hC₂ hW₂
  let h₃ := contravariantToKanSlice (M := M₃) hC₃ hW₃
  refine ⟨{
    cartesianModel := M₁
    maximalMarkingModel := M₂
    contravariantModel := M₃
    cartesianClasses := ⟨hC₁, hW₁, hF₁⟩
    maximalMarkingClasses := ⟨hC₂, hW₂, ?_⟩
    contravariantClasses := ⟨hC₃, hW₃, hF₃⟩
    flatMarking := h₀
    markedIdentity := h₁
    forgetMarking := h₂
    sliceIdentity := h₃
    flatMarkingEquivalence := ?_
    forgetMarkingEquivalence := ⟨hL₂, hR₂⟩
    sliceIdentityEquivalence := ?_
  }⟩
  · let := M₂
    rw [← trivialCofibrations_rlp, trivialCofibrations, hC₂, hW₂]
  · intro hKan
    let := hKan
    let := M₁
    let := joyalSliceModel S
    have hLeft := h₀.left_isEquivalence_iff_criterion.2 (flatOverQuillenCriterion hW₁ hF₁ h₀)
    exact ⟨hLeft, h₀.left_isEquivalence_iff_right.1 hLeft⟩
  · intro hKan
    let := hKan
    let := M₃
    exact sliceIdentityDerivedEquivalences hC₃ hW₃ hF₃ h₃

end

end HigherToposTheory.MarkedSSet
