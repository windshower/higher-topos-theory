module

import HigherToposTheory.Chapter1.SimplicialQuillenEquivalenceNerve
import HigherToposTheory.Chapter1.TrivialModelStructure

/-! The interchange of the two objects of an indiscrete simplicial model category
induces a categorical equivalence which interchanges two distinct nerve vertices. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  HomotopicalAlgebra Opposite Simplicial
open scoped Simplicial

namespace HigherToposTheory.Examples

noncomputable section

set_option backward.isDefEq.respectTransparency false

private inductive Two | first | second
  deriving DecidableEq

private instance : Category.{0} Two where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

private instance {X Y : Two} : Unique (X ⟶ Y) := inferInstanceAs (Unique PUnit)

private instance {X Y : Two} (f : X ⟶ Y) : IsIso f :=
  ⟨⟨default, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

private instance {J : Type} [Category J] : HasLimitsOfShape J Two where
  has_limit F := HasLimit.mk
    ⟨⟨.first, ⟨fun _ ↦ default, by intros; apply Subsingleton.elim⟩⟩,
      ⟨fun _ ↦ default, by intros; apply Subsingleton.elim,
        by intros; apply Subsingleton.elim⟩⟩

private instance {J : Type} [Category J] : HasColimitsOfShape J Two where
  has_colimit F := HasColimit.mk
    ⟨⟨.first, ⟨fun _ ↦ default, by intros; apply Subsingleton.elim⟩⟩,
      ⟨fun _ ↦ default, by intros; apply Subsingleton.elim,
        by intros; apply Subsingleton.elim⟩⟩

private instance : HasLimitsOfSize.{0,0} Two where
  has_limits_of_shape _ := inferInstance

private instance : HasColimitsOfSize.{0,0} Two where
  has_colimits_of_shape _ := inferInstance

private instance : ModelCategory Two := trivialModelStructure Two

private abbrev point : SSet.{0} := 𝟙_ SSet.{0}

private instance (K : SSet.{0}) : Unique (K ⟶ point) where
  default := isTerminalTensorUnit.from K
  uniq _ := isTerminalTensorUnit.hom_ext _ _

private instance : EnrichedOrdinaryCategory SSet.{0} Two where
  Hom _ _ := point
  id _ := 𝟙 _
  comp _ _ _ := isTerminalTensorUnit.from _
  id_comp _ _ := Subsingleton.elim _ _
  comp_id _ _ := Subsingleton.elim _ _
  assoc _ _ _ _ := Subsingleton.elim _ _
  homEquiv := Equiv.ofUnique _ _
  homEquiv_id _ := Subsingleton.elim _ _
  homEquiv_comp _ _ := Subsingleton.elim _ _

private def twoTensors : SimplicialTensorCotensor (C := Two) where
  tensor := Functor.const _
  cotensor := (Functor.const _).obj (𝟭 Two)
  tensorHom := ParametrizedAdjunction.mk'
    (fun X ↦ Adjunction.mkOfHomEquiv
      { homEquiv := fun K _ ↦ Equiv.ofUnique _ (K ⟶ point)
        homEquiv_naturality_left_symm := by intros; apply Subsingleton.elim
        homEquiv_naturality_right := by
          intro K X Y f g
          exact Subsingleton.elim (α := K ⟶ point) _ _ })
    (by
      intro X X' f K Y g
      exact Subsingleton.elim (α := K ⟶ point) _ _)
  tensorCotensor := ParametrizedAdjunction.mk'
    (fun _ ↦ Adjunction.mkOfHomEquiv
      { homEquiv := fun _ _ ↦ Equiv.ofUnique _ _
        homEquiv_naturality_left_symm := by intros; apply Subsingleton.elim
        homEquiv_naturality_right := by intros; apply Subsingleton.elim })
    (by intros; apply Subsingleton.elim)
  isIso_tensor X Y K := by
    change IsIso (X := point) (Y := (ihom K).obj point) _
    exact isIso_of_isTerminal isTerminalTensorUnit
      (isTerminalTensorUnit.isTerminalObj (ihom K)) _
  isIso_cotensor X Y K := by
    change IsIso (X := point) (Y := (ihom K).obj point) _
    exact isIso_of_isTerminal isTerminalTensorUnit
      (isTerminalTensorUnit.isTerminalObj (ihom K)) _

private theorem twoWeakEquivalence {X Y : Two} (f : X ⟶ Y) : WeakEquivalence f :=
  (trivialModelStructure_weakEquivalence_iff Two f).2 inferInstance

private theorem twoCompatible : IsSimplicialModelCategory.{0} Two := by
  refine ⟨twoTensors, ?_, ?_⟩
  · intro A B K L i j hi hj
    exact ⟨trivial⟩
  · intro A B K L i j hi hj hw
    exact (mem_trivialCofibrations_iff _).2 ⟨⟨trivial⟩, twoWeakEquivalence _⟩

private def other (x : Two) : Two := by
  cases x
  · exact Two.second
  · exact Two.first

private def swap : EnrichedFunctor SSet.{0} Two Two where
  obj := other
  map _ _ := 𝟙 _
  map_id _ := Subsingleton.elim (α := point ⟶ point) _ _
  map_comp _ _ _ := Subsingleton.elim (α := point ⊗ point ⟶ point) _ _

private def swapAdj : enrichedUnderlying swap ⊣ enrichedUnderlying swap :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun _ _ ↦ Equiv.ofUnique _ _
    homEquiv_naturality_left_symm := by intros; apply Subsingleton.elim
    homEquiv_naturality_right := by intros; apply Subsingleton.elim }

private theorem swapQuillen : IsQuillenAdjunction swapAdj :=
  ⟨by intros; trivial, by intros; exact
    (mem_trivialCofibrations_iff _).2 ⟨⟨trivial⟩, twoWeakEquivalence _⟩⟩

private theorem swapCriterion : swapQuillen.WeakEquivalenceCriterion := by
  intro X Y _ _ f
  exact ⟨fun _ ↦ twoWeakEquivalence _, fun _ ↦ twoWeakEquivalence _⟩

private theorem twoCofibrant (X : Two) : IsCofibrant X := ⟨trivial⟩

private abbrev firstBifibrant : BifibrantObject Two := ⟨.first, twoCofibrant _, ⟨trivial⟩⟩
private abbrev nerveCategory := bifibrantSimplicialCategory.{0,0,0,0} Two

example : ∃ (x y : (simplicialNerveFunctor.obj nerveCategory) _⦋0⦌),
    x ≠ y ∧
      (bifibrantRightNerveMap swapQuillen twoCofibrant).app (op ⦋0⦌) x = y ∧
      SimplicialMap.IsCategoricalEquivalence (bifibrantRightNerveMap swapQuillen twoCofibrant) := by
  let e := coherentNerveVertexEquiv nerveCategory
  let f := bifibrantRightNerveMap swapQuillen twoCofibrant
  let x := e.symm (ULift.up firstBifibrant)
  let y := f.app (op ⦋0⦌) x
  refine ⟨x, y, ?_, rfl, bifibrantRightNerveMap_isCategoricalEquivalence swapQuillen
    twoCofibrant twoCompatible twoCompatible swapCriterion⟩
  intro h
  have hy : (e y).down.obj = swap.obj (e x).down.obj :=
    bifibrantRightNerveMap_vertex swapQuillen twoCofibrant x
  have hx : e x = ULift.up firstBifibrant := e.apply_symm_apply _
  rw [← h, hx] at hy
  exact Two.noConfusion (show Two.first = Two.second from hy)

end

end HigherToposTheory.Examples
