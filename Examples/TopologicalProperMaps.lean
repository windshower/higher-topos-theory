module

import HigherToposTheory.Chapter7.TopologicalProperMaps
import Mathlib.Basic.Finite.Sum
import Mathlib.Topology.Inseparable

/-!
The projection from an indiscrete two-point summand and a singleton to
two discrete points is proper. Base change by the switch of the two
points moves the two-point fiber to the other base point.
-/

open CategoryTheory Limits
open HigherToposTheory.TopologicalProperMaps

namespace TopologicalProperMapsExamples

noncomputable section

private abbrev Two := TopCat.trivial.obj Bool
private abbrev One := TopCat.discrete.obj Unit
private abbrev Base := TopCat.discrete.obj Bool
private abbrev Source := TopCat.of (Two ⊕ One)

private def sheetMap : Source ⟶ Base :=
  TopCat.ofHom ⟨Sum.elim (fun _ : Two ↦ (false : Base)) (fun _ : One ↦ (true : Base)),
    continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩⟩

private def switch : Base ⟶ Base :=
  TopCat.ofHom ⟨Bool.not, continuous_of_discreteTopology⟩

private theorem sheetMap_isUniversallyClosed : IsUniversallyClosed sheetMap := by
  have : Finite Source := inferInstanceAs (Finite (Bool ⊕ Unit))
  exact (isUniversallyClosed_iff_isProperMap sheetMap).2 sheetMap.hom.continuous.isProperMap

private def twoPointLift (x : Two) : ↑(pullback switch sheetMap : TopCat.{0}) :=
  (TopCat.pullbackIsoProdSubtype switch sheetMap).inv ⟨(true, .inl x), rfl⟩

private def onePointLift : ↑(pullback switch sheetMap : TopCat.{0}) :=
  (TopCat.pullbackIsoProdSubtype switch sheetMap).inv ⟨(false, .inr ()), rfl⟩

private theorem twoPointLift_fst (x : Two) :
    pullback.fst switch sheetMap (twoPointLift x) = true :=
  TopCat.pullbackIsoProdSubtype_inv_fst_apply switch sheetMap _

private theorem twoPointLift_snd (x : Two) :
    pullback.snd switch sheetMap (twoPointLift x) = Sum.inl x :=
  TopCat.pullbackIsoProdSubtype_inv_snd_apply switch sheetMap _

private theorem onePointLift_fst :
    pullback.fst switch sheetMap onePointLift = false :=
  TopCat.pullbackIsoProdSubtype_inv_fst_apply switch sheetMap _

private theorem onePointLift_snd :
    pullback.snd switch sheetMap onePointLift = Sum.inr () :=
  TopCat.pullbackIsoProdSubtype_inv_snd_apply switch sheetMap _

private theorem twoPointLift_continuous : Continuous twoPointLift :=
  (TopCat.pullbackIsoProdSubtype switch sheetMap).inv.hom.continuous.comp
    ((continuous_const.prodMk continuous_inl).subtype_mk _)

private theorem twoPointFiber_inseparable : Inseparable (twoPointLift false) (twoPointLift true) := by
  have : IndiscreteTopology Two := ⟨rfl⟩
  exact (Inseparable.all (α := Two) false true).map twoPointLift_continuous

private theorem twoPointFiber_distinct : twoPointLift false ≠ twoPointLift true := by
  intro h
  have hCoordinates : (Sum.inl (false : Two) : Source) = Sum.inl (true : Two) :=
    (twoPointLift_snd (false : Two)).symm.trans
      ((congrArg (pullback.snd switch sheetMap) h).trans (twoPointLift_snd (true : Two)))
  exact Bool.false_ne_true (Sum.inl.inj hCoordinates)

example :
    IsClosedMap (pullback.fst switch sheetMap) ∧
      pullback.fst switch sheetMap (twoPointLift false) = true ∧
      pullback.snd switch sheetMap (twoPointLift false) = Sum.inl false ∧
      pullback.fst switch sheetMap onePointLift = false ∧
      pullback.snd switch sheetMap onePointLift = Sum.inr () ∧
      Inseparable (twoPointLift false) (twoPointLift true) ∧
      twoPointLift false ≠ twoPointLift true := by
  have hClosed : IsClosedMap (pullback.fst switch sheetMap) :=
    sheetMap_isUniversallyClosed (pullback.snd switch sheetMap) switch
      (pullback.fst switch sheetMap) (IsPullback.of_hasPullback switch sheetMap)
  exact ⟨hClosed, twoPointLift_fst false, twoPointLift_snd false, onePointLift_fst, onePointLift_snd,
    twoPointFiber_inseparable, twoPointFiber_distinct⟩

end

end TopologicalProperMapsExamples
