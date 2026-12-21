module

import HigherToposTheory.Chapter3.SmallUniversalCartesianPullback
import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter5.FactorizationSystems
import HigherToposTheory.Chapter5.TruncatedMorphisms
import LeanFormalizations.Quasicategories.FilteredUniverse

/-! Pull back the actual universal Cartesian projection along the edge arising
from the collapse of a discrete two-element space to a point. -/

open CategoryTheory HigherToposTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

private abbrev K := (Δ[1] : SSet.{1})

private def collapse : discreteKan Bool ⟶ discreteKan PUnit :=
  discreteKanFunctor.map (↾fun _ : Bool ↦ PUnit.unit)

private def diagram : K ⟶ spaces.{0} :=
  SSet.yonedaEquiv.symm (spacesEdge collapse.hom).edge

private def label : K ⟶ ambientOppositeCatInfinity.{0} :=
  edgeOp diagram ≫ spacesOppositeToAmbient.{0}

private theorem smallBase : FunctorToTypes.Small.{0} K := by
  intro d
  let e := (uliftStdIso.{0, 1} ⦋1⦌).app d
  exact Small.mk' (e.symm.toEquiv.trans Equiv.ulift)

example : FunctorToTypes.Small.{0} (pullback ambientUniversalProjection.{0}.hom label) :=
  small_ambientUniversalPullback label smallBase

end
