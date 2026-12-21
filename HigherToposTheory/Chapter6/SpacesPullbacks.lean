module

public import HigherToposTheory.Chapter6.ArrowPullbacks
public import HigherToposTheory.Chapter4.SpacesLimitExistence
import Mathlib.AlgebraicTopology.SimplicialSet.Finite

/-!
# The arrow target projection of spaces

The existence of pullbacks used in HTT Lemma 6.1.3.14 is for the original
target projection on the arrows of `spaces`. Cospan shapes are degreewise
small in the universe of the underlying Kan complexes.
-/

public section

open CategoryTheory SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- The original arrow target projection of the category of spaces is a
Cartesian fibration. -/
theorem spaces_arrowTarget_isCartesianFibration :
    IsCartesianFibration (arrowEndpoint spaces.{u} 1) := by
  apply isCartesianFibration_arrowTarget_iff_cospanLimits.2
  intro p
  let : FunctorToTypes.Small.{u} (Λ[2, 2] : SSet.{u + 1}) := by
    intro d
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ((Λ[2, 2] : SSet.{u + 1}).obj d)
    exact Small.mk' (e.trans (Equiv.ulift : ULift.{u} (Fin n) ≃ Fin n).symm)
  obtain ⟨q, hq, _, hlim⟩ := exists_limitDiagram_spaces p
  let c := (simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩
  refine ⟨c, (isInfinityLimit_iff_isLimitDiagram p c).2 ?_⟩
  simpa only [c, Equiv.apply_symm_apply] using hlim

end HigherToposTheory
