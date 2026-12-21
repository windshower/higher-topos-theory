module

import HigherToposTheory.Chapter1.CofibrantBousfieldGenerators
import HigherToposTheory.Chapter1.TrivialModelStructure
import Mathlib.CategoryTheory.Limits.Types.Limits

/-! The actual replacement of the inclusion `Bool ⟶ Option Bool` retains both original
values and still misses `none` under the original localization test. -/

open CategoryTheory HomotopicalAlgebra HigherToposTheory Limits MorphismProperty

namespace HigherToposTheory.Examples

noncomputable section

local instance : ModelCategory (Type 0) := trivialModelStructure _

private def includeSome : Bool ⟶ Option Bool := ↾Option.some

private def replacement := CofibrantGeneratorReplacement.ofHom includeSome

local instance : IsIso replacement.left :=
  (trivialModelStructure_weakEquivalence_iff _ _).1 inferInstance

private theorem comparison_value (b : Bool) :
    replacement.right (replacement.hom (inv replacement.left b)) = some b := by
  calc
    _ = includeSome (replacement.left (inv replacement.left b)) :=
      ConcreteCategory.congr_hom replacement.square (inv replacement.left b)
    _ = some b := congrArg includeSome (ConcreteCategory.congr_hom (IsIso.inv_hom_id replacement.left) b)

example : replacement.right (replacement.hom (inv replacement.left false)) = some false ∧
    replacement.right (replacement.hom (inv replacement.left true)) = some true :=
  ⟨comparison_value false, comparison_value true⟩

private abbrev W := weakEquivalences (Type 0)

private theorem identityInverts : W.IsInvertedBy (𝟭 (Type 0)) := by
  intro A B f hf
  exact (trivialModelStructure_weakEquivalence_iff _ f).1 ((weakEquivalence_iff f).2 hf)

private abbrev comparison := Localization.lift (𝟭 (Type 0)) identityInverts W.Q

private theorem original_not_inverted : ¬ IsIso (comparison.map (W.Q.map includeSome)) := by
  intro h
  let e := Localization.fac (𝟭 (Type 0)) identityInverts W.Q
  let : IsIso ((W.Q ⋙ comparison).map includeSome) := h
  have h' : IsIso ((𝟭 (Type 0)).map includeSome) := by
    have : IsIso ((W.Q ⋙ comparison).map includeSome ≫ e.hom.app (Option Bool)) := inferInstance
    rw [e.hom.naturality] at this
    exact IsIso.of_isIso_comp_left (e.hom.app Bool) _
  have hs : Function.Surjective includeSome := (isIso_iff_bijective includeSome).1 h' |>.2
  obtain ⟨b, hb⟩ := hs none
  exact Option.some_ne_none b hb

example : ¬ IsIso (comparison.op.map (W.Q.map replacement.hom).op) := by
  intro h
  let : IsIso (comparison.map (W.Q.map includeSome)).op :=
    (replacement.isIso_map_op_iff comparison.op).2 h
  exact original_not_inverted (isIso_of_op (comparison.map (W.Q.map includeSome)))

end
end HigherToposTheory.Examples
