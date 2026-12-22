module

import HigherToposTheory.Chapter3.EnrichedModel.EnrichedLaxPerfectness
import HigherToposTheory.Chapter1.TrivialModelStructure
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Monoidal.Closed.Types

/-!
# A filtered enriched comparison moving two arrows

The arrows between the two objects of a walking enriched category are the
two Booleans. The comparison is the identity at zero and interchanges the
arrows at every positive stage. Its target transition from zero to one is
the original nonidentity enriched functor.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty
open HigherToposTheory HigherToposTheory.EnrichedModel
open HigherToposTheory.EnrichedModel.FilteredEnrichedColimits

namespace EnrichedLaxPerfectnessExamples

attribute [local instance] enrichedCategory

noncomputable section

private abbrev V := Type
local instance : ModelCategory V := trivialModelStructure V

local instance : (weakEquivalences V).IsStableUnderFilteredColimits.{0,0} := by
  change (isomorphisms V).IsStableUnderFilteredColimits
  infer_instance

private abbrev L := 𝟭 V
local instance : L.IsLocalization (weakEquivalences V) :=
  Functor.IsLocalization.for_id _ (by rfl)

private abbrev A : EnrichedCat.{0,1,0} V := walkingArrow Bool

private def swap : A ⟶ A := walkingArrowMap (↾Bool.not)

private instance : IsIso swap := by
  have h : swap ≫ swap = 𝟙 A := by
    apply WalkingArrow.ext Bool (F := swap ≫ swap) (G := 𝟙 A) rfl rfl
    ext a
    change Bool.not (Bool.not a) = a
    exact Bool.not_not a
  exact ⟨⟨swap, h, h⟩⟩

private def phase (n : ℕ) : A ≅ A :=
  if n = 0 then Iso.refl _ else asIso swap

private def moving : ℕ ⥤ EnrichedCat.{0,1,0} V where
  obj _ := A
  map {i j} _ := (phase i).inv ≫ (phase j).hom
  map_id i := (phase i).inv_hom_id
  map_comp f g := by simp

private abbrev stationary : ℕ ⥤ EnrichedCat.{0,1,0} V := (Functor.const ℕ).obj A

private def comparison : stationary ⟶ moving where
  app n := (phase n).hom
  naturality i j f := by
    change 𝟙 A ≫ (phase j).hom = (phase i).hom ≫ (phase i).inv ≫ (phase j).hom
    simp

example :
    enrichedWeakEquivalencesAlong L (filteredComparison comparison) ∧
    stageLeg stationary 1 ≫ filteredComparison comparison = comparison.app 1 ≫ stageLeg moving 1 ∧
    (comparison.app 1).map WalkingArrow.Obj.source WalkingArrow.Obj.target false = true ∧
    (comparison.app 0).map WalkingArrow.Obj.source WalkingArrow.Obj.target false = false := by
  refine ⟨filteredComparison_weakEquivalenceAlong comparison L (fun j ↦ ?_),
    filteredComparison_fac comparison 1, ?_, ?_⟩
  · exact enrichedWeakEquivalencesAlong_containsIsomorphisms L _ (phase j).isIso_hom
  · rfl
  · rfl

end

end EnrichedLaxPerfectnessExamples
