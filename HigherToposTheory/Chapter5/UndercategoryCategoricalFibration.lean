module

public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.UndercategoryPostcompLifting
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter4.FatJoinGeneral

/-!
# Undercategory maps of categorical fibrations

[HTT Lemma 5.4.5.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=454) (April 9, 2017,
printed p. 436). For a categorical fibration `p : X ⟶ Y` and a diagram `f : K ⟶ X`,
postcomposition with `p` sends `X_{f/}` to `Y_{pf/}`, and this map is again a categorical
fibration.

A lifting problem for `j : A ⟶ B` against the undercategory map is a lifting problem for
`K ⋆ j` against `p` (`hasLiftingProperty_simplicialUndercategoryPostcomp`). If `j` is a
monomorphism, then so is `K ⋆ j` (`simplicialJoin_map_mono`). If `j` is a categorical
equivalence, then so is `K ⋆ j`, by HTT Corollary 4.2.1.3.

The Book form `SimplicialMap.IsCategoricalFibration` is the printed definition of §2.2.5, and it
agrees with the shared class `SSet.categoricalFibrations` by HTT Proposition 2.2.5.8
(`SimplicialMap.isCategoricalFibration_iff_categoricalFibrations`).

The source assumes that `X` and `Y` are ∞-categories. The argument does not use this, so both
`categoricalFibrations_simplicialUndercategoryPostcomp` and
`isCategoricalFibration_simplicialUndercategoryPostcomp` hold for arbitrary simplicial sets.
-/

public section

open CategoryTheory MorphismProperty SSet
open scoped CategoryTheory.Prod

universe u

namespace HigherToposTheory

/-- The Book categorical-fibration test of §2.2.5 agrees with the shared class, because the two
notions of categorical equivalence agree (HTT Proposition 2.2.5.8). -/
theorem SimplicialMap.isCategoricalFibration_iff_categoricalFibrations {X S : SSet.{u}}
    (p : X ⟶ S) : SimplicialMap.IsCategoricalFibration p ↔ categoricalFibrations p := by
  refine ⟨fun hp A B i ⟨hi, he⟩ ↦ ?_, fun hp A B i _ hi ↦ hp i ⟨inferInstance, ?_⟩⟩
  · let : Mono i := hi
    exact hp i ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences i).2 he)
  · exact (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences i).1 hi

/-- **HTT Lemma 5.4.5.3**, for the shared categorical fibrations and arbitrary simplicial sets.
For a categorical fibration `p : X ⟶ Y` and any diagram `f : K ⟶ X`, the induced map
`X_{f/} ⟶ Y_{pf/}` is a categorical fibration. -/
theorem categoricalFibrations_simplicialUndercategoryPostcomp {K X Y : SSet.{u}} (f : K ⟶ X)
    {p : X ⟶ Y} (hp : categoricalFibrations p) :
    categoricalFibrations (simplicialUndercategoryPostcomp f p) := by
  rintro A B j ⟨hj, he⟩
  let : Mono j := hj
  exact hasLiftingProperty_simplicialUndercategoryPostcomp j f p
    (hp _ ⟨simplicialJoin_map_mono (𝟙 K) j,
      categoricalEquivalences_simplicialJoin_map (categoricalEquivalences.of_isIso (𝟙 K)) he⟩)

/-- **HTT Lemma 5.4.5.3**, for the Book categorical-fibration test of §2.2.5 and arbitrary
simplicial sets. -/
theorem isCategoricalFibration_simplicialUndercategoryPostcomp {K X Y : SSet.{u}} (f : K ⟶ X)
    {p : X ⟶ Y} (hp : SimplicialMap.IsCategoricalFibration p) :
    SimplicialMap.IsCategoricalFibration (simplicialUndercategoryPostcomp f p) :=
  (SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).2
    (categoricalFibrations_simplicialUndercategoryPostcomp f
      ((SimplicialMap.isCategoricalFibration_iff_categoricalFibrations p).1 hp))

end HigherToposTheory
