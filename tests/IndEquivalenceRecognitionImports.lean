module

import HigherToposTheory.Chapter5.IndEquivalenceRecognition

open CategoryTheory Opposite SSet HigherToposTheory
open scoped Simplicial

universe u w

namespace HigherToposTheory

-- The restriction of a `κ`-continuous equivalence `Ind_κ(C) ⟶ D` to `C` has `κ`-compact values.
example {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{w}} (hκ : κ.IsRegular) {D : SSet.{u + 1}}
    (hD : HasSmallKappaFilteredColimits.{u + 1, w, u} D κ)
    {F : (indObjects C κ : SSet.{u + 1}) ⟶ D} (hF : IsSmallKappaContinuous.{u + 1, w, u} F κ)
    (he : categoricalEquivalences F) (x) :
    IsKappaCompactObject.{u + 1, w, u} κ ((indYonedaEmbedding C κ hκ ≫ F).app (op ⦋0⦌) x) :=
  (exists_comp_kappaCompactObjects_ι_iff _).1
    ((categoricalEquivalences_iff_indYonedaEmbedding_comp hκ hD hF).1 he).2.1 x

example : List Lean.Name :=
  [``exists_comp_kappaCompactObjects_ι_iff,
    ``forall_essImage_isKappaCompactObject_iff,
    ``functionSpaceVertexEquiv_mem_kappaContinuousFunctors,
    ``categoricalEquivalences_kappaContinuousFunctors_restriction,
    ``isKappaCompactObject_indYonedaEmbedding_app,
    ``isFullyFaithful_of_indYonedaEmbedding_comp,
    ``categoricalEquivalences_iff_indYonedaEmbedding_comp]

end HigherToposTheory
