module

import HigherToposTheory.Chapter7.StrictSheafGlobalSections

/-!
A `module` import of `HigherToposTheory.Chapter7.StrictSheafGlobalSections` exposes its public
declarations. The theorem applies to paracompact Hausdorff spaces, and it takes the sheaf condition
in the strict form.
-/

open CategoryTheory HigherToposTheory Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

example : List Lean.Name :=
  [``IsNConnective.isLocallyConnective, ``IsNConnective.nonempty_obj_top_of_hasCoveringDimLE,
    ``IsNConnective.nonempty_edge_of_hasCoveringDimLE,
    ``nonempty_edge_iff_nonempty_sheafSections_top]

private theorem isSheaf_of_strict {X : Type u} [TopologicalSpace X] {F : (Opens X)ᵒᵖ ⥤ SSet.{u}}
    (hF : ∀ V, (F.obj V).KanComplex) (hs : IsSimplicialPresheafSheaf (openCoverCoverage id) F) :
    IsSheaf (strictPresheafDiagramOfSpace F hF) :=
  (isSimplicialPresheafSheaf_iff_isSheaf _ F hF).1 hs

-- The strict sheaf condition and the Hausdorff separation axiom suffice.
example {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {n : ℕ}
    (hX : HasCoveringDimLE X n) (F : (Opens X)ᵒᵖ ⥤ SSet.{u}) (hF : ∀ V, (F.obj V).KanComplex)
    (hs : IsSimplicialPresheafSheaf (openCoverCoverage id) F)
    {t : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌} (ht : IsFinal _ t)
    (f : Edge (sheafOfDiagram _ (isSheaf_of_strict hF hs)) t)
    (hf : IsNConnective ((n : WithTop ℕ) : WithBot (WithTop ℕ)) f) :
    Nonempty (Edge t (sheafOfDiagram _ (isSheaf_of_strict hF hs))) :=
  hf.nonempty_edge_of_hasCoveringDimLE hX ht
