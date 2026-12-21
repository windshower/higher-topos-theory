module

import HigherToposTheory.Chapter7.StrictSheavesOfSpace

/-!
Import and exposure check for `HigherToposTheory.Chapter7.StrictSheavesOfSpace`.
-/

open CategoryTheory HigherToposTheory Opposite SSet TopologicalSpace
open scoped Simplicial

universe u

example : List Lean.Name := [
  ``uliftNerve_hom_ext,
  ``uliftNerve_leftCone_hom_ext,
  ``strictPresheafDiagram_vertex,
  ``strictPresheafDiagram_edge,
  ``isLimitDiagram_posetCone_iff_sieveCone,
  ``isSimplicialPresheafSheaf_iff_isLimitDiagram_posetCone,
  ``isSimplicialPresheafSheaf_iff_isSheaf,
  ``isSimplicialPresheafSheaf_iff_mem_sheavesOfSpace]

variable {X : Type u} [TopologicalSpace X]

-- The diagram on the lifted space is the diagram of `F` after transport of open subsets.
example (F : (Opens X)ᵒᵖ ⥤ SSet.{u}) (hF : ∀ V, (F.obj V).KanComplex) :
    strictPresheafDiagramOfSpace F hF =
      (nerveOpLiftIso (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr).hom ≫
        strictKanDiagramNerve F hF :=
  rfl

-- The covering condition of the strict sheaf property is the one in `IsCoveringSieve`.
example (U : Opens X) (S : Set (Opens X)) (hS : IsLowerSet S) (hU : ∀ V ∈ S, V ≤ U) :
    IsCoveringSieve U S ↔
      (fun (U : Opens X) (S : Set (Opens X)) ↦ (U : Set X) ⊆ ⋃ V ∈ S, (V : Set X)) U S :=
  ⟨fun h ↦ h.2.2, fun h ↦ ⟨hS, hU, h⟩⟩
