module

import HigherToposTheory.Chapter5.StrictArrowDiagrams
import HigherToposTheory.Chapter7.RelativeLocalFillers
import HigherToposTheory.Chapter7.StrictSheafPullbacks

/-!
Narrow imports for maps of strict simplicial sheaves: strict models of diagrams of arrows, local
lifts, and pullbacks of strict sheaves.
-/

open CategoryTheory HigherToposTheory Opposite SSet TopologicalSpace
open scoped Simplicial

universe u

example : List Lean.Name :=
  [``strictKanArrowDiagram, ``exists_strictKanArrowDiagram_areHomotopic, ``strictKanArrowCone,
    ``lift_apex_strictKanArrowCone, ``isSimplicialPresheafSheaf_of_isPullback,
    ``isSimplicialPresheafSheaf_representable, ``rlp_monomorphisms_of_hasLocalBoundaryLifts,
    ``weakEquivalence_app_of_stalks, ``weakEquivalence_colimMap_of_cofinal]

-- The identity has local lifts below every open subset.
example {X : Type u} [TopologicalSpace X] (F : (Opens X)ᵒᵖ ⥤ SSet.{u}) (U : Opens X) :
    HasLocalBoundaryLifts (𝟙 F) U := fun V _ _ g h w _ hx ↦
  have hid (H : (Opens X)ᵒᵖ ⥤ SSet.{u}) : H.map (homOfLE (le_refl V)).op = 𝟙 _ := H.map_id _
  ⟨V, le_rfl, hx, h, w.trans (congrArg (g ≫ ·) (hid F).symm),
    congrArg (h ≫ ·) (hid F).symm⟩
