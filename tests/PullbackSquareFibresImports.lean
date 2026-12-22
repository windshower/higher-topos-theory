module

import HigherToposTheory.Chapter7.PullbackSquareFibres
import HigherToposTheory.Chapter7.SheafSectionsMapClasses

/-!
A `module` import exposes the criterion for equivalences of spaces by contractible fibres and the
functoriality of homotopy classes of maps to the sections of a sheaf.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

example : List Lean.Name :=
  [``IsSquareWithSides, ``IsPullbackSquare.isIso_homMk_iff,
    ``isSquareWithSides_strictKanSquareNerve, ``isIso_homMk_of_contractible_fibres,
    ``simplicialMapClass_spacesHom_comp, ``simplicialMapClasses_map_sheafSectionsMap_comp,
    ``simplicialMapClasses_map_sheafSectionsMap_id,
    ``simplicialMapClasses_map_sheafSectionsMap_restriction,
    ``exists_local_boundary_filler_of_homMk_comp_eq_id]

-- Homotopic edges of `spaces` act in the same way on homotopy classes of maps from a sphere.
example {x y : spaces.{u} _⦋0⦌} {e e' : Edge x y} (h : homMk e = homMk e')
    (c : (simplicialMapClasses (∂Δ[2] : SSet.{u})).obj (spaces.vertexEquiv x).obj) :
    (simplicialMapClasses _).map (spacesHom e).hom c =
      (simplicialMapClasses _).map (spacesHom e').hom c := by
  have h' : homMk (Edge.id x) ≫ homMk e' = homMk e := by
    rw [HomotopyCategory.homMk_id, Category.id_comp, h]
  have h'' : homMk (Edge.id x) ≫ homMk e' = homMk e' := by
    rw [HomotopyCategory.homMk_id, Category.id_comp]
  rw [← simplicialMapClasses_map_spacesHom_comp h', simplicialMapClasses_map_spacesHom_comp h'']
