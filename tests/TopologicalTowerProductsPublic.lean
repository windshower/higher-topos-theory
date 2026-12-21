module

import HigherToposTheory

open CategoryTheory MonoidalCategory
open HigherToposTheory.TopologicalTowerProducts

universe u

example : List Lean.Name :=
  [``subsetTowerCocone_isColimit_iff, ``subsetTowerCocone_product_isColimit,
    ``subsetTowerCocone_productSimplex_isColimit]

example {X : Type u} [TopologicalSpace X] (A : ℕ → Set X) (hA : Monotone A)
    (Y : TopCat.{u}) (n : ℕ) (a : A n) (y : Y) :
    ((((tensoringRight TopCat.{u}).obj Y).mapCocone (subsetTowerCocone A hA)).ι.app n) (a, y) =
      ((a : X), y) :=
  subsetTowerCocone_product_ι_apply A hA Y n a y
