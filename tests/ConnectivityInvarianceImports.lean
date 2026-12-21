module

import HigherToposTheory.Chapter6.ConnectivityInvariance

/-!
A `module` import of `HigherToposTheory.Chapter6.ConnectivityInvariance` exposes its public
declarations.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

example : List Lean.Name :=
  [``hasTrivialHomotopyGroup_overcategoryVertex_map_iff,
    ``hasTrivialHomotopyGroup_overcategoryVertex_iff_of_areHomotopic,
    ``isNConnective_iff_of_areHomotopic, ``areHomotopic_of_commSq, ``isNConnective_iff_of_commSq,
    ``isNConnective_iff_of_isFinal]

-- Connectivity of an object does not depend on the final object or on the morphism to it.
example {C : SSet.{u}} [C.Quasicategory] {x t t' : C _⦋0⦌} (ht : IsFinal C t) (ht' : IsFinal C t')
    (f : Edge x t) (f' : Edge x t') (hf : IsNConnective ⊤ f) : IsNConnective ⊤ f' :=
  (isNConnective_iff_of_isFinal ht ht' (Iso.refl _) f f' _).1 hf
