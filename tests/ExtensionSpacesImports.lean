module

import HigherToposTheory.Chapter7.ExtensionSpaces

/-!
Import and universe check for `HigherToposTheory.Chapter7.ExtensionSpaces`. The target of the map
may lie in the universe of the base or in `Type`, without universe annotations.
-/

open CategoryTheory HigherToposTheory TopologicalSpace

universe u

example : List Lean.Name := [``ExtensionSpace, ``extensionOver, ``extensionOverSectionEquiv]

variable {X : TopCat.{u}} (A : Set X)

example {Z : Type u} [TopologicalSpace Z] (f₀ : C(A, Z)) : Over X := extensionOver A f₀

example (f₀ : C(A, Bool)) : Over X := extensionOver A f₀

-- A section over `V` of the space of extensions gives a map on `V` which agrees with `f₀`.
example (f₀ : C(A, Bool)) (V : Opens X)
    (f : C(V × PUnit.{1}, (extensionOver A f₀).left))
    (hf : ∀ z, (extensionOver A f₀).hom (f z) = z.1) (x : V) (hx : (x : X) ∈ A) :
    (extensionOverSectionEquiv A f₀ V PUnit ⟨f, hf⟩).1 (x, ⟨⟩) = f₀ ⟨x, hx⟩ :=
  (extensionOverSectionEquiv A f₀ V PUnit ⟨f, hf⟩).2 _ hx
