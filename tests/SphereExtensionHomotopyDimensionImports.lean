module

import HigherToposTheory.Chapter7.SphereExtensionHomotopyDimension

/-!
A `module` import of `HigherToposTheory.Chapter7.SphereExtensionHomotopyDimension` exposes
HTT Corollary 7.2.3.7 and the steps of the implication (2) ⇒ (3). The extension property of
condition (3) stays exposed, so a hypothesis of that form can be applied directly downstream.
-/

open HigherToposTheory

example : List Lean.Name :=
  [``simplicialMapClasses_map_sheafSectionsRestriction_comp,
    ``exists_local_boundary_filler_of_isBasis,
    ``exists_local_boundary_filler_relativeSingularSheaf_extensionSpace,
    ``HasHomotopyDimensionLE.hasSphereExtensionProperty,
    ``coveringDim_homotopyDim_sphereExtension_tfae,
    ``exists_hasHomotopyDimensionLE_sheavesOfSpace_iff,
    ``hasCoveringDimLE_iff_hasSphereExtensionProperty]

-- Condition (3) unfolds to an extension statement for each closed subset.
example {X : Type} [TopologicalSpace X] {n : ℕ} (h : HasSphereExtensionProperty X n)
    {A : Set X} (hA : IsClosed A) (f : A → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (hf : Continuous f) :
    ∃ g : X → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      Continuous g ∧ ∀ a : A, g a = f a :=
  h A hA f hf
