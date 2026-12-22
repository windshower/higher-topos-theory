module

import HigherToposTheory.Chapter7.SphereLocalExtension

/-!
A `module` import of `HigherToposTheory.Chapter7.SphereLocalExtension` exposes the local
extension theorems and the space of extensions over `X`. The space is exposed, so its projection
to `X` computes by `rfl` downstream.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.SphereLocalExtension Metric

example : List Lean.Name :=
  [``exists_collar_extension, ``exists_local_extension_closedBall,
    ``exists_local_simplex_extension, ``exists_local_simplex_extension_of_normalSpace,
    ``exists_local_simplex_extension_of_pos, ``exists_local_realizedSimplex_extension,
    ``HigherToposTheory.extensionOver, ``exists_local_boundary_filler_extensionSpace]

-- The projection of the space of extensions forgets the point of the sphere.
example (X : TopCat.{0}) {A : Set X} (f₀ : C(A, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (q : (extensionOver A f₀).left) : (extensionOver A f₀).hom q = q.val.1 :=
  rfl
