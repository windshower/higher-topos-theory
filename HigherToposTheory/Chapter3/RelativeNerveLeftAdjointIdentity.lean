module

public import HigherToposTheory.Chapter3.RelativeNerveLeftAdjointFiber
import all HigherToposTheory.Chapter3.RelativeNerveLeftAdjointFiber

/-!
# The relative-nerve left adjoint on the identity of the ordinary nerve

This module covers
[HTT Example 3.2.5.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=214).
Regard the ordinary nerve `N(C)` as an object over itself by its identity.
The value at an object `c` of the left adjoint `leftAdjointObj` is then the
nerve of the slice category `C / c`, naturally in `c`.

The comparison is `leftAdjointValueToOverNerve`. It sends a simplex together
with an arrow from its last vertex to `c` to the chain in `C / c` whose vertex
`i` is the arrow from vertex `i` to the last vertex followed by the given arrow.
Conversely, a chain in `C / c` gives its underlying chain in `C` and the
structure arrow of its last vertex. Each component is an isomorphism because
`isPullback_leftAdjointValue` exhibits it as the base change of the identity of
`N(C)`. We prove that these maps are natural in `c` for every object over
`N(C)`.
-/

@[expose] public section

open CategoryTheory Opposite Limits
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeNerve

noncomputable section

variable (C : Type u) [SmallCategory C]

/-- The diagram sending an object `c` to the nerve of the slice category over
`c`. An arrow `c ⟶ c'` acts on slice objects by postcomposition. -/
abbrev overNerveDiagram : C ⥤ SSet.{u} :=
  Over.mapFunctor C ⋙ nerveFunctor

variable {C}

/-- The comparison with the nerves of slice categories is natural in the
object of the indexing category. -/
@[reassoc]
theorem leftAdjointValueToOverNerve_naturality (X : Over (nerve C)) {c c' : C} (g : c ⟶ c') :
    (leftAdjointObj X).map g ≫ leftAdjointValueToOverNerve X c' =
      leftAdjointValueToOverNerve X c ≫ (overNerveDiagram C).map g := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro s
  change overChain s.base (s.hom ≫ g) = overChain s.base s.hom ⋙ Over.map g
  have h : ((overChain s.base s.hom ⋙ Over.map g).obj (Fin.last d.unop.len)).hom = s.hom ≫ g :=
    congrArg (· ≫ g) (overChain_last s.base s.hom)
  exact (congrArg (overChain s.base) h.symm).trans
    (overChain_eta (overChain s.base s.hom ⋙ Over.map g))

/-- The comparison of the left-adjoint value with the nerves of slice
categories, as a map of diagrams on `C`. -/
def leftAdjointToOverNerveDiagram (X : Over (nerve C)) :
    leftAdjointObj X ⟶ overNerveDiagram C where
  app c := leftAdjointValueToOverNerve X c
  naturality _ _ g := leftAdjointValueToOverNerve_naturality X g

/-- If the structure map is an isomorphism, the comparison with the slice
nerve is an isomorphism, being a base change of it. -/
instance isIso_leftAdjointValueToOverNerve (X : Over (nerve C)) [IsIso X.hom] (c : C) :
    IsIso (leftAdjointValueToOverNerve X c) :=
  (isPullback_leftAdjointValue X c).isIso_snd_of_isIso

/-- The case of the identity of `N(C)`. Instance search does not see through
`Over.mk` to find `IsIso (Over.mk (𝟙 (nerve C))).hom`, so it is stated separately. -/
instance isIso_leftAdjointValueToOverNerve_id (c : C) :
    IsIso (leftAdjointValueToOverNerve (Over.mk (𝟙 (nerve C))) c) :=
  have : IsIso (Over.mk (𝟙 (nerve C))).hom := inferInstanceAs (IsIso (𝟙 (nerve C)))
  isIso_leftAdjointValueToOverNerve _ c

/-- HTT Example 3.2.5.6: the left adjoint applied to the identity of `N(C)` is
the diagram `c ↦ N(C / c)`. -/
def leftAdjointIdentityIso :
    leftAdjointObj (Over.mk (𝟙 (nerve C))) ≅ overNerveDiagram C :=
  NatIso.ofComponents
    (fun c ↦ (asIso (leftAdjointValueToOverNerve (Over.mk (𝟙 (nerve C))) c) :))
    fun g ↦ leftAdjointValueToOverNerve_naturality _ g

@[simp]
theorem leftAdjointIdentityIso_hom :
    (leftAdjointIdentityIso (C := C)).hom =
      leftAdjointToOverNerveDiagram (Over.mk (𝟙 (nerve C))) :=
  rfl

instance isIso_leftAdjointToOverNerveDiagram_id :
    IsIso (leftAdjointToOverNerveDiagram (Over.mk (𝟙 (nerve C)))) :=
  (leftAdjointIdentityIso (C := C)).isIso_hom

/-- The forward map of `leftAdjointIdentityIso` sends a simplex with an arrow
from its last vertex to `c` to the chain in `C / c` whose vertex `i` is the
arrow from vertex `i` to the last vertex followed by that arrow. -/
theorem leftAdjointIdentityIso_hom_app_app_obj (c : C) (d : SimplexCategoryᵒᵖ)
    (s : LeftAdjointSimplex (Over.mk (𝟙 (nerve C))) c d) (i : Fin (d.unop.len + 1)) :
    (show ComposableArrows (Over c) d.unop.len from
      ((leftAdjointIdentityIso.hom.app c).app d s)).obj i =
        Over.mk (s.base.map (homOfLE (Fin.le_last i)) ≫ s.hom) :=
  leftAdjointValueToOverNerve_app_obj _ c d s i

/-- The inverse of `leftAdjointIdentityIso` sends a chain in `C / c` to its
underlying chain in `C` with the structure arrow of its last vertex. -/
theorem leftAdjointIdentityIso_inv_app_app (c : C) (d : SimplexCategoryᵒᵖ)
    (τ : ComposableArrows (Over c) d.unop.len) :
    (leftAdjointIdentityIso.inv.app c).app d τ =
      (⟨τ ⋙ Over.forget c, τ ⋙ Over.forget c, rfl, (τ.obj (Fin.last d.unop.len)).hom⟩ :
        LeftAdjointSimplex (Over.mk (𝟙 (nerve C))) c d) := by
  let e : (leftAdjointObj (Over.mk (𝟙 (nerve C)))).obj c ≅ (overNerveDiagram C).obj c :=
    leftAdjointIdentityIso.app c
  apply (ConcreteCategory.bijective_of_isIso (e.hom.app d)).1
  change (e.inv ≫ e.hom).app d τ = _
  rw [e.inv_hom_id]
  change τ = overChain (τ ⋙ Over.forget c) (τ.obj (Fin.last d.unop.len)).hom
  exact (overChain_eta τ).symm

end

end HigherToposTheory.RelativeNerve
