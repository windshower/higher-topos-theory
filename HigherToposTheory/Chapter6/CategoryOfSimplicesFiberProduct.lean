module

public import HigherToposTheory.Chapter4.CategoryOfSimplicesComma
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

/-!
# The category of simplices as a fiber product

[HTT Notation 6.1.2.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=556), April 2017,
printed p. 538, describes the category of simplices `Δ/K` of a simplicial set `K` in two ways.
Its objects are the maps `Δ[n] ⟶ K` and its morphisms are the triangles over `K`; this is the
Book's `CategoryOfSimplices K`. It is also the fiber product of the standard simplex functor
`Δ ⥤ SSet` with the forgetful functor `Over K ⥤ SSet`. This file proves the second description.
Mathlib's `CategoricalPullback` is the fiber product whose objects carry an isomorphism
`Δ[n] ≅ A` rather than an equality. The fiber product with an equality of objects is its full
subcategory on the objects whose isomorphism comes from an equality.

* `costructuredArrowEquivCategoricalPullback F b` identifies the comma category
  `CostructuredArrow F b` with the fiber product of `F` and `Over.forget b`, for any functor `F`.
  Followed by the two projections, its functor is `CostructuredArrow.proj F b` and
  `CostructuredArrow.toOver F b`.
* `CategoryOfSimplices.fiberProductEquivalence K` composes it with
  `CategoryOfSimplices.commaEquivalence K`. Its functor followed by the two projections is the
  projection `Δ/K ⥤ Δ` underlying `SimplicialObjectRestriction.ordinalProjection K` and the
  inclusion of `Δ/K` into `Over K`; see `fiberProductEquivalence_functor_comp_π₁` and
  `fiberProductEquivalence_functor_comp_π₂`. So the equivalence is the comparison functor of the
  square formed by these two functors, which commutes on the nose.
* `strictPullbackObjects F G` picks out the objects of the categorical pullback whose
  isomorphism comes from an equality of objects. `CategoryOfSimplices.toStrictFiberProduct K` is
  the functor from `Δ/K` to its full subcategory. It is full and faithful, and
  `CategoryOfSimplices.bijective_toStrictFiberProduct_obj` shows that it is bijective on
  objects, so `Δ/K` is isomorphic to this fiber product.

The remaining clause of the notation, the composite `N(Δ/K)ᵒᵖ ⟶ N(Δ)ᵒᵖ ⟶ C` written `U[K]`,
is `SimplicialObjectRestriction.diagram` in `HigherToposTheory.Chapter6.GroupoidObjectCriteria`.
-/

public section

open CategoryTheory Limits SSet
open CategoryTheory.Limits.CategoricalPullback
open scoped Simplicial

universe v₁ v₂ v₃ u₁ u₂ u₃ u

namespace HigherToposTheory

noncomputable section

section

variable {A : Type u₁} {B : Type u₂} [Category.{v₁} A] [Category.{v₂} B] (F : A ⥤ B) (b : B)

/-- The functor from the comma category `CostructuredArrow F b` to the fiber product of `F` and
`Over.forget b`. A map `F.obj a ⟶ b` goes to `a`, the same map as an object over `b`, and the
identity of `F.obj a`. -/
-- Simp lemmas need the implicit objects of the image to unfold, as for
-- `CategoryOfSimplices.toComma`.
@[expose, simps, implicit_reducible]
def costructuredArrowToCategoricalPullback :
    CostructuredArrow F b ⥤ CategoricalPullback F (Over.forget b) where
  obj x :=
    { fst := x.left
      snd := Over.mk x.hom
      iso := Iso.refl _ }
  map g :=
    { fst := g.left
      snd := Over.homMk (F.map g.left) (CostructuredArrow.w g)
      w := by simp }

/-- The functor from the fiber product of `F` and `Over.forget b` to the comma category
`CostructuredArrow F b`. An object `(a, A ⟶ b, F.obj a ≅ A)` goes to the composite
`F.obj a ≅ A ⟶ b`. -/
-- Simp lemmas need the implicit objects of the image to unfold, as for
-- `CategoryOfSimplices.toComma`.
@[expose, simps, implicit_reducible]
def categoricalPullbackToCostructuredArrow :
    CategoricalPullback F (Over.forget b) ⥤ CostructuredArrow F b where
  obj y := CostructuredArrow.mk (y.iso.hom ≫ y.snd.hom)
  map g := CostructuredArrow.homMk g.fst (by
    dsimp
    rw [g.w_assoc]
    simp)

/-- The comma category `CostructuredArrow F b` is equivalent to the fiber product of `F` and the
forgetful functor `Over.forget b`. -/
@[expose]
def costructuredArrowEquivCategoricalPullback :
    CostructuredArrow F b ≌ CategoricalPullback F (Over.forget b) :=
  CategoryTheory.Equivalence.mk (costructuredArrowToCategoricalPullback F b)
    (categoricalPullbackToCostructuredArrow F b)
    (NatIso.ofComponents (fun x ↦ CostructuredArrow.isoMk (Iso.refl x.left) (by simp))
      fun f ↦ by ext; simp)
    (NatIso.ofComponents (fun y ↦ mkIso (Iso.refl y.fst) (Over.isoMk y.iso (by simp)) (by simp))
      fun g ↦ by ext <;> simp)

/-- The functor of the equivalence is `costructuredArrowToCategoricalPullback F b`. -/
@[simp]
theorem costructuredArrowEquivCategoricalPullback_functor :
    (costructuredArrowEquivCategoricalPullback F b).functor =
      costructuredArrowToCategoricalPullback F b :=
  rfl

/-- The first projection of the fiber product recovers the projection of the comma category. -/
theorem costructuredArrowToCategoricalPullback_comp_π₁ :
    costructuredArrowToCategoricalPullback F b ⋙ π₁ F (Over.forget b) =
      CostructuredArrow.proj F b :=
  rfl

/-- The second projection of the fiber product recovers Mathlib's functor
`CostructuredArrow.toOver F b` from the comma category to `Over b`. -/
theorem costructuredArrowToCategoricalPullback_comp_π₂ :
    costructuredArrowToCategoricalPullback F b ⋙ π₂ F (Over.forget b) =
      CostructuredArrow.toOver F b :=
  rfl

end

section

variable {A : Type u₁} {B : Type u₂} {C : Type u₃} [Category.{v₁} A] [Category.{v₂} B]
  [Category.{v₃} C] (F : A ⥤ B) (G : C ⥤ B)

/-- The objects `(a, c, e)` of the categorical pullback of `F` and `G` whose isomorphism
`e : F.obj a ≅ G.obj c` comes from an equality `F.obj a = G.obj c`. Its full subcategory is the
fiber product of categories with an equality of objects: a morphism is a pair of morphisms whose
images under `F` and `G` agree up to these equalities. -/
@[expose]
def strictPullbackObjects : ObjectProperty (CategoricalPullback F G) :=
  fun y ↦ ∃ h : F.obj y.fst = G.obj y.snd, y.iso = eqToIso h

end

namespace CategoryOfSimplices

variable (K : SSet.{u})

/-- HTT Notation 6.1.2.5. The category of simplices `Δ/K` is equivalent to the fiber product of
the standard simplex functor `Δ ⥤ SSet` with the forgetful functor `Over K ⥤ SSet`. -/
@[expose]
def fiberProductEquivalence :
    CategoryOfSimplices K ≌ CategoricalPullback SSet.stdSimplex.{u} (Over.forget K) :=
  (commaEquivalence K).trans (costructuredArrowEquivCategoricalPullback _ K)

/-- The equivalence sends a simplex `σ : Δ[n] ⟶ K` to `⦋n⦌`, to `σ` as an object over `K`, and
to the identity of `Δ[n]`. -/
theorem fiberProductEquivalence_functor_obj (x : CategoryOfSimplices K) :
    (fiberProductEquivalence K).functor.obj x =
      { fst := ⦋x.dim⦌
        snd := Over.mk x.simplex
        iso := Iso.refl _ } :=
  rfl

/-- Followed by the first projection, the equivalence is the projection `Δ/K ⥤ Δ`. -/
theorem fiberProductEquivalence_functor_comp_π₁ :
    (fiberProductEquivalence K).functor ⋙ π₁ SSet.stdSimplex.{u} (Over.forget K) =
      toComma K ⋙ CostructuredArrow.proj SSet.stdSimplex.{u} K :=
  rfl

/-- Followed by the second projection, the equivalence is the inclusion of `Δ/K` into
`Over K`. -/
theorem fiberProductEquivalence_functor_comp_π₂ :
    (fiberProductEquivalence K).functor ⋙ π₂ SSet.stdSimplex.{u} (Over.forget K) =
      inducedFunctor _ := by
  refine CategoryTheory.Functor.hext (fun _ ↦ rfl) fun x y f ↦ heq_of_eq ?_
  ext : 1
  exact stdSimplex_map_toComma_map_left f

/-- HTT Notation 6.1.2.5 for the fiber product with an equality of objects. The functor from the
category of simplices `Δ/K` to the full subcategory of the categorical pullback on the objects
whose isomorphism is an equality. -/
@[expose]
def toStrictFiberProduct :
    CategoryOfSimplices K ⥤
      (strictPullbackObjects SSet.stdSimplex.{u} (Over.forget K)).FullSubcategory :=
  ObjectProperty.lift _ (fiberProductEquivalence K).functor fun _ ↦ ⟨rfl, rfl⟩

instance : (toStrictFiberProduct K).Full where
  map_surjective f :=
    ⟨(fiberProductEquivalence K).functor.preimage f.hom,
      ObjectProperty.hom_ext _ ((fiberProductEquivalence K).functor.map_preimage f.hom)⟩

instance : (toStrictFiberProduct K).Faithful where
  map_injective h :=
    (fiberProductEquivalence K).functor.map_injective ((ObjectProperty.ι _).congr_map h)

/-- The functor to the fiber product with an equality of objects is bijective on objects. As it is
also full and faithful, it is an isomorphism of categories. -/
theorem bijective_toStrictFiberProduct_obj : Function.Bijective (toStrictFiberProduct K).obj := by
  constructor
  · rintro ⟨n, σ⟩ ⟨m, τ⟩ h
    have h' := congrArg ObjectProperty.FullSubcategory.obj h
    change (⟨⦋n⦌, Over.mk σ, Iso.refl _⟩ :
      CategoricalPullback SSet.stdSimplex.{u} (Over.forget K)) = ⟨⦋m⦌, Over.mk τ, Iso.refl _⟩ at h'
    injection h' with hnm hστ
    obtain rfl : n = m := congrArg SimplexCategory.len hnm
    injection hστ with _ _ hστ'
    subst hστ'
    rfl
  · rintro ⟨⟨a, ⟨left, ⟨⟨⟩⟩, hom⟩, iso⟩, h, hiso⟩
    obtain rfl : left = stdSimplex.obj a := h.symm
    refine ⟨⟨a.len, hom⟩, ObjectProperty.FullSubcategory.ext ?_⟩
    change (⟨a, Over.mk hom, Iso.refl _⟩ :
      CategoricalPullback SSet.stdSimplex.{u} (Over.forget K)) = ⟨a, Over.mk hom, iso⟩
    have hiso' : iso = eqToIso h := hiso
    rw [hiso']
    rfl

instance : (toStrictFiberProduct K).EssSurj where
  mem_essImage y := by
    obtain ⟨x, rfl⟩ := (bijective_toStrictFiberProduct_obj K).2 y
    exact Functor.obj_mem_essImage _ x

instance : (toStrictFiberProduct K).IsEquivalence where

end CategoryOfSimplices

end

end HigherToposTheory
