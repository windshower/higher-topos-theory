module

public import HigherToposTheory.Chapter1.CompactlyGeneratedExponentials
public import HigherToposTheory.Chapter1.TopologicalMorphismEquivalences
public import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
public import Mathlib.Topology.CWComplex.Classical.Basic

import all HigherToposTheory.Chapter1.CompactlyGeneratedExponentials
import all HigherToposTheory.Chapter1.TopologicalMorphismEquivalences

/-!
# Equivalent objects of the topological category of spaces

[HTT Example 1.2.4.2, April 2017, printed p. 34](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=52).
CW complexes, with the compactly generated compact-open topology on each set of
continuous maps, form a topological category. Its objects are equivalent in the
sense of §1.2.4 exactly when they are homotopy equivalent.

* `cgTopologicalCategory` is CG with its closed self-enrichment: the hom space
  from `X` to `Y` is `cgFunctionSpace X Y`, the compact generation of the
  compact-open topology on `C(X, Y)`. Identities and composition are the usual
  ones (`cgTopologicalCategory.cgFunction_identityPoint`,
  `cgTopologicalCategory.cgFunction_composePoints`).
* `cgTopologicalSubcategory P` is its full topological subcategory on the objects
  with property `P`; Mathlib enriches a full subcategory by the ambient hom objects.
* A path in a compactly generated function space is the same as a homotopy
  (`cgFunctionSpace_joined_iff_homotopic`). One direction evaluates the path on
  the compactly generated product with the interval, the other curries the homotopy.
  With the Book's form of HTT Proposition 1.2.4.1 this identifies the equivalences
  with the homotopy equivalences, for CG and for every full subcategory.
* `cwTopologicalCategory` is the full subcategory on the Hausdorff spaces that admit
  a classical CW structure in Mathlib's sense, the convention of
  `ClassicalCWSkeleta`. Such spaces are compactly generated because the closed cells
  are compact and determine the topology (`compactlyGeneratedSpace_of_cwComplex`).
  Example 1.2.4.2 is `cwTopologicalCategory.nonempty_iso_iff_homotopyEquiv`.

Equivalence of objects is isomorphism in the path-component category `hC`, as in
§1.2.4. A point `f` of a hom space is an equivalence when `classOf f` is invertible,
which is the Book's `IsMorphismEquivalence f` (Remark 1.1.3.7). The theorems for
`cgTopologicalSubcategory` apply to any other notion of CW complex that is a property
of CG spaces.
-/

public section

open CategoryTheory CategoryTheory.EnrichedCategory Topology
open scoped MonoidalCategory Topology ContinuousMap

universe u

set_option autoImplicit false

namespace HigherToposTheory

open TopologicalCategory

noncomputable section

/-- CG as a topological category, with Mathlib's self-enrichment of the cartesian
closed category CG. The hom space from `X` to `Y` is the compactly generated
function space `cgFunctionSpace X Y`. -/
@[expose] def cgTopologicalCategory : TopologicalCategory.{u, u + 1} where
  Obj := CompactlyGeneratedWeakHausdorff.{u}
  enrichment := MonoidalClosed.enrichedCategorySelf _

/-- The full topological subcategory of `cgTopologicalCategory` on the objects with
property `P`. It keeps the hom spaces, identities and composition of CG. -/
@[expose] def cgTopologicalSubcategory (P : ObjectProperty CompactlyGeneratedWeakHausdorff.{u}) :
    TopologicalCategory.{u, u + 1} where
  Obj := P.FullSubcategory
  enrichment :=
    letI := MonoidalClosed.enrichedOrdinaryCategorySelf CompactlyGeneratedWeakHausdorff.{u}
    inferInstance

/-! ### Paths of maps are homotopies -/

/-- A path in the compactly generated function space is a homotopy, and conversely. -/
theorem cgFunctionSpace_joined_iff_homotopic {X Y : CompactlyGeneratedWeakHausdorff.{u}}
    (f g : (cgFunctionSpace X Y).obj) :
    Joined f g ↔ (cgFunction X Y f).Homotopic (cgFunction X Y g) := by
  constructor
  · rintro ⟨p⟩
    -- The ordinary product with the interval is already compactly generated, so the
    -- pairing lands continuously in the CG product, where evaluation is continuous.
    let _ := intervalProdCompactlyGenerated X.obj
    let pair : C(unitInterval × X.obj, X.obj × (cgFunctionSpace X Y).obj) :=
      ⟨fun q ↦ (q.2, p q.1), continuous_snd.prodMk (p.continuous.comp continuous_fst)⟩
    let pair' : C(unitInterval × X.obj, (X ⊗ cgFunctionSpace X Y).obj) :=
      ⟨pair, continuous_into_compactGeneration pair⟩
    exact ⟨{
      toContinuousMap := (cgContinuousMap (cgEvaluate X Y)).comp pair'
      map_zero_left x := by
        change cgFunction X Y (p 0) x = cgFunction X Y f x
        rw [p.source]
      map_one_left x := by
        change cgFunction X Y (p 1) x = cgFunction X Y g x
        rw [p.target] }⟩
  · rintro ⟨H⟩
    -- The curried homotopy is continuous for the compact-open topology, and the interval
    -- is compactly generated, so it stays continuous for the compact generation.
    exact ⟨{
      toFun t := H.curry t
      continuous_toFun := continuous_from_uCompactlyGeneratedSpace _
        fun (K : CompHaus.{u}) k ↦ continuous_into_compactGeneration (H.curry.comp k)
      source' := by simp
      target' := by simp }⟩

namespace cgTopologicalCategory

variable {X Y Z : CompactlyGeneratedWeakHausdorff.{u}}

/-- The hom space of `cgTopologicalCategory` is the compactly generated function space. -/
theorem hom_eq (X Y : cgTopologicalCategory.{u}) :
    (X ⟶[CompactlyGeneratedWeakHausdorff.{u}] Y) = cgFunctionSpace X Y :=
  rfl

/-- The identity point of `cgTopologicalCategory` is the identity map. -/
theorem cgFunction_identityPoint (X : CompactlyGeneratedWeakHausdorff.{u}) :
    cgFunction X X (identityPoint (C := cgTopologicalCategory.{u}) X) = ContinuousMap.id X.obj := by
  rfl

/-- Composition in `cgTopologicalCategory` is composition of continuous maps. -/
theorem cgFunction_composePoints (f : homSpace (C := cgTopologicalCategory.{u}) X Y)
    (g : homSpace (C := cgTopologicalCategory.{u}) Y Z) :
    cgFunction X Z (composePoints f g) = (cgFunction Y Z g).comp (cgFunction X Y f) := by
  rfl

end cgTopologicalCategory

namespace cgTopologicalSubcategory

variable {P : ObjectProperty CompactlyGeneratedWeakHausdorff.{u}}

/-- The hom space of a full topological subcategory is the ambient function space. -/
theorem hom_eq (X Y : cgTopologicalSubcategory P) :
    (X ⟶[CompactlyGeneratedWeakHausdorff.{u}] Y) = cgFunctionSpace X.obj Y.obj :=
  rfl

/-- The identity point of a full topological subcategory is the identity map. -/
theorem cgFunction_identityPoint (X : cgTopologicalSubcategory P) :
    cgFunction X.obj X.obj (identityPoint X) = ContinuousMap.id X.obj.obj := by
  rfl

/-- Composition in a full topological subcategory is composition of continuous maps. -/
theorem cgFunction_composePoints {X Y Z : cgTopologicalSubcategory P} (f : homSpace X Y)
    (g : homSpace Y Z) :
    cgFunction X.obj Z.obj (composePoints f g) =
      (cgFunction Y.obj Z.obj g).comp (cgFunction X.obj Y.obj f) := by
  rfl

end cgTopologicalSubcategory

/-! ### Equivalences are homotopy equivalences -/

private theorem exists_homotopyInverse_iff {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) :
    (∃ g : C(Y, X), (g.comp f).Homotopic (ContinuousMap.id X) ∧
      (f.comp g).Homotopic (ContinuousMap.id Y)) ↔ ∃ e : X ≃ₕ Y, e.toFun = f := by
  constructor
  · rintro ⟨g, h₁, h₂⟩
    exact ⟨⟨f, g, h₁, h₂⟩, rfl⟩
  · rintro ⟨e, rfl⟩
    exact ⟨e.invFun, e.left_inv, e.right_inv⟩

private theorem nonempty_iso_iff_of_isIso_iff {C : TopologicalCategory.{u, u + 1}} (x y : C)
    {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (toMap : homSpace x y → C(A, B)) (hs : Function.Surjective toMap)
    (h : ∀ f : homSpace x y, IsIso (classOf f) ↔ ∃ e : A ≃ₕ B, e.toFun = toMap f) :
    Nonempty (toHo x ≅ toHo y) ↔ Nonempty (A ≃ₕ B) := by
  constructor
  · rintro ⟨i⟩
    obtain ⟨f, hf⟩ := ZerothHomotopy.mk_surjective i.hom
    have : IsIso (classOf f) := by
      rw [show classOf f = i.hom from hf]
      infer_instance
    obtain ⟨e, -⟩ := (h f).1 this
    exact ⟨e⟩
  · rintro ⟨e⟩
    obtain ⟨f, hf⟩ := hs e.toFun
    have := (h f).2 ⟨e, hf.symm⟩
    exact ⟨asIso (classOf f)⟩

namespace cgTopologicalCategory

/-- A point of a hom space of `cgTopologicalCategory` is an equivalence exactly when
it is a homotopy equivalence. -/
theorem isIso_classOf_iff_homotopyEquiv {X Y : CompactlyGeneratedWeakHausdorff.{u}}
    (f : homSpace (C := cgTopologicalCategory.{u}) X Y) :
    IsIso (classOf f) ↔ ∃ e : X.obj ≃ₕ Y.obj, e.toFun = cgFunction X Y f := by
  refine (isIso_classOf_iff_exists_homotopyInverse f).trans
    (Iff.trans ?_ (exists_homotopyInverse_iff (cgFunction X Y f)))
  refine exists_congr fun g ↦ and_congr ?_ ?_
  · refine (cgFunctionSpace_joined_iff_homotopic (composePoints f g)
      (identityPoint (C := cgTopologicalCategory.{u}) X)).trans ?_
    rw [cgFunction_composePoints, cgFunction_identityPoint]
  · refine (cgFunctionSpace_joined_iff_homotopic (composePoints g f)
      (identityPoint (C := cgTopologicalCategory.{u}) Y)).trans ?_
    rw [cgFunction_composePoints, cgFunction_identityPoint]

/-- **HTT Example 1.2.4.2** for CG: two objects of `cgTopologicalCategory` are
equivalent exactly when they are homotopy equivalent. -/
theorem nonempty_iso_iff_homotopyEquiv (X Y : CompactlyGeneratedWeakHausdorff.{u}) :
    Nonempty (toHo (C := cgTopologicalCategory.{u}) X ≅ toHo Y) ↔ Nonempty (X.obj ≃ₕ Y.obj) :=
  nonempty_iso_iff_of_isIso_iff (C := cgTopologicalCategory.{u}) X Y (cgFunction X Y)
    (fun g ↦ ⟨g, rfl⟩) isIso_classOf_iff_homotopyEquiv

end cgTopologicalCategory

namespace cgTopologicalSubcategory

variable {P : ObjectProperty CompactlyGeneratedWeakHausdorff.{u}}

/-- In a full topological subcategory of CG, a point of a hom space is an
equivalence exactly when it is a homotopy equivalence. -/
theorem isIso_classOf_iff_homotopyEquiv {X Y : cgTopologicalSubcategory P} (f : homSpace X Y) :
    IsIso (classOf f) ↔ ∃ e : X.obj.obj ≃ₕ Y.obj.obj, e.toFun = cgFunction X.obj Y.obj f := by
  refine (isIso_classOf_iff_exists_homotopyInverse f).trans
    (Iff.trans ?_ (exists_homotopyInverse_iff (cgFunction X.obj Y.obj f)))
  refine exists_congr fun g ↦ and_congr ?_ ?_
  · refine (cgFunctionSpace_joined_iff_homotopic (X := X.obj) (composePoints f g)
      (identityPoint X)).trans ?_
    rw [cgFunction_composePoints, cgFunction_identityPoint]
  · refine (cgFunctionSpace_joined_iff_homotopic (X := Y.obj) (composePoints g f)
      (identityPoint Y)).trans ?_
    rw [cgFunction_composePoints, cgFunction_identityPoint]

/-- Two objects of a full topological subcategory of CG are equivalent exactly when
they are homotopy equivalent. -/
theorem nonempty_iso_iff_homotopyEquiv (X Y : cgTopologicalSubcategory P) :
    Nonempty (toHo X ≅ toHo Y) ↔ Nonempty (X.obj.obj ≃ₕ Y.obj.obj) :=
  nonempty_iso_iff_of_isIso_iff X Y (cgFunction X.obj Y.obj) (fun g ↦ ⟨g, rfl⟩)
    isIso_classOf_iff_homotopyEquiv

end cgTopologicalSubcategory

/-! ### CW complexes -/

/-- A Hausdorff space with a classical CW structure is compactly generated: its
closed cells are compact and a set is closed once it meets every closed cell in a
closed set. -/
theorem compactlyGeneratedSpace_of_cwComplex (X : Type u) [TopologicalSpace X] [T2Space X]
    [CWComplex (Set.univ : Set X)] : CompactlyGeneratedSpace X :=
  compactlyGeneratedSpace_of_isClosed_of_t2 fun s hs ↦
    (CWComplex.closed (Set.univ : Set X) s (Set.subset_univ s)).2 fun _ _ ↦
      hs _ CWComplex.isCompact_closedCell

/-- The CG spaces that are Hausdorff and admit a classical CW structure. -/
@[expose] def IsClassicalCWSpace (X : CompactlyGeneratedWeakHausdorff.{u}) : Prop :=
  T2Space X.obj ∧ Nonempty (CWComplex (Set.univ : Set X.obj))

/-- The topological category of CW complexes of HTT Example 1.2.4.2: the full
topological subcategory of CG on the classical CW complexes. -/
abbrev cwTopologicalCategory : TopologicalCategory.{u, u + 1} :=
  cgTopologicalSubcategory IsClassicalCWSpace.{u}

namespace cwTopologicalCategory

/-- A Hausdorff space with a classical CW structure, as an object of
`cwTopologicalCategory`. -/
@[expose] def of (X : Type u) [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)] :
    cwTopologicalCategory.{u} :=
  have := compactlyGeneratedSpace_of_cwComplex X
  ⟨⟨CompactlyGenerated.of X, isWeakHausdorff_of_t2 X⟩,
    show T2Space X ∧ Nonempty (CWComplex (Set.univ : Set X)) from ⟨inferInstance, ⟨inferInstance⟩⟩⟩

/-- Every object of `cwTopologicalCategory` arises from `of`. -/
theorem exists_eq_of (X : cwTopologicalCategory.{u}) :
    ∃ (_ : T2Space X.obj.obj) (_ : CWComplex (Set.univ : Set X.obj.obj)), X = of X.obj.obj := by
  obtain ⟨⟨⟨⟨A, tA⟩, hA⟩, hX⟩, hT, ⟨hC⟩⟩ := X
  exact ⟨hT, hC, rfl⟩

/-- **HTT Example 1.2.4.2**: two objects of the topological category of CW complexes
are equivalent exactly when they are homotopy equivalent. -/
theorem nonempty_iso_iff_homotopyEquiv (X Y : cwTopologicalCategory.{u}) :
    Nonempty (toHo X ≅ toHo Y) ↔ Nonempty (X.obj.obj ≃ₕ Y.obj.obj) :=
  cgTopologicalSubcategory.nonempty_iso_iff_homotopyEquiv X Y

end cwTopologicalCategory

end

end HigherToposTheory
