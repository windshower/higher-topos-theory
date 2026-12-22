module

public import HigherToposTheory.Chapter5.AdjointCompactObjects
public import HigherToposTheory.Chapter7.FunctorFilteredColimits
public import HigherToposTheory.Chapter7.KSheafLocality

import HigherToposTheory.Chapter5.PointwiseColimitDiagrams
import all HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import HigherToposTheory.Chapter7.SheafKSheafEquivalence
import all HigherToposTheory.Chapter7.SheafLimits
import HigherToposTheory.Chapter7.SmallColimitsLeftExact

/-!
# Filtered colimits of `K`-sheaves

Let `X` be a Hausdorff space and `C` a quasicategory with left exact filtered colimits. A filtered
colimit of `K`-sheaves on `X` with values in `C`, formed in the presheaves on the compact subsets of
`X`, is a `K`-sheaf. The proof of
[HTT Corollary 7.3.4.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=794) uses this for
sheaves of spaces.

The first two axioms of HTT Definition 7.3.4.1 say that `F(∅)` is final and that certain squares are
pullback squares, so they are preserved by left exact colimits. The third axiom says that `F(K)` is
the colimit of the `F(K')` for `K ⋐ K'`, and it is preserved by all pointwise colimits. Local
compactness of `X` is not used.

* `LeftExactColimit.isKSheaf_colimitConeApex`: a pointwise colimit of `K`-sheaves is a `K`-sheaf, if
  colimits of the given shape in `C` are left exact.
* `kSheafEvaluation C K`: the functor `Shv_K(X; C) ⟶ C`, `F ↦ F(K)`.
* `LeftExactColimit.exists_colimitDiagram_kSheaves` and
  `LeftExactColimit.isColimitDiagram_kSheaves_iff`: these colimits exist in `Shv_K(X; C)` and are
  computed on the values at the compact subsets.
* `isSmallKappaContinuous_kSheafEvaluation`: `Shv_K(X; C)` has small filtered colimits, and
  evaluation at a compact subset preserves them.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

namespace FunctorFilteredColimits

variable {I C : SSet.{u}} [C.Quasicategory]

private instance : (emptyShape.{u}).Finite :=
  ⟨@Finite.of_subsingleton _ ⟨fun x ↦ isEmptyElim x.simplex⟩⟩

/-- If colimits of shape `I` in `C` are left exact, then a pointwise colimit of functors `A ⟶ C` of
shape `I` has a final value at a vertex of `A` whenever all the functors do. -/
theorem LeftExactColimit.isFinal_app_of_pointwise_colimitDiagram {A : SSet.{u}}
    (L : LeftExactColimit I C) (a : A _⦋0⦌) (q : simplicialRightCone I ⟶ (ihom A).obj C)
    (hq : IsColimitDiagram (q ≫ evalAtVertex a C))
    (hs : ∀ i : I _⦋0⦌, IsFinal C (((functionSpaceVertexEquiv A C).symm
      ((simplicialRightConeDiagram.app I ≫ q).app (op ⦋0⦌) i)).app (op ⦋0⦌) a)) :
    IsFinal C (((functionSpaceVertexEquiv A C).symm (colimitConeApex q)).app (op ⦋0⦌) a) := by
  rw [isFinal_app_iff]
  exact L.isLimitDiagram_comp_of_pointwise_colimitDiagram (K := emptyShape) (SSet.const a) q
    (fun x ↦ by rwa [const_app_vertex]) fun i ↦ (isFinal_app_iff _ a).1 (hs i)

end FunctorFilteredColimits

open FunctorFilteredColimits KSheafLocality

variable {X : Type u} [TopologicalSpace X]

namespace KSheafLocality

/-- Every vertex of the nerve is a compact subset. -/
theorem compactVertex_surjective : Function.Surjective (compactVertex (X := X)) := fun x ↦ by
  obtain ⟨K, hK⟩ := nerveVertex_surjective (SSet.opObjEquiv x)
  exact ⟨K, (congrArg SSet.opObjEquiv.symm hK).trans (SSet.opObjEquiv.symm_apply_apply x)⟩

variable [T2Space X]

/-- Evaluation of `K`-sheaves at a compact subset `K`: the functor `Shv_K(X; C) ⟶ C`,
`F ↦ F(K)`. -/
@[expose] def kSheafEvaluation (C : SSet.{u}) (K : CompactSubsets X) :
    (kSheaves X C : SSet.{u}) ⟶ C :=
  (kSheaves X C).ι ≫ evalAtVertex (compactVertex K) C

/-- On objects, evaluation at `K` is the value at `K` of the underlying presheaf. -/
theorem kSheafEvaluation_app_vertex {C : SSet.{u}} (F : (kSheaves X C : SSet.{u}) _⦋0⦌)
    (K : CompactSubsets X) : (kSheafEvaluation C K).app (op ⦋0⦌) F =
      ((functionSpaceVertexEquiv (nerve (CompactSubsets X)).op C).symm F.val).app (op ⦋0⦌)
        (compactVertex K) := by
  have h := evalAtVertex_app_functionSpaceVertexEquiv
    ((functionSpaceVertexEquiv (nerve (CompactSubsets X)).op C).symm F.val) (compactVertex K)
  rw [Equiv.apply_symm_apply] at h
  exact h

end KSheafLocality

variable {I C : SSet.{u}}

private theorem isColimitDiagram_evalAtVertex
    {q : simplicialRightCone I ⟶ (ihom (nerve (CompactSubsets X)).op).obj C}
    (h : ∀ K : CompactSubsets X, IsColimitDiagram (q ≫ evalAtVertex (compactVertex K) C))
    (x : (nerve (CompactSubsets X)).op _⦋0⦌) : IsColimitDiagram (q ≫ evalAtVertex x C) := by
  obtain ⟨K, rfl⟩ := compactVertex_surjective x
  exact h K

variable [T2Space X] [C.Quasicategory]

/-- **A filtered colimit of `K`-sheaves is a `K`-sheaf.** Let `q` be a cocone of presheaves on the
compact subsets of a Hausdorff space, whose values at every compact subset form a colimit cocone in
`C`, and suppose that colimits of the shape of `q` in `C` are left exact. If all presheaves in the
base of `q` are `K`-sheaves, then so is the presheaf at the cone point. -/
theorem FunctorFilteredColimits.LeftExactColimit.isKSheaf_colimitConeApex
    (L : LeftExactColimit I C)
    (q : simplicialRightCone I ⟶ (ihom (nerve (CompactSubsets X)).op).obj C)
    (hq : ∀ K : CompactSubsets X, IsColimitDiagram (q ≫ evalAtVertex (compactVertex K) C))
    (hs : ∀ i : I _⦋0⦌, IsKSheaf ((functionSpaceVertexEquiv _ C).symm
      ((simplicialRightConeDiagram.app I ≫ q).app (op ⦋0⦌) i))) :
    IsKSheaf ((functionSpaceVertexEquiv _ C).symm (colimitConeApex q)) :=
  ⟨L.isFinal_app_of_pointwise_colimitDiagram _ q (hq _) fun i ↦ (hs i).1,
    fun K K' ↦ L.isPullbackSquare_comp_of_pointwise_colimitDiagram _ q
      (fun _ ↦ isColimitDiagram_evalAtVertex hq _) fun i ↦ (hs i).2.1 K K',
    fun K ↦ isColimitDiagram_comp_of_pointwise _ q
      (fun _ ↦ isColimitDiagram_evalAtVertex hq _) fun i ↦ (hs i).2.2 K⟩

/-- A cocone in `Shv_K(X; C)` is a colimit cocone if its values at every compact subset form a
colimit cocone, provided that the diagrams of values have colimits. -/
private theorem isColimitDiagram_kSheaves_of_evaluation (L : LeftExactColimit I C)
    (q : simplicialRightCone I ⟶ (kSheaves X C : SSet.{u}))
    (h : ∀ K : CompactSubsets X, IsColimitDiagram (q ≫ kSheafEvaluation C K)) :
    IsColimitDiagram q := by
  let : ((ihom (nerve (CompactSubsets X)).op).obj C).Quasicategory :=
    functorSimplicialSet_quasicategory _ C
  exact isColimitDiagram_of_fullSubcategory _ q ((isColimitDiagram_functorSimplicialSet_iff _
    fun _ ↦ L.exists_isColimitDiagram _).2 (isColimitDiagram_evalAtVertex h))

/-- **Filtered colimits of `K`-sheaves exist.** If colimits of shape `I` in `C` are left exact, then
every diagram of `K`-sheaves of shape `I` has a colimit cocone whose values at every compact subset
form a colimit cocone in `C`. -/
theorem FunctorFilteredColimits.LeftExactColimit.exists_colimitDiagram_kSheaves
    (L : LeftExactColimit I C) (p : I ⟶ (kSheaves X C : SSet.{u})) :
    ∃ q : simplicialRightCone I ⟶ (kSheaves X C : SSet.{u}),
      simplicialRightConeDiagram.app I ≫ q = p ∧ IsColimitDiagram q ∧
        ∀ K : CompactSubsets X, IsColimitDiagram (q ≫ kSheafEvaluation C K) := by
  obtain ⟨c, hc, hcolim⟩ : ∃ c : simplicialRightCone I ⟶ (ihom (nerve (CompactSubsets X)).op).obj C,
      simplicialRightConeDiagram.app I ≫ c = p ≫ (kSheaves X C).ι ∧ IsColimitDiagram c :=
    exists_colimitDiagram_functorSimplicialSet (p ≫ (kSheaves X C).ι)
      fun _ ↦ L.exists_isColimitDiagram _
  have hval := (isColimitDiagram_functorSimplicialSet_iff c
    fun _ ↦ L.exists_isColimitDiagram _).1 hcolim
  have hmem (x : ((ihom (nerve (CompactSubsets X)).op).obj C) _⦋0⦌) :
      x ∈ (kSheaves X C).obj (op ⦋0⦌) ↔ IsKSheaf ((functionSpaceVertexEquiv _ C).symm x) := by
    rw [← CompactOrOpen.mem_kSheaves_vertex, Equiv.apply_symm_apply]
  have hbase (i : I _⦋0⦌) : (simplicialRightConeDiagram.app I ≫ c).app (op ⦋0⦌) i ∈
      (kSheaves X C).obj (op ⦋0⦌) := by
    rw [hc]
    exact (p.app (op ⦋0⦌) i).property
  have hrange : Subcomplex.range c ≤ kSheaves X C := by
    apply simplicialJoin_range_le_fullSubcategory
    · exact range_le_fullSubcategory_of_vertices _ _ fun i ↦
        (mem_fullSubcategory_obj_zero _ _).1 (hbase i)
    · apply range_le_fullSubcategory_of_vertices
      intro x
      obtain rfl : x = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) :=
        stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
      exact (mem_fullSubcategory_obj_zero _ _).1 ((hmem _).2
        (L.isKSheaf_colimitConeApex c (fun _ ↦ hval _) fun i ↦ (hmem _).1 (hbase i)))
  have hq (K : CompactSubsets X) : Subcomplex.lift c hrange ≫ kSheafEvaluation C K =
      c ≫ evalAtVertex (compactVertex K) C := by
    rw [kSheafEvaluation, ← Category.assoc, Subcomplex.lift_ι]
  have hval' (K : CompactSubsets X) :
      IsColimitDiagram (Subcomplex.lift c hrange ≫ kSheafEvaluation C K) := (hq K).symm ▸ hval _
  refine ⟨Subcomplex.lift c hrange, ?_, isColimitDiagram_kSheaves_of_evaluation L _ hval', hval'⟩
  apply (cancel_mono (kSheaves X C).ι).1
  rw [Category.assoc, Subcomplex.lift_ι, hc]

/-- **Filtered colimits of `K`-sheaves are computed on compact subsets.** If colimits of shape `I`
in `C` are left exact, then a cocone of `K`-sheaves of shape `I` is a colimit cocone exactly when
its values at every compact subset form a colimit cocone. -/
theorem FunctorFilteredColimits.LeftExactColimit.isColimitDiagram_kSheaves_iff
    (L : LeftExactColimit I C) (q : simplicialRightCone I ⟶ (kSheaves X C : SSet.{u})) :
    IsColimitDiagram q ↔ ∀ K : CompactSubsets X, IsColimitDiagram (q ≫ kSheafEvaluation C K) := by
  refine ⟨fun hq K ↦ ?_, isColimitDiagram_kSheaves_of_evaluation L q⟩
  let : (kSheaves X C : SSet.{u}).Quasicategory :=
    let : ((ihom (nerve (CompactSubsets X)).op).obj C).Quasicategory :=
      functorSimplicialSet_quasicategory _ C
    inferInstanceAs (fullSubcategory _ (kSheafProperty X C) : SSet.{u}).Quasicategory
  obtain ⟨r, hr, hcolim, hval⟩ :=
    L.exists_colimitDiagram_kSheaves (simplicialRightConeDiagram.app I ≫ q)
  exact isColimitDiagram_comp_of_base_eq _ hr.symm hq hcolim (hval K)

/-- If small filtered colimits in `C` are left exact, then `K`-sheaves with values in `C` have small
filtered colimits, and evaluation at a compact subset preserves them. -/
theorem isSmallKappaContinuous_kSheafEvaluation (hC : HasLeftExactFilteredColimits.{u, v} C)
    (K : CompactSubsets X) :
    IsSmallKappaContinuous.{u, w, v} (kSheafEvaluation C K) Cardinal.aleph0 := by
  let : ((ihom (nerve (CompactSubsets X)).op).obj C).Quasicategory :=
    functorSimplicialSet_quasicategory _ C
  have hf {J : SSet.{u}} (hJ : IsKappaFiltered J Cardinal.aleph0.{w}) : IsFiltered J := by
    have h := (isKappaFiltered_lift_iff.{u, w, u} J Cardinal.aleph0).2 hJ
    rw [Cardinal.lift_aleph0, ← Cardinal.lift_aleph0.{w, u}] at h
    exact (isKappaFiltered_lift_iff.{u, u, w} J Cardinal.aleph0).1 h
  exact
    { domain :=
        { quasicategory :=
            inferInstanceAs (fullSubcategory _ (kSheafProperty X C) : SSet.{u}).Quasicategory
          isRegular := Cardinal.isRegular_aleph0
          exists_colimit := fun {J} _ hJ p ↦ by
            obtain ⟨L⟩ := hC J (hf hJ)
            obtain ⟨q, hq, hcolim, -⟩ := L.exists_colimitDiagram_kSheaves p
            exact ⟨q, hq, hcolim⟩ }
      codomain := inferInstance
      preserves_colimit := fun {J} _ hJ q hq ↦ by
        obtain ⟨L⟩ := hC J (hf hJ)
        exact (L.isColimitDiagram_kSheaves_iff q).1 hq K }

end

end HigherToposTheory
