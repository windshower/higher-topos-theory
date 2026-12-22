module

public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices

import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter4.InfinityColimitComparison
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import all HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.RelativeColimitProductCones

/-!
# Colimits of colimits, and pointwise colimits of functors

* `isColimitDiagram_productRightCones`: in a diagram on a product of two right cones, the two orders
  of taking colimits agree. This is
  [HTT Lemma 5.5.2.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=481) over a point.
* `isColimitDiagram_comp_of_pointwise`: a pointwise colimit of functors sends a cocone to a colimit
  cocone if every functor in the diagram does. The shapes are arbitrary.
* `isColimitDiagram_comp_of_base_eq`: whether a functor preserves the colimit of a diagram does not
  depend on the choice of the colimit cocone.

The versions for limits are in `HigherToposTheory.Chapter5.PointwiseLimitDiagrams`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {A K L C D : SSet.{u}}

/-- A vertex of the base of a right cone. -/
abbrev rightConeBaseVertex (k : K _⦋0⦌) : (simplicialRightCone K) _⦋0⦌ :=
  (simplicialJoinInl K (Δ[0] : SSet.{u})).app (op ⦋0⦌) k

/-- **Colimits commute with colimits.** Suppose that a diagram on a product of two right cones
restricts to a colimit cocone on the second factor at each vertex of the first cone, and to a
colimit cocone on the first factor at each vertex of the base of the second cone. Then it restricts
to a colimit cocone on the first factor at the second cone point. -/
theorem isColimitDiagram_productRightCones [C.Quasicategory]
    (p : simplicialRightCone L ⊗ simplicialRightCone K ⟶ C)
    (h₁ : ∀ x : (simplicialRightCone L) _⦋0⦌, IsColimitDiagram (K := K)
      (lift (SSet.const x) (𝟙 (simplicialRightCone K)) ≫ p))
    (h₂ : ∀ k : K _⦋0⦌, IsColimitDiagram (K := L)
      (lift (𝟙 (simplicialRightCone L)) (SSet.const (rightConeBaseVertex k)) ≫ p)) :
    IsColimitDiagram (K := L) (lift (𝟙 (simplicialRightCone L))
      (SSet.const (SSet.yonedaEquiv (simplicialRightConePoint.app K))) ≫ p) := by
  let : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_point
  let T := stdSimplex.isTerminalObj₀.{u}
  have hq : SimplicialMap.IsCategoricalFibration (T.from C) :=
    (SimplicialMap.isCategoricalFibration_iff_innerFibration_of_isTerminal _ T).2
      ((quasicategory_iff_of_isTerminal _ T).1 inferInstance)
  have hrel {M : SSet.{u}} (c : simplicialRightCone M ⟶ C) :=
    isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal T (T.from C) c
  have hfst {f g : simplicialRightCone K ⟶ simplicialRightCone L} (e : f = g) :
      IsColimitDiagram (K := K) (lift f (𝟙 (simplicialRightCone K)) ≫ p) =
        IsColimitDiagram (K := K) (lift g (𝟙 (simplicialRightCone K)) ≫ p) := by rw [e]
  have hsnd {f g : simplicialRightCone L ⟶ simplicialRightCone K} (e : f = g) :
      IsColimitDiagram (K := L) (lift (𝟙 (simplicialRightCone L)) f ≫ p) =
        IsColimitDiagram (K := L) (lift (𝟙 (simplicialRightCone L)) g ≫ p) := by rw [e]
  have h := isRelativeColimitDiagram_productRightCones (T.from C) hq p
    (fun x ↦ (hrel (M := K) _).2 ((hfst (toPoint_comp_eq_const x)).mpr (h₁ _)))
    (fun y ↦ (hrel (M := L) _).2 ((hsnd ((toPoint_comp_eq_const _).trans
      (congrArg SSet.const (SSet.yonedaEquiv_comp y _)))).mpr (h₂ _)))
  exact (hsnd (toPoint_comp_eq_const _)).mp ((hrel (M := L) _).1 h)

/-- **A pointwise colimit of functors preserves the colimit cocones that all the functors
preserve.** Let `c` be a cocone in `A`, and let `q` be a cocone of functors `A ⟶ C` whose values at
the vertices of `c` are colimit cocones. If every functor in the base of `q` sends `c` to a colimit
cocone, then so does the functor at the cone point of `q`. -/
theorem isColimitDiagram_comp_of_pointwise [C.Quasicategory]
    (c : simplicialRightCone L ⟶ A) (q : simplicialRightCone K ⟶ (ihom A).obj C)
    (hq : ∀ x : (simplicialRightCone L) _⦋0⦌,
      IsColimitDiagram (q ≫ evalAtVertex (c.app (op ⦋0⦌) x) C))
    (hc : ∀ k : K _⦋0⦌, IsColimitDiagram (c ≫ (functionSpaceVertexEquiv A C).symm
      ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k))) :
    IsColimitDiagram (c ≫ (functionSpaceVertexEquiv A C).symm (colimitConeApex q)) := by
  have hfirst (x : (simplicialRightCone L) _⦋0⦌) :
      lift (SSet.const x) (𝟙 (simplicialRightCone K)) ≫ c ▷ simplicialRightCone K ≫ uncurry q =
        q ≫ evalAtVertex (c.app (op ⦋0⦌) x) C := by
    rw [comp_evalAtVertex, lift_whiskerRight_assoc, SSet.const_comp]
  have hsecond (y : (simplicialRightCone K) _⦋0⦌) :
      lift (𝟙 (simplicialRightCone L)) (SSet.const y) ≫ c ▷ simplicialRightCone K ≫ uncurry q =
        c ≫ (functionSpaceVertexEquiv A C).symm (q.app (op ⦋0⦌) y) := by
    rw [← slice_uncurry, lift_whiskerRight_assoc, comp_lift_assoc, Category.id_comp,
      Category.comp_id, SSet.comp_const]
  have h := isColimitDiagram_productRightCones (c ▷ simplicialRightCone K ≫ uncurry q)
    (fun x ↦ (hfirst x).symm ▸ hq x) (fun k ↦ (hsecond _).symm ▸ hc k)
  exact (congrArg (fun f : simplicialRightCone L ⟶ C ↦ IsColimitDiagram f) ((hsecond _).trans
    (congrArg (fun v ↦ c ≫ (functionSpaceVertexEquiv A C).symm v)
      (SSet.yonedaEquiv_comp (simplicialRightConePoint.app K) q).symm))).mp h

/-! ### Preservation of one colimit diagram -/

/-- If a functor preserves one colimit diagram extending a given diagram, then it preserves every
colimit diagram extending it. -/
theorem isColimitDiagram_comp_of_base_eq [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D)
    {q r : simplicialRightCone K ⟶ C}
    (h : simplicialRightConeDiagram.app K ≫ q = simplicialRightConeDiagram.app K ≫ r)
    (hq : IsColimitDiagram q) (hr : IsColimitDiagram r) (hF : IsColimitDiagram (r ≫ F)) :
    IsColimitDiagram (q ≫ F) := by
  let p := simplicialRightConeDiagram.app K ≫ r
  let P := simplicialUndercategoryPostcomp p F
  let : (simplicialUndercategory p).Quasicategory := quasicategory_simplicialUndercategory p
  let : (simplicialUndercategory (p ≫ F)).Quasicategory := quasicategory_simplicialUndercategory _
  let v (c : simplicialRightCone K ⟶ C) (hc : simplicialRightConeDiagram.app K ≫ c = p) :
      (simplicialUndercategory p) _⦋0⦌ := (simplicialUndercategoryVertexEquiv p).symm ⟨c, hc⟩
  have hv (c : simplicialRightCone K ⟶ C) (hc) :
      IsColimitDiagram c ↔ SimplicialMap.IsHInitial (v c hc) := by
    rw [← isInfinityColimit_iff_isHInitial, isInfinityColimit_iff_isColimitDiagram]
    simp only [v, Equiv.apply_symm_apply]
  have hP (c : simplicialRightCone K ⟶ C) (hc) :
      IsColimitDiagram (c ≫ F) ↔ SimplicialMap.IsHInitial (P.app (op ⦋0⦌) (v c hc)) := by
    rw [← isInfinityColimit_iff_isHInitial, isInfinityColimit_iff_isColimitDiagram]
    have e : (simplicialUndercategoryVertexEquiv (p ≫ F) (P.app (op ⦋0⦌) (v c hc))).val =
        c ≫ F := by
      rw [simplicialUndercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
        simplicialUndercategoryHomEquiv_postcomp, ← simplicialUndercategoryVertexEquiv_apply_val]
      exact congrArg (fun d ↦ d.val ≫ F)
        ((simplicialUndercategoryVertexEquiv p).apply_symm_apply ⟨c, hc⟩)
    exact (Iff.of_eq (congrArg (fun d ↦ IsColimitDiagram (K := K) d) e)).symm
  obtain ⟨iq⟩ := ((hv q h).1 hq).isInitial_homotopyCategory
  obtain ⟨ir⟩ := ((hv r rfl).1 hr).isInitial_homotopyCategory
  have e : HomotopyCategory.mk (P.app (op ⦋0⦌) (v r rfl)) ≅
      HomotopyCategory.mk (P.app (op ⦋0⦌) (v q h)) :=
    (SSet.mapHomotopyCategory P).mapIso (ir.uniqueUpToIso iq)
  exact (hP q h).2
    ((SimplicialMap.isHInitial_iff_of_homotopyCategoryIso e).1 ((hP r rfl).1 hF))

end

end HigherToposTheory
