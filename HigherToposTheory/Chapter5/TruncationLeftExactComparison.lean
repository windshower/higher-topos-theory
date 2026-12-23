module

public import HigherToposTheory.Chapter5.LeftAdjointSpaces
public import HigherToposTheory.Chapter6.ToposFibrations
public import HigherToposTheory.Chapter6.TruncatedObjectLocalizations

import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionFullSubcategories
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter6.ToposAdjointFunctors

/-!
# Truncation commutes with left exact left adjoints

[HTT Proposition 5.5.6.28](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=518), April 2017,
printed p. 500. Let `F : C ⟶ D` be a left exact functor between ∞-categories with finite limits.
By [HTT Proposition 5.5.6.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=514), `F`
restricts to a functor `τ≤k F : τ≤k C ⟶ τ≤k D`. If `F` has a right adjoint `G`, then for given
truncation reflections `τ≤k^C` and `τ≤k^D` the two composites `τ≤k^D ∘ F` and `τ≤k F ∘ τ≤k^C`
are equivalent.

The proof follows the source. The right adjoint `G` is left exact, so it restricts to
`τ≤k G : τ≤k D ⟶ τ≤k C`, and `τ≤k F` is left adjoint to `τ≤k G`. By
[HTT Proposition 5.2.2.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=360) the two
composites are left adjoint to `G ∘ ι_D` and `ι_C ∘ τ≤k G`. These two functors are equal, so the
left adjoints are equivalent.

## Main results

- `IsLeftExact.preservesTruncatedObjects`: the hypothesis of `truncatedObjectsMap` for a left
  exact functor out of an ∞-category with finite limits.
- `IsLeftExact.areHomotopic_truncation_comp`: the comparison `τ≤k^D ∘ F ≃ τ≤k F ∘ τ≤k^C`, for a
  left exact functor with a right adjoint and given truncation reflections.
- `IsLeftExact.areHomotopic_truncation_comp_ι`: the same comparison after the inclusion
  `τ≤k D ⊆ D`, that is `ι ∘ τ≤k^D ∘ F ≃ F ∘ ι ∘ τ≤k^C`.
- `IsInfinityTopos.areHomotopic_truncation_comp`: for ∞-topoi the right adjoint exists for every
  functor which preserves small colimits, so the hypothesis of the source suffices there.

## Scope

The source treats presentable ∞-categories `C` and `D` and a left exact functor `F` which
preserves small colimits. Two inputs of the printed proof are not yet in the Book for general
presentable ∞-categories: the existence of the truncation reflections (HTT Proposition 5.5.6.18)
and the right adjoint of `F` (HTT Corollary 5.5.2.9). The general statement takes the reflections
and the right adjoint as hypotheses. For ∞-topoi both are available, and
`IsInfinityTopos.areHomotopic_truncation_comp` needs only the printed hypotheses on `F`.
-/

public section

open CategoryTheory Opposite SSet
open HigherToposTheory.PresheafAmbient (PreservesSmallColimits)
open scoped Simplicial

universe u v

namespace HigherToposTheory

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]

/-- A left exact functor out of an ∞-category with finite limits carries `k`-truncated objects to
`k`-truncated objects (HTT Proposition 5.5.6.16). This is the hypothesis of
`truncatedObjectsMap`. -/
theorem IsLeftExact.preservesTruncatedObjects {F : C ⟶ D} (hF : IsLeftExact F)
    (hC : AdmitsFiniteColimits C.op) (k : ℤ) (x : C _⦋0⦌) (hx : IsTruncatedObject k x) :
    IsTruncatedObject k (F.app (op ⦋0⦌) x) :=
  IsLeftExact.isTruncatedObject_map hF
    (fun K _ p ↦ admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hC K p) k hx

/-- **HTT Proposition 5.5.6.28**, for given truncation reflections and a given right adjoint. Let
`F : C ⟶ D` be a left exact functor between ∞-categories with finite limits, with a right adjoint
`G`. Let `RC : C ⟶ τ≤k C` and `RD : D ⟶ τ≤k D` be left adjoint to the inclusions. Then
`RD ∘ F` is equivalent to `τ≤k F ∘ RC`, where `τ≤k F : τ≤k C ⟶ τ≤k D` is the restriction of `F`. -/
theorem IsLeftExact.areHomotopic_truncation_comp {F : C ⟶ D} {G : D ⟶ C} (hF : IsLeftExact F)
    (adj : IsQuasicategoryLeftAdjoint F G) (hC : AdmitsFiniteColimits C.op)
    (hD : AdmitsFiniteColimits D.op) {k : ℤ} {RC : C ⟶ (truncatedObjects k C : SSet.{u})}
    {RD : D ⟶ (truncatedObjects k D : SSet.{u})}
    (hRC : IsQuasicategoryLeftAdjoint RC (truncatedObjects k C).ι)
    (hRD : IsQuasicategoryLeftAdjoint RD (truncatedObjects k D).ι) :
    AreHomotopic (F ≫ RD) (RC ≫ truncatedObjectsMap F k (hF.preservesTruncatedObjects hC k)) := by
  let : (truncatedObjects k C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let : (truncatedObjects k D : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  -- The right adjoint is left exact, so it restricts to the truncated objects.
  have hG := (adj.isLeftExact_right hD).preservesTruncatedObjects hD k
  -- The restricted functors are adjoint.
  have adjk : IsQuasicategoryLeftAdjoint
      (truncatedObjectsMap F k (hF.preservesTruncatedObjects hC k)) (truncatedObjectsMap G k hG) :=
    adj.restrict_fullSubcategories (truncatedObjectsMap_ι _ _ _) (truncatedObjectsMap_ι _ _ _)
  -- Both composites are left adjoint to the same functor `τ≤k D ⟶ C`.
  have h₁ := isQuasicategoryLeftAdjoint_comp _ _ _ _ adj hRD
  have h₂ := isQuasicategoryLeftAdjoint_comp _ _ _ _ hRC adjk
  rw [truncatedObjectsMap_ι] at h₂
  exact h₁.areHomotopic_of_commonRightAdjoint h₂

/-- **HTT Proposition 5.5.6.28** in the ambient target. Under the hypotheses of
`IsLeftExact.areHomotopic_truncation_comp`, `ι ∘ RD ∘ F` is equivalent to `F ∘ ι ∘ RC`. -/
theorem IsLeftExact.areHomotopic_truncation_comp_ι {F : C ⟶ D} {G : D ⟶ C} (hF : IsLeftExact F)
    (adj : IsQuasicategoryLeftAdjoint F G) (hC : AdmitsFiniteColimits C.op)
    (hD : AdmitsFiniteColimits D.op) {k : ℤ} {RC : C ⟶ (truncatedObjects k C : SSet.{u})}
    {RD : D ⟶ (truncatedObjects k D : SSet.{u})}
    (hRC : IsQuasicategoryLeftAdjoint RC (truncatedObjects k C).ι)
    (hRD : IsQuasicategoryLeftAdjoint RD (truncatedObjects k D).ι) :
    AreHomotopic (F ≫ RD ≫ (truncatedObjects k D).ι) (RC ≫ (truncatedObjects k C).ι ≫ F) := by
  have h := (hF.areHomotopic_truncation_comp adj hC hD hRC hRD).comp_right (truncatedObjects k D).ι
  simpa only [Category.assoc, truncatedObjectsMap_ι] using h

/-- **HTT Proposition 5.5.6.28 for ∞-topoi.** Let `F : X ⟶ Y` be a left exact functor between
∞-topoi which preserves small colimits, and let `RX` and `RY` be `k`-truncation reflections.
Then `RY ∘ F` is equivalent to `τ≤k F ∘ RX`. The right adjoint of `F` is supplied by the
adjoint functor theorem for ∞-topoi. -/
theorem IsInfinityTopos.areHomotopic_truncation_comp {X Y : SSet.{max (u + 1) v}}
    [X.Quasicategory] [Y.Quasicategory] (hX : IsInfinityTopos.{u, v} X)
    (hY : IsInfinityTopos.{u, v} Y) {F : X ⟶ Y} (hF : IsLeftExact F)
    (hc : PreservesSmallColimits.{u} F) {k : ℤ}
    {RX : X ⟶ (truncatedObjects k X : SSet.{max (u + 1) v})}
    {RY : Y ⟶ (truncatedObjects k Y : SSet.{max (u + 1) v})}
    (hRX : IsQuasicategoryLeftAdjoint RX (truncatedObjects k X).ι)
    (hRY : IsQuasicategoryLeftAdjoint RY (truncatedObjects k Y).ι) :
    AreHomotopic (F ≫ RY)
      (RX ≫ truncatedObjectsMap F k
        (hF.preservesTruncatedObjects (IsInfinityTopos.admitsFiniteColimits_op hX) k)) := by
  obtain ⟨G, adj⟩ := IsInfinityTopos.exists_rightAdjoint hX hY hc
  exact hF.areHomotopic_truncation_comp adj (IsInfinityTopos.admitsFiniteColimits_op hX)
    (IsInfinityTopos.admitsFiniteColimits_op hY) hRX hRY

end HigherToposTheory
