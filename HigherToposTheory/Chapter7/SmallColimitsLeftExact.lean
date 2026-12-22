module

public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter7.SheavesAndKSheaves
public import Mathlib.Topology.Homeomorph.Lemmas

import all HigherToposTheory.Chapter5.ColimitFunctorLimitDiagrams
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import HigherToposTheory.Chapter5.SiftedColimitProducts
import all HigherToposTheory.Chapter7.FunctorFilteredColimits

/-!
# Small colimits and left exact filtered colimits

[HTT Definition 7.3.4.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=787) says when filtered
colimits in a presentable ∞-category are left exact. The Book states its consequences for
quasicategories `C` with `HasLeftExactFilteredColimits`: every small filtered ∞-category `I` has
some left exact colimit functor `Fun(I, C) ⟶ C`. This follows if `C` has small colimits and if all
colimit functors `Fun(I, C) ⟶ C` are left exact. Of the assumption that `C` is presentable, only the
existence of small colimits is used, and accessibility is not.

As an application we state
[HTT Theorem 7.3.4.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=789) for quasicategories
with small colimits in which filtered colimits are left exact, and for a space `X` in the universe
that bounds the small colimits.

## Main definitions and results

- `FunctorFilteredColimits.FilteredColimitsAreLeftExact`: the condition of HTT Definition 7.3.4.2.
- `FunctorFilteredColimits.hasLeftExactFilteredColimits_of_admitsSmallColimits`: the implication.
- `FunctorFilteredColimits.HasLeftExactFilteredColimits.filteredColimitsAreLeftExact`: the converse
  for quasicategories with finite limits.
- `CompactOrOpen.isKSheaf_and_isPointwiseRightKan_iff_of_admitsSmallColimits`: the theorem.
-/

public section

open CategoryTheory MonoidalClosed Opposite SSet
open scoped Simplicial
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.KSheafLocality
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)

universe u v w

namespace HigherToposTheory

namespace FunctorFilteredColimits

/-- **The condition of HTT Definition 7.3.4.2.** Every colimit functor `Fun(I, C) ⟶ C` of a small
filtered ∞-category `I` is left exact. The colimit functors are given by the sections of the
restriction from colimit diagrams to diagrams of shape `I`. In a presentable ∞-category they exist.
Without this assumption the condition can hold for trivial reasons, so it is used together with the
existence of small colimits. -/
@[expose] def FilteredColimitsAreLeftExact (C : SSet.{u}) : Prop :=
  ∀ (I : SSet.{u}) [FunctorToTypes.Small.{v} I], IsFiltered I →
    ∀ s : functorSimplicialSet I C ⟶ (colimitDiagrams I C : SSet.{u}),
      s ≫ colimitDiagramRestriction I C = 𝟙 _ → IsLeftExact (colimitFunctorFromSection s)

/-- If a quasicategory has small colimits and filtered colimits in it are left exact, then every
small filtered ∞-category has a left exact colimit functor. -/
theorem hasLeftExactFilteredColimits_of_admitsSmallColimits {C : SSet.{u}} [C.Quasicategory]
    (hC : AdmitsSmallColimits.{v} C) (h : FilteredColimitsAreLeftExact.{u, v} C) :
    HasLeftExactFilteredColimits.{u, v} C := by
  intro I _ hI
  obtain ⟨s, hs⟩ := exists_colimitDiagramSection_of_colimits fun d : I ⟶ C ↦ hC d
  exact ⟨⟨s, hs, h I hI s hs⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- Two colimit functors of the same shape are homotopic. -/
theorem areHomotopic_colimitFunctorFromSection {I C : SSet.{u}} [C.Quasicategory]
    {s s' : functorSimplicialSet I C ⟶ (colimitDiagrams I C : SSet.{u})}
    (hs : s ≫ colimitDiagramRestriction I C = 𝟙 _)
    (hs' : s' ≫ colimitDiagramRestriction I C = 𝟙 _) :
    AreHomotopic (colimitFunctorFromSection s') (colimitFunctorFromSection s) := by
  let g : (ihom I).obj C ⟶ (ihom (simplicialRightCone I)).obj C := s' ≫ (colimitDiagrams I C).ι
  -- The family of colimit diagrams given by `s'` is one pointwise colimit diagram.
  let r : simplicialRightCone I ⟶ (ihom ((ihom I).obj C)).obj C := transposeFamily g
  have hr (x) : IsColimitDiagram (r ≫ evalAtVertex x C) := by
    dsimp only [r]
    rw [transposeFamily_apply, ← diagramVertexEquiv_eq]
    exact (mem_colimitDiagrams_vertex _).1 (s'.app (op ⦋0⦌) x).property
  have hbase : transposeFamily (simplicialRightConeDiagram.app I ≫ r) = 𝟙 _ := by
    rw [transposeFamily_pre, transposeFamily_twice]
    exact (Category.assoc _ _ _).trans ((congrArg (s' ≫ ·) colimitDiagramRestriction_eq.symm).trans
      hs')
  have h := areHomotopic_apex_transpose hs r hr
  rwa [hbase, Category.id_comp, colimitConeApex_eq_app_coneApex, ← transposeFamily_apply,
    transposeFamily_twice, show g ≫ evalAtVertex (coneApex I) C = colimitFunctorFromSection s' from
      (Category.assoc _ _ _).trans (colimitFunctor_eq_apex s').symm] at h

/-- If a quasicategory has finite limits, then the condition in HTT Definition 7.3.4.2 does not
depend on the choice of the colimit functors: it holds if every small filtered ∞-category has a left
exact colimit functor. -/
theorem HasLeftExactFilteredColimits.filteredColimitsAreLeftExact {C : SSet.{u}}
    [C.Quasicategory] (h : HasLeftExactFilteredColimits.{u, v} C)
    (hC : AdmitsFiniteColimits C.op) : FilteredColimitsAreLeftExact.{u, v} C := by
  intro I _ hI s hs
  obtain ⟨L⟩ := h I hI
  let : ((ihom I).obj C).Quasicategory := functorSimplicialSet_quasicategory I C
  have hfin := admitsFiniteLimits_functor I C hC
  refine (isLeftExact_iff_preservesFiniteLimitDiagrams hfin _).2 fun K _ q hq ↦ ?_
  exact (isLimitDiagram_iff_of_areHomotopic
    ((areHomotopic_colimitFunctorFromSection hs L.restrict_chooseCone).comp_left q)).1
    ((isLeftExact_iff_preservesFiniteLimitDiagrams hfin _).1 L.leftExact K q hq)

/-- A left exact colimit functor of shape `I` contains a colimit diagram for each diagram of shape
`I`. -/
theorem LeftExactColimit.exists_isColimitDiagram {I C : SSet.{u}} (L : LeftExactColimit I C)
    (d : I ⟶ C) : ∃ q : simplicialRightCone I ⟶ C,
      simplicialRightConeDiagram.app I ≫ q = d ∧ IsColimitDiagram q := by
  obtain ⟨h₁, h₂, -⟩ := colimitFunctorFromSection_vertex L.restrict_chooseCone
    ((functorSimplicialSetVertexEquiv I C).symm d)
  rw [Equiv.apply_symm_apply] at h₁
  exact ⟨_, h₁, h₂⟩

end FunctorFilteredColimits

/-- The lift of a locally compact space to a larger universe is locally compact. -/
instance locallyCompactSpace_ulift (X : Type v) [TopologicalSpace X] [LocallyCompactSpace X] :
    LocallyCompactSpace (ULift.{w} X) :=
  Homeomorph.ulift.isClosedEmbedding.locallyCompactSpace

namespace CompactOrOpen

open FunctorFilteredColimits

/-- **HTT Theorem 7.3.4.9** for a locally compact Hausdorff space `X` in the universe `v`, and a
quasicategory `C` that has `v`-small colimits and in which filtered colimits are left exact. This is
the printed statement, except that `C` does not have to be accessible. -/
theorem isKSheaf_and_isPointwiseRightKan_iff_of_admitsSmallColimits (X : Type v)
    [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] {C : SSet.{max v w}} [C.Quasicategory]
    (hC : AdmitsSmallColimits.{v} C) (h : FilteredColimitsAreLeftExact.{max v w, v} C)
    (F : nerve (CompactOrOpen (ULift.{w} X))ᵒᵖ ⟶ C) :
    (IsKSheaf (iK (ULift.{w} X) ≫ F) ∧
        IsPointwiseRightKan (posetObjProp fun S : CompactOrOpen (ULift.{w} X) ↦ IsCompact S.1) F) ↔
      (IsSheaf (iU (ULift.{w} X) ≫ F) ∧
        IsPointwiseLeftKan (posetObjProp fun S : CompactOrOpen (ULift.{w} X) ↦ IsOpen S.1) F) :=
  isKSheaf_and_isPointwiseRightKan_iff _
    (hasLeftExactFilteredColimits_of_admitsSmallColimits hC h) F

end CompactOrOpen

end HigherToposTheory
