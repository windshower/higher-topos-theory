module

import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import HigherToposTheory.Chapter7.KSheafFilteredColimits
import HigherToposTheory.Chapter7.LeftExactFilteredColimits

/-!
# Examples for filtered colimits of `K`-sheaves

1. Not every pointwise colimit of `K`-sheaves is a `K`-sheaf. The colimit of the empty diagram is
   the constant presheaf at an initial object, and its value at the empty set is not final. We take
   the partially ordered set `{false < true}` as the target. So the assumption that colimits of the
   given shape are left exact cannot be omitted.
2. In a filtered diagram of `K`-sheaves of spaces suppose that the values at one compact set `K` are
   contractible. Then the value of the colimit at `K` is contractible. For `K = ∅` this is part of
   the proof that the colimit is a `K`-sheaf.
-/

open CategoryTheory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.KSheafLocality
open HigherToposTheory.FunctorFilteredColimits
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace Examples.KSheafFilteredColimits

noncomputable section

/-! ### The empty diagram -/

section Empty

variable (X : Type) [TopologicalSpace X] (E : SSet.{0})

/-- The constant presheaf with value the smallest element of `{false < true}`. -/
def bottom : (nerve (CompactSubsets X)).op ⟶ nerve Bool := SSet.const (nerveVertex false)

/-- The constant cocone of shape `E` at `bottom X`, in the presheaves on compact subsets. -/
def bottomCocone : simplicialRightCone E ⟶ (ihom (nerve (CompactSubsets X)).op).obj (nerve Bool) :=
  SSet.const (functionSpaceVertexEquiv _ _ (bottom X))

private theorem const_app {A D : SSet.{0}} (d : D _⦋0⦌) (a : A _⦋0⦌) :
    (SSet.const d : A ⟶ D).app (op ⦋0⦌) a = d :=
  (congrArg (fun f : ⦋0⦌ ⟶ ⦋0⦌ ↦ D.map f.op d) (Subsingleton.elim _ (𝟙 ⦋0⦌))).trans
    (by rw [op_id, D.map_id]; rfl)

variable [hE : ∀ n, IsEmpty (E.obj n)]

/-- The constant presheaf at the smallest element is the pointwise colimit of the empty diagram. -/
theorem isColimitDiagram_bottomCocone (x : (nerve (CompactSubsets X)).op _⦋0⦌) :
    IsColimitDiagram (K := E) (bottomCocone X E ≫ evalAtVertex x (nerve Bool)) := by
  have h : bottomCocone X E ≫ evalAtVertex x (nerve Bool) = SSet.const (nerveVertex false) := by
    rw [bottomCocone, SSet.const_comp, evalAtVertex_app_functionSpaceVertexEquiv, bottom, const_app]
  refine (congrArg (fun f : simplicialRightCone E ⟶ nerve Bool ↦ IsColimitDiagram f) h).mpr
    ((isColimitDiagram_nerve_iff _).2 ⟨?_, fun _ _ ↦ ?_⟩)
  · rintro _ ⟨k, -⟩
    exact (hE _).elim k
  · exact Bool.false_le _

omit E hE in
/-- The value of this presheaf at the empty set is not final, so it is not a `K`-sheaf. -/
theorem not_isKSheaf_bottom [T2Space X] : ¬ IsKSheaf (bottom X) := fun h ↦ by
  have h' := h.1
  rw [bottom, const_app] at h'
  obtain ⟨t⟩ := (isFinal_nerve_iff_nonempty_isTerminal false).1 h'
  exact absurd (leOfHom (t.from true)) (by decide)

/-- Colimits of the empty shape in `{false < true}` are not left exact, since otherwise the
presheaf above would be a `K`-sheaf. -/
example : ¬ Nonempty (LeftExactColimit E (nerve Bool)) := fun ⟨L⟩ ↦ by
  have hcolim := isColimitDiagram_bottomCocone PUnit E
  have hapex : colimitConeApex (bottomCocone PUnit E) =
      functionSpaceVertexEquiv _ _ (bottom PUnit) := by
    change SSet.yonedaEquiv (_ ≫ SSet.const _) = _
    rw [SSet.comp_const, SSet.yonedaEquiv_const]
  have h := L.isKSheaf_colimitConeApex (bottomCocone PUnit E) (fun _ ↦ hcolim _)
    fun k ↦ (hE _).elim k
  exact not_isKSheaf_bottom PUnit ((congrArg IsKSheaf
    ((congrArg _ hapex).trans (Equiv.symm_apply_apply _ _))).mp h)

end Empty

/-! ### `K`-sheaves of spaces that vanish on a compact set -/

/-- In a small filtered diagram of `K`-sheaves of spaces, if all values at `K` are contractible,
then so is the value at `K` of the colimit. -/
example {X : Type (u + 1)} [TopologicalSpace X] [T2Space X] {I : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} I] (hI : IsFiltered I)
    (q : simplicialRightCone I ⟶ (kSheavesSpaces X : SSet.{u + 1})) (hq : IsColimitDiagram q)
    (K : CompactSubsets X) (h : ∀ i : I _⦋0⦌, IsFinal spaces.{u}
      ((kSheafEvaluation spaces.{u} K).app (op ⦋0⦌)
        ((simplicialRightConeDiagram.app I ≫ q).app (op ⦋0⦌) i))) :
    IsFinal spaces.{u} ((kSheafEvaluation spaces.{u} K).app (op ⦋0⦌) (colimitConeApex q)) := by
  obtain ⟨L⟩ := hasLeftExactFilteredColimits_spaces I hI
  have hK := (L.isColimitDiagram_kSheaves_iff q).1 hq K
  rw [kSheafEvaluation_app_vertex]
  exact L.isFinal_app_of_pointwise_colimitDiagram (compactVertex K)
    (q ≫ (kSheavesSpaces X).ι) hK fun i ↦ by
      have hi := h i
      rwa [kSheafEvaluation_app_vertex] at hi

end

end Examples.KSheafFilteredColimits
