module

import HigherToposTheory.Chapter5.StronglySaturatedPreimages
import HigherToposTheory.Chapter5.FactorizationLocalization
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import Mathlib.Order.GaloisConnection.Basic

/-!
The first projection of the nerve of the Boolean square preserves all small
colimits. Its equivalence kernel contains the vertical edge through `true`,
whose endpoints are distinct in the original nerve.
-/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial

namespace HigherToposTheory.Examples.StronglySaturatedPreimages

private local instance : Category (Bool × Bool) := Preorder.smallCategory _

private abbrev first : (Bool × Bool) ⥤ Bool :=
  (monotone_fst : Monotone (Prod.fst : Bool × Bool → Bool)).functor

private theorem projection_adjunction :
    GaloisConnection (Prod.fst : Bool × Bool → Bool) (fun b ↦ (b, true)) := by
  intro p b
  change p.1 ≤ b ↔ p.1 ≤ b ∧ p.2 ≤ true
  simp

private theorem projection_preservesColimits :
    PresheafAmbient.PreservesSmallColimits.{0,0} (nerveMap first) := by
  intro K _ q hq
  change simplicialJoin K (Δ[0] : SSet.{0}) ⟶ nerve (Bool × Bool) at q
  have h := projection_adjunction.isLUB_l_image ((isColimitDiagram_nerve_iff q).1 hq)
  apply (isColimitDiagram_nerve_iff (q ≫ nerveMap first)).2
  rw [← Set.range_comp] at h
  exact h

private theorem nerve_admitsSmallColimits (U : Type) [CompleteLattice U] :
    PresheafAmbient.AdmitsSmallColimits.{0,0} (nerve U) := by
  intro K _ p
  exact (hasSmallColimits_nerve_iff.2 fun s ↦ ⟨sSup s, isLUB_sSup s⟩) K p

private abbrev vertical : (nerve (Bool × Bool)).Edge
    (nerveEquiv.symm (true, false)) (nerveEquiv.symm (true, true)) :=
  nerve.edgeMk (homOfLE (by decide : (true, false) ≤ (true, true)))

private abbrev f : (Δ[1] : SSet.{0}) ⟶ nerve (Bool × Bool) :=
  SSet.yonedaEquiv.symm vertical.edge

private theorem vertical_not_equivalence : ¬ IsEquivalenceEdge f := by
  intro hf
  obtain ⟨e⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 hf
  have e' : vertical.InvStruct := e.ofEq (by
    rw [SSet.Edge.mk'_edge, Equiv.apply_symm_apply])
  have h := leOfHom (nerve.homEquiv e'.inv)
  exact (by decide : ¬ true ≤ false) h.2

set_option backward.isDefEq.respectTransparency false in
private theorem projected_vertical_equivalence : IsEquivalenceEdge (f ≫ nerveMap first) := by
  have h : f ≫ nerveMap first = SSet.const (nerveEquiv.symm true) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      nerve.edgeMk_edge, nerveMap_app_mk₁]
    have hm : first.map (homOfLE (by decide : (true, false) ≤ (true, true))) = 𝟙 true :=
      Subsingleton.elim _ _
    let v : (nerve Bool) _⦋0⦌ := nerveEquiv.symm true
    have hdegenerate :
        SSet.yonedaEquiv (SSet.const (X := (Δ[1] : SSet.{0})) v) = ComposableArrows.mk₁ (𝟙 true) := by
      rw [← SSet.comp_const (stdSimplex.σ (0 : Fin 1)), stdSimplex.yonedaEquiv_σ_comp,
        SSet.yonedaEquiv_const]
      exact nerve.σ_zero_nerveEquiv_symm true
    exact (congrArg ComposableArrows.mk₁ hm).trans hdegenerate.symm
  rw [h]
  exact isEquivalenceEdge_const _

example :
    LocalEquivalences.IsStronglySaturated.{0,0}
        {e | IsEquivalenceEdge (e ≫ nerveMap first)} ∧
      IsEquivalenceEdge (f ≫ nerveMap first) ∧ ¬ IsEquivalenceEdge f :=
  ⟨isStronglySaturated_equivalenceKernel (nerveMap first)
    (nerve_admitsSmallColimits _) (nerve_admitsSmallColimits _) projection_preservesColimits,
    projected_vertical_equivalence, vertical_not_equivalence⟩

end HigherToposTheory.Examples.StronglySaturatedPreimages
