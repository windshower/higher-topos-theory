module

import HigherToposTheory.Chapter6.HypercompletionWhitehead

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial

namespace HigherToposTheory.HypercompletionWhiteheadExample

noncomputable section

private structure PairObject : Type where
  label : Bool

private instance : SmallCategory PairObject where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

private theorem pairHom_isIso {x y : PairObject} (f : x ⟶ y) : IsIso f :=
  ⟨⟨PUnit.unit, rfl, rfl⟩⟩

private abbrev C := nerve PairObject

private theorem edge_isEquivalence (f : (Δ[1] : SSet.{0}) ⟶ C) : IsEquivalenceEdge f := by
  let E : C.HomotopyCategory ≌ PairObject :=
    Cat.equivOfIso (asIso (nerveAdjunction.counit.app (Cat.of PairObject)))
  let e := Edge.mk' (SSet.yonedaEquiv f)
  let : IsIso (E.functor.map (HomotopyCategory.homMk e)) := pairHom_isIso _
  exact isIso_of_reflects_iso (HomotopyCategory.homMk e) E.functor

private def movingEdge : (Δ[1] : SSet.{0}) ⟶ C :=
  SSet.yonedaEquiv.symm (@nerve.edgeMk PairObject _ ⟨false⟩ ⟨true⟩ PUnit.unit).edge

/-- The full hypercompletion of the two-object groupoid contains the actual edge from
false to true. Its lift has the given nonconstant composite in the original nerve. -/
example : ∃ g : (Δ[1] : SSet.{0}) ⟶ (hypercompletion C).toSSet,
    g ≫ hypercompletionInclusion C = movingEdge ∧
      stdSimplex.δ (1 : Fin 2) ≫ (g ≫ hypercompletionInclusion C) ≠
        stdSimplex.δ (0 : Fin 2) ≫ (g ≫ hypercompletionInclusion C) := by
  let : IsIso (hypercompletionInclusion C) :=
    (isIso_hypercompletionInclusion_iff).2 (fun f _ => edge_isEquivalence f)
  let g := movingEdge ≫ inv (hypercompletionInclusion C)
  have hg : g ≫ hypercompletionInclusion C = movingEdge := by simp [g]
  refine ⟨g, hg, ?_⟩
  rw [hg]
  intro e
  have h := congrArg (fun u : (Δ[0] : SSet.{0}) ⟶ C =>
    (nerveEquiv (SSet.yonedaEquiv u)).label) e
  change false = true at h
  cases h

end

end HigherToposTheory.HypercompletionWhiteheadExample
