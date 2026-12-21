module

import HigherToposTheory.Chapter3.FiniteEquivalenceDetector
import HigherToposTheory.Chapter1.StandardSimplexEdges

open CategoryTheory SSet
open HigherToposTheory.FiniteEquivalenceDetector SSet.HomotopyCategory
open scoped Simplicial

namespace HigherToposTheory.Examples.FiniteEquivalenceDetector

example : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
    (SSet.yonedaEquiv.symm coherentIso.hom.{0}.edge)))) :=
  (isIso_homMk_iff_extends _).2 ⟨toCoherentIso, edge_toCoherentIso⟩

-- The distinguished edge joins distinct vertices of the finite quotient.
example :
    shape.{0}.δ 1 (SSet.yonedaEquiv edge) ≠ shape.{0}.δ 0 (SSet.yonedaEquiv edge) := by
  let e := Edge.mk' (SSet.yonedaEquiv edge.{0})
  have he : (e.map toCoherentIso).edge = coherentIso.hom.edge := by
    rw [Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, edge_toCoherentIso,
      Equiv.apply_symm_apply]
  have hs := (e.map toCoherentIso).src_eq
  have ht := (e.map toCoherentIso).tgt_eq
  rw [he, coherentIso.hom.src_eq] at hs
  rw [he, coherentIso.hom.tgt_eq] at ht
  intro h
  have hv := hs.trans ((congrArg (toCoherentIso.app (Opposite.op ⦋0⦌)) h).trans ht.symm)
  exact Bool.false_ne_true (congrArg (fun v : coherentIso.{0} _⦋0⦌ ↦ WalkingIso.equivBool (v.obj 0)) hv)

-- A map out of the detector cannot send its edge to the nonidentity edge of the standard
-- interval. That would produce a simplicial edge from 1 to 0 in the interval.
example : ¬ ∃ g : shape.{0} ⟶ (Δ[1] : SSet.{0}), edge ≫ g = 𝟙 _ := by
  rintro ⟨g, hg⟩
  let f := Edge.mk' (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0})))
  have he : ((Edge.mk' (SSet.yonedaEquiv edge.{0})).map g).edge = f.edge := by
    rw [Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, hg]
    rfl
  exact stdSimplex_one_false_of_edge ((edgeInvStruct.map g).ofEq he).inv rfl rfl

end HigherToposTheory.Examples.FiniteEquivalenceDetector
