module

import HigherToposTheory.Chapter2.NonpositiveCategoryReflection
import HigherToposTheory.Chapter2.Bifibrations
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter1.StandardSimplexEdges

open CategoryTheory MonoidalCategory HigherToposTheory Opposite SSet
open CartesianMonoidalCategory (snd)
open scoped Simplicial

namespace NonpositiveCategoryReflectionExamples

private abbrev square : SSet.{0} := coherentIso.{0} ⊗ Δ[1]

private instance : square.Quasicategory :=
  quasicategory_of_innerFibration (snd coherentIso (Δ[1] : SSet.{0}))

private abbrev leftEnd : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
private abbrev rightEnd : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1

private abbrev a : square _⦋0⦌ := (coherentIso.x₀, leftEnd)
private abbrev b : square _⦋0⦌ := (coherentIso.x₁, leftEnd)
private abbrev c : square _⦋0⦌ := (coherentIso.x₀, rightEnd)

-- The reflection identifies the two vertices of the walking isomorphism
-- over the initial vertex of the interval and keeps the other end distinct.
example : a ≠ b ∧
    (zeroCategoryReflectionUnit square).app (op ⦋0⦌) a =
      (zeroCategoryReflectionUnit square).app (op ⦋0⦌) b ∧
    (zeroCategoryReflectionUnit square).app (op ⦋0⦌) a ≠
      (zeroCategoryReflectionUnit square).app (op ⦋0⦌) c := by
  let e := Edge.id leftEnd
  let f : Edge a b := ⟨(coherentIso.hom.edge, e.edge), Prod.ext coherentIso.hom.src_eq e.src_eq,
    Prod.ext coherentIso.hom.tgt_eq e.tgt_eq⟩
  let g : Edge b a := ⟨(coherentIso.inv.edge, e.edge), Prod.ext coherentIso.inv.src_eq e.src_eq,
    Prod.ext coherentIso.inv.tgt_eq e.tgt_eq⟩
  refine ⟨fun h ↦ coherentIso_x₀_ne_x₁ (congrArg Prod.fst h),
    (zeroCategoryReflectionUnit_vertex_eq_iff square a b).2 ⟨⟨f⟩, ⟨g⟩⟩, ?_⟩
  intro h
  obtain ⟨p⟩ := ((zeroCategoryReflectionUnit_vertex_eq_iff square a c).1 h).2
  exact stdSimplex_one_false_of_edge (p.map (snd coherentIso (Δ[1] : SSet.{0}))) rfl rfl

end NonpositiveCategoryReflectionExamples
