module

import HigherToposTheory.Chapter3.RelativeNerveSubsetData

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.RelativeNerve
open scoped Simplicial

namespace RelativeNerveSubsetDataExamples

noncomputable section

/-- The constant diagram at the standard 1-simplex on the ordinal `[1]`. -/
private abbrev family : Fin 2 ⥤ SSet.{0} := (Functor.const _).obj Δ[1]

private abbrev edgeChain : ComposableArrows (Fin 2) 1 :=
  ComposableArrows.mk₁ (homOfLE (show (0 : Fin 2) ≤ 1 from by decide))

/-- The edge whose initial-segment values are the inclusions of `Δ[0]` and
`Δ[1]` as initial segments of `Δ[1]`. -/
private def edge : Simplex family 1 where
  base := edgeChain
  value j := stdSimplex.map (prefixInclusion (Nat.le_of_lt_succ j.isLt))
  compatible {i j} h := by
    change _ = _ ≫ 𝟙 _
    rw [Category.comp_id, ← Functor.map_comp]
    rfl

private abbrev lastVertex : ((stdSimplex.face ({1} : Finset (Fin 2)) : SSet.{0})) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm 1,
    (stdSimplex.obj₀Equiv_symm_mem_face_iff _ _).2 (Finset.mem_singleton_self 1)⟩

-- The initial-segment value at `0` is the vertex `0`, while the subset value
-- on `{1}` is the vertex `1`: it is restricted from the value on `{0, 1}`.
example : stdSimplex.obj₀Equiv (SSet.yonedaEquiv (edge.value 0)) = 0 := rfl

example : stdSimplex.obj₀Equiv
    (((subsetSimplexEquiv family 1 edge).value {1} (Finset.singleton_nonempty 1)).app
      (op ⦋0⦌) lastVertex) = 1 := rfl

end

end RelativeNerveSubsetDataExamples
