module

import HigherToposTheory.Chapter3.RelativeNerveLeftAdjointIdentity

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.RelativeNerve
open scoped Simplicial

namespace RelativeNerveLeftAdjointIdentityExamples

noncomputable section

private abbrev idOver : Over (nerve (Fin 3)) := Over.mk (𝟙 (nerve (Fin 3)))

/-- The vertex `0` of `N(Fin 3)` with the arrow `0 ⟶ 2`, a vertex of the
left-adjoint value at `2`. -/
private def vertex : LeftAdjointSimplex idOver 2 (op ⦋0⦌) :=
  ⟨ComposableArrows.mk₀ 0, ComposableArrows.mk₀ 0, rfl, homOfLE (by decide)⟩

-- Its image in `N(Fin 3 / 2)` is the slice object `0 ⟶ 2`.
example : (show ComposableArrows (Over (2 : Fin 3)) 0 from
    (leftAdjointIdentityIso.hom.app 2).app (op ⦋0⦌) vertex).obj 0 =
      Over.mk (homOfLE (show (0 : Fin 3) ≤ 2 from by decide)) := by
  rw [leftAdjointIdentityIso_hom_app_app_obj]
  rfl

/-- The edge `(0 ⟶ 2) ⟶ (1 ⟶ 2)` of the nerve of the slice over `2`. -/
private def sliceEdge : ComposableArrows (Over (2 : Fin 3)) 1 :=
  ComposableArrows.mk₁ (Over.homMk (homOfLE (show (0 : Fin 3) ≤ 1 from by decide)) :
    Over.mk (homOfLE (show (0 : Fin 3) ≤ 2 from by decide)) ⟶
      Over.mk (homOfLE (show (1 : Fin 3) ≤ 2 from by decide)))

-- The inverse forgets the slice structure on the chain and keeps the arrow from
-- the last vertex.
example : ((leftAdjointIdentityIso.inv.app 2).app (op ⦋1⦌) sliceEdge).base.obj 0 = 0 ∧
    ((leftAdjointIdentityIso.inv.app 2).app (op ⦋1⦌) sliceEdge).base.obj 1 = 1 := by
  rw [leftAdjointIdentityIso_inv_app_app]
  exact ⟨rfl, rfl⟩

-- On the value at `1`, the arrow `1 ⟶ 2` acts on slice objects by postcomposition.
example : (((overNerveDiagram (Fin 3)).map (homOfLE (show (1 : Fin 3) ≤ 2 from by decide))).app
    (op ⦋0⦌) (ComposableArrows.mk₀ (Over.mk (homOfLE (show (0 : Fin 3) ≤ 1 from by decide))))).obj
      0 = Over.mk (homOfLE (show (0 : Fin 3) ≤ 2 from by decide)) := rfl

end

end RelativeNerveLeftAdjointIdentityExamples
