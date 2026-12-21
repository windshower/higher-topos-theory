module

import HigherToposTheory.Chapter3.RelativeNerveFunctoriality

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.RelativeNerve
open scoped Simplicial

namespace RelativeNerveFunctorialityExamples

noncomputable section

private abbrev Two := (SimplicialObject.const Type).obj Bool

/-- The constant diagram at the two-point discrete simplicial set. -/
private def twoFamily : Fin 2 ⥤ SSet.{0} := (Functor.const _).obj Two

private abbrev edgeChain : ComposableArrows (Fin 2) 1 :=
  ComposableArrows.mk₁ (homOfLE (show (0 : Fin 2) ≤ 1 from by decide))

/-- An edge of the relative nerve over `0 ⟶ 1` with constant values `true`. -/
private def edge : Simplex twoFamily 1 where
  base := edgeChain
  value _ := SSet.const true
  compatible _ := by
    change _ ≫ SSet.const true = SSet.const true ≫ 𝟙 Two
    rw [SSet.comp_const, Category.comp_id]

-- The canonical map to the ordinary nerve, through the constant point diagram,
-- remembers the chain `0 ⟶ 1`.
example : ((relativeNerveMap (toConstPoint twoFamily) ≫ relativeNerveConstPointIso.hom).app
    (op ⦋1⦌) edge).obj 1 = 1 := by
  rw [relativeNerveMap_comp_constPointIso_hom]
  rfl

-- The inverse of the comparison for the constant point diagram lifts the same chain.
example : ((relativeNerveConstPointIso (C := Fin 2)).inv.app (op ⦋1⦌) edgeChain).base =
    edgeChain := rfl

-- The fiber of the canonical map over `0` is the two-point value.
example : pullback (relativeNerveMap (toConstPoint twoFamily) ≫ relativeNerveConstPointIso.hom)
    (SSet.const (nerveEquiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{0}) ⟶ nerve (Fin 2)) ≅ Two :=
  relativeNerveConstPointFiberIso twoFamily _ 0

-- Any diagram with terminal values works, for example the chosen terminal object.
example : relativeNerve ((Functor.const (Fin 2)).obj (⊤_ SSet.{0})) ≅ nerve (Fin 2) :=
  relativeNerveIsoOfIsTerminal _ fun _ ↦ terminalIsTerminal

private def boolFlip : twoFamily ⟶ twoFamily :=
  (Functor.const _).map ((SimplicialObject.const Type).map (↾Bool.not : Bool ⟶ Bool))

-- Flipping the values of the diagram and then including the fiber at `0` agrees
-- with including the fiber first and then applying the relative nerve to the flip.
example : SSet.yonedaEquiv
    (((relativeNerveFiberInclusion twoFamily 0 ≫ relativeNerveMap boolFlip).app (op ⦋0⦌)
      false).value 0) = true := by
  rw [← relativeNerveFiberInclusion_naturality]
  rfl

end

end RelativeNerveFunctorialityExamples
