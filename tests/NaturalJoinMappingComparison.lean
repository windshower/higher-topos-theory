import HigherToposTheory

/-!
The comparison is used through the ordinary Book import. The moving case restricts
two nonconstant diagrams along different face maps and postcomposes into a larger
simplex. The vertex case applies the section-space proof along a terminal endpoint.
-/

open CategoryTheory SSet HigherToposTheory
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse)
open LeanFormalizations.Quasicategories.KanHomotopyCategory (classOf)
open scoped Simplicial

namespace NaturalJoinMappingComparisonTests

noncomputable section

private def firstEdge : (Δ[1] : SSet.{0}) ⟶ Δ[3] :=
  simplicialJoinInl Δ[1] Δ[1] ≫ (simplicialJoinStdIso 1 1).hom

private def lastEdge : (Δ[1] : SSet.{0}) ⟶ Δ[3] :=
  simplicialJoinInr Δ[1] Δ[1] ≫ (simplicialJoinStdIso 1 1).hom

private def leftFace : (Δ[0] : SSet.{0}) ⟶ Δ[1] := stdSimplex.δ (0 : Fin 2)
private def rightFace : (Δ[0] : SSet.{0}) ⟶ Δ[1] := stdSimplex.δ (1 : Fin 2)
private def ambientFace : (Δ[3] : SSet.{0}) ⟶ Δ[4] := stdSimplex.δ (2 : Fin 5)

example : leftFace ≫ firstEdge ≠ rightFace ≫ firstEdge := by
  intro h
  simp only [leftFace, rightFace, firstEdge, simplicialJoinStdIso_inl] at h
  have hv := congrArg (fun f ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv f)) h
  change (1 : Fin 4) = 0 at hv
  exact (by decide : (1 : Fin 4) ≠ 0) hv

example :
    joinLeftMappingChange firstEdge lastEdge (𝟙 Δ[1]) (𝟙 Δ[1]) (𝟙 Δ[3])
      (p' := firstEdge) (q' := lastEdge) (by simp) (by simp) = 𝟙 _ := by
  simp

private def firstPoint : (Δ[0] : SSet.{0}) ⟶ Δ[4] :=
  leftFace ≫ firstEdge ≫ ambientFace
private def lastPoint : (Δ[0] : SSet.{0}) ⟶ Δ[4] :=
  rightFace ≫ lastEdge ≫ ambientFace

example :
    classOf (X := kanJoinLeftMapping firstEdge lastEdge)
        (Y := kanJoinLeftMapping firstPoint lastPoint)
        (joinLeftMappingChange firstEdge lastEdge leftFace rightFace ambientFace rfl rfl) ≫
      (joinMappingHomotopyIso firstPoint lastPoint).hom =
    (joinMappingHomotopyIso firstEdge lastEdge).hom ≫
      classOf (X := kanJoinRightMapping firstEdge lastEdge)
        (Y := kanJoinRightMapping firstPoint lastPoint)
        (joinRightMappingChange firstEdge lastEdge leftFace rightFace ambientFace rfl rfl) :=
  joinMappingHomotopyIso_naturality firstEdge lastEdge leftFace rightFace ambientFace rfl rfl

private def y : (Δ[3] : SSet.{0}) _⦋0⦌ := SSet.yonedaEquiv (leftFace ≫ lastEdge)

example : HasSimplicialHomotopyInverse
    (simplicialUndercategoryFiberRestrict firstEdge leftFace (SSet.const y)) :=
  IsCofinal.hasSimplicialHomotopyInverse_fiberRestrict_via_sections
    firstEdge y leftFace isCofinal_terminalEndpoint

end

end NaturalJoinMappingComparisonTests
