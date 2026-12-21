module

import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter5.SmallFunctorCoreColimits
import Mathlib.CategoryTheory.Limits.Shapes.Preorder.Fin
import Mathlib.SetTheory.Cardinal.Regular
import LeanFormalizations.Quasicategories.Isofibrations
import HigherToposTheory.Chapter1.StandardSimplexEdges

/-! An edge of the walking arrow becomes an equivalence at the next stage. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.SmallFunctorCoreColimits

noncomputable section

private def forward : (Δ[1] : SSet.{0}) ⟶ SSet.coherentIso :=
  SSet.yonedaEquiv.symm SSet.coherentIso.hom.edge

private def stage : Fin 2 ⥤ SSet.{0} := ComposableArrows.mk₁ forward

private def stageCocone : Cocone stage := coconeOfDiagramTerminal (Fin.isTerminalLast 1) stage

private theorem stageQuasicategory (j : Fin 2) : (stage.obj j).Quasicategory := by
  fin_cases j
  · exact quasicategory_stdSimplex 1
  · change SSet.coherentIso.Quasicategory
    infer_instance

local instance : Fact (Cardinal.aleph 1 : Cardinal.{0}).IsRegular :=
  ⟨Cardinal.isRegular_aleph_one⟩

local instance : IsCardinalFiltered (Fin 2) (Cardinal.aleph 1 : Cardinal.{0}) :=
  isCardinalFiltered_of_hasTerminal _ _

private def stageCoreColimit :
    IsColimit ((ihom (𝟙_ SSet.{0}) ⋙ equivalenceCoreFunctor).mapCocone stageCocone) := by
  have hκ : Cardinal.aleph0.{0} < Cardinal.aleph 1 := Cardinal.aleph0_lt_aleph_one
  have hK : IsKappaSmall (𝟙_ SSet.{0}) (Cardinal.aleph 1 : Cardinal.{0}) :=
    hasCardinalLT_of_finite _ _ hκ.le
  exact isColimit_smallFunctorCoreMapCocone hκ hK
    (colimitOfDiagramTerminal (Fin.isTerminalLast 1) stage) stageQuasicategory

-- The initial edge has no inverse and maps to the distinguished coherent isomorphism.
example :
    let initial : (Δ[1] : SSet.{0}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
    forward.app (op ⦋1⦌) initial = SSet.coherentIso.hom.edge ∧
      ¬ Nonempty (Edge.mk' initial).InvStruct := by
  constructor
  · change SSet.yonedaEquiv forward = _
    exact Equiv.apply_symm_apply _ _
  · rintro ⟨i⟩
    exact stdSimplex_one_false_of_edge i.inv rfl rfl

-- The edge at the terminal stage lies in the core of the actual cotensor.
private def terminalCoreEdge :
    (equivalenceCore ((ihom (𝟙_ SSet.{0})).obj SSet.coherentIso) : SSet.{0}) _⦋1⦌ := by
  let f := (MonoidalClosed.unitNatIso (C := SSet.{0})).hom.app SSet.coherentIso
  exact (equivalenceCoreMap f).app _
    ⟨SSet.coherentIso.hom.edge, (edge_mem_equivalenceCore_iff).2 ⟨SSet.coherentIso.invStructHom.ofEq rfl⟩⟩

-- The comparison sends the colimit's stage-one edge to that specific core edge.
example :
    let H := ihom (𝟙_ SSet.{0}) ⋙ equivalenceCoreFunctor
    let e := IsColimit.coconePointUniqueUpToIso (colimit.isColimit (stage ⋙ H)) stageCoreColimit
    e.hom.app (op ⦋1⦌) ((colimit.ι (stage ⋙ H) 1).app (op ⦋1⦌) terminalCoreEdge) =
      terminalCoreEdge := by
  dsimp only
  have h := IsColimit.comp_coconePointUniqueUpToIso_hom
    (colimit.isColimit (stage ⋙ (ihom (𝟙_ SSet.{0}) ⋙ equivalenceCoreFunctor))) stageCoreColimit 1
  have h₁ : stageCocone.ι.app (1 : Fin 2) = 𝟙 _ := by
    change stage.map ((Fin.isTerminalLast 1).from (1 : Fin 2)) = 𝟙 _
    rw [Subsingleton.elim ((Fin.isTerminalLast 1).from (1 : Fin 2)) (𝟙 1), CategoryTheory.Functor.map_id]
  refine (congrArg (fun f ↦ f.app (op ⦋1⦌) terminalCoreEdge) h).trans ?_
  let H := ihom (𝟙_ SSet.{0}) ⋙ equivalenceCoreFunctor
  change (H.map (stageCocone.ι.app (1 : Fin 2))).app (op ⦋1⦌) terminalCoreEdge = _
  have h₂ : H.map (stageCocone.ι.app (1 : Fin 2)) = 𝟙 (H.obj (stage.obj 1)) :=
    (congrArg (fun f : stage.obj 1 ⟶ stage.obj 1 ↦ H.map f) h₁).trans (H.map_id _)
  exact congrArg (fun f ↦ f.app (op ⦋1⦌) terminalCoreEdge) h₂

end

end HigherToposTheory.Examples.SmallFunctorCoreColimits
