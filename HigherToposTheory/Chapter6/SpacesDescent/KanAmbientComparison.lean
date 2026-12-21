module

import all HigherToposTheory.Chapter6.BifibrantSliceNerveUniverse
import HigherToposTheory.Chapter6.KanSliceBaseChange
import HigherToposTheory.Chapter5.SimplicialModelUniverseTransport
import HigherToposTheory.Chapter2.EnrichedCartesianSquares
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
import all HigherToposTheory.Chapter6.SpacesDescent.KanSelfEnrichment

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra SSet HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace KanAmbientComparison

noncomputable section

set_option quotPrecheck false
set_option hygiene false
set_option backward.isDefEq.respectTransparency false

private abbrev liftedKan := simplicialEnrichmentULift.{u,u+1} KanCat.{u}

private def originalSpacesChart :
    simplicialNerveFunctor.obj liftedKan.{u} ≅ spaces.{u} :=
  simplicialNerveEnrichmentULiftIso.{u,u+1} KanCat.{u}

local instance kanAmbientComparisonKanModel : ModelCategory SSet.{u} := kanQuillenModelCategory

open BifibrantSliceNerve SplitUniverseQuillen

attribute [local instance] liftedModelCategory

local notation "V" => SSet.{u}
local notation "W" => SSet.{u+1}
local notation "A" => liftedModelEnrichment.{u, u+1, u} V
local notation "B" => DerivedQuillenAdjunction.bifibrant A
local notation "K" => liftedKan.{u}

section ClosedModel

local instance (priority := 2000) kanAmbientComparisonSelfEnrichment : EnrichedOrdinaryCategory V V :=
  MonoidalClosed.enrichedOrdinaryCategorySelf V

private def fromKan (x : KanCat.{u}) : B :=
  liftedApex V x.obj ⟨(isCofibrant_iff _).2 ((SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance), x.property⟩

private def toKan (x : B) : KanCat.{u} :=
  ⟨(down V).functor.obj (ForgetEnrichment.of W x.val), (isFibrant_down V _).1 x.property.2⟩

def ambientIso : B ≅ K where
  hom :=
    { obj := toKan
      map := fun _ _ => 𝟙 _
      map_id := fun _ => Category.comp_id _
      map_comp := fun x y z => by
        simp only [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]
        exact congrArg (fun m => Functor.LaxMonoidal.μ SSet.uliftFunctor.{u+1,u} _ _ ≫
          SSet.uliftFunctor.{u+1,u}.map m)
          (kanSelfEnrichment_comp (toKan x).obj (toKan y).obj (toKan z).obj).symm }
  inv :=
    { obj := fromKan
      map := fun _ _ => 𝟙 _
      map_id := fun _ => Category.comp_id _
      map_comp := fun x y z => by
        simp only [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]
        exact congrArg (fun m => Functor.LaxMonoidal.μ SSet.uliftFunctor.{u+1,u} _ _ ≫
          SSet.uliftFunctor.{u+1,u}.map m)
          (kanSelfEnrichment_comp (toKan (fromKan x)).obj (toKan (fromKan y)).obj
            (toKan (fromKan z)).obj) }
  hom_inv_id := by
    apply EnrichedFunctor.ext W (fun x => by cases x; rfl)
    intro x y
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
    exact Category.comp_id _
  inv_hom_id := by
    apply EnrichedFunctor.ext W (fun x => by cases x; rfl)
    intro x y
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
    exact Category.comp_id _

/-- Identifies the actual ambient bifibrant model nerve with the original spaces. -/
def ambientNerveIso : simplicialNerveFunctor.obj B ≅ spaces.{u} :=
  simplicialNerveFunctor.mapIso ambientIso ≪≫ originalSpacesChart

end ClosedModel

/-- The actual edge of spaces corresponding to a map of Kan complexes. -/
def kanMapEdge {x y : KanCat.{u}} (f : x ⟶ y) : (Δ[1] : W) ⟶ spaces.{u} :=
  (coherentNerveEdgeOfPoint (C := K)
    (liftPointEquiv.{u,u+1} (x ⟶[V] y) (eHomEquiv V f))).val ≫ originalSpacesChart.hom

/-- Every supplied edge in the original spaces is the actual nerve edge of an
ordinary simplicial map between Kan complexes. -/
theorem exists_kanMapEdge (e : (Δ[1] : W) ⟶ spaces.{u}) :
    ∃ (x y : KanCat.{u}) (f : x ⟶ y), kanMapEdge f = e := by
  let k := e ≫ originalSpacesChart.inv
  let x : K := (SSet.yonedaEquiv k).obj coherentIntervalSource
  let y : K := (SSet.yonedaEquiv k).obj coherentIntervalTarget
  let m : CoherentNerveEdge x y := ⟨k, coherentNerveEdge_source k, coherentNerveEdge_target k⟩
  let E : ((show KanCat.{u} from x) ⟶ (show KanCat.{u} from y)) ≃ CoherentNerveEdge x y :=
    (eHomEquiv V).trans ((liftPointEquiv.{u,u+1} _).trans
      ((SSet.unitHomEquiv _).trans (coherentNerveEdgeEquiv x y).symm))
  refine ⟨x, y, E.symm m, ?_⟩
  change (E (E.symm m)).val ≫ originalSpacesChart.hom = e
  rw [E.apply_symm_apply]
  change (e ≫ originalSpacesChart.inv) ≫ originalSpacesChart.hom = e
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end
end KanAmbientComparison
