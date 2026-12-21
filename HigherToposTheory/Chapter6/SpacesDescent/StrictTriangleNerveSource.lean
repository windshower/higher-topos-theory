module

import all HigherToposTheory.Chapter6.SpacesDescent.StrictTriangleSource
import all LeanFormalizations.Quasicategories.EnrichedOverNerve
import all LeanFormalizations.Quasicategories.EnrichedJoin
import HigherToposTheory.Chapter1.EnrichedPrecompositionEquivalence

open CategoryTheory Limits MonoidalCategory
open LeanFormalizations.Quasicategories
open CartesianMonoidalCategory (toUnit toUnit_unique)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

set_option quotPrecheck false
set_option hygiene false
set_option backward.isDefEq.respectTransparency false

local notation "V" => SSet.{u}

variable {D : Type u} [Category.{u} D] [SimplicialCategory D] {x y : D}
  (F : EnrichedOver.Fibers V x) (G : EnrichedOver.Fibers V y) (f : x ⟶ y)

local notation "H" => EnrichedOver.Fibers.ofHasPullbacks V (Over.mk f)

private theorem nerve_comp {A B C : Type u} [Category.{u} A] [Category.{u} B] [Category.{u} C]
    [SimplicialCategory A] [SimplicialCategory B] [SimplicialCategory C]
    (a : EnrichedFunctor V A B) (b : EnrichedFunctor V B C) :
    SimplicialNerve.map a ≫ SimplicialNerve.map b = SimplicialNerve.map (a.comp V b) :=
  (simplicialNerveFunctor.map_comp
    (show EnrichedCat.of V A ⟶ EnrichedCat.of V B from a)
    (show EnrichedCat.of V B ⟶ EnrichedCat.of V C from b)).symm

set_option maxHeartbeats 900000 in
/-- The source cone equation on the entire coherent nerve of strict triangles. -/
theorem strictTriangle_sourceNerveCone :
    letI := F.enrichment
    letI := G.enrichment
    letI := (H).enrichment
    simplicialJoinBifunctor.map
      (SimplicialNerve.map.{u,u} (C := Over x) (D := Over (Over.mk f)) (strictTriangle F G f) ×ₘ
        𝟙 (Δ[0] : V)) ≫
      @EnrichedOver.Fibers.nerveCone.{u,u} (Over y) _ G.enrichment (Over.mk f) (H) ≫
      SimplicialNerve.map.{u,u} (C := Over y) (D := D) G.forget =
    EnrichedOver.Fibers.nerveCone.{u,u} (C := D) F := by
  let := F.enrichment
  let := G.enrichment
  let := (H).enrichment
  let t := strictTriangle F G f
  let c := EnrichedOver.constant V D (Over.mk f)
  let r := EnrichedOver.nervePoint.{u,u} x
  let h := EnrichedOver.nervePoint.{u,u} (Over.mk f)
  let i := simplicialNerveJoinIso (Over x) D
  let j := simplicialNerveJoinIso (Over (Over.mk f)) (Over y)
  let m : EnrichedFunctor V (ForgetEnrichment V (EnrichedJoin (Over x) D))
      (ForgetEnrichment V (EnrichedJoin (Over (Over.mk f)) (Over y))) :=
    EnrichedJoin.mapPair V t c
  let l : EnrichedFunctor V (ForgetEnrichment V (EnrichedJoin (Over (Over.mk f)) (Over y))) (Over y) :=
    (H).cone (Over y)
  have hr : r ≫ SimplicialNerve.map c = h := EnrichedOver.nervePoint_map x c
  have hn : i.inv ≫ SimplicialNerve.map m =
      simplicialJoinBifunctor.map (SimplicialNerve.map t ×ₘ SimplicialNerve.map c) ≫ j.inv := by
    apply (cancel_mono j.hom).1
    rw [Category.assoc, simplicialNerveJoinIso_naturality, Iso.inv_hom_id_assoc,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  have hb : (SimplicialNerve.map t ×ₘ 𝟙 (Δ[0] : V)) ≫ (𝟙 _ ×ₘ h) =
      (𝟙 _ ×ₘ r) ≫ (SimplicialNerve.map t ×ₘ SimplicialNerve.map c) := by
    change (SimplicialNerve.map t ≫ 𝟙 _, 𝟙 _ ≫ h) =
      (𝟙 _ ≫ SimplicialNerve.map t, r ≫ SimplicialNerve.map c)
    rw [Category.comp_id, Category.id_comp, Category.id_comp, hr]
  change simplicialJoinBifunctor.map (SimplicialNerve.map t ×ₘ 𝟙 (Δ[0] : V)) ≫
      (simplicialJoinBifunctor.map (𝟙 _ ×ₘ h) ≫ j.inv ≫
        SimplicialNerve.map l) ≫ SimplicialNerve.map G.forget =
    simplicialJoinBifunctor.map (𝟙 _ ×ₘ r) ≫ i.inv ≫ SimplicialNerve.map (F.cone D)
  slice_lhs 1 2 => rw [← Functor.map_comp, hb, Functor.map_comp]
  simp only [Category.assoc]
  rw [← Category.assoc (simplicialJoinBifunctor.map (_ ×ₘ _)) j.inv, ← hn]
  simp only [Category.assoc]
  slice_lhs 3 4 => rw [nerve_comp m l]
  slice_lhs 3 4 => rw [nerve_comp (m.comp V l) G.forget]
  exact congrArg (fun k => simplicialJoinBifunctor.map (𝟙 _ ×ₘ r) ≫ i.inv ≫
    SimplicialNerve.map k) (strictTriangle_sourceCone F G f)

end
end HigherToposTheory
