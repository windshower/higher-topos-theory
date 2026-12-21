module

import all HigherToposTheory.Chapter6.SpacesDescent.StrictSlicePostcompose
import all LeanFormalizations.Quasicategories.EnrichedOverNerve
import all LeanFormalizations.Quasicategories.EnrichedJoin
import HigherToposTheory.Chapter1.EnrichedPrecompositionEquivalence

open CategoryTheory Limits MonoidalCategory
open LeanFormalizations.Quasicategories
open CartesianMonoidalCategory (toUnit toUnit_unique)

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

set_option maxHeartbeats 900000 in
/-- Restricting the strict triangle cone to the source apex remembers the
original structure arrow and the actual maps of domains. -/
theorem strictTriangle_sourceCone :
    letI := F.enrichment
    letI := G.enrichment
    letI := (H).enrichment
    ((EnrichedJoin.mapPair V (strictTriangle F G f) (EnrichedOver.constant V D (Over.mk f))).comp V
      ((H).cone (Over y))).comp V G.forget = F.cone D := by
  let := F.enrichment
  let := G.enrichment
  let := (H).enrichment
  refine EnrichedFunctor.ext V (fun a => by cases a <;> rfl) ?_
  rintro (a | a) (b | b)
  · change (((strictTriangleHom F G f a b ≫ 𝟙 _) ≫ (H).ι _ _) ≫ G.ι _ _) ≫ 𝟙 _ = F.ι a b
    rw [Category.comp_id, Category.comp_id, strictTriangleHom_projection]
    exact strictPostcomposeHom_projection F G f a b
  · let q : 𝟙_ V ⟶ 𝟙_ V := (CartesianMonoidalCategory.isTerminalTensorUnit (C := V)).from _
    let h : (Over.map f).obj a ⟶ Over.mk f := (triangleObject f a).hom
    change ((q ≫ G.point h) ≫ G.ι ((Over.map f).obj a) (Over.mk f)) ≫ 𝟙 _ = eHomEquiv V a.hom
    have hq : q = 𝟙 _ := (CartesianMonoidalCategory.isTerminalTensorUnit (C := V)).hom_ext _ _
    rw [Category.comp_id, hq, Category.id_comp]
    exact G.point_ι h
  · exact initialIsInitial.hom_ext _ _
  · change ((((toUnit _ ≫ G.point (𝟙 (Over.mk f))) ≫ 𝟙 _) ≫
        (toUnit _ ≫ G.point (𝟙 (Over.mk f)))) ≫ G.ι _ _) ≫ 𝟙 _ =
      toUnit _ ≫ eHomEquiv V (𝟙 x)
    simp only [Category.assoc, Category.comp_id, CartesianMonoidalCategory.comp_toUnit_assoc,
      G.point_ι, Over.id_left]
    rfl

end
end HigherToposTheory
