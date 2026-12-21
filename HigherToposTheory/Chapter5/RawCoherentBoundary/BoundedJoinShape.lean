module

import all HigherToposTheory.Chapter5.RawCoherentBoundary.BoundedJoinSection
import all HigherToposTheory.Chapter5.RawCoherentBoundary.BoundedJoinCells
import all HigherToposTheory.Chapter5.RawCoherentBoundary.BoundedColorDeformation
import all HigherToposTheory.Chapter5.RawCoherentBoundary.RawCylinderTransfer

open CategoryTheory Limits Opposite SSet MorphismProperty
open HigherToposTheory (simplicialCubeBoundary)
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

namespace BoundedJoinShape

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open BoundedJoinLayout BoundedJoinCells BoundedJoinCommonCone BoundedJoinGeometry BoundedJoinSplice
open BoundedJoinSection CollapsedJoinProjection

private abbrev One := (Δ[0] : SSet.{u})
private abbrev B (m : ℕ) := BoundedJoinCommonCone.B.{u} m
private abbrev L (m : ℕ) := BoundedJoinCommonCone.L.{u} m
private abbrev q (m : ℕ) : (layout.{u} m : SSet.{u}) ⟶ L m := pushout.inl _ _
private abbrev tp := stdSimplex.isTerminalObj₀.{u}
private abbrev delta (m : ℕ) := (Δ[m+1] : SSet.{u})

private abbrev colorJoin (m : ℕ) : simplicialJoin One.{u} (right.{u} m) ≅ delta.{u} m :=
  simplicialJoinStdIso 0 m ≪≫ SSet.stdSimplex.mapIso (zeroShift m).symm

private abbrev rawColor (m : ℕ) : ambient.{u} m ⟶ simplicialJoin One.{u} (right.{u} m) :=
  simplicialJoinBifunctor.map (tp.from (B m) ×ₘ 𝟙 (right m))

private theorem base_rawColor (m : ℕ) :
    simplicialJoinInl (B.{u} m) (right m) ≫ rawColor m =
      tp.from (B m) ≫ simplicialJoinInl One (right m) :=
  simplicialJoinInl_naturality _ _

private def projection₀ (m : ℕ) : L.{u} m ⟶ simplicialJoin One.{u} (right.{u} m) :=
  pushout.desc ((layout m).ι ≫ rawColor m) (simplicialJoinInl One (right m)) (by
    rw [← Category.assoc, baseIn_ι, base_rawColor])

def projection (m : ℕ) : L.{u} m ⟶ delta.{u} m :=
  projection₀ m ≫ (colorJoin m).hom

theorem section_projection (m : ℕ) :
    BoundedJoinSection.sectionMap.{u} m ≫ projection m = 𝟙 _ := by
  change (section₀ m ≫ q m) ≫ projection₀ m ≫ (colorJoin m).hom = _
  rw [Category.assoc, ← Category.assoc (q m), show q.{u} m ≫ projection₀ m =
    (layout m).ι ≫ rawColor m from pushout.inl_desc ..]
  simp only [Category.assoc, reassoc_of% (section₀_ι.{u} m)]
  change (stdSimplex.map (zeroShift m).hom ≫ (simplicialJoinStdIso 0 m).inv ≫
    simplicialJoinBifunctor.map (bottomPoint m ×ₘ 𝟙 (right m))) ≫
      rawColor m ≫ (colorJoin m).hom = _
  simp only [Category.assoc]
  rw [← Category.assoc (simplicialJoinBifunctor.map _), ← CategoryTheory.Functor.map_comp,
    prod_comp, tp.hom_ext (bottomPoint.{u} m ≫ tp.from (B m)) (𝟙 _), Category.id_comp,
    ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
  change stdSimplex.map (zeroShift m).hom ≫ (simplicialJoinStdIso 0 m).inv ≫
    (simplicialJoinStdIso 0 m).hom ≫ stdSimplex.map (zeroShift m).inv = _
  rw [Iso.inv_hom_id_assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id]

private abbrev colorNerveJoin (m : ℕ) :
    nerve (BoundedColorDeformation.ColorLabel.{u} m) ≅ simplicialJoin One.{u} (right.{u} m) :=
  nerveJoinIso _ _ ≪≫ simplicialJoinBifunctor.mapIso ((stdSimplex.isoNerve.{u} 0).symm.prod
    (stdSimplex.isoNerve.{u} m).symm)

private theorem bounded_color (m : ℕ) :
    BoundedColorDeformation.p₀.{u} m ≫ (colorNerveJoin m).hom =
      (BoundedJoinLabel.bounded m).ι ≫ (BoundedJoinGeometry.compare m).hom ≫ rawColor m := by
  rw [BoundedColorDeformation.p₀, Category.assoc]
  congr 1
  change nerveMap (BoundedColorDeformation.F.{u} m) ≫ (nerveJoinIso _ _).hom ≫
      simplicialJoinBifunctor.map ((stdSimplex.isoNerve.{u} 0).inv ×ₘ (stdSimplex.isoNerve.{u} m).inv) =
    ((nerveJoinIso _ _).hom ≫
      simplicialJoinBifunctor.map (𝟙 (B.{u} m) ×ₘ (stdSimplex.isoNerve.{u} m).inv)) ≫ rawColor m
  rw [← Category.assoc, nerveJoinIso_naturality, Category.assoc, Category.assoc,
    ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, prod_comp, prod_comp]
  change (nerveJoinIso _ _).hom ≫ simplicialJoinBifunctor.map
      ((nerveMap (BoundedColorDeformation.forgetMask.{u} m) ≫ (stdSimplex.isoNerve.{u} 0).inv) ×ₘ
        (𝟙 _ ≫ (stdSimplex.isoNerve.{u} m).inv)) = _
  rw [tp.hom_ext (nerveMap (BoundedColorDeformation.forgetMask.{u} m) ≫
    (stdSimplex.isoNerve.{u} 0).inv) (tp.from (B m)), Category.id_comp, Category.id_comp,
    Category.comp_id]

private theorem layout_base (m : ℕ) :
    baseIn (layout.{u} m) (pureVirtual_le_layout m) ≫ layoutToBounded m =
      BoundedColorDeformation.virtualBase.{u} m := by
  apply (cancel_mono (BoundedJoinLabel.bounded m).ι).1
  rw [Category.assoc, show layoutToBounded.{u} m ≫ (BoundedJoinLabel.bounded m).ι =
    (layout m).ι ≫ (BoundedJoinGeometry.compare m).inv from Subcomplex.lift_ι ..,
    baseIn_ι_assoc, compare_inl, BoundedColorDeformation.virtualBase_ι]

private def collapseToBounded (m : ℕ) : L.{u} m ⟶ BoundedColorDeformation.closed.{u} m :=
  map (𝟙 (B m)) (layoutToBounded m) ((layout_base m).trans (Category.id_comp _).symm)

private theorem collapseToBounded_equiv (m : ℕ) :
    categoricalEquivalences (collapseToBounded.{u} m) := by
  have : IsIso (layoutToBounded.{u} m) :=
    (show IsIso (layoutBoundedIso.{u} m).hom from inferInstance)
  have hi : IsIso (collapseToBounded.{u} m) :=
    ((isPushout_map_fixed (layoutToBounded m) (layout_base m)).flip).isIso_inl_of_isIso
  exact categoricalEquivalences.of_isIso _

private theorem projection₀_compare (m : ℕ) :
    projection₀.{u} m = collapseToBounded m ≫ BoundedColorDeformation.projection m ≫
      (colorNerveJoin m).hom := by
  have hq : Epi (q.{u} m) := (IsPushout.of_hasPushout
    (baseIn (layout.{u} m) (pureVirtual_le_layout m)) (tp.{u}.from (B.{u} m))).epi_inl_of_epi
      (by exact BoundedColorDeformation.cubeTerminal_epi m)
  apply (cancel_epi (q m)).1
  rw [show q.{u} m ≫ projection₀ m = _ from pushout.inl_desc ..,
    ← Category.assoc (q.{u} m), collapseToBounded, inl_map, Category.assoc]
  have hp : BoundedColorDeformation.q.{u} m ≫ BoundedColorDeformation.projection m =
      BoundedColorDeformation.p₀ m := pushout.inl_desc ..
  rw [← Category.assoc (BoundedColorDeformation.q.{u} m)
    (BoundedColorDeformation.projection m) (colorNerveJoin m).hom, hp, bounded_color]
  rw [← Category.assoc (layoutToBounded m), show layoutToBounded.{u} m ≫
    (BoundedJoinLabel.bounded m).ι = (layout m).ι ≫ (BoundedJoinGeometry.compare m).inv
    from Subcomplex.lift_ι .., Category.assoc, Iso.inv_hom_id_assoc]

theorem projection_categorical (m : ℕ) : categoricalEquivalences (projection.{u} m) := by
  rw [projection, projection₀_compare, Category.assoc, Category.assoc]
  exact categoricalEquivalences.comp_mem _ _ (collapseToBounded_equiv m)
    (categoricalEquivalences.comp_mem _ _ (BoundedColorDeformation.projection_categorical m)
      (categoricalEquivalences.of_isIso _))

private def colorEdge₀ (m : ℕ) : rightMappingCone One.{u} ⟶ simplicialJoin One.{u} (right.{u} m) :=
  pushout.desc (simplicialJoinBifunctor.map (𝟙 One ×ₘ lastPoint m))
    (simplicialJoinInl One (right m)) (by
      rw [simplicialJoinInl_naturality, tp.hom_ext (tp.from One) (𝟙 _)])

def colorEdge (m : ℕ) : rightMappingCone One.{u} ⟶ delta.{u} m :=
  colorEdge₀ m ≫ (colorJoin m).hom

theorem cone_projection (m : ℕ) :
    coneToLayout.{u} m ≫ projection m =
      rightMappingConeMap (tp.from (B.{u} m)) ≫ colorEdge m := by
  rw [projection, colorEdge, ← Category.assoc, ← Category.assoc]
  congr 1
  apply pushout.hom_ext
  · rw [← Category.assoc, coneToLayout, inl_map, Category.assoc,
      show q.{u} m ≫ projection₀ m = _ from pushout.inl_desc .., ← Category.assoc, coneToLayout₀_ι,
      ← Category.assoc, rightMappingCone_inl_map, Category.assoc, colorEdge₀, pushout.inl_desc,
      rawColor, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
      prod_comp, prod_comp, Category.id_comp, Category.comp_id, Category.comp_id]
    rfl
  · rw [← Category.assoc, coneToLayout, inr_map, projection₀, pushout.inr_desc,
      ← Category.assoc, rightMappingConeSource_map, colorEdge₀, pushout.inr_desc]

/-- The concrete higher-dimensional cylinder shape for the literal Book cube. -/
def shape (m : ℕ) (hm : 0 < m) : RawCylinderTransfer.Shape.{u} m where
  total := L m
  common := A m
  fromBoundaryCone := boundaryConeToCommon m hm
  mono_fromBoundaryCone := boundaryConeToCommon_mono m hm
  commonInclusion := commonToLayout m
  coneInclusion := coneToLayout m
  overlap := boundaryCone_agrees m hm
  gluedAnodyne := gluedAnodyne m hm
  boundary := boundaryMap m
  sectionMap := BoundedJoinSection.sectionMap m
  projection := projection m
  projectionEquivalence := projection_categorical m
  section_projection := section_projection m
  section_boundary := section_boundary m
  colorEdge := colorEdge m
  cone_projection := cone_projection m

end

end BoundedJoinShape
