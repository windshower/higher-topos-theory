module

import all HigherToposTheory.Chapter6.BifibrantSliceNerveUniverse
import all HigherToposTheory.Chapter6.BifibrantSliceNerve

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra SSet
open LeanFormalizations.Quasicategories
open CartesianMonoidalCategory (toUnit toUnit_unique)

universe u v h

namespace HigherToposTheory.BifibrantSliceNerve

noncomputable section
set_option quotPrecheck false
set_option hygiene false
set_option backward.isDefEq.respectTransparency false

local notation "V" => SSet.{u}
local notation "W" => SSet.{max u v}
local notation "L" => SSet.uliftFunctor.{v, u}

attribute [local instance] liftedModelCategory liftObjectsEnrichment uliftCategory

variable {D : Type v} [Category.{h} D] [EnrichedOrdinaryCategory V D]
  [ModelCategory D] {z : D} {hz : IsCofibrant z ∧ IsFibrant z}

local notation "B" => comparisonSource D z hz
local notation "P" => projection (liftedApex D z hz)
local notation "F" => EnrichedOver.Fibers.ofHasPullbacks V z

private theorem strictMappingIso_fst (a b : B) :
    (strictMappingIso a b).hom ≫ (P).map a b =
      (L).map ((F).ι (originalArrow a) (originalArrow b)) := by
  exact (preservedStrictPullback a b).isoPullback_hom_fst

/-- The unit leg of the strict Hom pullback is preserved by the original isomorphism. -/
theorem strictMappingIso_unit (a b : B) :
    (strictMappingIso a b).hom ≫ toUnit (a ⟶[W] b) =
      (L).map (toUnit ((F).obj (originalArrow a) (originalArrow b))) ≫
        (Functor.Monoidal.εIso L).inv := by
  exact toUnit_unique _ _

/-- The structure leg of the same pullback, expressed in the lifted ambient Hom. -/
theorem strictMappingIso_leg (a b : B) :
    (strictMappingIso a b).hom ≫ (P).map a b ≫ eHomWhiskerLeft W a.val.left b.val.hom =
      toUnit _ ≫ eHomEquiv W a.val.hom := by
  rw [← Category.assoc, strictMappingIso_fst, strictPostcompose_down,
    ← Functor.map_comp, (F).triangle, Functor.map_comp, strictPoint_down, ← Category.assoc]
  congr 1

/-- The strict fiber isomorphism transports its enriched identity with the unit constraint. -/
theorem strictMappingIso_identity (a : B) :
    Functor.LaxMonoidal.ε L ≫ (L).map ((F).point (𝟙 (originalArrow a))) ≫
      (strictMappingIso a a).hom = eId W a := by
  apply (IsPullback.of_hasPullback
    (eHomWhiskerLeft W a.val.left a.val.hom) (eHomEquiv W a.val.hom)).hom_ext
  · change (_ ≫ _) ≫ (P).map a a = eId W a ≫ (P).map a a
    simp only [Category.assoc, strictMappingIso_fst, EnrichedFunctor.map_id,
      ← Functor.map_comp, EnrichedOver.Fibers.point_ι, Over.id_left, eHomEquiv_id]
    rfl
  · exact (CartesianMonoidalCategory.isTerminalTensorUnit (C := W)).hom_ext _ _

/-- The strict fiber isomorphism respects the enriched composite in the original slice. -/
theorem strictMappingIso_comp (a b c : B) :
    Functor.LaxMonoidal.μ L ((F).obj (originalArrow a) (originalArrow b))
        ((F).obj (originalArrow b) (originalArrow c)) ≫
      (L).map ((F).comp (originalArrow a) (originalArrow b) (originalArrow c)) ≫
        (strictMappingIso a c).hom =
      ((strictMappingIso a b).hom ⊗ₘ (strictMappingIso b c).hom) ≫ eComp W a b c := by
  apply (IsPullback.of_hasPullback
    (eHomWhiskerLeft W a.val.left c.val.hom) (eHomEquiv W a.val.hom)).hom_ext
  · change (_ ≫ _) ≫ (P).map a c = (_ ≫ _) ≫ (P).map a c
    simp only [Category.assoc, strictMappingIso_fst, EnrichedFunctor.map_comp,
      tensorHom_comp_tensorHom_assoc, ← Functor.map_comp, (F).comp_ι]
    let i := (F).ι (originalArrow a) (originalArrow b)
    let j := (F).ι (originalArrow b) (originalArrow c)
    let m := eComp V (originalArrow a).left (originalArrow b).left (originalArrow c).left
    change Functor.LaxMonoidal.μ L _ _ ≫ (L).map (i ⊗ₘ j) ≫ (L).map m =
      ((L).map i ⊗ₘ (L).map j) ≫ (Functor.LaxMonoidal.μ L _ _ ≫ (L).map m)
    rw [Functor.LaxMonoidal.μ_natural_assoc]
  · exact (CartesianMonoidalCategory.isTerminalTensorUnit (C := W)).hom_ext _ _

end

end HigherToposTheory.BifibrantSliceNerve
