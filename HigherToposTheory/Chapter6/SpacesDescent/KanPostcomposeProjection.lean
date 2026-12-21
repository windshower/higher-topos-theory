module

import all HigherToposTheory.Chapter6.SpacesDescent.KanBifibrantPostcompose
import all HigherToposTheory.Chapter6.KanSliceNerveAdjoints
import all HigherToposTheory.Chapter6.SimplicialSliceAdjoints

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra SSet
open LeanFormalizations.Quasicategories
open CartesianMonoidalCategory (toUnit)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

open BifibrantSliceNerve BifibrantSliceMappingComparison

set_option quotPrecheck false
set_option hygiene false
set_option backward.isDefEq.respectTransparency false

local notation "V" => SSet.{u}
local notation "W" => SSet.{u+1}
local notation "L" => SSet.uliftFunctor.{u+1,u}

local instance (priority := 2000) kanPostcomposeProjectionSelfEnrichment : EnrichedOrdinaryCategory V V :=
  MonoidalClosed.enrichedOrdinaryCategorySelf V

local instance kanPostcomposeProjectionKanModel : ModelCategory V := kanQuillenModelCategory

attribute [local instance] liftedModelCategory

private theorem strictProjection_transport {S : V} {a a' b b' : Over S}
    (ha : a = a') (hb : b = b') :
    let F := EnrichedOver.Fibers.ofHasPullbacks V S
    eqToHom (congrArg₂ F.obj ha hb) ≫ F.ι a' b' =
      F.ι a b ≫ eqToHom (congrArg₂ (fun a b : Over S => (ihom a.left).obj b.left) ha hb) := by
  subst a'
  subst b'
  simp

private theorem mappingIso_transport {S : V} {a a' b b' : Over S}
    (ha : a = a') (hb : b = b') :
    let F := EnrichedOver.Fibers.ofHasPullbacks V S
    (mappingIso a b).hom ≫ eqToHom (congrArg₂ sliceEnrichedMapping ha hb) =
      eqToHom (congrArg₂ F.obj ha hb) ≫ (mappingIso a' b').hom := by
  subst a'
  subst b'
  simp

variable {X Y : V} (hX : IsCofibrant X ∧ IsFibrant X) (hY : IsCofibrant Y ∧ IsFibrant Y)
  (f : X ⟶ Y) [Fibration f]

local notation "apexX" => liftedApex V X hX
local notation "apexY" => liftedApex V Y hY
local notation "P" => bifibrantPostcompose hX hY f
local notation "F" => EnrichedOver.Fibers.ofHasPullbacks V X
local notation "G" => EnrichedOver.Fibers.ofHasPullbacks V Y

set_option maxHeartbeats 900000 in
/-- In the original structure-arrow fibers, bifibrant postcomposition
is the lifted canonical map of strict fibers. -/
theorem strictMappingIso_bifibrantPostcompose
    (a b : comparisonSource V X hX) :
    let ea := (bifibrantPostcomposeObject_original hX hY f a).symm
    let eb := (bifibrantPostcomposeObject_original hX hY f b).symm
    (strictMappingIso a b).hom ≫ (P).map a b =
      (L).map (strictPostcomposeHom F G f (originalArrow a) (originalArrow b) ≫
        eqToHom (congrArg₂ (G).obj ea eb)) ≫ (strictMappingIso ((P).obj a) ((P).obj b)).hom := by
  dsimp only
  let pa := (P).obj a
  let pb := (P).obj b
  let ea := (bifibrantPostcomposeObject_original hX hY f a).symm
  let eb := (bifibrantPostcomposeObject_original hX hY f b).symm
  let m := strictPostcomposeHom F G f (originalArrow a) (originalArrow b)
  let t := eqToHom (congrArg₂ (G).obj ea eb)
  have hh : eqToHom (congrArg₂ (fun a b : Over Y => (ihom a.left).obj b.left) ea eb) = 𝟙 _ := rfl
  apply (IsPullback.of_hasPullback
    (eHomWhiskerLeft W pa.val.left pb.val.hom) (eHomEquiv W pa.val.hom)).hom_ext
  · change (_ ≫ _) ≫ (projection apexY).map pa pb = (_ ≫ _) ≫ (projection apexY).map pa pb
    have hP : (P).map a b ≫ (projection apexY).map pa pb = (projection apexX).map a b :=
      strictPostcomposeHom_projection (strictFibers apexX) (strictFibers apexY)
        (liftedKanArrow hX hY f) a.val b.val
    have hy := strictMappingIso_projection ((P).obj a) ((P).obj b)
    rw [show eqToHom (originalDomainHom_eq ((P).obj a) ((P).obj b)) = 𝟙 _ from rfl,
      Category.comp_id] at hy
    have hx := strictMappingIso_projection a b
    rw [show eqToHom (originalDomainHom_eq a b) = 𝟙 _ from rfl, Category.comp_id] at hx
    simp only [Category.assoc, hP, hx, Functor.map_comp]
    erw [hy]
    change (L).map ((F).ι (originalArrow a) (originalArrow b)) =
      (L).map m ≫ (L).map t ≫ (L).map ((G).ι (originalArrow pa) (originalArrow pb))
    have hcast : t ≫ (G).ι (originalArrow pa) (originalArrow pb) =
        (G).ι ((Over.map f).obj (originalArrow a)) ((Over.map f).obj (originalArrow b)) :=
      (strictProjection_transport ea eb).trans ((congrArg (fun k => (G).ι _ _ ≫ k) hh).trans
        (Category.comp_id _))
    rw [← Functor.map_comp_assoc, ← Functor.map_comp, Category.assoc]
    exact congrArg (L).map
      ((strictPostcomposeHom_projection F G f (originalArrow a) (originalArrow b)).symm.trans
        (congrArg (fun k => m ≫ k) hcast).symm)
  · exact (CartesianMonoidalCategory.isTerminalTensorUnit (C := W)).hom_ext _ _

local notation "K" => SplitUniverseQuillen.liftFunctor.{u,u+1} (KanSliceBaseChange.KanSlice X)
  (KanSliceBaseChange.kanPostcompose f)

set_option maxHeartbeats 900000 in
/-- The canonical chart to Kan slice families intertwines the actual
restricted enriched postcomposition functors. -/
theorem strictSliceChart_bifibrantPostcompose :
    P ≫ strictSliceChart hY = strictSliceChart hX ≫ K := by
  let := sliceSimplicialEnrichment X
  let := sliceSimplicialEnrichment Y
  have ho : ∀ a, (strictSliceChart hY).obj ((P).obj a) = (K).obj ((strictSliceChart hX).obj a) :=
    fun a => Subtype.ext (bifibrantPostcomposeObject_original hX hY f a)
  refine EnrichedFunctor.ext W ho fun a b => ?_
  let pa := (P).obj a
  let pb := (P).obj b
  let ea := bifibrantPostcomposeObject_original hX hY f a
  let eb := bifibrantPostcomposeObject_original hX hY f b
  let M := mappingIso (originalArrow a) (originalArrow b)
  let N := mappingIso (originalArrow pa) (originalArrow pb)
  let Q := mappingIso ((Over.map f).obj (originalArrow a)) ((Over.map f).obj (originalArrow b))
  let E := strictMappingIso a b
  let D := strictMappingIso pa pb
  let m := strictPostcomposeHom F G f (originalArrow a) (originalArrow b)
  let n := (SimplicialSliceAdjoints.enrichedPostcompose f).map (originalArrow a) (originalArrow b)
  let s := eqToHom (congrArg₂ (G).obj ea eb)
  let t := eqToHom (congrArg₂ (G).obj ea.symm eb.symm)
  let r := eqToHom (congrArg₂ sliceEnrichedMapping ea eb)
  change ((P).map a b ≫ D.inv ≫ (L).map N.hom) ≫
      eqToHom (congrArg (L).obj (congrArg₂ sliceEnrichedMapping ea eb)) =
    (E.inv ≫ (L).map M.hom) ≫ (L).map n
  rw [← eqToHom_map L (congrArg₂ sliceEnrichedMapping ea eb)]
  apply (cancel_epi E.hom).1
  have hP : E.hom ≫ (P).map a b = (L).map (m ≫ t) ≫ D.hom :=
    strictMappingIso_bifibrantPostcompose hX hY f a b
  have hN : N.hom ≫ r = s ≫ Q.hom := mappingIso_transport ea eb
  have hM : M.hom ≫ n = m ≫ Q.hom := mappingIso_postcompose f (originalArrow a) (originalArrow b)
  have hs : t ≫ s = 𝟙 _ := by simp [s, t]
  calc
    _ = (L).map ((m ≫ t) ≫ N.hom ≫ r) := by
      simp only [Category.assoc]
      rw [← Category.assoc E.hom ((P).map a b), hP]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Functor.map_comp]
      rfl
    _ = (L).map (M.hom ≫ n) := by
      have hts : t ≫ N.hom ≫ r = Q.hom := by
        rw [hN, ← Category.assoc, hs, Category.id_comp]
      exact congrArg (L).map ((Category.assoc m t (N.hom ≫ r)).trans
        ((congrArg (fun k => m ≫ k) hts).trans hM.symm))
    _ = _ := by simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]

/-- The square holds for the actual `nervePostcompose`, on every simplex. -/
theorem strictSliceChart_nervePostcompose :
    simplicialNerveFunctor.map P ≫ simplicialNerveFunctor.map (strictSliceChart hY) =
    simplicialNerveFunctor.map (strictSliceChart hX) ≫ KanSliceBaseChange.nervePostcompose f := by
  change simplicialNerveFunctor.map P ≫ simplicialNerveFunctor.map (strictSliceChart hY) =
    simplicialNerveFunctor.map (strictSliceChart hX) ≫ simplicialNerveFunctor.map K
  rw [← Functor.map_comp, ← Functor.map_comp, strictSliceChart_bifibrantPostcompose]

end
end HigherToposTheory
