module

import all HigherToposTheory.Chapter6.SpacesDescent.KanSliceBifibrantChart
import all HigherToposTheory.Chapter6.BifibrantSliceNerve
import all HigherToposTheory.Chapter6.BifibrantSliceNerveUniverse
import all HigherToposTheory.Chapter6.SpacesDescent.StrictSlicePostcompose

open CategoryTheory Limits MonoidalCategory Opposite HomotopicalAlgebra SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SimplicialUnstraightening SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

open BifibrantSliceNerve KanSliceBaseChange

set_option quotPrecheck false
set_option hygiene false
set_option backward.isDefEq.respectTransparency false

local notation "V" => SSet.{u}
local notation "W" => SSet.{u+1}
local notation "L" => SSet.uliftFunctor.{u+1,u}

local instance (priority := 2000) kanBifibrantPostcomposeSelfEnrichment : EnrichedOrdinaryCategory V V :=
  MonoidalClosed.enrichedOrdinaryCategorySelf V

local instance kanBifibrantPostcomposeKanModel : ModelCategory V := kanQuillenModelCategory

attribute [local instance] liftedModelCategory

local notation "D" => liftedModelEnrichment.{u,u+1,u} V
local notation "B" => DerivedQuillenAdjunction.bifibrant D
local notation "ι" => DerivedQuillenAdjunction.bifibrantInclusion D

variable {X Y : SSet.{u}} (hX : IsCofibrant X ∧ IsFibrant X) (hY : IsCofibrant Y ∧ IsFibrant Y)
  (f : X ⟶ Y) [Fibration f]

local notation "apexX" => liftedApex V X hX
local notation "apexY" => liftedApex V Y hY
local notation "A" => comparisonSource V X hX
local notation "Z" => comparisonSource V Y hY

def liftedKanArrow : ForgetEnrichment.of W apexX ⟶ ForgetEnrichment.of W apexY :=
  ForgetEnrichment.homOf W (eHomEquiv W ((down V).inverse.map f))

omit [Fibration f] in
theorem liftedKanArrow_original :
    (down V).functor.map ((ι).forget.map (liftedKanArrow hX hY f)) = f := by
  rw [show (ι).forget.map (liftedKanArrow hX hY f) = (down V).inverse.map f from
     bifibrantInclusion_fromMap (x := apexX) (y := apexY) _]
  exact down_up_arrow f

/-- Postcompose inside the exact bifibrant slice of 6.1.3.13. -/
def bifibrantPostcomposeObject (a : A) : Z := by
  let k := liftedKanArrow hX hY f
  let : Fibration ((ι).forget.map k) := (fibration_iff _).2
    (show fibrations V ((down V).functor.map ((ι).forget.map k)) from by
      rw [liftedKanArrow_original]
      exact (fibration_iff f).1 inferInstance)
  let : Fibration ((ι).forget.map a.val.hom) := a.property
  exact ofFibration (a.val.hom ≫ k) (by rw [Functor.map_comp]; infer_instance)

/-- The original arrow of the postcomposed bifibrant object is the actual
postcomposed arrow in the Kan model. -/
theorem bifibrantPostcomposeObject_original (a : A) :
    originalArrow (bifibrantPostcomposeObject hX hY f a) = (Over.map f).obj (originalArrow a) := by
  change Over.mk ((down V).functor.map ((ι).forget.map
    (a.val.hom ≫ liftedKanArrow hX hY f))) = _
  rw [Functor.map_comp, Functor.map_comp, liftedKanArrow_original]
  rfl

/-- The actual strict postcomposition functor restricts to the bifibrant
model slices when the change of base is a fibration. -/
def bifibrantPostcompose : A ⟶ Z := by
  let := (strictFibers apexX).enrichment
  let := (strictFibers apexY).enrichment
  let F := strictPostcompose (strictFibers apexX) (strictFibers apexY) (liftedKanArrow hX hY f)
  exact ⟨bifibrantPostcomposeObject hX hY f, fun a b => F.map a.val b.val,
    fun a => F.map_id a.val, fun a b c => F.map_comp a.val b.val c.val⟩

/-- The strict comparison functors into the whole model slices form the
postcomposition square before taking the coherent nerve. -/
theorem bifibrantPostcompose_inclusion :
    (bifibrantPostcompose hX hY f) ≫ sliceInclusion apexY =
      sliceInclusion apexX ≫ strictPostcompose (strictFibers apexX) (strictFibers apexY)
        (liftedKanArrow hX hY f) := by
  refine EnrichedFunctor.ext W (fun _ => rfl) fun a b => ?_
  change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
  rw [Category.comp_id, Category.id_comp]
  rfl

end
end HigherToposTheory
