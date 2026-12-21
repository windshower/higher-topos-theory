module

import all HigherToposTheory.Chapter6.SpacesDescent.KanOriginalOverEdge
import all HigherToposTheory.Chapter6.SpacesDescent.OriginalKanRepresentative

open CategoryTheory HomotopicalAlgebra SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

open BifibrantSliceNerve KanAmbientComparison

set_option quotPrecheck false
set_option hygiene false
set_option backward.isDefEq.respectTransparency false

local notation "V" => SSet.{u}
local notation "W" => SSet.{u+1}

local instance (priority := 2000) originalRepresentativeIdentificationSelfEnrichment : EnrichedOrdinaryCategory V V :=
  MonoidalClosed.enrichedOrdinaryCategorySelf V

local instance originalRepresentativeIdentificationKanModel : ModelCategory V := kanQuillenModelCategory

attribute [local instance] liftedModelCategory

local notation "D" => liftedModelEnrichment.{u,u+1,u} V
local notation "B" => DerivedQuillenAdjunction.bifibrant D
local notation "ι" => DerivedQuillenAdjunction.bifibrantInclusion D

private def modelObject (z : B) : V :=
  (down V).functor.obj (ForgetEnrichment.of W z.val)

private theorem modelObject_bifibrant (z : B) : IsCofibrant (modelObject z) ∧ IsFibrant (modelObject z) :=
  ⟨(isCofibrant_down V _).1 z.property.1, (isFibrant_down V _).1 z.property.2⟩

private theorem modelObject_lifted (z : B) : liftedApex V (modelObject z) (modelObject_bifibrant z) = z := by
  cases z
  rfl

/-- The fibration edge in the retained factorization is exactly the edge
to which the direct Kan model comparison applies. -/
theorem OriginalKanRepresentative.identify_fibration {e : (Δ[1] : W) ⟶ spaces.{u}}
    (R : OriginalKanRepresentative e) :
    ∃ (X Y : V) (hX : IsCofibrant X ∧ IsFibrant X) (hY : IsCofibrant Y ∧ IsFibrant Y)
      (f : X ⟶ Y), Fibration f ∧
        kanOriginalEdge hX hY f = SSet.yonedaEquiv.symm
          (((ordinaryPointEdge (C := B) R.fibration).map ambientNerveIso.hom).edge) := by
  let X := modelObject R.replacement
  let Y := modelObject R.target
  let f : X ⟶ Y := (down V).functor.map ((ι).forget.map R.fibration)
  let hX := modelObject_bifibrant R.replacement
  let hY := modelObject_bifibrant R.target
  let g : ForgetEnrichment.of W (liftedApex V X hX) ⟶ ForgetEnrichment.of W (liftedApex V Y hY) :=
    R.fibration
  have hf : liftedKanArrow hX hY f = g := inclusion_injective
    ((down V).functor.map_injective (liftedKanArrow_original hX hY f))
  refine ⟨X, Y, hX, hY, f, R.fibration_isKan, ?_⟩
  change (coherentNerveEdgeOfPoint (C := B) (eHomEquiv W (liftedKanArrow hX hY f))).val ≫
    ambientNerveIso.hom = _
  rw [hf, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
  exact congrArg (· ≫ ambientNerveIso.hom) (Equiv.symm_apply_apply SSet.yonedaEquiv
    (coherentNerveEdgeOfPoint (C := B) (eHomEquiv W g)).val).symm

end
end HigherToposTheory
