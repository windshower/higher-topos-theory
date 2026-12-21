module

import all HigherToposTheory.Chapter6.SpacesDescent.KanSliceBifibrantChart
import all HigherToposTheory.Chapter6.SpacesDescent.OriginalKanRepresentative
import all HigherToposTheory.Chapter6.BifibrantSliceNerveUniverse

open CategoryTheory HomotopicalAlgebra SSet
open LeanFormalizations.Quasicategories
open scoped SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

open BifibrantSliceNerve

set_option quotPrecheck false
set_option hygiene false
set_option backward.isDefEq.respectTransparency false

local notation "V" => SSet.{u}
local notation "W" => SSet.{u+1}

local instance (priority := 2000) kanSliceChartIsoSelfEnrichment : EnrichedOrdinaryCategory V V :=
  MonoidalClosed.enrichedOrdinaryCategorySelf V

local instance kanSliceChartIsoKanModel : ModelCategory V := kanQuillenModelCategory

attribute [local instance] liftedModelCategory

variable {S : V} (hS : IsCofibrant S ∧ IsFibrant S)

local notation "A" => comparisonSource V S hS
local notation "C" => SplitUniverseQuillen.lifted.{u,u+1} (KanSliceBaseChange.KanSlice S)

private theorem overArrow_heq {a b : Over S} (h : a = b) : HEq a.hom b.hom := by
  subst b
  rfl

private theorem strictSliceObject_injective : Function.Injective (strictSliceObject hS) := by
  intro a b h
  have hA : originalArrow a = originalArrow b := congrArg Subtype.val h
  have hObj : a.val.left = b.val.left := by
    apply Subtype.ext
    exact ULift.ext (congrArg Over.left hA)
  have hHom := overArrow_heq hA
  apply Subtype.ext
  obtain ⟨⟨a, ⟨⟨⟩⟩, m⟩, ha⟩ := a
  obtain ⟨⟨b, ⟨⟨⟩⟩, n⟩, hb⟩ := b
  change a = b at hObj
  subst b
  have hn : m = n := inclusion_injective ((down V).functor.map_injective (eq_of_heq hHom))
  subst n
  rfl

set_option maxHeartbeats 900000 in
/-- The strict comparison to Kan families has a strict inverse because
both presentations have the same objects and isomorphic enriched Homs. -/
def kanSliceChartIso : A ≅ C := by
  let F := strictSliceChart hS
  let e := Equiv.ofBijective (strictSliceObject hS)
    ⟨strictSliceObject_injective hS, strictSliceObject_surjective hS⟩
  have hF : EnrichedEquivalence.FullyFaithful F := fun a b =>
    inferInstanceAs (IsIso (BifibrantSliceMappingComparison.liftedMappingIso a b).inv)
  let E₁ : (C ⟶ A) ≃ (A ⟶ A) := EnrichedFunctor.precompEquiv F e (fun _ => rfl) hF
  let E₂ : (C ⟶ C) ≃ (A ⟶ C) := EnrichedFunctor.precompEquiv F e (fun _ => rfl) hF
  let r := E₁.symm (𝟙 A)
  have hr : F ≫ r = 𝟙 A :=
    (EnrichedFunctor.precompEquiv_apply F e (fun _ => rfl) hF r).symm.trans (E₁.apply_symm_apply _)
  refine ⟨F, r, hr, E₂.injective ?_⟩
  calc
    E₂ (r ≫ F) = F ≫ (r ≫ F) := EnrichedFunctor.precompEquiv_apply F e (fun _ => rfl) hF _
    _ = F ≫ 𝟙 C := by rw [← Category.assoc, hr, Category.id_comp, Category.comp_id]
    _ = E₂ (𝟙 C) := (EnrichedFunctor.precompEquiv_apply F e (fun _ => rfl) hF _).symm

end
end HigherToposTheory
