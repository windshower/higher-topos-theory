module

import all HigherToposTheory.Chapter5.RawCoherentBoundary.RawConeMaximum
import LeanFormalizations.Quasicategories.SimplicialJoinDetermination

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

namespace RightConeGeneratorExt

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private abbrev One := (Δ[0] : SSet.{u})
private abbrev t := stdSimplex.isTerminalObj₀.{u}

theorem ext {X Y : SSet.{u}} (F G : rightMappingCone X ⟶ Y)
    (hsrc : rightMappingConeSource X ≫ F = rightMappingConeSource X ≫ G)
    (htip : rightMappingConeTarget X ≫ F = rightMappingConeTarget X ≫ G)
    (hgen : ∀ (n : ℕ) (f : (Δ[n] : SSet.{u}) ⟶ X),
      RawConeMaximum.coneGen n ≫ rightMappingConeMap f ≫ F =
        RawConeMaximum.coneGen n ≫ rightMappingConeMap f ≫ G) : F = G := by
  apply pushout.hom_ext _ hsrc
  let J := CostructuredArrow stdSimplexWithEmpty.{u} X
  let Q := simplicialJoinUnderRight One.{u} ⋙ Under.forget One
  let : IsConnected J := isConnected_augmentedSimplexDiagram X
  let : PreservesColimitsOfShape J Q := simplicialJoinRight_preservesConnectedColimits _ One.{u}
  let hc := isColimitOfPreserves Q ((stdSimplexWithEmpty_isDense.{u}.isDenseAt X).some)
  apply hc.hom_ext
  intro j
  obtain ⟨n, f, rfl⟩ := CostructuredArrow.mk_surjective j
  cases n with
  | star =>
    change (⊥_ SSet.{u}) ⟶ X at f
    have hi : IsIso (simplicialJoinInr (⊥_ SSet.{u}) One) := isIso_simplicialJoinInr_initial _
    apply (cancel_epi (simplicialJoinInr (⊥_ SSet.{u}) One)).1
    change simplicialJoinInr (⊥_ SSet.{u}) One ≫
        simplicialJoinBifunctor.map (f ×ₘ 𝟙 One) ≫ pushout.inl _ _ ≫ F =
      simplicialJoinInr (⊥_ SSet.{u}) One ≫
        simplicialJoinBifunctor.map (f ×ₘ 𝟙 One) ≫ pushout.inl _ _ ≫ G
    simp only [reassoc_of% (simplicialJoinInr_naturality f (𝟙 One))]
    exact htip
  | of n =>
    obtain ⟨n⟩ := n
    apply (cancel_epi (simplicialJoinStdIso.{u} n 0).inv).1
    change _ ≫ simplicialJoinBifunctor.map (f ×ₘ 𝟙 One) ≫ pushout.inl _ _ ≫ F =
      _ ≫ simplicialJoinBifunctor.map (f ×ₘ 𝟙 One) ≫ pushout.inl _ _ ≫ G
    have h := hgen n f
    simpa only [RawConeMaximum.coneGen, Category.assoc, rightMappingCone_inl_map_assoc] using h

end

end RightConeGeneratorExt
