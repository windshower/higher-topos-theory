module

import HigherToposTheory

/-! Downstream access to HTT Example 5.2.7.1 and the nerve of an ordinary adjunction from the
Book root. -/

open CategoryTheory HigherToposTheory HigherToposTheory.AbelianGroupLocalization TensorProduct

example : List Lean.Name :=
  [``isQuasicategoryLeftAdjoint_nerveMap, ``isFullyFaithful_nerveMap, ``isIso_homMk_nerve_iff,
    ``pPowerTorsionMaps, ``pPowerTorsionMaps_iff, ``pPowerTorsionMaps_iff_isIso_map,
    ``uniquelyDivisible, ``tensorAway, ``tensorAway_map_tmul, ``tensorAwayUnit,
    ``tensorAwayUnit_apply, ``isUnit_algebraMap_of_uniquelyDivisible,
    ``uniquelyDivisible_tensorAway, ``localizationReflector, ``localizationReflector_comp_ι,
    ``tensorAway_hom_ext, ``localizationAdjunction,
    ``isLocalizationFunctor_nerveMap_localizationReflector,
    ``isIso_homMk_map_nerveMap_localizationReflector_iff,
    ``localizationReflector_universalProperty, ``IsQuasicategoryLeftAdjoint.of_endpointIso]

/-- The localization instance is found by importers, here at `p = 3`. -/
example (M : Type) [AddCommGroup M] :
    IsLocalizedModule (Submonoid.powers ((3 : ℕ) : ℤ)) (tensorAwayUnit 3 M) :=
  inferInstance

/-- The reflector is literally `M ↦ M ⊗ ℤ[1/p]` for importers. -/
example (M : AddCommGrpCat.{0}) :
    ((localizationReflector 2).obj M).obj =
      AddCommGrpCat.of (M ⊗[ℤ] Localization.Away ((2 : ℕ) : ℤ)) :=
  rfl

/-- The nerve adjunction applies to a category whose objects and morphisms lie in different
universes: abelian groups in `Type 1` with morphisms in `Type`. -/
example : IsQuasicategoryLeftAdjoint (nerveMap (localizationReflector.{0} 2))
    (nerveMap (uniquelyDivisible.{0} 2).ι) :=
  isQuasicategoryLeftAdjoint_nerveMap (localizationAdjunction 2)
