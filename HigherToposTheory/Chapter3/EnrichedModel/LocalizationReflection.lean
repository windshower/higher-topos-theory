module

public import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma
import Mathlib.AlgebraicTopology.ModelCategory.CofibrantObjectHomotopy

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra

namespace HigherToposTheory.EnrichedModel

universe w u w' u'

variable {V : Type u} [Category.{w} V] [ModelCategory V]
  {H : Type u'} [Category.{w'} H] (L : V ⥤ H) [L.IsLocalization (weakEquivalences V)]

/-- For a cofibration of bifibrant objects, a localized inverse supplies a
strict retraction after extending a right homotopy. -/
theorem weakEquivalence_cofibration_of_localized_iso {X Y : V} [IsCofibrant X]
    [IsCofibrant Y] [IsFibrant X] [IsFibrant Y] (i : X ⟶ Y)
    [Cofibration i] [IsIso (L.map i)] : WeakEquivalence i := by
  obtain ⟨r, hr⟩ := map_surjective_of_isLocalization L Y X (inv (L.map i))
  have h : RightHomotopyRel (i ≫ r) (𝟙 X) := by
    apply (RightHomotopyRel.iff_map_eq L _ _).mpr
    rw [L.map_comp, hr, IsIso.hom_inv_id, L.map_id]
  obtain ⟨P, hP, ⟨K⟩⟩ := h.exists_good_pathObject
  let := hP
  obtain ⟨r', K', hK⟩ := K.homotopy_extension i r rfl
  have hret : i ≫ r' = 𝟙 X := by
    rw [← K'.h₁, ← Category.assoc, hK, K.h₁]
  have hr' : L.map r' = inv (L.map i) := by
    apply (cancel_epi (L.map i)).mp
    rw [← L.map_comp, hret, L.map_id, IsIso.hom_inv_id]
  have h' : RightHomotopyRel (r' ≫ i) (𝟙 Y) := by
    apply (RightHomotopyRel.iff_map_eq L _ _).mpr
    rw [L.map_comp, hr', IsIso.inv_hom_id, L.map_id]
  obtain ⟨_, ⟨K''⟩⟩ := h'
  have hweak : WeakEquivalence (r' ≫ i) := K''.weakEquivalence_iff.mpr inferInstance
  let rArrow : RetractArrow i (r' ≫ i) :=
    { i := Arrow.homMk i (𝟙 Y) (by simp [← Category.assoc, hret])
      r := Arrow.homMk r' (𝟙 Y) (Category.comp_id _).symm
      retract := by ext <;> simp [hret] }
  exact (weakEquivalence_iff _).mpr
    (MorphismProperty.of_retract rArrow ((weakEquivalence_iff _).mp hweak))

open FibrantObject in
private theorem weakEquivalence_of_localized_iso_of_cofibrant_source
    {X Y : V} [IsCofibrant X] (f : X ⟶ Y) [IsIso (L.map f)] : WeakEquivalence f := by
  let f' := HoCat.resolutionMap f
  have hi (Z : V) : IsIso (L.map (HoCat.iResolutionObj Z)) :=
    Localization.inverts L (weakEquivalences V) _
      ((weakEquivalence_iff _).mp inferInstance)
  have hff : IsIso (L.map f') := by
    have h := congrArg L.map (HoCat.resolutionMap_fac f)
    rw [L.map_comp, L.map_comp] at h
    have : IsIso (L.map (HoCat.iResolutionObj X) ≫ L.map f') := h.symm ▸ inferInstance
    exact IsIso.of_isIso_comp_left (L.map (HoCat.iResolutionObj X)) (L.map f')
  let fac := MorphismProperty.factorizationData (cofibrations V) (trivialFibrations V) f'
  have : Cofibration fac.i := (cofibration_iff _).mpr fac.hi
  have : Fibration fac.p := (fibration_iff _).mpr fac.hp.1
  have : WeakEquivalence fac.p := (weakEquivalence_iff _).mpr fac.hp.2
  have : IsIso (L.map fac.p) :=
    Localization.inverts L (weakEquivalences V) _ ((weakEquivalence_iff _).mp inferInstance)
  have : IsFibrant fac.Z := isFibrant_of_fibration fac.p
  let : IsCofibrant (HoCat.resolutionObj X) := isCofibrant_of_cofibration (HoCat.iResolutionObj X)
  let : IsCofibrant fac.Z := isCofibrant_of_cofibration fac.i
  have : IsIso (L.map fac.i) := by
    have : IsIso (L.map fac.i ≫ L.map fac.p) := by rwa [← L.map_comp, fac.fac]
    exact IsIso.of_isIso_comp_right (L.map fac.i) (L.map fac.p)
  have : WeakEquivalence fac.i := weakEquivalence_cofibration_of_localized_iso L fac.i
  apply (HoCat.weakEquivalence_resolutionMap_iff f).mp
  change WeakEquivalence f'
  rw [← fac.fac]
  infer_instance

open CofibrantObject in
/-- The ordinary model localization reflects weak equivalences on the original
morphisms. Use the map of chosen cofibrant replacements, whose source is cofibrant. -/
theorem weakEquivalence_of_isIso_modelLocalizationMap
    {X Y : V} (f : X ⟶ Y) [IsIso (L.map f)] : WeakEquivalence f := by
  let g := HoCat.resolutionMap f
  have h (Z : V) : IsIso (L.map (HoCat.pResolutionObj Z)) :=
    Localization.inverts L _ _ ((weakEquivalence_iff _).1 inferInstance)
  have hg : IsIso (L.map g) := by
    have hfac : L.map g ≫ L.map (HoCat.pResolutionObj Y) =
        L.map (HoCat.pResolutionObj X) ≫ L.map f := by
      rw [← L.map_comp, ← L.map_comp]
      exact congrArg L.map (HoCat.resolutionMap_fac f)
    have : IsIso (L.map g ≫ L.map (HoCat.pResolutionObj Y)) := hfac.symm ▸ inferInstance
    exact IsIso.of_isIso_comp_right (L.map g) (L.map (HoCat.pResolutionObj Y))
  let : IsIso (L.map g) := hg
  exact (HoCat.weakEquivalence_resolutionMap_iff f).1
    (weakEquivalence_of_localized_iso_of_cofibrant_source L g)

/-- Model localization reflects weak equivalences, in particular when all original
objects are cofibrant. -/
theorem weakEquivalence_of_localized_iso (allCofibrant : ∀ X : V, IsCofibrant X)
    {X Y : V} (f : X ⟶ Y) [IsIso (L.map f)] : WeakEquivalence f := by
  let : IsCofibrant X := allCofibrant X
  exact weakEquivalence_of_localized_iso_of_cofibrant_source L f

end HigherToposTheory.EnrichedModel
