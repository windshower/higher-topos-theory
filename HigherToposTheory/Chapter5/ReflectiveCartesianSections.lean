module

public import HigherToposTheory.Chapter5.CartesianSectionMappingSpaces
public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.CartesianSectionMappingSpaces
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.Localizations

/-!
# Reflectivity of Cartesian sections over the walking arrow

[HTT Lemma 5.5.3.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=489)
(April 9, 2017, printed p. 471). An original section admits a comparison to a
Cartesian section that is the identity at the terminal vertex. Precomposition
with this comparison is an isomorphism on maps into any Cartesian section,
by naturality of terminal evaluation on the actual mapping spaces.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
  (sectionSpace boundaryLastVertex boundaryOneOfVertices boundaryOneOfVertices_face
    toKanHomotopyCategory)
open HigherToposTheory.PointwiseKanExtension
open HigherToposTheory.CartesianSectionMappingSpaces
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {M : SSet.{u}}

local notation "I" => Δ[1]
local notation "P" => Δ[0]
local notation "iv" => stdSimplex.obj₀Equiv.symm
local notation "one" => iv (1 : Fin 2)
local notation "point" => (SSet.const one : P ⟶ I)
local notation "H" => SimplicialGeometricHomotopyCategory
local notation "Q" => toSimplicialGeometricHomotopyCategory
local notation "vtx" => SimplicialMap.homotopyEnrichmentVertex
local notation "enrichedVertex" => fun X z ↦ ForgetEnrichment.of H (vtx X z)
local notation "homMap" => fun f x y ↦ homotopyHomMap f (x := x) (y := y) rfl rfl

variable (p : M ⟶ I)

local notation "𝒞" => sectionSpace p (𝟙 I)
local notation "evFiber" => strictFiberSectionEvaluation p one

/-- The original strict sections whose section arrows are Cartesian over the given projection. -/
@[expose]
def cartesianSectionProperty : ObjectProperty (𝒞).HomotopyCategory := fun x ↦
  IsCartesianEdge p (strictSectionVertexEquiv p (𝟙 I) (HomotopyCategory.objEquiv x)).val

@[simp]
theorem cartesianSectionProperty_mk (x : 𝒞 _⦋0⦌) :
    cartesianSectionProperty p (HomotopyCategory.mk x) ↔
      IsCartesianEdge p (strictSectionVertexEquiv p (𝟙 I) x).val := Iff.rfl

private theorem terminalFiber_vertex_eq {x y : 𝒞 _⦋0⦌}
    (h : point ≫ (strictSectionVertexEquiv p (𝟙 I) y).val =
      point ≫ (strictSectionVertexEquiv p (𝟙 I) x).val) :
    (evFiber).app (op ⦋0⦌) y = (evFiber).app (op ⦋0⦌) x := by
  have hconst : (SSet.const ((evFiber).app (op ⦋0⦌) y) : P ⟶ pullback p point) =
      SSet.const ((evFiber).app (op ⦋0⦌) x) := by
    apply pullback.hom_ext
    · rw [SSet.const_comp, SSet.const_comp]
      change SSet.const ((terminalEvaluation p).app (op ⦋0⦌) y) =
        SSet.const ((terminalEvaluation p).app (op ⦋0⦌) x)
      simpa only [terminalEvaluation_vertex] using h
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv hconst

/-- An actual comparison edge to a Cartesian replacement of the supplied section.
In the original strict terminal fiber the comparison is the degenerate edge. -/
theorem exists_cartesianSectionComparison (hp : IsCartesianFibration p) (x : 𝒞 _⦋0⦌) :
    ∃ η : (I : SSet.{u}) ⟶ 𝒞,
      η.app (op ⦋0⦌) (iv 0) = x ∧
      cartesianSectionProperty p (HomotopyCategory.mk (η.app (op ⦋0⦌) one)) ∧
      η ≫ evFiber = SSet.const ((evFiber).app (op ⦋0⦌) x) := by
  let e := (strictSectionVertexEquiv p (𝟙 I) x).val
  have he : e ≫ p = 𝟙 I := (strictSectionVertexEquiv p (𝟙 I) x).property
  obtain ⟨d, hd, hdBase, hdCart⟩ := hp.2 (𝟙 I) (point ≫ e) (by
    simp only [Category.assoc, he, stdSimplex.δ_zero_eq_const, Category.comp_id])
  let y := (strictSectionVertexEquiv p (𝟙 I)).symm ⟨d, hdBase⟩
  have hy : (strictSectionVertexEquiv p (𝟙 I) y).val = d := by
    simp only [y, Equiv.apply_symm_apply]
  have hCart : IsCartesianEdge p (strictSectionVertexEquiv p (𝟙 I) y).val := hy ▸ hdCart
  have hyx : (evFiber).app (op ⦋0⦌) y = (evFiber).app (op ⦋0⦌) x := by
    apply terminalFiber_vertex_eq p
    rw [hy]
    simpa only [stdSimplex.δ_zero_eq_const] using hd
  let b := boundaryOneOfVertices x y
  have face (i : Fin 2) : boundary.ι i ≫ b =
      if i = 0 then (SSet.const y : P ⟶ 𝒞) else SSet.const x := by
    simpa only [b, SSet.yonedaEquiv_const] using
      boundaryOneOfVertices_face (SSet.const x : P ⟶ 𝒞) (SSet.const y : P ⟶ 𝒞) i
  let g : (I : SSet.{u}) ⟶ pullback p point := SSet.const ((evFiber).app (op ⦋0⦌) x)
  let sq : CommSq b (boundary 1).ι evFiber g := ⟨by
    apply boundary.hom_ext
    intro i
    rw [← Category.assoc, face, ← Category.assoc, boundary.ι_ι]
    fin_cases i <;> simp [g, SSet.const_comp, SSet.comp_const, hyx]⟩
  have hlast : b.app (op ⦋0⦌) (boundaryLastVertex 0) = y := by
    have h : SSet.yonedaEquiv (boundary.ι.{u} (0 : Fin 2)) = boundaryLastVertex 0 :=
      Subtype.ext (by decide)
    rw [← h, ← SSet.yonedaEquiv_comp, face, ite_eq_left (rfl : (0 : Fin 2) = 0), SSet.yonedaEquiv_const]
  obtain ⟨lift⟩ := (hasLift_terminalBoundary p hp 0 sq (hlast.symm ▸ hCart)).exists_lift
  have vertex (i : Fin 2) :
      stdSimplex.δ i ≫ lift.l = if i = 0 then (SSet.const y : P ⟶ 𝒞) else SSet.const x := by
    rw [← boundary.ι_ι, Category.assoc, lift.fac_left, face]
  have h0 : lift.l.app (op ⦋0⦌) (iv 0) = x := by
    simpa only [stdSimplex.δ_one_eq_const, ite_eq_right (by decide : (1 : Fin 2) ≠ 0),
      SSet.const_comp, SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv (vertex 1)
  have h1 : lift.l.app (op ⦋0⦌) one = y := by
    have hface : stdSimplex.δ (0 : Fin 2) ≫ lift.l = SSet.const y :=
      (vertex 0).trans (ite_eq_left rfl)
    simpa only [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]
      using congrArg SSet.yonedaEquiv hface
  exact ⟨lift.l, h0, (cartesianSectionProperty_mk p _).2 (h1.symm ▸ hCart), lift.fac_right⟩

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_terminalEvaluation_homMap (hp : IsCartesianFibration p)
    (x z : 𝒞 _⦋0⦌) (hz : cartesianSectionProperty p (HomotopyCategory.mk z)) :
    IsIso (homMap (terminalEvaluation p) x z) := by
  let : InnerFibration p := hp.innerFibration
  let : M.Quasicategory := quasicategory_of_innerFibration p
  let : (𝒞).Quasicategory := quasicategory_sectionSpace_of_innerFibration p (𝟙 I)
  let t := terminalEvaluation p
  have : IsIso (toKanHomotopyCategory.map (rightMappingSpaceMap t x z)) :=
    isIso_toKanHomotopyCategory_map_terminalEvaluation p hp x z
    ((cartesianSectionProperty_mk p z).1 hz)
  have : IsIso (toKanHomotopyCategory.map
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap t x z)) := by
    have hc : IsIso (toKanHomotopyCategory.map (rightMappingSpaceIso x z).hom ≫
        toKanHomotopyCategory.map
          (LeanFormalizations.Quasicategories.rightMappingSpaceMap t x z)) := by
      rw [← Functor.map_comp, ← rightMappingSpaceIso_naturality, Functor.map_comp]
      infer_instance
    exact IsIso.of_isIso_comp_left (toKanHomotopyCategory.map (rightMappingSpaceIso x z).hom) _
  have : IsIso ((Q).map (LeanFormalizations.Quasicategories.rightMappingSpaceMap t x z)) :=
    isIso_geometricMap_iff.2 inferInstance
  have hc : IsIso ((rightMappingSpaceHomotopyIso x z).hom ≫ homMap t x z) := by
    rw [← rightMappingSpaceHomotopyIso_naturality]
    infer_instance
  exact IsIso.of_isIso_comp_left (rightMappingSpaceHomotopyIso x z).hom _

private theorem isIso_precompose_of_constant {X : SSet.{u}} (η : (I : SSet.{u}) ⟶ X)
    (b z : X _⦋0⦌) (h : η = SSet.const b) :
    IsIso (eHomWhiskerRight H
      (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge η)) (enrichedVertex X z)) := by
  subst η
  rw [homotopyEnrichmentEdge_const]
  change IsIso (eHomWhiskerRight H (𝟙 _) (enrichedVertex X z))
  rw [eHomWhiskerRight_id]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_whiskerRight_cartesianSection (hp : IsCartesianFibration p)
    (η : (I : SSet.{u}) ⟶ 𝒞) (b : M _⦋0⦌) (hη : η ≫ terminalEvaluation p = SSet.const b)
    (z : 𝒞 _⦋0⦌) (hz : cartesianSectionProperty p (HomotopyCategory.mk z)) :
    IsIso (eHomWhiskerRight H
      (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge η)) (enrichedVertex 𝒞 z)) := by
  let t := terminalEvaluation p
  let e := edgeOfSimplicialMap η
  have hem : e.map t = edgeOfSimplicialMap (η ≫ t) := by
    apply Edge.ext
    rw [Edge.map_edge]
    exact (SSet.yonedaEquiv_comp η t).symm
  have he := preHom_map t e z
  rw [hem, show e = edgeOfSimplicialMap η from rfl] at he
  simp only [eEdge, homotopyEnrichmentEdge_raw] at he
  have := isIso_terminalEvaluation_homMap p hp (η.app (op ⦋0⦌) (iv 0)) z hz
  have := isIso_terminalEvaluation_homMap p hp (η.app (op ⦋0⦌) one) z hz
  have := isIso_precompose_of_constant (η ≫ t) b (t.app (op ⦋0⦌) z) hη
  have hc : IsIso (eHomWhiskerRight H
      (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge η))
      (enrichedVertex 𝒞 z) ≫ homMap t (η.app (op ⦋0⦌) (iv 0)) z) := by
    rw [he]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (homMap t (η.app (op ⦋0⦌) (iv 0)) z)

/-- The actual precomposition comparison for terminal-identity edges into any Cartesian section. -/
theorem isIso_precompose_cartesianSection (hp : IsCartesianFibration p)
    (η : (I : SSet.{u}) ⟶ 𝒞) (b : M _⦋0⦌) (hη : η ≫ terminalEvaluation p = SSet.const b)
    (z : 𝒞 _⦋0⦌) (hz : cartesianSectionProperty p (HomotopyCategory.mk z)) :
    IsIso (homotopyHomPrecompose (SimplicialMap.homotopyEnrichmentEdge η) (vtx 𝒞 z)) := by
  unfold homotopyHomPrecompose
  exact isIso_whiskerRight_cartesianSection p hp η b hη z hz

/-- A comparison to a Cartesian section with identity terminal component is a localization. -/
theorem isLocalizationMorphism_cartesianSection (hp : IsCartesianFibration p)
    (η : (I : SSet.{u}) ⟶ 𝒞) (b : M _⦋0⦌) (hη : η ≫ terminalEvaluation p = SSet.const b)
    (hCart : cartesianSectionProperty p (HomotopyCategory.mk (η.app (op ⦋0⦌) one))) :
    IsLocalizationMorphism (cartesianSectionProperty p) η := by
  let : InnerFibration p := hp.innerFibration
  let : (𝒞).Quasicategory := quasicategory_sectionSpace_of_innerFibration p (𝟙 I)
  exact (isLocalizationMorphism_iff _ _).2
    ⟨hCart, fun z hz ↦ isIso_whiskerRight_cartesianSection p hp η b hη z hz⟩

/-- The original comparison to a Cartesian section gives a localization with literal identity
terminal component. -/
theorem exists_cartesianSectionLocalization (hp : IsCartesianFibration p) (x : 𝒞 _⦋0⦌) :
    ∃ η : (I : SSet.{u}) ⟶ 𝒞,
      η.app (op ⦋0⦌) (iv 0) = x ∧
      η ≫ terminalEvaluation p = SSet.const ((terminalEvaluation p).app (op ⦋0⦌) x) ∧
      IsLocalizationMorphism (cartesianSectionProperty p) η := by
  obtain ⟨η, h₀, hCart, hη⟩ := exists_cartesianSectionComparison p hp x
  have hTerminal : η ≫ terminalEvaluation p =
      SSet.const ((terminalEvaluation p).app (op ⦋0⦌) x) := by
    rw [terminalEvaluation, ← Category.assoc, hη, SSet.const_comp]
    rfl
  exact ⟨η, h₀, hTerminal, isLocalizationMorphism_cartesianSection p hp η _ hTerminal hCart⟩

/-- HTT Lemma 5.5.3.16. The literal full subcategory of Cartesian sections of the
supplied Cartesian fibration over the walking arrow is reflective. -/
theorem isReflectiveSubcategory_cartesianSections (hp : IsCartesianFibration p) :
    IsReflectiveSubcategory (cartesianSectionProperty p) := by
  let : InnerFibration p := hp.innerFibration
  let : (𝒞).Quasicategory := quasicategory_sectionSpace_of_innerFibration p (𝟙 I)
  apply isReflectiveSubcategory_of_forall_exists_isLocalizationMorphism
  intro x
  obtain ⟨η, h₀, _, hLoc⟩ := exists_cartesianSectionLocalization p hp x
  exact ⟨η, h₀, hLoc⟩

end

end HigherToposTheory
