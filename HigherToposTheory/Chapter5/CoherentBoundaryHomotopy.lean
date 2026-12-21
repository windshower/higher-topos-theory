module

public import HigherToposTheory.Chapter2.JoyalBergnerSmallGeneration
public import HigherToposTheory.Chapter5.CoherentBoundaryAttachment
public import Mathlib.AlgebraicTopology.ModelCategory.LeftHomotopy
import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import LeanFormalizations.Quasicategories.KanQuillenCriterion

public import HigherToposTheory.Chapter5.CoherentNerveBoundaryFillers
import all HigherToposTheory.Chapter5.CoherentNerveBoundaryFillers
import all LeanFormalizations.Quasicategories.CoherentInnerHornAttachment

/-!
# Relative homotopies of coherent boundary fillers

[HTT Lemma 5.4.1.1, April 9, 2017, printed p. 419](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=437)
compares relative homotopies of an actual coherent simplex filler with those of
its endpoint cube filler. We use the realized boundary attachment and the
three weak-equivalence classes on the original categories.
-/

@[expose] public section

open CategoryTheory EnrichedCategory Limits MorphismProperty HomotopicalAlgebra SSet
open LeanFormalizations.Quasicategories SimplicialWalkingArrow RightMappingComparison
open CoherentWeight
open scoped Simplicial

universe v u

namespace HigherToposTheory.CoherentBoundaryHomotopy

open CoherentBoundaryAttachment CoherentNerveBoundaryFillers RealizedCoherentBoundary

noncomputable section

local instance : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

/-- A left homotopy with both ends fixing the same boundary. The cylinder projection
is a weak equivalence in the original category. -/
def RelativeLeftHomotopy {C : Type u} [Category.{v} C] (W : MorphismProperty C)
    {A B D : C} (i : A ⟶ B) (p : A ⟶ D) (f g : B ⟶ D) : Prop :=
  ∃ (P : Precylinder B) (b : A ⟶ P.I) (H : P.LeftHomotopy f g),
    W P.π ∧ i ≫ P.i₀ = b ∧ i ≫ P.i₁ = b ∧ b ≫ H.h = p

/-- This is the model-category cylinder relation in the undercategory, whose weak
equivalences are tested on the underlying maps. -/
theorem relativeLeftHomotopy_iff_under {C : Type u} [Category.{v} C] (W : MorphismProperty C)
    {A B D : C} (i : A ⟶ B) (p : A ⟶ D) {f g : B ⟶ D}
    (hf : i ≫ f = p) (hg : i ≫ g = p) :
    let : CategoryWithWeakEquivalences (Under A) := ⟨W.inverseImage (Under.forget A)⟩
    RelativeLeftHomotopy W i p f g ↔
      LeftHomotopyRel (X := Under.mk i) (Y := Under.mk p) (Under.homMk f hf) (Under.homMk g hg) := by
  let : CategoryWithWeakEquivalences (Under A) := ⟨W.inverseImage (Under.forget A)⟩
  constructor
  · rintro ⟨P, b, H, hπ, h₀, h₁, hH⟩
    let Q : Cylinder (Under.mk i) :=
      { I := Under.mk b
        i₀ := Under.homMk P.i₀ h₀
        i₁ := Under.homMk P.i₁ h₁
        π := Under.homMk P.π (by
          change b ≫ P.π = i
          rw [← h₀, Category.assoc, P.i₀_π, Category.comp_id])
        i₀_π := Under.UnderMorphism.ext P.i₀_π
        i₁_π := Under.UnderMorphism.ext P.i₁_π
        weakEquivalence_π := ⟨hπ⟩ }
    exact ⟨Q, ⟨⟨Under.homMk H.h hH, Under.UnderMorphism.ext H.h₀, Under.UnderMorphism.ext H.h₁⟩⟩⟩
  · rintro ⟨P, ⟨H⟩⟩
    exact ⟨P.toPrecylinder.map (Under.forget A), P.I.hom,
      ⟨H.h.right, congrArg CommaMorphism.right H.h₀, congrArg CommaMorphism.right H.h₁⟩,
      P.weakEquivalence_π.1, Under.w P.i₀, Under.w P.i₁, Under.w H.h⟩

/-- The cylinder can be chosen with the cofibrant fold factor in HTT A.2.2.
In the undercategory the domain of this factor is the pushout of the two copies
of `i`. The construction retains the same relative maps and works for every target. -/
theorem relativeLeftHomotopy_iff_cofibrantFold {C : Type u} [Category.{v} C] [ModelCategory C]
    {A B D : C} (i : A ⟶ B) (p : A ⟶ D) (f g : B ⟶ D) :
    RelativeLeftHomotopy (weakEquivalences C) i p f g ↔
      ∃ (P : Precylinder B) (H : P.LeftHomotopy f g) (w : i ≫ P.i₀ = i ≫ P.i₁),
        (weakEquivalences C) P.π ∧
          Cofibration (pushout.desc P.i₀ P.i₁ w) ∧ (i ≫ P.i₀) ≫ H.h = p := by
  constructor
  · rintro ⟨P, b, H, hπ, w₀, w₁, wH⟩
    let q := pushout.desc P.i₀ P.i₁ (w₀.trans w₁.symm)
    let d := factorizationData (cofibrations C) (trivialFibrations C) q
    let j₀ := pushout.inl i i ≫ d.i
    let j₁ := pushout.inr i i ≫ d.i
    have w : i ≫ j₀ = i ≫ j₁ := pushout.condition_assoc d.i
    have e₀ : j₀ ≫ d.p = P.i₀ := by
      dsimp only [j₀]
      rw [Category.assoc, d.fac]
      exact pushout.inl_desc _ _ _
    have e₁ : j₁ ≫ d.p = P.i₁ := by
      dsimp only [j₁]
      rw [Category.assoc, d.fac]
      exact pushout.inr_desc _ _ _
    have w₀' : j₀ ≫ d.p ≫ P.π = 𝟙 _ := (Category.assoc _ _ _).symm.trans
      (e₀ ▸ P.i₀_π)
    have w₁' : j₁ ≫ d.p ≫ P.π = 𝟙 _ := (Category.assoc _ _ _).symm.trans
      (e₁ ▸ P.i₁_π)
    let Q : Precylinder B := ⟨d.Z, j₀, j₁, d.p ≫ P.π, w₀', w₁'⟩
    have h₀ : Q.i₀ ≫ d.p ≫ H.h = f := (Category.assoc _ _ _).symm.trans (e₀ ▸ H.h₀)
    have h₁ : Q.i₁ ≫ d.p ≫ H.h = g := (Category.assoc _ _ _).symm.trans (e₁ ▸ H.h₁)
    have he : pushout.desc Q.i₀ Q.i₁ w = d.i := by
      apply pushout.hom_ext
      · exact pushout.inl_desc _ _ _
      · exact pushout.inr_desc _ _ _
    refine ⟨Q, ⟨d.p ≫ H.h, h₀, h₁⟩, w, (weakEquivalences C).comp_mem _ _ d.hp.2 hπ,
      (cofibration_iff _).2 (he.symm ▸ d.hi), ?_⟩
    change (i ≫ j₀) ≫ d.p ≫ H.h = p
    rw [Category.assoc, ← Category.assoc j₀, e₀, ← Category.assoc, w₀, wH]
  · rintro ⟨P, H, w, hπ, _, wH⟩
    exact ⟨P, i ≫ P.i₀, H, hπ, rfl, w.symm, wH⟩

private theorem relativeLeftHomotopy_map {C D : Type*} [Category* C] [Category* D]
    {W : MorphismProperty C} {V : MorphismProperty D} (F : C ⥤ D)
    (hF : ∀ ⦃A B : C⦄ (f : A ⟶ B), W f → V (F.map f))
    {A B T : C} {i : A ⟶ B} {p : A ⟶ T} {f g : B ⟶ T}
    (h : RelativeLeftHomotopy W i p f g) :
    RelativeLeftHomotopy V (F.map i) (F.map p) (F.map f) (F.map g) := by
  obtain ⟨P, b, H, hπ, h₀, h₁, hH⟩ := h
  refine ⟨P.map F, F.map b, ⟨F.map H.h, ?_, ?_⟩, hF P.π hπ, ?_, ?_, ?_⟩
  · change F.map P.i₀ ≫ F.map H.h = F.map f
    rw [← F.map_comp, H.h₀]
  · change F.map P.i₁ ≫ F.map H.h = F.map g
    rw [← F.map_comp, H.h₁]
  · change F.map i ≫ F.map P.i₀ = F.map b
    rw [← F.map_comp, h₀]
  · change F.map i ≫ F.map P.i₁ = F.map b
    rw [← F.map_comp, h₁]
  · change F.map b ≫ F.map H.h = F.map p
    rw [← F.map_comp, hH]


private def pointedHomMap {B C D : SmallSimplicialCategory.{u}} {F : B ⟶ C} {G : B ⟶ D}
    {k : C ⟶ D} (w : F ≫ k = G) (a b : B) :
    (F.obj a ⟶[SSet.{u}] F.obj b) ⟶ (G.obj a ⟶[SSet.{u}] G.obj b) :=
  homMap k (congrArg (fun H : B ⟶ D ↦ H.obj a) w)
    (congrArg (fun H : B ⟶ D ↦ H.obj b) w)

@[reassoc]
private theorem pointedHomMap_comp {B C D E : SmallSimplicialCategory.{u}}
    {F : B ⟶ C} {G : B ⟶ D} {H : B ⟶ E} {k : C ⟶ D} {l : D ⟶ E}
    (w₀ : F ≫ k = G) (w₁ : G ≫ l = H) (a b : B) :
    pointedHomMap w₀ a b ≫ pointedHomMap w₁ a b =
      pointedHomMap (show F ≫ (k ≫ l) = H from
        (Category.assoc F k l).symm.trans ((congrArg (· ≫ l) w₀).trans w₁)) a b :=
  homMap_comp rfl _ _ _ _ _ _

private theorem pointedHomMap_comp_of_eq {B C D E : SmallSimplicialCategory.{u}}
    {F : B ⟶ C} {G : B ⟶ D} {H : B ⟶ E} {k : C ⟶ D} {l : D ⟶ E} {t : C ⟶ E}
    (e : k ≫ l = t) (w₀ : F ≫ k = G) (w₁ : G ≫ l = H) (w : F ≫ t = H) (a b : B) :
    pointedHomMap w₀ a b ≫ pointedHomMap w₁ a b = pointedHomMap w a b :=
  homMap_comp e _ _ _ _ _ _

@[reassoc]
private theorem map_pointedHomMap {B C D : SmallSimplicialCategory.{u}}
    {F : B ⟶ C} {G : B ⟶ D} {k : C ⟶ D} (w : F ≫ k = G) (a b : B) :
    F.map a b ≫ pointedHomMap w a b = G.map a b := by
  have hh := homMap_comp w (a := a) (b := b) rfl rfl
    (congrArg (fun H : B ⟶ D ↦ H.obj a) w)
    (congrArg (fun H : B ⟶ D ↦ H.obj b) w) rfl rfl
  simpa only [pointedHomMap, homMap, eqToHom_refl, Category.comp_id] using hh

private theorem pointedHomMap_eq_id {B C : SmallSimplicialCategory.{u}}
    {F : B ⟶ C} {k : C ⟶ C} (h : k = 𝟙 C) (w : F ≫ k = F) (a b : B) :
    pointedHomMap w a b = 𝟙 _ := by
  subst k
  exact Category.comp_id _

private theorem pointedHomMap_weakEquivalence {B C D : SmallSimplicialCategory.{u}}
    {F : B ⟶ C} {G : B ⟶ D} {k : C ⟶ D} (w : F ≫ k = G)
    (h : JoyalBergner.bergnerWeakEquivalences k) (a b : B) :
    simplicialGeometricWeakEquivalences (pointedHomMap w a b) :=
  MorphismProperty.RespectsIso.postcomp simplicialGeometricWeakEquivalences (eqToHom _) _ (h.1 (F.obj a) (F.obj b))

variable {m : ℕ} {D : SmallSimplicialCategory.{u}}

local notation "N" => simplicialNerveFunctor.obj D

abbrev realizationFiller (f : (Δ[m + 1] : SSet.{u}) ⟶ N) :=
  (coherentRealizationAdjunction.homEquiv _ _).symm f

private theorem realizationFiller_eq (f₀ : (∂Δ[m + 1] : SSet.{u}) ⟶ N) (f : NerveFillers f₀)
    (w : inclusion m ≫ realizationFiller f.val = boundaryAdjunct f₀) :
    (endpointFiller f₀ f).val = (simplexHomIso m).inv ≫
      pointedHomMap w (boundaryFirst m) (boundaryLast m) := by
  rw [endpointFiller_val]
  rfl

/-- A Bergner cylinder under the actual coherent boundary gives a geometric
cylinder under its original endpoint cube boundary, with the two specified maps. -/
theorem endpoint_relativeLeftHomotopy_of_realization
    (f₀ : (∂Δ[m + 1] : SSet.{u}) ⟶ N) (f g : NerveFillers f₀)
    (h : RelativeLeftHomotopy JoyalBergner.bergnerWeakEquivalences (inclusion m)
      (boundaryAdjunct f₀) (realizationFiller f.val) (realizationFiller g.val)) :
    RelativeLeftHomotopy simplicialGeometricWeakEquivalences (simplicialCubeBoundary m).ι
      (endpointBoundaryMap f₀) (endpointFiller f₀ f).val (endpointFiller f₀ g).val := by
  obtain ⟨P, b, H, hπ, w₀, w₁, wH⟩ := h
  let a := boundaryFirst.{u} m
  let z := boundaryLast.{u} m
  have wπ : b ≫ P.π = inclusion m := by rw [← w₀, Category.assoc, P.i₀_π, Category.comp_id]
  let Q : Precylinder (simplicialCube.{u} m) :=
    { I := b.obj a ⟶[SSet.{u}] b.obj z
      i₀ := (simplexHomIso m).inv ≫ pointedHomMap w₀ a z
      i₁ := (simplexHomIso m).inv ≫ pointedHomMap w₁ a z
      π := pointedHomMap wπ a z ≫ (simplexHomIso m).hom
      i₀_π := by
        rw [Category.assoc, pointedHomMap_comp_assoc, pointedHomMap_eq_id P.i₀_π,
          Category.id_comp, Iso.inv_hom_id]
      i₁_π := by
        rw [Category.assoc, pointedHomMap_comp_assoc, pointedHomMap_eq_id P.i₁_π,
          Category.id_comp, Iso.inv_hom_id] }
  let c := (boundaryHomIso m).inv ≫ b.map a z
  let J : Q.LeftHomotopy (endpointFiller f₀ f).val (endpointFiller f₀ g).val :=
    { h := pointedHomMap wH a z
      h₀ := by
        change ((simplexHomIso m).inv ≫ pointedHomMap w₀ a z) ≫ _ = _
        rw [Category.assoc, pointedHomMap_comp_of_eq H.h₀ w₀ wH (adjunct_restrict f₀ f)]
        exact (realizationFiller_eq f₀ f _).symm
      h₁ := by
        change ((simplexHomIso m).inv ≫ pointedHomMap w₁ a z) ≫ _ = _
        rw [Category.assoc, pointedHomMap_comp_of_eq H.h₁ w₁ wH (adjunct_restrict f₀ g)]
        exact (realizationFiller_eq f₀ g _).symm }
  refine ⟨Q, c, J, ?_, ?_, ?_, ?_⟩
  · exact MorphismProperty.RespectsIso.postcomp simplicialGeometricWeakEquivalences (simplexHomIso m).hom _
      (pointedHomMap_weakEquivalence wπ hπ a z)
  · change (simplicialCubeBoundary m).ι ≫ (simplexHomIso m).inv ≫ pointedHomMap w₀ a z = c
    rw [← Category.assoc, ← endpointInclusion_cube, Category.assoc, map_pointedHomMap]
  · change (simplicialCubeBoundary m).ι ≫ (simplexHomIso m).inv ≫ pointedHomMap w₁ a z = c
    rw [← Category.assoc, ← endpointInclusion_cube, Category.assoc, map_pointedHomMap]
  · change ((boundaryHomIso m).inv ≫ b.map a z) ≫ pointedHomMap wH a z = _
    rw [Category.assoc, map_pointedHomMap]
    unfold endpointBoundaryMap
    rfl

/-- Coherent realization of the cylinder under the actual simplex boundary
induces the corresponding relative homotopy of the original endpoint cubes. -/
theorem endpoint_relativeLeftHomotopy_of_nerve
    (f₀ : (∂Δ[m + 1] : SSet.{u}) ⟶ N) (f g : NerveFillers f₀)
    (h : RelativeLeftHomotopy SSet.categoricalEquivalences (boundary (m + 1)).ι f₀ f.val g.val) :
    RelativeLeftHomotopy simplicialGeometricWeakEquivalences (simplicialCubeBoundary m).ι
      (endpointBoundaryMap f₀) (endpointFiller f₀ f).val (endpointFiller f₀ g).val := by
  apply endpoint_relativeLeftHomotopy_of_realization f₀ f g
  have hh := relativeLeftHomotopy_map coherentRealization
    (fun {_ _} k hk ↦ (JoyalBergner.realization_weakEquivalence_iff k).2
      ((joyalModelCategory_weakEquivalences_iff k).2
        ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences k).2 hk))) h
  let ε := coherentRealizationAdjunction.counit.app D
  obtain ⟨P, b, H, hp, hl, hr, hg⟩ := hh
  exact ⟨P, b, H.postcomp ε, hp, hl, hr, by
    change b ≫ (H.h ≫ ε) = boundaryAdjunct f₀
    rw [← Category.assoc, hg]
    exact (coherentRealizationAdjunction.homEquiv_counit _ _ f₀).symm⟩


private def cell {K : SSet.{u}} {C : SmallSimplicialCategory.{u}} {a b : C}
    (k : K ⟶ (a ⟶[SSet.{u}] b)) : asSCat K ⟶ C :=
  walkingSimplicialArrow.map k ≫ (simplicialHomAttachment a b).val

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem cell_pre {K L : SSet.{u}} {C : SmallSimplicialCategory.{u}} {a b : C}
    (i : K ⟶ L) (k : L ⟶ (a ⟶[SSet.{u}] b)) :
    walkingSimplicialArrow.map i ≫ cell k = cell (i ≫ k) := by
  rw [cell, cell, Functor.map_comp, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem cell_post {K : SSet.{u}} {C E : SmallSimplicialCategory.{u}} {a b : C}
    {a' b' : E} (k : K ⟶ (a ⟶[SSet.{u}] b)) (F : C ⟶ E)
    (ha : F.obj a = a') (hb : F.obj b = b') :
    cell k ≫ F = cell (k ≫ homMap F ha hb) := by
  rw [cell, cell, Functor.map_comp, Category.assoc, Category.assoc,
    simplicialHomAttachment_naturality F ha hb]

private theorem walkingCofibration [ModelCategory SmallSimplicialCategory.{u}]
    (hC : cofibrations SmallSimplicialCategory.{u} = weakSaturation.{u} JoyalBergner.bergnerGenerators)
    {K L : SSet.{u}} (f : K ⟶ L) [Mono f] :
    cofibrations SmallSimplicialCategory.{u} (walkingSimplicialArrow.map f) := by
  rw [← trivialFibrations_llp, JoyalBergner.trivialFibrations_eq_generating_rlp hC]
  exact JoyalBergner.walkingArrow_llp_of_mono f

private theorem cubeCell_realizationFiller (f₀ : (∂Δ[m + 1] : SSet.{u}) ⟶ N)
    (f : NerveFillers f₀) :
    cell (simplexHomIso m).inv ≫ realizationFiller f.val = cell (endpointFiller f₀ f).val := by
  rw [realizationFiller_eq f₀ f (adjunct_restrict f₀ f)]
  exact cell_post _ _ _ _

private theorem cubeCell_boundaryAdjunct (f₀ : (∂Δ[m + 1] : SSet.{u}) ⟶ N) :
    cell (boundaryHomIso m).inv ≫ boundaryAdjunct f₀ = cell (endpointBoundaryMap f₀) := by
  unfold endpointBoundaryMap
  refine (cell_post _ _ rfl rfl).trans ?_
  rw [homMap, eqToHom_refl, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- Attach a cylinder of the actual endpoint cube to the realized simplex.
The inclusion of the first end is a pushout of a walking-arrow trivial cofibration. -/
theorem realization_relativeLeftHomotopy_of_endpoint
    (f₀ : (∂Δ[m + 1] : SSet.{u}) ⟶ N) (f g : NerveFillers f₀)
    (h : RelativeLeftHomotopy simplicialGeometricWeakEquivalences (simplicialCubeBoundary m).ι
      (endpointBoundaryMap f₀) (endpointFiller f₀ f).val (endpointFiller f₀ g).val) :
    RelativeLeftHomotopy JoyalBergner.bergnerWeakEquivalences (inclusion m)
      (boundaryAdjunct f₀) (realizationFiller f.val) (realizationFiller g.val) := by
  obtain ⟨M, -, hC, hW, -⟩ := JoyalBergner.exists_bergnerModelCategory_quillenEquivalence.{u}
  let : ModelCategory SmallSimplicialCategory.{u} := M
  obtain ⟨P, b, H, hπ, w₀, w₁, wH⟩ := h
  let i := (simplicialCubeBoundary.{u} m).ι
  let k₀ := cell (boundaryHomIso.{u} m).inv
  let k₁ := cell (simplexHomIso.{u} m).inv
  let q := inclusion.{u} m
  have sq : IsPushout (walkingSimplicialArrow.map i) k₀ k₁ q :=
    isPushout_realizedBoundaryCubeAttachment m
  let e := walkingSimplicialArrow.map P.i₀
  let s := IsPushout.of_hasPushout e k₁
  let l := pushout.inl e k₁
  let j₀ := pushout.inr e k₁
  have w₁' : walkingSimplicialArrow.map i ≫ walkingSimplicialArrow.map P.i₁ ≫ l = k₀ ≫ q ≫ j₀ := by
    calc
      walkingSimplicialArrow.map i ≫ walkingSimplicialArrow.map P.i₁ ≫ l =
          walkingSimplicialArrow.map (i ≫ P.i₁) ≫ l := by simp [Functor.map_comp]
      _ = walkingSimplicialArrow.map b ≫ l := by rw [w₁]
      _ = walkingSimplicialArrow.map i ≫ e ≫ l := by rw [← w₀, Functor.map_comp, Category.assoc]
      _ = walkingSimplicialArrow.map i ≫ k₁ ≫ j₀ := by rw [s.w]
      _ = k₀ ≫ q ≫ j₀ := sq.w_assoc j₀
  let j₁ := sq.desc (walkingSimplicialArrow.map P.i₁ ≫ l) (q ≫ j₀) w₁'
  have wp : e ≫ walkingSimplicialArrow.map P.π ≫ k₁ = k₁ ≫ 𝟙 _ := by
    rw [← Category.assoc, ← Functor.map_comp, P.i₀_π, walkingSimplicialArrow.map_id, Category.id_comp,
      Category.comp_id]
  let p := s.desc (walkingSimplicialArrow.map P.π ≫ k₁) (𝟙 _) wp
  have hp₀ : j₀ ≫ p = 𝟙 _ := s.inr_desc _ _ _
  have hp₁ : j₁ ≫ p = 𝟙 _ := by
    apply sq.hom_ext
    · rw [sq.inl_desc_assoc, Category.assoc, s.inl_desc, ← Category.assoc, ← Functor.map_comp,
        P.i₁_π, walkingSimplicialArrow.map_id, Category.id_comp, Category.comp_id]
    · rw [sq.inr_desc_assoc, Category.assoc, hp₀]
  have ww : e ≫ cell H.h = k₁ ≫ realizationFiller f.val := by
    rw [cell_pre, H.h₀, cubeCell_realizationFiller f₀ f]
  let T := s.desc (cell H.h) (realizationFiller f.val) ww
  have hT₀ : j₀ ≫ T = realizationFiller f.val := s.inr_desc _ _ _
  have hT₁ : j₁ ≫ T = realizationFiller g.val := by
    apply sq.hom_ext
    · rw [sq.inl_desc_assoc, Category.assoc, s.inl_desc, cell_pre, H.h₁,
        cubeCell_realizationFiller f₀ g]
    · rw [sq.inr_desc_assoc, Category.assoc, hT₀, adjunct_restrict, adjunct_restrict]
  have : Mono P.i₀ := mono_of_mono_fac P.i₀_π
  have hi : simplicialGeometricWeakEquivalences P.i₀ := by
    apply simplicialGeometricWeakEquivalences.of_postcomp P.i₀ P.π hπ
    rw [P.i₀_π]
    exact simplicialGeometricWeakEquivalences.id_mem _
  have hj₀ : (weakEquivalences SmallSimplicialCategory.{u}) j₀ :=
    ((trivialCofibrations SmallSimplicialCategory.{u}).of_isPushout s.flip
      ⟨walkingCofibration hC P.i₀, hW.symm ▸ JoyalBergner.walkingArrow_weakEquivalence P.i₀ hi⟩).2
  let : WeakEquivalence j₀ := ⟨hj₀⟩
  have hp : WeakEquivalence p := weakEquivalence_of_precomp_of_fac hp₀
  exact ⟨⟨_, j₀, j₁, p, hp₀, hp₁⟩, q ≫ j₀, ⟨T, hT₀, hT₁⟩,
    hW ▸ hp.1, rfl, (sq.inr_desc _ _ _), by rw [Category.assoc, hT₀, adjunct_restrict]⟩

/-- The two given realized fillers are left homotopic in the Bergner
undercategory exactly when their endpoint fillers are left homotopic under
the cubical boundary in the Kan model structure. The enrichment is arbitrary. -/
theorem realization_relativeLeftHomotopy_iff_endpoint
    (f₀ : (∂Δ[m + 1] : SSet.{u}) ⟶ N) (f g : NerveFillers f₀) :
    RelativeLeftHomotopy JoyalBergner.bergnerWeakEquivalences (inclusion m)
      (boundaryAdjunct f₀) (realizationFiller f.val) (realizationFiller g.val) ↔
    RelativeLeftHomotopy simplicialGeometricWeakEquivalences (simplicialCubeBoundary m).ι
      (endpointBoundaryMap f₀) (endpointFiller f₀ f).val (endpointFiller f₀ g).val :=
  ⟨endpoint_relativeLeftHomotopy_of_realization f₀ f g,
    realization_relativeLeftHomotopy_of_endpoint f₀ f g⟩

set_option backward.isDefEq.respectTransparency false in
/-- Pull the nerve of a very good enriched cylinder back along the actual unit.
Fibrancy is used only to extend the enriched homotopy to that cylinder. -/
theorem nerve_relativeLeftHomotopy_of_realization
    [ModelCategory SmallSimplicialCategory.{u}] [IsFibrant D]
    (hC : cofibrations SmallSimplicialCategory.{u} = weakSaturation.{u} JoyalBergner.bergnerGenerators)
    (f₀ : (∂Δ[m + 1] : SSet.{u}) ⟶ N) (f g : NerveFillers f₀)
    (h : RelativeLeftHomotopy (weakEquivalences SmallSimplicialCategory.{u}) (inclusion m)
      (boundaryAdjunct f₀) (realizationFiller f.val) (realizationFiller g.val)) :
    RelativeLeftHomotopy SSet.categoricalEquivalences (boundary (m + 1)).ι f₀ f.val g.val := by
  obtain ⟨P, b, H, hπ, w₀, w₁, wH⟩ := h
  let d := factorizationData (trivialCofibrations SmallSimplicialCategory.{u})
    (fibrations SmallSimplicialCategory.{u}) P.π
  let : WeakEquivalence P.π := ⟨hπ⟩
  have hp : WeakEquivalence d.p := weakEquivalence_of_precomp_of_fac d.fac
  have hπ' : (monomorphisms SSet.{u}).rlp (simplicialNerveFunctor.map d.p) := by
    apply JoyalBergner.nerve_rlp_monomorphisms
    rw [← JoyalBergner.trivialFibrations_eq_generating_rlp hC]
    exact ⟨d.hp, hp.1⟩
  let sq : CommSq H.h d.i (terminal.from D) (terminal.from _) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  let η : (Δ[m + 1] : SSet.{u}) ⟶
      simplicialNerveFunctor.obj (coherentRealization.obj (Δ[m + 1] : SSet.{u})) :=
    coherentRealizationAdjunction.unit.app _
  let p := simplicialNerveFunctor.map d.p
  let π := pullback.snd p η
  let r := pullback.fst p η
  let j₀ : (Δ[m + 1] : SSet.{u}) ⟶ pullback p η :=
    pullback.lift (η ≫ simplicialNerveFunctor.map (P.i₀ ≫ d.i)) (𝟙 _) (by
      rw [Category.assoc, ← Functor.map_comp, Category.assoc, d.fac, P.i₀_π,
        simplicialNerveFunctor.map_id, Category.comp_id, Category.id_comp])
  let j₁ : (Δ[m + 1] : SSet.{u}) ⟶ pullback p η :=
    pullback.lift (η ≫ simplicialNerveFunctor.map (P.i₁ ≫ d.i)) (𝟙 _) (by
      rw [Category.assoc, ← Functor.map_comp, Category.assoc, d.fac, P.i₁_π,
        simplicialNerveFunctor.map_id, Category.comp_id, Category.id_comp])
  have j₀π : j₀ ≫ π = 𝟙 _ := pullback.lift_snd _ _ _
  have j₁π : j₁ ≫ π = 𝟙 _ := pullback.lift_snd _ _ _
  have j₀r : j₀ ≫ r = η ≫ simplicialNerveFunctor.map (P.i₀ ≫ d.i) := pullback.lift_fst _ _ _
  have j₁r : j₁ ≫ r = η ≫ simplicialNerveFunctor.map (P.i₁ ≫ d.i) := pullback.lift_fst _ _ _
  let i := (boundary (m + 1)).ι
  have hη : i ≫ η = coherentRealizationAdjunction.unit.app _ ≫
      simplicialNerveFunctor.map (inclusion m) := coherentRealizationAdjunction.unit.naturality i
  have he₀ : i ≫ j₀ ≫ r = coherentRealizationAdjunction.unit.app _ ≫
      simplicialNerveFunctor.map (b ≫ d.i) := by
    rw [j₀r, ← Category.assoc i η, hη, Category.assoc, ← Functor.map_comp,
      ← Category.assoc (inclusion m), w₀]
  have he₁ : i ≫ j₁ ≫ r = coherentRealizationAdjunction.unit.app _ ≫
      simplicialNerveFunctor.map (b ≫ d.i) := by
    rw [j₁r, ← Category.assoc i η, hη, Category.assoc, ← Functor.map_comp,
      ← Category.assoc (inclusion m), w₁]
  have w : i ≫ j₁ = i ≫ j₀ := by
    apply pullback.hom_ext
    · simpa only [Category.assoc] using he₁.trans he₀.symm
    · rw [Category.assoc, Category.assoc, j₁π, j₀π]
  let T := r ≫ simplicialNerveFunctor.map sq.lift
  have h₀ : j₀ ≫ T = f.val := by
    change j₀ ≫ r ≫ simplicialNerveFunctor.map sq.lift = f.val
    rw [← Category.assoc, j₀r, Category.assoc, ← Functor.map_comp, Category.assoc, sq.fac_left, H.h₀]
    exact (coherentRealizationAdjunction.homEquiv_unit _ _ (realizationFiller f.val)).symm.trans
      (Equiv.apply_symm_apply _ _)
  have h₁ : j₁ ≫ T = g.val := by
    change j₁ ≫ r ≫ simplicialNerveFunctor.map sq.lift = g.val
    rw [← Category.assoc, j₁r, Category.assoc, ← Functor.map_comp, Category.assoc, sq.fac_left, H.h₁]
    exact (coherentRealizationAdjunction.homEquiv_unit _ _ (realizationFiller g.val)).symm.trans
      (Equiv.apply_symm_apply _ _)
  refine ⟨⟨_, j₀, j₁, π, j₀π, j₁π⟩, i ≫ j₀, ⟨T, h₀, h₁⟩, ?_, rfl, w, ?_⟩
  · exact categoricalEquivalence_of_rlp_monomorphisms
      ((monomorphisms SSet.{u}).rlp.of_isPullback (IsPullback.of_hasPullback p η) hπ')
  · change (i ≫ j₀) ≫ T = f₀
    rw [Category.assoc, h₀, f.prop]


private theorem relativeLeftHomotopy_postcomp {C : Type*} [Category* C]
    {W : MorphismProperty C} {A B D E : C} {i : A ⟶ B} {p : A ⟶ D} {f g : B ⟶ D}
    (k : D ⟶ E) (h : RelativeLeftHomotopy W i p f g) :
    RelativeLeftHomotopy W i (p ≫ k) (f ≫ k) (g ≫ k) := by
  obtain ⟨P, b, H, hπ, w₀, w₁, wH⟩ := h
  exact ⟨P, b, H.postcomp k, hπ, w₀, w₁, (Category.assoc b H.h k).symm.trans
    (congrArg (· ≫ k) wH)⟩

private theorem relativeLeftHomotopy_of_trivialFibration {C : Type*} [Category* C] [ModelCategory C]
    {A B D E : C} {i : A ⟶ B} {p : A ⟶ D} {f g : B ⟶ D} (hf : i ≫ f = p) (hg : i ≫ g = p)
    (k : D ⟶ E) [Fibration k] [WeakEquivalence k]
    (h : RelativeLeftHomotopy (weakEquivalences C) i (p ≫ k) (f ≫ k) (g ≫ k)) :
    RelativeLeftHomotopy (weakEquivalences C) i p f g := by
  obtain ⟨P, H, w, hπ, hC, _⟩ := (relativeLeftHomotopy_iff_cofibrantFold _ _ _ _).1 h
  let j := pushout.desc P.i₀ P.i₁ w
  let lhs := pushout.desc f g (hf.trans hg.symm)
  have w' : lhs ≫ k = j ≫ H.h := by
    apply pushout.hom_ext
    · rw [pushout.inl_desc_assoc, pushout.inl_desc_assoc, H.h₀]
    · rw [pushout.inr_desc_assoc, pushout.inr_desc_assoc, H.h₁]
  let Q : CommSq lhs j k H.h := ⟨w'⟩
  let : Cofibration j := hC
  have eq₀ : P.i₀ ≫ Q.lift = f := by
    rw [← pushout.inl_desc P.i₀ P.i₁ w, Category.assoc, Q.fac_left, pushout.inl_desc]
  have eq₁ : P.i₁ ≫ Q.lift = g := by
    rw [← pushout.inr_desc P.i₀ P.i₁ w, Category.assoc, Q.fac_left, pushout.inr_desc]
  refine ⟨P, i ≫ P.i₀, ⟨Q.lift, eq₀, eq₁⟩, hπ, rfl, w.symm, ?_⟩
  rw [Category.assoc, eq₀, hf]

private theorem relativeLeftHomotopy_of_weakEquivalence {C : Type*} [Category* C] [ModelCategory C]
    {A B D E : C} [IsFibrant D] [IsFibrant E] {i : A ⟶ B} {p : A ⟶ D} {f g : B ⟶ D}
    (hf : i ≫ f = p) (hg : i ≫ g = p) (k : D ⟶ E) [WeakEquivalence k]
    (h : RelativeLeftHomotopy (weakEquivalences C) i (p ≫ k) (f ≫ k) (g ≫ k)) :
    RelativeLeftHomotopy (weakEquivalences C) i p f g := by
  let d : FibrantBrownFactorization k := Classical.arbitrary _
  have h' : RelativeLeftHomotopy (weakEquivalences C) i
      ((p ≫ d.i) ≫ d.p) ((f ≫ d.i) ≫ d.p) ((g ≫ d.i) ≫ d.p) := by
    simpa only [Category.assoc, d.fac] using h
  have hh := relativeLeftHomotopy_of_trivialFibration
    (show i ≫ f ≫ d.i = p ≫ d.i from (reassoc_of% hf) d.i)
    (show i ≫ g ≫ d.i = p ≫ d.i from (reassoc_of% hg) d.i) d.p h'
  simpa only [Category.assoc, d.i_r, Category.comp_id] using relativeLeftHomotopy_postcomp d.r hh

/-- Transport a specified nerve filler along the nerve of an enriched functor. -/
def mapFiller {D E : SmallSimplicialCategory.{u}} (k : D ⟶ E)
    (f₀ : (∂Δ[m + 1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (f : NerveFillers f₀) :
    NerveFillers (f₀ ≫ simplicialNerveFunctor.map k) :=
  ⟨f.val ≫ simplicialNerveFunctor.map k, by rw [← Category.assoc, f.prop]⟩

private theorem boundaryAdjunct_post {D E : SmallSimplicialCategory.{u}} (k : D ⟶ E)
    (f₀ : (∂Δ[m + 1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) :
    boundaryAdjunct (f₀ ≫ simplicialNerveFunctor.map k) = boundaryAdjunct f₀ ≫ k :=
  coherentRealizationAdjunction.homEquiv_naturality_right_symm f₀ k

private theorem realizationFiller_post {D E : SmallSimplicialCategory.{u}} (k : D ⟶ E)
    (f : (Δ[m + 1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) :
    realizationFiller (f ≫ simplicialNerveFunctor.map k) = realizationFiller f ≫ k :=
  coherentRealizationAdjunction.homEquiv_naturality_right_symm f k


set_option backward.isDefEq.respectTransparency false in
private theorem endpointFiller_post {D E : SmallSimplicialCategory.{u}} (k : D ⟶ E)
    (f₀ : (∂Δ[m + 1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (f : NerveFillers f₀) :
    let f₀' := f₀ ≫ simplicialNerveFunctor.map k
    let w := (boundaryAdjunct_post k f₀).symm
    (endpointFiller f₀' (mapFiller k f₀ f)).val = (endpointFiller f₀ f).val ≫
      pointedHomMap w (boundaryFirst m) (boundaryLast m) := by
  dsimp only
  have w : inclusion m ≫ realizationFiller (f.val ≫ simplicialNerveFunctor.map k) =
      boundaryAdjunct (f₀ ≫ simplicialNerveFunctor.map k) :=
    adjunct_restrict (f₀ ≫ simplicialNerveFunctor.map k) (mapFiller k f₀ f)
  rw [realizationFiller_eq _ _ w, realizationFiller_eq f₀ f (adjunct_restrict f₀ f),
    Category.assoc, pointedHomMap_comp_of_eq (realizationFiller_post k f.val).symm _ _ w]

private theorem endpointBoundaryMap_post {D E : SmallSimplicialCategory.{u}} (k : D ⟶ E)
    (f₀ : (∂Δ[m + 1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) :
    endpointBoundaryMap (f₀ ≫ simplicialNerveFunctor.map k) = endpointBoundaryMap f₀ ≫
      pointedHomMap (boundaryAdjunct_post k f₀).symm (boundaryFirst m) (boundaryLast m) := by
  unfold endpointBoundaryMap
  rw [Category.assoc, map_pointedHomMap]

private theorem isFibrant_joyal_of_quasicategory (X : SSet.{u}) [X.Quasicategory] :
    letI := joyalModelCategory.{u}
    IsFibrant X := by
  let := joyalModelCategory.{u}
  have : (⊤_ SSet.{u}).Quasicategory :=
    (SSet.quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  rw [isFibrant_iff, fibration_iff, joyalModelCategory_classes.{u}.2.2]
  exact (SSet.categoricalFibrations_iff_quasicategoryIsofibrations _).2
    (SSet.quasicategoryIsofibrations_terminal_from X)

set_option backward.isDefEq.respectTransparency false in
/-- The relative homotopy equivalence on the actual nerve of a locally Kan
simplicial category, with its original fillers and their shared boundary. -/
theorem nerve_relativeLeftHomotopy_iff_endpoint_of_locallyKan
    [∀ a b : D, (a ⟶[SSet.{u}] b).KanComplex]
    (f₀ : (∂Δ[m + 1] : SSet.{u}) ⟶ N) (f g : NerveFillers f₀) :
    RelativeLeftHomotopy SSet.categoricalEquivalences (boundary (m + 1)).ι f₀ f.val g.val ↔
      RelativeLeftHomotopy simplicialGeometricWeakEquivalences (simplicialCubeBoundary m).ι
        (endpointBoundaryMap f₀) (endpointFiller f₀ f).val (endpointFiller f₀ g).val := by
  refine ⟨endpoint_relativeLeftHomotopy_of_nerve f₀ f g, fun hc ↦ ?_⟩
  obtain ⟨M, -, hC, hW, -⟩ := JoyalBergner.exists_bergnerModelCategory_quillenEquivalence.{u}
  let : ModelCategory SmallSimplicialCategory.{u} := M
  let d := factorizationData (trivialCofibrations SmallSimplicialCategory.{u})
    (fibrations SmallSimplicialCategory.{u}) (terminal.from D)
  have : IsFibrant d.Z := (isFibrant_iff _).2 ⟨by
    rw [terminalIsTerminal.hom_ext (terminal.from d.Z) d.p]
    exact d.hp⟩
  let : ∀ a b : d.Z, (a ⟶[SSet.{u}] b).KanComplex :=
    JoyalBergner.locallyKan_of_isFibrant hC hW d.Z
  have hd : JoyalBergner.bergnerWeakEquivalences d.i := hW ▸ d.hi.2
  let k := simplicialNerveFunctor.map d.i
  let f₀' := f₀ ≫ k
  let f' := mapFiller d.i f₀ f
  let g' := mapFiller d.i f₀ g
  have hc' : RelativeLeftHomotopy simplicialGeometricWeakEquivalences (simplicialCubeBoundary m).ι
      (endpointBoundaryMap f₀') (endpointFiller f₀' f').val (endpointFiller f₀' g').val := by
    dsimp only [f₀', f', g', k]
    simpa only [endpointBoundaryMap_post, endpointFiller_post] using
      relativeLeftHomotopy_postcomp (pointedHomMap (boundaryAdjunct_post d.i f₀).symm
        (boundaryFirst m) (boundaryLast m)) hc
  have hr := realization_relativeLeftHomotopy_of_endpoint f₀' f' g' hc'
  have hr' : RelativeLeftHomotopy (weakEquivalences SmallSimplicialCategory.{u}) (inclusion m)
      (boundaryAdjunct f₀') (realizationFiller f'.val) (realizationFiller g'.val) := hW.symm ▸ hr
  have hn := nerve_relativeLeftHomotopy_of_realization hC f₀' f' g' hr'
  let : ModelCategory SSet.{u} := joyalModelCategory.{u}
  let : (simplicialNerveFunctor.obj D).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u} D) _ _ inferInstance
  let : (simplicialNerveFunctor.obj d.Z).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u} d.Z) _ _ inferInstance
  let : IsFibrant N := isFibrant_joyal_of_quasicategory _
  let : IsFibrant (simplicialNerveFunctor.obj d.Z) := isFibrant_joyal_of_quasicategory _
  have : WeakEquivalence k := ⟨(joyalModelCategory_weakEquivalences_iff k).2
    ((SimplicialFunctor.isGeometricEquivalence_iff_coherentNerve d.i).1
      ((JoyalBergner.bergnerWeakEquivalences_iff _).1 hd))⟩
  rw [← joyalModelCategory_classes.{u}.2.1] at hn ⊢
  exact relativeLeftHomotopy_of_weakEquivalence f.prop g.prop k hn


/-- The actual map on endpoint Homs induced by an enriched functor. The marked
endpoints are those of the fixed simplex boundary and its image. -/
@[no_expose]
def mapEndpointHom {D E : SmallSimplicialCategory.{u}} (k : D ⟶ E)
    (f₀ : (∂Δ[m + 1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) :
    endpointHom f₀ ⟶ endpointHom (f₀ ≫ simplicialNerveFunctor.map k) :=
  pointedHomMap (boundaryAdjunct_post k f₀).symm (boundaryFirst m) (boundaryLast m)

/-- The boundary map itself is transported by postcomposition on the actual endpoint Hom. -/
theorem endpointBoundaryMap_map {D E : SmallSimplicialCategory.{u}} (k : D ⟶ E)
    (f₀ : (∂Δ[m + 1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) :
    endpointBoundaryMap (f₀ ≫ simplicialNerveFunctor.map k) = endpointBoundaryMap f₀ ≫
      mapEndpointHom k f₀ := endpointBoundaryMap_post k f₀

/-- Transporting a specified simplex filler transports its literal cubical filler. -/
theorem endpointFiller_map {D E : SmallSimplicialCategory.{u}} (k : D ⟶ E)
    (f₀ : (∂Δ[m + 1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (f : NerveFillers f₀) :
    (endpointFiller (f₀ ≫ simplicialNerveFunctor.map k) (mapFiller k f₀ f)).val =
      (endpointFiller f₀ f).val ≫ mapEndpointHom k f₀ := endpointFiller_post k f₀ f

/-- The occurrence of the supplied endpoint Hom in the functorial Kan
replacement is a weak equivalence on the original Hom. -/
theorem mapEndpointHom_kanReplacement_weakEquivalence
    (f₀ : (∂Δ[m + 1] : SSet.{u}) ⟶ N) :
    simplicialGeometricWeakEquivalences (mapEndpointHom (cgEnrichmentAdjunction.unit.app D) f₀) :=
  pointedHomMap_weakEquivalence (boundaryAdjunct_post _ _).symm
    (JoyalBergner.bergnerKanReplacement_unit_weakEquivalence D) _ _

/-- Relative homotopy on the derived coherent nerve of an arbitrary simplicial
category. The supplied fillers and their boundaries are transported by the
explicit object-preserving singular-realization unit. The resulting relative
left homotopy tests agree on the derived nerve and the replaced endpoint Hom. -/
theorem nerve_relativeLeftHomotopy_iff_endpoint_afterKanReplacement
    (f₀ : (∂Δ[m + 1] : SSet.{u}) ⟶ N) (f g : NerveFillers f₀) :
    let k := cgEnrichmentAdjunction.unit.app D
    let f₀' := f₀ ≫ simplicialNerveFunctor.map k
    RelativeLeftHomotopy SSet.categoricalEquivalences (boundary (m + 1)).ι f₀'
      (mapFiller k f₀ f).val (mapFiller k f₀ g).val ↔
    RelativeLeftHomotopy simplicialGeometricWeakEquivalences (simplicialCubeBoundary m).ι
      (endpointBoundaryMap f₀ ≫ mapEndpointHom k f₀)
      ((endpointFiller f₀ f).val ≫ mapEndpointHom k f₀)
      ((endpointFiller f₀ g).val ≫ mapEndpointHom k f₀) := by
  dsimp only
  simpa only [endpointBoundaryMap_map, endpointFiller_map] using
    (nerve_relativeLeftHomotopy_iff_endpoint_of_locallyKan
      (f₀ ≫ simplicialNerveFunctor.map (cgEnrichmentAdjunction.unit.app D))
      (mapFiller (cgEnrichmentAdjunction.unit.app D) f₀ f)
      (mapFiller (cgEnrichmentAdjunction.unit.app D) f₀ g))

open scoped SSet.modelCategoryQuillen in
private theorem geometric_pullback_snd_of_fibration {X Y T : SSet.{u}}
    (k : X ⟶ Y) (q : T ⟶ Y) [Fibration q]
    (hk : simplicialGeometricWeakEquivalences k) :
    simplicialGeometricWeakEquivalences (pullback.snd k q) := by
  let F := exInfinity.{u}
  let L := toKanHomotopyCategory.{u}
  let : (F.obj X).KanComplex := kanComplex_exInfinity X
  let : (F.obj Y).KanComplex := kanComplex_exInfinity Y
  let : Fibration (F.map q) := fibration_exInfinity_map q
  have hk' : IsIso (L.map (F.map k)) := (isIso_toKanHomotopyCategory_map_exInfinity_map_iff k).2
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map k).1 hk)
  have hs := hasSimplicialHomotopyInverse_pullback_snd_of_fibration (F.map k) (F.map q)
    ((isIso_toKanHomotopyCategory_map_iff_of_kan _).1 hk')
  let p := IsPullback.of_hasPullback k q
  apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
  apply (isIso_toKanHomotopyCategory_map_exInfinity_map_iff _).1
  rw [← (p.map F).isoPullback_hom_snd, L.map_comp]
  let : IsIso (L.map (pullback.snd (F.map k) (F.map q))) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (simplicialGeometricWeakEquivalences_of_homotopyInverse hs)
  infer_instance

open MonoidalCategory CartesianMonoidalCategory in
open scoped SSet.modelCategoryQuillen in
private theorem geometric_relativeLeftHomotopy_of_weakEquivalence {A B X Y : SSet.{u}}
    {i : A ⟶ B} {p : A ⟶ X} {f g : B ⟶ X} (hf : i ≫ f = p) (hg : i ≫ g = p)
    (k : X ⟶ Y) (hk : simplicialGeometricWeakEquivalences k)
    (h : RelativeLeftHomotopy simplicialGeometricWeakEquivalences i (p ≫ k) (f ≫ k) (g ≫ k)) :
    RelativeLeftHomotopy simplicialGeometricWeakEquivalences i p f g := by
  obtain ⟨P, b, H, hπ, hb₀, hb₁, _⟩ := h
  let J := SSet.modelCategoryQuillen.J.{u}
  let d := factorizationData J.rlp.llp J.rlp (lift P.π H.h)
  let : Fibration d.p := (SSet.modelCategoryQuillen.fibration_iff _).2 d.hp
  let l := (𝟙 B) ⊗ₘ k
  let a := pullback.fst l d.p
  let r := pullback.snd l d.p
  let π := a ≫ fst B X
  let T := a ≫ snd B X
  have he (e : B ⟶ P.I) (hπe : e ≫ P.π = 𝟙 B) (t : B ⟶ X)
      (hHe : e ≫ H.h = t ≫ k) : lift (𝟙 B) t ≫ l = (e ≫ d.i) ≫ d.p := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [l, Category.assoc, tensorHom_fst, lift_fst_assoc, Category.id_comp, d.fac,
        lift_fst, hπe]
    · simp only [l, Category.assoc, tensorHom_snd, lift_snd_assoc, d.fac,
        lift_snd, hHe]
  let j₀ := pullback.lift (lift (𝟙 B) f) (P.i₀ ≫ d.i) (he P.i₀ P.i₀_π f H.h₀)
  let j₁ := pullback.lift (lift (𝟙 B) g) (P.i₁ ≫ d.i) (he P.i₁ P.i₁_π g H.h₁)
  have j₀a : j₀ ≫ a = lift (𝟙 B) f := pullback.lift_fst _ _ _
  have j₁a : j₁ ≫ a = lift (𝟙 B) g := pullback.lift_fst _ _ _
  have j₀r : j₀ ≫ r = P.i₀ ≫ d.i := pullback.lift_snd _ _ _
  have j₁r : j₁ ≫ r = P.i₁ ≫ d.i := pullback.lift_snd _ _ _
  have h₀ : j₀ ≫ T = f := by
    change j₀ ≫ a ≫ snd B X = f
    rw [← Category.assoc, j₀a, lift_snd]
  have h₁ : j₁ ≫ T = g := by
    change j₁ ≫ a ≫ snd B X = g
    rw [← Category.assoc, j₁a, lift_snd]
  have hp₀ : j₀ ≫ π = 𝟙 _ := by
    change j₀ ≫ a ≫ fst B X = 𝟙 _
    rw [← Category.assoc, j₀a, lift_fst]
  have hp₁ : j₁ ≫ π = 𝟙 _ := by
    change j₁ ≫ a ≫ fst B X = 𝟙 _
    rw [← Category.assoc, j₁a, lift_fst]
  have hπ' : simplicialGeometricWeakEquivalences (d.p ≫ fst B Y) := by
    have hd : simplicialGeometricWeakEquivalences d.i :=
      simplicialGeometricWeakEquivalences_of_anodyneExtensions d.hi
    apply simplicialGeometricWeakEquivalences.of_precomp _ _ hd
    rw [← Category.assoc, d.fac, lift_fst]
    exact hπ
  have hq : simplicialGeometricWeakEquivalences π := by
    have hr := geometric_pullback_snd_of_fibration l d.p
      (simplicialGeometricWeakEquivalences_tensor _ _ (simplicialGeometricWeakEquivalences.id_mem _) hk)
    have heq : π = r ≫ d.p ≫ fst B Y := by
      change a ≫ fst B X = r ≫ d.p ≫ fst B Y
      rw [← Category.assoc, ← pullback.condition, Category.assoc, tensorHom_fst, Category.comp_id]
    rw [heq]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _ hr hπ'
  refine ⟨⟨_, j₀, j₁, π, hp₀, hp₁⟩, i ≫ j₀, ⟨T, h₀, h₁⟩, hq, rfl, ?_, ?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, j₁a, j₀a]
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, lift_fst, Category.comp_id]
      · simpa only [Category.assoc, lift_snd] using hg.trans hf.symm
    · rw [Category.assoc, Category.assoc, j₁r, j₀r, ← Category.assoc, ← Category.assoc, hb₁, hb₀]
  · rw [Category.assoc, h₀, hf]

/-- For arbitrary enrichment, relative homotopy of the two original endpoint
cube fillers agrees with relative homotopy on the derived coherent nerve. -/
theorem nerve_relativeLeftHomotopy_afterKanReplacement_iff_endpoint
    (f₀ : (∂Δ[m + 1] : SSet.{u}) ⟶ N) (f g : NerveFillers f₀) :
    let k := cgEnrichmentAdjunction.unit.app D
    let f₀' := f₀ ≫ simplicialNerveFunctor.map k
    RelativeLeftHomotopy SSet.categoricalEquivalences (boundary (m + 1)).ι f₀'
      (mapFiller k f₀ f).val (mapFiller k f₀ g).val ↔
    RelativeLeftHomotopy simplicialGeometricWeakEquivalences (simplicialCubeBoundary m).ι
      (endpointBoundaryMap f₀) (endpointFiller f₀ f).val (endpointFiller f₀ g).val := by
  dsimp only
  have hh := nerve_relativeLeftHomotopy_iff_endpoint_afterKanReplacement f₀ f g
  dsimp only at hh
  rw [hh]
  exact ⟨geometric_relativeLeftHomotopy_of_weakEquivalence (endpointFiller f₀ f).prop
    (endpointFiller f₀ g).prop _ (mapEndpointHom_kanReplacement_weakEquivalence f₀),
    relativeLeftHomotopy_postcomp _⟩

end

end HigherToposTheory.CoherentBoundaryHomotopy
