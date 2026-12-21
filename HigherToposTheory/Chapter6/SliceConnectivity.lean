module

public import HigherToposTheory.Chapter2.OvercategoryRightFibration
public import HigherToposTheory.Chapter6.EffectiveEpimorphisms
public import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter2.SliceEquivalences
import HigherToposTheory.Chapter6.FaceWedgePullbackComparison
import HigherToposTheory.Chapter6.CechMonomorphism
import HigherToposTheory.Chapter6.SquareShapeComparison
import all HigherToposTheory.Chapter4.PushoutPasting
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import LeanFormalizations.Quasicategories.RightConeAnodyne
import LeanFormalizations.Quasicategories.SimplicialJoinMonomorphisms

/-!
# Connectivity in a slice

[HTT Proposition 6.5.1.19](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=682)
(April 9, 2017, printed pp. 664–665).

For a triangle in a quasicategory, the slice over its middle-to-last edge maps to the slice
over its middle vertex by a trivial Kan fibration. It sends the vertex classified by the
triangle to the vertex classified by its first edge. The proof compares the original
Čech realizations and transports the sphere cotensors and their 0-truncations.
-/

public section

open CategoryTheory MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The map on slices at a point induced by a right fibration is a trivial Kan fibration. -/
theorem IsRightFibration.trivialKanFibrations_simplicialOvercategoryPostcomp_point
    {C D : SSet.{u}} {F : C ⟶ D} (hF : IsRightFibration F) (z : (Δ[0] : SSet.{u}) ⟶ C) :
    trivialKanFibrations (simplicialOvercategoryPostcomp z F) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  exact ((monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff
    (Arrow.isoMk' _ (leftJoinExtensionsPostcomp z F) (simplicialOvercategoryIsoShared z)
      (simplicialOvercategoryIsoShared (z ≫ F)) (simplicialOvercategoryIsoShared_postcomp z F).symm)).2
    (rlp_monomorphisms_leftJoinExtensionsPostcomp_point_of_rightFibrations
      ((isRightFibration_iff_rightFibrations F).1 hF) z)

set_option backward.isDefEq.respectTransparency false in
/-- The comparison over a fixed right cone is a trivial Kan fibration. -/
theorem IsRightFibration.trivialKanFibrations_simplicialOvercategoryPostcomp_rightCone
    {C D K : SSet.{u}} {F : C ⟶ D} (hF : IsRightFibration F)
    (z : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    trivialKanFibrations (simplicialOvercategoryPostcomp z F) := by
  let P := (Δ[0] : SSet.{u})
  let R := LeanFormalizations.Quasicategories.simplicialJoinBifunctor.obj (K, P)
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  intro A B j hj
  let : Mono j := hj
  let jK := LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (j ×ₘ 𝟙 K)
  let : Mono jK := simplicialJoin_map_mono j (𝟙 K)
  let i := LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (j ×ₘ 𝟙 R)
  have hjoin : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (jK ×ₘ 𝟙 P) ≫
      (simplicialJoinAssociator B K P).hom = (simplicialJoinAssociator A K P).hom ≫ i := by
    simpa only [jK, i, R, ← prod_id, CategoryTheory.Functor.map_id] using
      simplicialJoinAssociator_naturality j (𝟙 K) (𝟙 P)
  have hi : rightAnodyneExtensions i :=
    (rightFibrations.llp.arrow_mk_iso_iff (Arrow.isoMk' _ _
      (simplicialJoinAssociator A K P) (simplicialJoinAssociator B K P) hjoin.symm)).1
      (rightAnodyneExtensions_simplicialJoin_map_point jK)
  refine ⟨fun {a b} s ↦ ?_⟩
  let aa := simplicialOvercategoryHomEquiv z A a
  let bb := simplicialOvercategoryHomEquiv (z ≫ F) B b
  have hs : aa.val ≫ F = i ≫ bb.val := by
    have hs' := congrArg (fun k ↦ (simplicialOvercategoryHomEquiv (z ≫ F) A k).val) s.w
    rw [simplicialOvercategoryHomEquiv_postcomp, simplicialOvercategoryHomEquiv_naturality] at hs'
    exact hs'
  let sq : CommSq aa.val i F bb.val := ⟨hs⟩
  let : sq.HasLift := (hi F ((isRightFibration_iff_rightFibrations F).1 hF)).sq_hasLift sq
  have hbase : LeanFormalizations.Quasicategories.simplicialJoinInr A R ≫ i = LeanFormalizations.Quasicategories.simplicialJoinInr B R := by
    simpa only [i, Category.id_comp] using
      LeanFormalizations.Quasicategories.simplicialJoinInr_naturality j (𝟙 R)
  have hc : LeanFormalizations.Quasicategories.simplicialJoinInr B R ≫ sq.lift = z := calc
    _ = (LeanFormalizations.Quasicategories.simplicialJoinInr A R ≫ i) ≫ sq.lift := congrArg (· ≫ sq.lift) hbase.symm
    _ = LeanFormalizations.Quasicategories.simplicialJoinInr A R ≫ aa.val := (Category.assoc _ _ _).trans
      (congrArg (LeanFormalizations.Quasicategories.simplicialJoinInr A R ≫ ·) sq.fac_left)
    _ = z := aa.property
  let l := (simplicialOvercategoryHomEquiv z B).symm ⟨sq.lift, hc⟩
  have hl : ((simplicialOvercategoryHomEquiv z B) l).val = sq.lift :=
    congrArg Subtype.val ((simplicialOvercategoryHomEquiv z B).apply_symm_apply _)
  refine CommSq.HasLift.mk' ⟨l, ?_, ?_⟩
  · apply (simplicialOvercategoryHomEquiv z A).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_naturality, hl]
    exact sq.fac_left
  · apply (simplicialOvercategoryHomEquiv (z ≫ F) B).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_postcomp, hl]
    exact sq.fac_right

private theorem overcategoryPostcomp_restrict {A B C D : SSet.{u}} (k : A ⟶ B)
    (q : B ⟶ C) (F : C ⟶ D) :
    simplicialOvercategoryPostcomp q F ≫ simplicialOvercategoryRestrict k (p := q ≫ F) rfl =
      simplicialOvercategoryRestrict k (p := q) rfl ≫
        simplicialOvercategoryChange (k ≫ q) (𝟙 A) F (by rw [Category.id_comp, Category.assoc]) := by
  let U := simplicialOvercategory q
  apply (simplicialOvercategoryHomEquiv (k ≫ q ≫ F) U).injective
  apply Subtype.ext
  have h₁ := simplicialOvercategoryHomEquiv_postcomp q F (𝟙 U)
  have h₂ := simplicialOvercategoryHomEquiv_restrict k (p := q) rfl (𝟙 U)
  rw [Category.id_comp] at h₁ h₂
  rw [simplicialOvercategoryHomEquiv_restrict, simplicialOvercategoryHomEquiv_change,
    h₁, h₂, ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc]

private theorem overcategoryChange_id {A C D : SSet.{u}} (a : A ⟶ C) (F : C ⟶ D)
    {z : A ⟶ D} (hz : a ≫ F = z) :
    simplicialOvercategoryChange a (𝟙 A) F ((Category.id_comp _).trans hz) =
      simplicialOvercategoryPostcomp a F ≫ eqToHom (congrArg simplicialOvercategory hz) := by
  subst z
  simp [simplicialOvercategoryPostcomp]

private theorem overcategoryPostcomp_restrict_assoc {A B C D : SSet.{u}} (k : A ⟶ B)
    (q : B ⟶ C) (F : C ⟶ D) :
    simplicialOvercategoryChange (k ≫ q) (𝟙 A) F
      (show 𝟙 A ≫ (k ≫ q) ≫ F = k ≫ (q ≫ F) by rw [Category.id_comp, Category.assoc]) =
      simplicialOvercategoryPostcomp (k ≫ q) F ≫
        eqToHom (congrArg simplicialOvercategory (Category.assoc k q F)) :=
  overcategoryChange_id (k ≫ q) F (Category.assoc k q F)

private theorem categoricalEquivalences_overcategoryRestrict_shapeIso {A B C : SSet.{u}}
    (e : A ≅ B) (q : B ⟶ C) :
    categoricalEquivalences (simplicialOvercategoryRestrict e.hom (p := q) rfl) := by
  have : IsIso (leftJoinExtensionsRestrict e.hom q) := isIso_leftJoinExtensionsRestrict _ _
  exact (categoricalEquivalences.arrow_mk_iso_iff
    (Arrow.isoMk (simplicialOvercategoryIsoShared q)
      (simplicialOvercategoryIsoShared (e.hom ≫ q))
      (simplicialOvercategoryRestrict_isoShared e.hom q).symm)).2
    (categoricalEquivalences.of_isIso (leftJoinExtensionsRestrict e.hom q))

private theorem categoricalEquivalences_overcategoryPostcomp_of_shapeIso {A B C D : SSet.{u}}
    (e : A ≅ B) (q : B ⟶ C) (F : C ⟶ D)
    (h : categoricalEquivalences (simplicialOvercategoryPostcomp (e.hom ≫ q) F)) :
    categoricalEquivalences (simplicialOvercategoryPostcomp q F) := by
  apply categoricalEquivalences.of_postcomp _ (simplicialOvercategoryRestrict e.hom (p := q ≫ F) rfl)
    (categoricalEquivalences_overcategoryRestrict_shapeIso e _)
  rw [overcategoryPostcomp_restrict, overcategoryPostcomp_restrict_assoc]
  exact categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_overcategoryRestrict_shapeIso e _)
    (categoricalEquivalences.comp_mem _ _ h (categoricalEquivalences.of_isIso _))

/-- For a right fibration, the comparison preserves and detects left limit cones over a
right cone. This is the shape that occurs in the two-face Čech squares. -/
theorem IsRightFibration.isLimitDiagram_iff_comp_rightCone
    {C D K : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {F : C ⟶ D} (hF : IsRightFibration F)
    (q : simplicialJoin (Δ[0] : SSet.{u}) (simplicialJoin K (Δ[0] : SSet.{u})) ⟶ C) :
    IsLimitDiagram q ↔ IsLimitDiagram (q ≫ F) := by
  let P := (Δ[0] : SSet.{u})
  let k := simplicialJoinInr P (simplicialJoin K P)
  have hcomp : categoricalEquivalences (simplicialOvercategoryPostcomp q F) :=
    categoricalEquivalences_overcategoryPostcomp_of_shapeIso
      (simplicialJoinAssociator P K P) q F
      (categoricalEquivalence_of_rlp_monomorphisms
        ((trivialKanFibrations_eq_rlp_monomorphisms ▸
          hF.trivialKanFibrations_simplicialOvercategoryPostcomp_rightCone _)))
  have hbase : categoricalEquivalences
      (simplicialOvercategoryChange (k ≫ q) (𝟙 _) F
        (show 𝟙 _ ≫ (k ≫ q) ≫ F = k ≫ (q ≫ F) by rw [Category.id_comp, Category.assoc])) := by
    rw [overcategoryPostcomp_restrict_assoc]
    exact categoricalEquivalences.comp_mem _ _
      (categoricalEquivalence_of_rlp_monomorphisms
        ((trivialKanFibrations_eq_rlp_monomorphisms ▸
          hF.trivialKanFibrations_simplicialOvercategoryPostcomp_rightCone _)))
      (categoricalEquivalences.of_isIso _)
  rw [← SimplicialObjectRestriction.categoricalEquivalences_overcategoryRestrict_iff_isLimitDiagram q,
    ← SimplicialObjectRestriction.categoricalEquivalences_overcategoryRestrict_iff_isLimitDiagram (q ≫ F)]
  change categoricalEquivalences (simplicialOvercategoryRestrict k (p := q) rfl) ↔
    categoricalEquivalences (simplicialOvercategoryRestrict k (p := q ≫ F) rfl)
  constructor
  · intro h
    apply categoricalEquivalences.of_precomp (simplicialOvercategoryPostcomp q F) _ hcomp
    rw [overcategoryPostcomp_restrict]
    exact categoricalEquivalences.comp_mem _ _ h hbase
  · intro h
    apply categoricalEquivalences.of_postcomp _ _ hbase
    rw [← overcategoryPostcomp_restrict]
    exact categoricalEquivalences.comp_mem _ _ hcomp h

/-- The same map with its codomain written using the image vertex. -/
def pointSliceMap {C D : SSet.{u}} (F : C ⟶ D) (z : C _⦋0⦌) :
    simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C) ⟶
      simplicialOvercategory (SSet.const (F.app (op ⦋0⦌) z) : (Δ[0] : SSet.{u}) ⟶ D) :=
  simplicialOvercategoryChange (SSet.const z) (𝟙 (Δ[0] : SSet.{u})) F
    (by rw [Category.id_comp, SSet.const_comp])

private theorem pointSliceMap_eq {C D : SSet.{u}} (F : C ⟶ D) (z : C _⦋0⦌) :
    pointSliceMap F z =
      simplicialOvercategoryPostcomp (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C) F ≫
        eqToHom (congrArg simplicialOvercategory (SSet.const_comp z F)) :=
  overcategoryChange_id (SSet.const z) F (SSet.const_comp z F)

theorem IsRightFibration.trivialKanFibrations_pointSliceMap
    {C D : SSet.{u}} {F : C ⟶ D} (hF : IsRightFibration F) (z : C _⦋0⦌) :
    trivialKanFibrations (pointSliceMap F z) := by
  rw [pointSliceMap_eq]
  exact trivialKanFibrations.comp_mem _ _
    (hF.trivialKanFibrations_simplicialOvercategoryPostcomp_point (SSet.const z))
    (trivialKanFibrations.of_isIso _)

/-- The point-slice comparison sends the vertex for the given edge to the vertex for its image. -/
theorem pointSliceMap_overcategoryVertex {C D : SSet.{u}} (F : C ⟶ D) {x z : C _⦋0⦌}
    (f : SSet.Edge x z) :
    (pointSliceMap F z).app (op ⦋0⦌) (overcategoryVertex f) = overcategoryVertex (f.map F) := by
  apply (simplicialOvercategoryVertexEquiv _).injective
  apply Subtype.ext
  rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp, pointSliceMap,
    simplicialOvercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp,
    ← simplicialOvercategoryVertexEquiv_apply_val, simplicialOvercategoryVertexEquiv_overcategoryVertex,
    simplicialOvercategoryVertexEquiv_overcategoryVertex]
  let i := (simplicialJoinStdIso.{u} 0 0).hom
  change (i ≫ SSet.yonedaEquiv.symm f.edge) ≫ F =
    i ≫ SSet.yonedaEquiv.symm ((F.app (op ⦋1⦌)) f.edge)
  rw [Category.assoc, SSet.yonedaEquiv_symm_comp]

private theorem truncationUnit_map {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {F : C ⟶ D} (hF : categoricalEquivalences F) (k : ℤ)
    {x y : C _⦋0⦌} (e : Edge x y)
    (he : IsLocalizationMorphism (truncatedObjectProperty k C) (SSet.yonedaEquiv.symm e.edge)) :
    IsLocalizationMorphism (truncatedObjectProperty k D) (SSet.yonedaEquiv.symm (e.map F).edge) := by
  have hEq := (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences F).2 hF
  let : (mapHomotopyCategory F).IsEquivalence := hEq.isEquivalence_mapHomotopyCategory
  have hFF : SimplicialMap.IsFullyFaithful F := ((SimplicialMap.isGeometricEquivalence_iff F).1 hEq).1
  rw [isLocalizationMorphism_iff_isIso_precompose_edge] at he ⊢
  refine ⟨(isTruncatedObject_iff_of_categoricalEquivalence hF y).2 he.1, fun t ht ↦ ?_⟩
  obtain ⟨z, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (F := mapHomotopyCategory F)
    (HomotopyCategory.mk t)
  induction z using SSet.HomotopyCategory.rec with
  | mk z =>
    change HomotopyCategory.mk (F.app (op ⦋0⦌) z) ≅ HomotopyCategory.mk t at i
    have hz := (isTruncatedObject_iff_of_categoricalEquivalence hF z).1
      ((isTruncatedObject_iff_of_iso i k).2 ht)
    have heIso : IsIso (eHomWhiskerRight SimplicialGeometricHomotopyCategory (eEdge e)
        (eVertex C z)) := he.2 z hz
    have hxIso : IsIso (homotopyHomMap F (x := x) (y := z) rfl rfl) :=
      isIso_hMap_of_fullyFaithful F hFF x z
    have : IsIso (homotopyHomMap F (x := y) (y := z) rfl rfl) :=
      isIso_hMap_of_fullyFaithful F hFF y z
    have hh := preHom_map F e z
    have : IsIso (eHomWhiskerRight SimplicialGeometricHomotopyCategory
        (eEdge (e.map F)) (eVertex D (F.app (op ⦋0⦌) z))) := by
      apply (isIso_comp_left_iff (homotopyHomMap F (x := y) (y := z) rfl rfl) _).1
      rw [← hh]
      change IsIso (eHomWhiskerRight SimplicialGeometricHomotopyCategory (eEdge e)
        (eVertex C z) ≫ homotopyHomMap F (x := x) (y := z) rfl rfl)
      exact IsIso.comp_isIso' heIso hxIso
    exact isIso_preHom_of_targetIso _ (enrichedVertexIso i)

/-- The edge from the cotensor apex to the last vertex of the sphere. -/
def sphereEvaluationEdge (n : ℕ) :
    (Δ[1] : SSet.{u}) ⟶
      simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) :=
  (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const (boundaryLastVertex n))

/-- The homotopy group in Definition 6.5.1.1 is trivial at the chosen degree.
The sphere cotensor is a limit of the constant sphere diagram. Evaluating it at the
last vertex gives the object whose 0-truncation is final in the original slice. -/
def HasTrivialHomotopyGroup {C : SSet.{u}} (x : C _⦋0⦌) (n : ℕ) : Prop :=
  ∃ q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶ C,
    simplicialJoinInr _ _ ≫ q = SSet.const x ∧ IsLimitDiagram q ∧
      ∃ (a : C _⦋0⦌) (ev : Edge a x),
        SSet.yonedaEquiv.symm ev.edge = sphereEvaluationEdge n ≫ q ∧
          ∃ t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌,
            IsTruncatedObject (-2) t ∧
              ∃ unit : Edge (overcategoryVertex ev) t,
                IsLocalizationMorphism (truncatedObjectProperty 0 _)
                  (SSet.yonedaEquiv.symm unit.edge)

/-- Triviality of a homotopy group is preserved by categorical equivalences of quasicategories. -/
theorem HasTrivialHomotopyGroup.map {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {F : C ⟶ D} (hF : categoricalEquivalences F)
    {x : C _⦋0⦌} {n : ℕ} (h : HasTrivialHomotopyGroup x n) :
    HasTrivialHomotopyGroup (F.app (op ⦋0⦌) x) n := by
  obtain ⟨q, hconst, hq, a, ev, hev, t, ht, unit, hu⟩ := h
  refine ⟨q ≫ F, by rw [← Category.assoc, hconst, SSet.const_comp],
    (isLimitDiagram_comp_iff_of_categoricalEquivalences hF q).2 hq, _, ev.map F, ?_, ?_⟩
  · rw [← Category.assoc, ← hev, SSet.yonedaEquiv_symm_comp]
    rfl
  let Q := pointSliceMap F x
  have hQ : categoricalEquivalences Q := by
    have hs := categoricalEquivalences_simplicialOvercategoryPostcomp
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) F hF
    change categoricalEquivalences (pointSliceMap F x)
    rw [pointSliceMap_eq]
    exact categoricalEquivalences.comp_mem _ _ hs (categoricalEquivalences.of_isIso _)
  let := quasicategory_simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
  let := quasicategory_simplicialOvercategory
    (SSet.const (F.app (op ⦋0⦌) x) : (Δ[0] : SSet.{u}) ⟶ D)
  refine ⟨Q.app (op ⦋0⦌) t, (isTruncatedObject_iff_of_categoricalEquivalence hQ t).2 ht, ?_⟩
  have hv : Q.app (op ⦋0⦌) (overcategoryVertex ev) = overcategoryVertex (ev.map F) :=
    pointSliceMap_overcategoryVertex F ev
  have hm : ∃ u : Edge (Q.app (op ⦋0⦌) (overcategoryVertex ev)) (Q.app (op ⦋0⦌) t),
      IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm u.edge) :=
    ⟨unit.map Q, truncationUnit_map hQ 0 unit hu⟩
  exact hv ▸ hm

/-- A trivial Kan fibration of quasicategories preserves and detects triviality of the homotopy
groups of an object. -/
theorem hasTrivialHomotopyGroup_iff_of_trivialKanFibration
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {F : C ⟶ D}
    (hF : trivialKanFibrations F) (x : C _⦋0⦌) (n : ℕ) :
    HasTrivialHomotopyGroup x n ↔ HasTrivialHomotopyGroup (F.app (op ⦋0⦌) x) n := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hF
  have heF := categoricalEquivalence_of_rlp_monomorphisms hF
  refine ⟨fun h ↦ h.map heF, fun h ↦ ?_⟩
  let v := (SSet.const (F.app (op ⦋0⦌) x) : (Δ[0] : SSet.{u}) ⟶ D)
  let u := (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
  let sq : CommSq u v F (𝟙 D) := ⟨by rw [Category.comp_id]; exact SSet.const_comp x F⟩
  let : Mono v := stdSimplex.isTerminalObj₀.mono_from v
  let : sq.HasLift := (hF v (monomorphisms.infer_property v)).sq_hasLift sq
  have heS : categoricalEquivalences sq.lift := by
    apply categoricalEquivalences.of_postcomp _ F heF
    rw [sq.fac_right]
    exact categoricalEquivalences.of_isIso _
  have hs : sq.lift.app (op ⦋0⦌) (F.app (op ⦋0⦌) x) = x := by
    have hx := congrArg SSet.yonedaEquiv sq.fac_left
    simpa only [v, u, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using hx
  exact hs ▸ h.map heS

open SimplicialObjectRestriction in
private theorem IsRightFibration.isLimitDiagram_iff_comp_faceCospan
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {F : C ⟶ D} (hF : IsRightFibration F)
    (q : simplicialJoin (Δ[0] : SSet.{u}) (nerve FaceCospan.{u}) ⟶ C) :
    IsLimitDiagram q ↔ IsLimitDiagram (q ≫ F) := by
  let e := suffixPointJoinBoundaryIso.{u} 0 ≪≫ nerveFaceCospanIsoHorn.symm
  calc
    IsLimitDiagram q ↔
        IsLimitDiagram (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ e.hom) ≫ q) :=
      isLimitDiagram_iff_of_iso e q
    _ ↔ IsLimitDiagram
        ((simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ e.hom) ≫ q) ≫ F) :=
      hF.isLimitDiagram_iff_comp_rightCone _
    _ ↔ IsLimitDiagram (q ≫ F) := by
      rw [Category.assoc]
      exact (isLimitDiagram_iff_of_iso e (q ≫ F)).symm

open SimplicialObjectRestriction in
private theorem IsRightFibration.isCechNerve_iff_comp
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {F : C ⟶ D} (hF : IsRightFibration F)
    (V : AugmentedSimplicialObjectIn C) : IsCechNerve V ↔ IsCechNerve (V ≫ F) := by
  have hforget : (AugmentedSimplicialObjectIn.forget (V ≫ F)) = V.forget ≫ F := by
    rw [AugmentedSimplicialObjectIn.forget_eq, AugmentedSimplicialObjectIn.forget_eq, Category.assoc]
  rw [isCechNerve_iff, isCechNerve_iff, hforget, augmentationPullbackSquare_comp]
  simp only [IsGroupoidObject, faceSquareDiagram_comp, ← hF.isLimitDiagram_iff_comp_faceCospan]

private theorem rightAnodyneExtensions_augmentationEdgeMap :
    rightAnodyneExtensions augmentationEdgeMap.{u} := by
  rw [← CechTruncation.joinEdge_degreeVertex_zero_augmentation]
  let v := (SSet.const (CechTruncation.degreeVertex.{u} 0) : (Δ[0] : SSet.{u}) ⟶ _)
  let : Mono v := stdSimplex.isTerminalObj₀.mono_from _
  exact rightFibrations.llp.comp_mem _ _ (llp_of_isIso _ _)
    (rightFibrations.llp.comp_mem _ _
      (rightAnodyneExtensions_simplicialJoin_map_point v) (llp_of_isIso _ _))

/-- Effective epimorphisms in a point slice are detected by the actual projection,
given existence of geometric realizations in the base. -/
theorem isEffectiveEpimorphism_iff_map_sliceProjection
    {C : SSet.{u}} [C.Quasicategory] (z : (Δ[0] : SSet.{u}) ⟶ C)
    (hColim : ∀ p : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit p c)
    {a b : (simplicialOvercategory z) _⦋0⦌} (f : SSet.Edge a b) :
    IsEffectiveEpimorphism f ↔ IsEffectiveEpimorphism (f.map (simplicialOvercategoryProjection z)) := by
  let := quasicategory_simplicialOvercategory z
  let F := simplicialOvercategoryProjection z
  have hF := isRightFibration_simplicialOvercategoryProjection z
  have hres (V : AugmentedSimplicialObjectIn (simplicialOvercategory z)) :
      IsSimplicialResolution V ↔ IsSimplicialResolution (V ≫ F) := by
    unfold IsSimplicialResolution
    rw [augmentedSimplicialObjectConeEquiv_apply, augmentedSimplicialObjectConeEquiv_apply,
      ← Category.assoc]
    exact isColimitDiagram_iff_isColimitDiagram_comp_projection z _ (hColim _)
  constructor
  · rintro ⟨V, hcech, hV⟩
    refine ⟨V ≫ F, ⟨(hF.isCechNerve_iff_comp V).1 hcech.1, ?_⟩, (hres V).1 hV⟩
    change F.app (op ⦋1⦌) (V.app (op ⦋1⦌) augmentationEdge) = F.app (op ⦋1⦌) f.edge
    rw [hcech.2]
  · rintro ⟨W, hcech, hW⟩
    let fMap := SSet.yonedaEquiv.symm f.edge
    have hw : fMap ≫ F = augmentationEdgeMap ≫ W := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, augmentationEdgeMap_comp, hcech.2,
        Equiv.apply_symm_apply]
      rfl
    let sq : CommSq fMap augmentationEdgeMap F W := ⟨hw⟩
    let : sq.HasLift :=
      (rightAnodyneExtensions_augmentationEdgeMap F ((isRightFibration_iff_rightFibrations F).1 hF)).sq_hasLift sq
    let V := sq.lift
    refine ⟨V, ⟨(hF.isCechNerve_iff_comp V).2 (sq.fac_right.symm ▸ hcech.1), ?_⟩,
      (hres V).2 (sq.fac_right.symm ▸ hW)⟩
    apply SSet.yonedaEquiv.symm.injective
    change SSet.yonedaEquiv.symm (V.app (op ⦋1⦌) augmentationEdge) = fMap
    rw [← augmentationEdgeMap_comp]
    exact sq.fac_left

/-- HTT Definition 6.5.1.10, with the sphere-limit computation of Definition 6.5.1.1.
The outer bottom represents degree −1, and the inner top represents ∞. -/
def IsNConnective {C : SSet.{u}} {a b : C _⦋0⦌}
    (n : WithBot (WithTop ℕ)) (f : Edge a b) : Prop :=
  match n with
  | none => True
  | some n =>
      IsEffectiveEpimorphism f ∧
        ∀ k : ℕ, (k : WithTop ℕ) < n → HasTrivialHomotopyGroup (overcategoryVertex f) k

/-- Degree zero in Definition 6.5.1.10 is the Čech effective epimorphism condition. -/
@[simp] theorem isNConnective_zero_iff {C : SSet.{u}} {a b : C _⦋0⦌} (f : Edge a b) :
    IsNConnective (0 : WithBot (WithTop ℕ)) f ↔ IsEffectiveEpimorphism f := by
  change (IsEffectiveEpimorphism f ∧
    ∀ k : ℕ, (k : WithTop ℕ) < 0 → HasTrivialHomotopyGroup (overcategoryVertex f) k) ↔ _
  simp

/-- HTT Proposition 6.5.1.19. The same triangle, before and after projecting from the
slice over its last vertex, has the same connectivity in every degree. The base only
needs the existence of geometric realizations, which is used for the Čech-colimit test. -/
theorem isNConnective_iff_map_sliceProjection
    {C : SSet.{u}} [C.Quasicategory] (z : (Δ[0] : SSet.{u}) ⟶ C)
    (hColim : ∀ p : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit p c)
    {a b : (simplicialOvercategory z) _⦋0⦌} (f : Edge a b) (n : WithBot (WithTop ℕ)) :
    IsNConnective n f ↔ IsNConnective n (f.map (simplicialOvercategoryProjection z)) := by
  let F := simplicialOvercategoryProjection z
  let hF := isRightFibration_simplicialOvercategoryProjection z
  let := quasicategory_simplicialOvercategory z
  cases n with
  | bot => rfl
  | coe n =>
    unfold IsNConnective
    refine and_congr (isEffectiveEpimorphism_iff_map_sliceProjection z hColim f) ?_
    refine forall_congr' fun k ↦ forall_congr' fun _ ↦ ?_
    let := quasicategory_simplicialOvercategory
      (SSet.const b : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory z)
    let := quasicategory_simplicialOvercategory
      (SSet.const (F.app (op ⦋0⦌) b) : (Δ[0] : SSet.{u}) ⟶ C)
    have h :=
      hasTrivialHomotopyGroup_iff_of_trivialKanFibration
        (hF.trivialKanFibrations_pointSliceMap b) (overcategoryVertex f) k
    rw [pointSliceMap_overcategoryVertex] at h
    exact h

end

end HigherToposTheory
