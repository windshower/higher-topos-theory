module

import HigherToposTheory.Chapter1.StrictCoherentDiagrams
import HigherToposTheory.Chapter1.HomotopyGroupBasepointPaths
import all HigherToposTheory.Chapter1.CompactlyGeneratedProducts
import all HigherToposTheory.Chapter1.DiscreteTopologicalCategory
import all HigherToposTheory.Chapter1.TopologicalCategories
import LeanFormalizations.Quasicategories.WalkingIdempotent
import LeanFormalizations.Quasicategories.CategoricalInverses
import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCategories
import Mathlib.Topology.Clopen
import Mathlib.Topology.Piecewise

/-!
An example for HTT Remark 1.2.6.1 on the actual CGWH enrichments. The continuous
monoid map collapses the positive ray of `{0} ∪ [1,∞)` to the absorbing
idempotent. Its homotopy inverse on the hom space chooses 1 on that ray. A
strict lift would have to choose an idempotent of the additive monoid there.
-/

open CategoryTheory EnrichedCategory
open HigherToposTheory HigherToposTheory.TopologicalCategory
open LeanFormalizations.Quasicategories
open scoped MonoidalCategory Topology

namespace HigherToposTheory.StrictCoherentDiagramsExample

noncomputable section

private abbrev M := { x : ℝ // x = 0 ∨ 1 ≤ x }
private abbrev E := WalkingIdempotent.{0}
private abbrev End := ULift.{0} WalkingIdempotentEnd
private abbrev V := CompactlyGeneratedWeakHausdorff.{0}

private def zeroM : M := ⟨0, Or.inl rfl⟩
private def oneM : M := ⟨1, Or.inr le_rfl⟩

private theorem nonnegM (x : M) : 0 ≤ (x : ℝ) :=
  x.property.elim (fun h ↦ h.symm.le) (fun h ↦ zero_le_one.trans h)

private def addM (x y : M) : M :=
  ⟨(x : ℝ) + y, x.property.elim
    (fun h ↦ by simpa only [h, zero_add] using y.property)
    (fun h ↦ Or.inr (by linarith [nonnegM y]))⟩

private theorem zeroClopen : IsClopen { x : M | (x : ℝ) = 0 } := by
  refine ⟨isClosed_eq continuous_subtype_val continuous_const, ?_⟩
  have h : { x : M | (x : ℝ) = 0 } = Subtype.val ⁻¹' Set.Iio (1 : ℝ) := by
    ext x
    change (x : ℝ) = 0 ↔ (x : ℝ) < 1
    exact ⟨fun hx ↦ by rw [hx]; norm_num, fun hx ↦ x.property.resolve_right hx.not_ge⟩
  rw [h]
  exact isOpen_Iio.preimage continuous_subtype_val

private def homSpaceM : V :=
  ⟨CompactlyGenerated.of M, isWeakHausdorff_of_t2 M⟩

set_option maxHeartbeats 400000 in
/-- The one-object topological category with the actual additive submonoid of the reals. -/
private def rayCategory : TopologicalCategory.{0, 0} where
  Obj := PUnit
  enrichment :=
    { Hom := fun _ _ ↦ homSpaceM
      id := fun _ ↦ cgHom (ContinuousMap.const _ zeroM)
      comp := fun _ _ _ ↦ cgHom ⟨fun p ↦ addM p.1 p.2,
        continuous_le_dom (compactGeneration_refines _)
          (((continuous_subtype_val.comp continuous_fst).add
            (continuous_subtype_val.comp continuous_snd)).subtype_mk _)⟩
      id_comp := by
        intro x y
        apply ObjectProperty.hom_ext
        apply ConcreteCategory.hom_ext
        intro a
        apply Subtype.ext
        change M at a
        exact zero_add (a : ℝ)
      comp_id := by
        intro x y
        apply ObjectProperty.hom_ext
        apply ConcreteCategory.hom_ext
        intro a
        apply Subtype.ext
        change M at a
        exact add_zero (a : ℝ)
      assoc := by
        intro w x y z
        apply ObjectProperty.hom_ext
        apply ConcreteCategory.hom_ext
        intro a
        apply Subtype.ext
        change M × (M × M) at a
        exact add_assoc (a.1 : ℝ) a.2.1 a.2.2 }

private abbrev target := discreteTopologicalCategory E

private def projectValue (x : M) : End :=
  if (x : ℝ) = 0 then ⟨.identity⟩ else ⟨.idempotent⟩

private def project : C(M, TopCat.discrete.obj End) where
  toFun := projectValue
  continuous_toFun :=
    continuous_const.if (fun x hx ↦ by rw [zeroClopen.frontier_eq] at hx; exact hx.elim)
      continuous_const

private theorem projectValue_add (x y : M) :
    projectValue (addM x y) = projectValue y * projectValue x := by
  have h : ((addM x y : M) : ℝ) = 0 ↔ (x : ℝ) = 0 ∧ (y : ℝ) = 0 := by
    change (x : ℝ) + y = 0 ↔ _
    constructor
    · intro h
      exact ⟨by linarith [nonnegM x, nonnegM y], by linarith [nonnegM x, nonnegM y]⟩
    · rintro ⟨hx, hy⟩
      simp [hx, hy]
  unfold projectValue
  rw [if_congr h rfl rfl]
  by_cases hx : (x : ℝ) = 0 <;> by_cases hy : (y : ℝ) = 0 <;> simp [hx, hy] <;> rfl

/-- The projection to the discrete walking idempotent. -/
private def collapseRay : rayCategory ⟶ target where
  obj _ := SingleObj.star End
  map _ _ := cgHom project
  map_id _ := by
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro x
    change projectValue zeroM = (1 : End)
    norm_num [projectValue, zeroM]
    rfl
  map_comp _ _ _ := by
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro p
    change M × M at p
    change projectValue (addM p.1 p.2) = projectValue p.2 * projectValue p.1
    exact projectValue_add p.1 p.2

private def choosePoint : C(TopCat.discrete.obj End, M) where
  toFun e := match e.down with
    | .identity => zeroM
    | .idempotent => oneM
  continuous_toFun := continuous_of_discreteTopology

private def rayHomotopyValue (t : unitInterval) (x : M) : ℝ :=
  if (x : ℝ) = 0 then 0 else 1 + (t : ℝ) * ((x : ℝ) - 1)

private def rayHomotopy : (choosePoint.comp project).Homotopy (ContinuousMap.id M) where
  toFun p := ⟨rayHomotopyValue p.1 p.2, by
    unfold rayHomotopyValue
    split_ifs with h
    · exact Or.inl rfl
    · have hx := p.2.property.resolve_left h
      exact Or.inr (by linarith [mul_nonneg p.1.property.1 (sub_nonneg.mpr hx)])⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_const.if
    · intro p hp
      change p ∈ frontier (Prod.snd ⁻¹' { x : M | (x : ℝ) = 0 }) at hp
      rw [(zeroClopen.preimage (f := Prod.snd) continuous_snd).frontier_eq] at hp
      exact hp.elim
    · exact continuous_const.add
        ((continuous_subtype_val.comp continuous_fst).mul
          ((continuous_subtype_val.comp continuous_snd).sub continuous_const))
  map_zero_left x := by
    apply Subtype.ext
    change rayHomotopyValue 0 x =
      ((match (projectValue x).down with
        | .identity => zeroM
        | .idempotent => oneM) : M).val
    by_cases h : (x : ℝ) = 0 <;> simp [rayHomotopyValue, projectValue, zeroM, oneM, h]
  map_one_left x := by
    apply Subtype.ext
    by_cases h : (x : ℝ) = 0 <;> simp [rayHomotopyValue, h]

private theorem collapseRay_isGeometricEquivalence : IsGeometricEquivalence collapseRay := by
  apply (isGeometricEquivalence_iff_weakHomotopyEquivalence collapseRay).2
  constructor
  · intro x y
    change IsWeakHomotopyEquivalence project
    apply isWeakHomotopyEquivalence_of_homotopyInverse project choosePoint rayHomotopy
    have h : project.comp choosePoint = ContinuousMap.id (TopCat.discrete.obj End) := by
      ext ⟨e⟩
      cases e
      · change projectValue zeroM = _
        norm_num [projectValue, zeroM]
        rfl
      · change projectValue oneM = _
        norm_num [projectValue, oneM]
        rfl
    rw [h]
    exact ContinuousMap.Homotopy.refl _
  · intro d
    change E at d
    exact ⟨PUnit.unit, ⟨eqToIso (congrArg toHo (Subsingleton.elim _ d))⟩⟩

private abbrev Point := Discrete PUnit
private abbrev pointCategory := discreteTopologicalCategory Point
private def point : Point := ⟨PUnit.unit⟩

private def forgetToPoint : target ⟶ pointCategory where
  obj _ := point
  map _ _ := cgHom (ContinuousMap.const _ (𝟙 point))
  map_id _ := by
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  map_comp _ _ _ := by
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro x
    exact (Category.id_comp (𝟙 point)).symm

private def insertPoint : pointCategory ⟶ target where
  obj _ := SingleObj.star End
  map _ _ := cgHom (ContinuousMap.const _ (1 : End))
  map_id _ := by
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  map_comp _ _ _ := by
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro x
    exact (one_mul (1 : End)).symm

private theorem strict_projects_to_point (F : target ⟶ rayCategory) :
    F ≫ collapseRay = forgetToPoint ≫ insertPoint := by
  refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
  intro x y
  let s : target := SingleObj.star End
  change (F.map x y ≫ collapseRay.map (F.obj x) (F.obj y)) ≫
      𝟙 (s ⟶[V] s) =
    forgetToPoint.map x y ≫ insertPoint.map point point
  change E at x y
  have hx : x = SingleObj.star End := Subsingleton.elim _ _
  have hy : y = SingleObj.star End := Subsingleton.elim _ _
  subst x
  subst y
  apply ObjectProperty.hom_ext
  apply ConcreteCategory.hom_ext
  intro f
  change End at f
  let star : target := SingleObj.star End
  let mapF : End → M := cgContinuousMap (F.map star star)
  have hm (e : End) (he : e * e = e) : (mapF e : ℝ) = 0 := by
    have heval := congrArg
      (fun k ↦ (cgContinuousMap k (e, e) : M).val) (F.map_comp star star star)
    change (mapF (e * e) : ℝ) = (mapF e : ℝ) + (mapF e : ℝ) at heval
    rw [he] at heval
    linarith
  have hidem : f * f = f := by
    obtain ⟨e⟩ := f
    cases e <;> rfl
  change projectValue (mapF f) = 1
  simp [projectValue, hm f hidem]
  rfl

/-- A map of the walking-idempotent nerve factoring through a point cannot be equivalent to
its identity. Passing to homotopy categories, it identifies the two endomorphisms. -/
private theorem factoring_through_point_not_equivalent
    (f : Idem.{0} ⟶ nerve Point) (g : nerve Point ⟶ Idem.{0}) :
    ¬ AreHomotopic (f ≫ g) (𝟙 _) := by
  intro h
  have hh := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h
  have he : SSet.categoricalEquivalences (f ≫ g) :=
    (SSet.categoricalEquivalences_iff_exists_inverse _).2
      ⟨𝟙 _, by simpa only [Category.comp_id] using hh,
        by simpa only [Category.id_comp] using hh⟩
  let : (SSet.mapHomotopyCategory (f ≫ g)).IsEquivalence :=
    SSet.isEquivalence_hoFunctor_map_of_categoricalEquivalences he
  let ed := Cat.equivOfIso (nerveFunctorCompHoFunctorIso.app (Cat.of E))
  let ep := Cat.equivOfIso (nerveFunctorCompHoFunctorIso.app (Cat.of Point))
  let x := ed.inverse.obj (SingleObj.star End)
  let a : x ⟶ x := ed.inverse.map (1 : End)
  let b : x ⟶ x := ed.inverse.map (ULift.up WalkingIdempotentEnd.idempotent : End)
  have hab : (SSet.mapHomotopyCategory f).map a = (SSet.mapHomotopyCategory f).map b := by
    apply ep.functor.map_injective
    let y : Point := ep.functor.obj ((SSet.mapHomotopyCategory f).obj x)
    let : Subsingleton (y ⟶ y) := inferInstance
    exact @Subsingleton.elim (y ⟶ y) _ _ _
  have hh' : (SSet.mapHomotopyCategory (f ≫ g)).map a =
      (SSet.mapHomotopyCategory (f ≫ g)).map b := by
    have heq := congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp f g)
    change SSet.mapHomotopyCategory (f ≫ g) =
      SSet.mapHomotopyCategory f ⋙ SSet.mapHomotopyCategory g at heq
    rw [heq]
    exact congrArg ((SSet.mapHomotopyCategory g).map) hab
  have e := ed.inverse.map_injective ((SSet.mapHomotopyCategory (f ≫ g)).map_injective hh')
  exact (by decide : WalkingIdempotentEnd.identity ≠ .idempotent) (congrArg ULift.down e)

private def identityDiagram : Idem.{0} ⟶ topologicalNerve target :=
  coherentDiagramOfEnriched (𝟙 target)

private theorem identityDiagram_eq : identityDiagram = (discreteTopologicalNerveIso E).hom :=
  coherentDiagramOfEnriched_id

private theorem strict_lift_impossible (F : target ⟶ rayCategory) :
    ¬ AreHomotopic
      (coherentDiagramOfEnriched F ≫ topologicalNerveFunctor.map collapseRay)
      identityDiagram := by
  intro h
  rw [← coherentDiagramOfEnriched_comp, strict_projects_to_point F,
    coherentDiagramOfEnriched_comp, identityDiagram_eq] at h
  have hh := h.comp_right (discreteTopologicalNerveIso E).inv
  let j := discreteTopologicalNerveIso Point
  let f := coherentDiagramOfEnriched forgetToPoint ≫ j.inv
  let g := j.hom ≫ topologicalNerveMap insertPoint ≫ (discreteTopologicalNerveIso E).inv
  have hf : f ≫ g = (coherentDiagramOfEnriched forgetToPoint ≫
      topologicalNerveMap insertPoint) ≫ (discreteTopologicalNerveIso E).inv := by
    dsimp only [f, g]
    simp only [Category.assoc, j.inv_hom_id_assoc]
  apply factoring_through_point_not_equivalent f g
  rw [hf]
  change AreHomotopic ((coherentDiagramOfEnriched forgetToPoint ≫
    topologicalNerveMap insertPoint) ≫ (discreteTopologicalNerveIso E).inv) (𝟙 _)
  exact (discreteTopologicalNerveIso E).hom_inv_id ▸ hh

/-- The identity strict diagram lifts coherently along the genuine topological equivalence.
Every such lift is outside the strict image, even up to equivalence. -/
example :
    ∃ q : Idem.{0} ⟶ topologicalNerve rayCategory,
      AreHomotopic (q ≫ topologicalNerveFunctor.map collapseRay) identityDiagram ∧
      ∀ F : target ⟶ rayCategory, ¬ AreHomotopic (coherentDiagramOfEnriched F) q := by
  obtain ⟨q, hq⟩ := exists_coherentDiagramLift collapseRay
    collapseRay_isGeometricEquivalence identityDiagram
  refine ⟨q, hq, fun F h ↦ strict_lift_impossible F ?_⟩
  exact (h.comp_right (topologicalNerveFunctor.map collapseRay)).trans hq


end
end HigherToposTheory.StrictCoherentDiagramsExample
