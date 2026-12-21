module

public import HigherToposTheory.Chapter5.AdjointCompactObjects
public import HigherToposTheory.Chapter5.CompactLeftFibrationBaseChange
public import HigherToposTheory.Chapter5.PresheafAmbient
import all HigherToposTheory.Chapter5.CompactLeftFibrationBaseChange
import HigherToposTheory.Chapter5.CorepresentableDiagramComparison
import HigherToposTheory.Chapter5.IndAmbientCones
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer

/-!
# Compact left fibrations

[HTT Definition 5.3.4.5 and Notation 5.3.4.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=414),
Lemma 5.3.4.8 [(1)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=414) and
[(2)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=415)
and [Definition 5.1.6.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=348),
April 2017, printed pp. 330, 396 and 397.

The indexing shapes, the ambient quasicategory and the regular cardinal have
independent universes `w`, `u` and `v`. A left fibration over `C : SSet.{u}`
is classified by a map from the universe lift of `C` to `spaces.{u}`.
Compactness is tested on the lifts of the colimit cones of `C`. When every
`w`-small shape has a representative in universe `u`, this agrees with
κ-continuity of the classifying map itself, for one classifier or for all of
them. Both clauses of the lemma reduce to one geometric condition on the
restriction of the left fibration to a colimit cone.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### Compact objects -/

/-- An object is compact when it is `ℵ₀`-compact. The existence of small
filtered colimits is part of the condition. -/
def IsCompactObject {C : SSet.{u}} (x : C _⦋0⦌) : Prop :=
  IsKappaCompactObject.{u, 0, w} Cardinal.aleph0 x

private theorem isKappaFiltered_aleph0_iff {K : SSet.{u}} :
    HigherToposTheory.IsKappaFiltered K Cardinal.aleph0.{v} ↔
      HigherToposTheory.IsKappaFiltered K Cardinal.aleph0.{0} := by
  have h := isKappaFiltered_lift_iff.{u, 0, v} K Cardinal.aleph0
  rwa [Cardinal.lift_aleph0] at h

/-- The universe of the cardinal `ℵ₀` does not affect compactness. -/
theorem isCompactObject_iff_isKappaCompactObject {C : SSet.{u}} (x : C _⦋0⦌) :
    IsCompactObject.{u, w} x ↔ IsKappaCompactObject.{u, v, w} Cardinal.aleph0 x :=
  ⟨fun h ↦ ⟨⟨h.1.quasicategory, Cardinal.isRegular_aleph0,
      fun hK ↦ h.1.exists_colimit (isKappaFiltered_aleph0_iff.1 hK)⟩,
      fun hK ↦ h.2 (isKappaFiltered_aleph0_iff.1 hK)⟩,
    fun h ↦ ⟨⟨h.1.quasicategory, Cardinal.isRegular_aleph0,
      fun hK ↦ h.1.exists_colimit (isKappaFiltered_aleph0_iff.2 hK)⟩,
      fun hK ↦ h.2 (isKappaFiltered_aleph0_iff.2 hK)⟩⟩

/-- The full subcategory of `C` on its κ-compact objects. -/
def kappaCompactObjects (C : SSet.{u}) (κ : Cardinal.{v}) : C.Subcomplex :=
  fullSubcategory C fun X ↦ IsKappaCompactObject.{u, v, w} κ (SSet.HomotopyCategory.objEquiv X)

/-- The vertices of the full subcategory are the κ-compact objects. -/
@[simp]
theorem mem_kappaCompactObjects_obj_zero {C : SSet.{u}} {κ : Cardinal.{v}} (x : C _⦋0⦌) :
    x ∈ (kappaCompactObjects.{u, v, w} C κ).obj (op ⦋0⦌) ↔ IsKappaCompactObject.{u, v, w} κ x :=
  mem_fullSubcategory_obj_zero _ x

/-- A simplex lies in the full subcategory exactly when all its vertices are κ-compact. -/
theorem mem_kappaCompactObjects_obj {C : SSet.{u}} {κ : Cardinal.{v}} {d : SimplexCategoryᵒᵖ}
    (x : C.obj d) :
    x ∈ (kappaCompactObjects.{u, v, w} C κ).obj d ↔
      ∀ a : ⦋0⦌ ⟶ d.unop, IsKappaCompactObject.{u, v, w} κ (C.map a.op x) :=
  Iff.rfl

/-! ### Continuity of a map out of a universe lift -/

section UniverseLift

private abbrev L := SSet.uliftFunctor.{u + 1, u}

private theorem small_of_univLE [UnivLE.{w, u}] (K : SSet.{u + 1}) [FunctorToTypes.Small.{w} K] :
    FunctorToTypes.Small.{u} K :=
  fun d ↦ small_map (equivShrink.{w} (K.obj d))

private theorem isKappaFiltered_lift_iff_self {K : SSet.{u}} {κ : Cardinal.{v}} :
    HigherToposTheory.IsKappaFiltered (L.obj K) κ ↔ HigherToposTheory.IsKappaFiltered K κ := by
  rw [isKappaFiltered_iff_shared, isKappaFiltered_iff_shared]
  exact isKappaFiltered_ulift_iff K κ

/-- A small shape in the larger universe is the lift of a small shape in the smaller one. -/
private theorem exists_shapeDescent [UnivLE.{w, u}] (K : SSet.{u + 1})
    [FunctorToTypes.Small.{w} K] :
    ∃ (J : SSet.{u}) (_ : FunctorToTypes.Small.{w} J), Nonempty (L.obj J ≅ K) := by
  let : FunctorToTypes.Small.{u} K := small_of_univLE.{u, w} K
  let e : L.obj (FunctorToTypes.shrink.{u} K) ≅ K := IndAmbient.shrinkLiftIso.{u, u + 1} K
  exact ⟨_, fun d ↦ small_of_injective ((e.app d).toEquiv.injective.comp ULift.up_injective), ⟨e⟩⟩

private theorem isColimitDiagram_liftCone_comp_iff {C K : SSet.{u}} {D : SSet.{u + 1}}
    (c : simplicialRightCone K ⟶ C) (q : L.obj C ⟶ D) :
    IsColimitDiagram (IndAmbient.liftCone.{u, u + 1} c ≫ q) ↔
      IsColimitDiagram ((uliftJoinStdIso.{u, u + 1} K ⦋0⦌).inv ≫ L.map c ≫ q) :=
  (congrArg (IsColimitDiagram (K := L.obj K)) (Category.assoc _ _ _)).to_iff

/-- Testing a map out of a universe lift on a colimit cone of a small shape reduces to the
lift of a colimit cone in the original quasicategory. -/
private theorem exists_coneDescent [UnivLE.{w, u}] {C : SSet.{u}} [C.Quasicategory]
    {D : SSet.{u + 1}} [D.Quasicategory] (q : L.obj C ⟶ D) {K : SSet.{u + 1}}
    [FunctorToTypes.Small.{w} K] (c : simplicialRightCone K ⟶ L.obj C) (hc : IsColimitDiagram c) :
    ∃ (J : SSet.{u}) (_ : FunctorToTypes.Small.{w} J) (_ : L.obj J ≅ K)
      (d : simplicialRightCone J ⟶ C), IsColimitDiagram d ∧
        (IsColimitDiagram ((uliftJoinStdIso.{u, u + 1} J ⦋0⦌).inv ≫ L.map d ≫ q) →
          IsColimitDiagram (c ≫ q)) := by
  let : (L.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  obtain ⟨J, hJ, ⟨e⟩⟩ := exists_shapeDescent.{u, w} K
  let t := simplicialRightConeFunctor.map e.hom
  let d := IndAmbient.descendCone.{u, u + 1} (t ≫ c)
  have hd : IndAmbient.liftCone.{u, u + 1} d = t ≫ c :=
    IndAmbient.liftCone_descendCone.{u, u + 1} (t ≫ c)
  have he := isCofinal_of_isIso e.hom
  refine ⟨J, hJ, e, d, ?_, fun h ↦ (he.isColimitDiagram_reindex_iff (c ≫ q)).1 ?_⟩
  · apply (IndAmbient.isColimitDiagram_liftCone_iff.{u, u + 1} d).1
    rw [hd]
    exact (he.isColimitDiagram_reindex_iff c).2 hc
  · have h' := (isColimitDiagram_liftCone_comp_iff d q).2 h
    rw [hd] at h'
    exact (congrArg (IsColimitDiagram (K := L.obj J)) (Category.assoc t c q)).mp h'

end UniverseLift

/-- Small κ-filtered colimits exist in a quasicategory exactly when they exist in its
universe lift. -/
theorem hasSmallKappaFilteredColimits_ulift_iff [UnivLE.{w, u}] {C : SSet.{u}}
    {κ : Cardinal.{v}} :
    HasSmallKappaFilteredColimits.{u + 1, v, w} ((SSet.uliftFunctor.{u + 1, u}).obj C) κ ↔
      HasSmallKappaFilteredColimits.{u, v, w} C κ := by
  constructor
  · intro h
    refine ⟨(quasicategory_ulift_iff C).1 h.quasicategory, h.isRegular, fun {K} _ hK p ↦ ?_⟩
    let : FunctorToTypes.Small.{w} (L.obj K) := IndAmbient.small_lift.{u, u + 1} K
    obtain ⟨c, hc, hcol⟩ := h.exists_colimit (isKappaFiltered_lift_iff_self.2 hK) (L.map p)
    have hd : IndAmbient.liftCone.{u, u + 1} (IndAmbient.descendCone.{u, u + 1} c) = c :=
      IndAmbient.liftCone_descendCone _
    refine ⟨IndAmbient.descendCone.{u, u + 1} c, ?_,
      (IndAmbient.isColimitDiagram_liftCone_iff.{u, u + 1} _).1 (hd.symm ▸ hcol)⟩
    apply (fullyFaithfulSSetULift.{u, u + 1}).map_injective
    exact (IndAmbient.liftCone_diagram.{u, u + 1} _).symm.trans
      ((congrArg (simplicialRightConeDiagram.app (L.obj K) ≫ ·) hd).trans hc)
  · intro h
    let : C.Quasicategory := h.quasicategory
    let : (L.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
    refine ⟨inferInstance, h.isRegular, fun {K} _ hK p ↦ ?_⟩
    obtain ⟨J, _, ⟨e⟩⟩ := exists_shapeDescent.{u, w} K
    have hJ := isKappaFiltered_lift_iff_self.1 ((isKappaFiltered_iff_of_iso e κ).2 hK)
    obtain ⟨c, hc, hcol⟩ := h.exists_colimit hJ
      ((fullyFaithfulSSetULift.{u, u + 1}).preimage (e.hom ≫ p))
    have hc' : simplicialRightConeDiagram.app (L.obj J) ≫ IndAmbient.liftCone.{u, u + 1} c =
        e.hom ≫ p :=
      (IndAmbient.liftCone_diagram.{u, u + 1} c).trans
        ((congrArg L.map hc).trans (Functor.FullyFaithful.map_preimage _ _))
    refine ⟨simplicialRightConeFunctor.map e.inv ≫ IndAmbient.liftCone.{u, u + 1} c, ?_,
      ((isCofinal_of_isIso e.inv).isColimitDiagram_reindex_iff _).2
        ((IndAmbient.isColimitDiagram_liftCone_iff.{u, u + 1} c).2 hcol)⟩
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Functor.id_map,
      Category.assoc, hc', e.inv_hom_id_assoc]

/-- A map out of the universe lift of `C` is κ-continuous exactly when it carries the
lift of each small κ-filtered colimit cone of `C` to a colimit cone. -/
theorem isSmallKappaContinuous_ulift_iff [UnivLE.{w, u}] {C : SSet.{u}} {D : SSet.{u + 1}}
    [D.Quasicategory] {κ : Cardinal.{v}} (q : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ D) :
    IsSmallKappaContinuous.{u + 1, v, w} q κ ↔
      HasSmallKappaFilteredColimits.{u, v, w} C κ ∧
        ∀ {K : SSet.{u}} [FunctorToTypes.Small.{w} K]
          (_hK : HigherToposTheory.IsKappaFiltered K κ) (c : simplicialRightCone K ⟶ C),
          IsColimitDiagram c → IsColimitDiagram ((uliftJoinStdIso.{u, u + 1} K ⦋0⦌).inv ≫
            (SSet.uliftFunctor.{u + 1, u}).map c ≫ q) := by
  constructor
  · intro h
    refine ⟨hasSmallKappaFilteredColimits_ulift_iff.1 h.domain, fun {K} _ hK c hc ↦ ?_⟩
    let : FunctorToTypes.Small.{w} (L.obj K) := IndAmbient.small_lift.{u, u + 1} K
    exact (isColimitDiagram_liftCone_comp_iff c q).1
      (h.preserves_colimit (isKappaFiltered_lift_iff_self.2 hK) _
        ((IndAmbient.isColimitDiagram_liftCone_iff.{u, u + 1} c).2 hc))
  · rintro ⟨hC, h⟩
    refine ⟨hasSmallKappaFilteredColimits_ulift_iff.2 hC, inferInstance, fun {K} _ hK c hc ↦ ?_⟩
    let : C.Quasicategory := hC.quasicategory
    obtain ⟨J, _, e, d, hd, hdq⟩ := exists_coneDescent.{u, w} q c hc
    exact hdq (h (isKappaFiltered_lift_iff_self.1 ((isKappaFiltered_iff_of_iso e κ).2 hK)) d hd)

/-- The definition of a κ-compact object agrees with κ-continuity of the functor it
corepresents. -/
theorem isKappaCompactObject_iff_isSmallKappaContinuous [UnivLE.{w, u}] {C : SSet.{u}}
    {κ : Cardinal.{v}} (x : C _⦋0⦌) :
    IsKappaCompactObject.{u, v, w} κ x ↔
      IsSmallKappaContinuous.{u + 1, v, w} (printedCovariantYonedaRestriction x) κ :=
  (isSmallKappaContinuous_ulift_iff _).symm

/-! ### Compact left fibrations -/

/-- A left fibration over a quasicategory with small κ-filtered colimits is κ-compact when
its classifying functor preserves these colimits. The condition does not depend on the choice
of classifier, by `isKappaCompactLeftFibration_iff_of_classification`. The shapes `K` lie in the
universe of `C`, so if some `w`-small types have no representative there, only shapes of ambient
size are tested. -/
def IsKappaCompactLeftFibration {C : SSet.{u}} (κ : Cardinal.{v}) (P : Over C) : Prop :=
  HasSmallKappaFilteredColimits.{u, v, w} C κ ∧ leftFibrations P.hom ∧
    ∀ {K : SSet.{u}} [FunctorToTypes.Small.{w} K]
      (_hK : HigherToposTheory.IsKappaFiltered K κ) (c : simplicialRightCone K ⟶ C),
      IsColimitDiagram c → IsColimitDiagram (compactLeftFibrationTestCone P c)

/-- A κ-compact left fibration is tested on its restrictions to the original colimit cones. -/
theorem isKappaCompactLeftFibration_iff_geometric {C : SSet.{u}} {κ : Cardinal.{v}}
    {P : Over C} (hP : leftFibrations P.hom) :
    IsKappaCompactLeftFibration.{u, v, w} κ P ↔
      HasSmallKappaFilteredColimits.{u, v, w} C κ ∧
        ∀ {K : SSet.{u}} [FunctorToTypes.Small.{w} K]
          (_hK : HigherToposTheory.IsKappaFiltered K κ) (c : simplicialRightCone K ⟶ C),
          IsColimitDiagram c → simplicialGeometricWeakEquivalences
            (pullback.fst (pullback.snd P.hom c) (simplicialRightConeDiagram.app K)) :=
  ⟨fun h ↦ ⟨h.1, fun hK c hc ↦
      (compactTestCone_iff_geometric P hP c).1 (h.2.2 hK c hc)⟩,
    fun h ↦ ⟨h.1, hP, fun hK c hc ↦
      (compactTestCone_iff_geometric P hP c).2 (h.2 hK c hc)⟩⟩

/-- κ-compactness of a left fibration, tested on the counits of the adjunction between
postcomposition and pullback along the inclusion of a diagram in its cone. The counit at the
restriction of `P` to a cone is the inclusion of its restriction to the diagram. -/
theorem isKappaCompactLeftFibration_iff_counit {C : SSet.{u}} {κ : Cardinal.{v}} {P : Over C} :
    IsKappaCompactLeftFibration.{u, v, w} κ P ↔
      HasSmallKappaFilteredColimits.{u, v, w} C κ ∧ leftFibrations P.hom ∧
        ∀ {K : SSet.{u}} [FunctorToTypes.Small.{w} K]
          (_hK : HigherToposTheory.IsKappaFiltered K κ) (c : simplicialRightCone K ⟶ C),
          IsColimitDiagram c → simplicialGeometricWeakEquivalences
            ((Over.mapPullbackAdj (simplicialRightConeDiagram.app K)).counit.app
              ((Over.pullback c).obj P)).left :=
  ⟨fun h ↦ ⟨h.1, h.2.1, ((isKappaCompactLeftFibration_iff_geometric h.2.1).1 h).2⟩,
    fun h ↦ (isKappaCompactLeftFibration_iff_geometric h.2.1).2 ⟨h.1, h.2.2⟩⟩

/-- For any classifier `q` of a left fibration, κ-compactness of the left fibration is
κ-continuity of `q`. -/
theorem isKappaCompactLeftFibration_iff_of_classification [UnivLE.{w, u}] {C : SSet.{u}}
    {κ : Cardinal.{v}} {P : Over C} (hP : leftFibrations P.hom)
    (q : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ spaces.{u})
    (hq : LeftFibrationCovariantZigzag (Over.mk ((SSet.uliftFunctor.{u + 1, u}).map P.hom))
      (Over.mk (pullback.snd pointedSpacesProjection q))) :
    IsKappaCompactLeftFibration.{u, v, w} κ P ↔ IsSmallKappaContinuous.{u + 1, v, w} q κ := by
  rw [isSmallKappaContinuous_ulift_iff, isKappaCompactLeftFibration_iff_geometric hP]
  refine and_congr_right fun _ ↦ ⟨fun h K _ hK c hc ↦ ?_, fun h K _ hK c hc ↦ ?_⟩
  · exact (compactTestCone_iff_geometric_of_classification P hP c q hq).2 (h hK c hc)
  · exact (compactTestCone_iff_geometric_of_classification P hP c q hq).1 (h hK c hc)

/-- **HTT Definition 5.3.4.5**, last paragraph. A left fibration is κ-compact exactly when it
is classified by some κ-continuous functor to spaces. -/
theorem isKappaCompactLeftFibration_iff_exists_classifier [UnivLE.{w, u}] {C : SSet.{u}}
    {κ : Cardinal.{v}} (P : Over C) :
    IsKappaCompactLeftFibration.{u, v, w} κ P ↔ leftFibrations P.hom ∧
      ∃ q : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ spaces.{u},
        LeftFibrationCovariantZigzag (Over.mk ((SSet.uliftFunctor.{u + 1, u}).map P.hom))
          (Over.mk (pullback.snd pointedSpacesProjection q)) ∧
        IsSmallKappaContinuous.{u + 1, v, w} q κ := by
  constructor
  · intro h
    have hq := smallLeftFibration_classification P.hom h.2.1
    exact ⟨h.2.1, _, hq, (isKappaCompactLeftFibration_iff_of_classification h.2.1 _ hq).1 h⟩
  · rintro ⟨hP, q, hq, h⟩
    exact (isKappaCompactLeftFibration_iff_of_classification hP q hq).2 h

/-- κ-compactness only depends on a left fibration up to covariant equivalence. -/
theorem LeftFibrationCovariantZigzag.isKappaCompactLeftFibration_iff {C : SSet.{u}}
    {κ : Cardinal.{v}} {P Q : Over C} (h : LeftFibrationCovariantZigzag P Q)
    (hP : leftFibrations P.hom) (hQ : leftFibrations Q.hom) :
    IsKappaCompactLeftFibration.{u, v, w} κ P ↔ IsKappaCompactLeftFibration.{u, v, w} κ Q := by
  rw [isKappaCompactLeftFibration_iff_geometric hP, isKappaCompactLeftFibration_iff_geometric hQ]
  exact and_congr_right fun _ ↦ ⟨
    fun hg K _ hK c hc ↦ ((compactPullbackZigzag h c).geometric_restriction_iff _).1 (hg hK c hc),
    fun hg K _ hK c hc ↦ ((compactPullbackZigzag h c).geometric_restriction_iff _).2 (hg hK c hc)⟩

/-- **HTT Lemma 5.3.4.8 (1).** An object is κ-compact exactly when the projection from its
undercategory is a κ-compact left fibration. Both sides include the existence of small
κ-filtered colimits. -/
theorem isKappaCompactObject_iff_isKappaCompactLeftFibration {C : SSet.{u}} {κ : Cardinal.{v}}
    (x : C _⦋0⦌) :
    IsKappaCompactObject.{u, v, w} κ x ↔ IsKappaCompactLeftFibration.{u, v, w} κ
      (Over.mk (simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))) := by
  have key (hC : HasSmallKappaFilteredColimits.{u, v, w} C κ) :
      leftFibrations (simplicialUndercategoryProjection
        (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) := by
    let : C.Quasicategory := hC.quasicategory
    exact (isLeftFibration_iff_leftFibrations _).1
      (isLeftFibration_simplicialUndercategoryProjection _)
  constructor
  · intro h
    let : C.Quasicategory := h.1.quasicategory
    exact (isKappaCompactLeftFibration_iff_geometric (key h.1)).2 ⟨h.1, fun hK c hc ↦
      (isColimitDiagram_compactTestCone_iff x c).1 (h.2 hK c hc)⟩
  · intro h
    let : C.Quasicategory := h.1.quasicategory
    exact ⟨h.1, fun hK c hc ↦ (isColimitDiagram_compactTestCone_iff x c).2
      (((isKappaCompactLeftFibration_iff_geometric (key h.1)).1 h).2 hK c hc)⟩

/-- κ-compactness of an object, tested on the restrictions of its undercategory to small
κ-filtered colimit cones. -/
theorem isKappaCompactObject_iff_geometric {C : SSet.{u}} {κ : Cardinal.{v}} (x : C _⦋0⦌) :
    IsKappaCompactObject.{u, v, w} κ x ↔ HasSmallKappaFilteredColimits.{u, v, w} C κ ∧
      ∀ {K : SSet.{u}} [FunctorToTypes.Small.{w} K]
        (_hK : HigherToposTheory.IsKappaFiltered K κ) (c : simplicialRightCone K ⟶ C),
        IsColimitDiagram c → simplicialGeometricWeakEquivalences (pullback.fst
          (pullback.snd (simplicialUndercategoryProjection
            (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) c) (simplicialRightConeDiagram.app K)) :=
  and_congr_right fun hC ↦ by
    let : C.Quasicategory := hC.quasicategory
    exact ⟨fun h K _ hK c hc ↦ (isColimitDiagram_compactTestCone_iff x c).1 (h hK c hc),
      fun h K _ hK c hc ↦ (isColimitDiagram_compactTestCone_iff x c).2 (h hK c hc)⟩

/-- **HTT Lemma 5.3.4.8 (2).** The base change of a κ-compact left fibration along a
κ-continuous functor is a κ-compact left fibration. -/
theorem IsKappaCompactLeftFibration.baseChange {C D : SSet.{u}} {κ : Cardinal.{v}}
    {P : Over D} (hP : IsKappaCompactLeftFibration.{u, v, w} κ P) {f : C ⟶ D}
    (hf : IsSmallKappaContinuous.{u, v, w} f κ) :
    IsKappaCompactLeftFibration.{u, v, w} κ ((Over.pullback f).obj P) := by
  have hl : leftFibrations ((Over.pullback f).obj P).hom :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hP.2.1
  refine (isKappaCompactLeftFibration_iff_geometric hl).2 ⟨hf.domain, fun {K} _ hK c hc ↦ ?_⟩
  have hg := ((isKappaCompactLeftFibration_iff_geometric hP.2.1).1 hP).2 hK (c ≫ f)
    (hf.preserves_colimit hK c hc)
  exact ((LeftFibrationCovariantZigzag.of_iso ((Over.pullbackComp c f).app P)
    (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hl)).geometric_restriction_iff
      (simplicialRightConeDiagram.app K)).1 hg

/-! ### Completely compact left fibrations -/

/-- **HTT Definition 5.1.6.5.** A left fibration is completely compact exactly when it is
classified by some functor to spaces that preserves small colimits. The functor is tested on
all small colimit cones in its own source, the universe lift of `C`. -/
theorem isCompletelyCompactLeftFibration_iff_exists_classifier [UnivLE.{w, u}] {C : SSet.{u}}
    [C.Quasicategory] (P : Over C) :
    IsCompletelyCompactLeftFibration.{u, w} P ↔ leftFibrations P.hom ∧
      ∃ q : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ spaces.{u},
        LeftFibrationCovariantZigzag (Over.mk ((SSet.uliftFunctor.{u + 1, u}).map P.hom))
          (Over.mk (pullback.snd pointedSpacesProjection q)) ∧
        PresheafAmbient.PreservesSmallColimits.{w, u + 1} q := by
  constructor
  · intro h
    have hq := smallLeftFibration_classification P.hom h.1
    refine ⟨h.1, _, hq, fun {K} _ c hc ↦ ?_⟩
    obtain ⟨J, _, _, d, hd, hdq⟩ := exists_coneDescent.{u, w} (smallLeftFibrationDiagram P.hom) c hc
    exact hdq ((completelyCompactLeftFibration_iff_of_classification P h.1 _ hq).1 h d hd)
  · rintro ⟨hP, q, hq, h⟩
    refine (completelyCompactLeftFibration_iff_of_classification P hP q hq).2
      fun {K} _ c hc ↦ ?_
    let : FunctorToTypes.Small.{w} (L.obj K) := IndAmbient.small_lift.{u, u + 1} K
    exact (isColimitDiagram_liftCone_comp_iff c q).1
      (h _ ((IndAmbient.isColimitDiagram_liftCone_iff.{u, u + 1} c).2 hc))

end

end HigherToposTheory
