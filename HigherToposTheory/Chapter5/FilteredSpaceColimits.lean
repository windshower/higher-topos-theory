module

public import HigherToposTheory.Chapter5.KappaContinuity
public import HigherToposTheory.Chapter5.YonedaValueUniverse
public import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.DiagramSectionTransport
import HigherToposTheory.Chapter4.PointedLimitSectionCriterion
import HigherToposTheory.Chapter4.SpacesLimitExistence
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import Mathlib.CategoryTheory.Monoidal.Closed.Functor
import LeanFormalizations.Quasicategories.CodiscreteNerveProjection
import HigherToposTheory.Chapter5.FilteredCofinalPoset.StageCompatibleMap
public import HigherToposTheory.Chapter5.PresheafSequentialColimits

/-!
# Space colimits and cofinal restriction

The colimit functor used in [HTT Proposition 5.3.3.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=412)
comes from a colimit cone on the universal evaluation diagram. Cofinal
reindexing restricts this cone and keeps its apex. In the printed reduction,
the cofinal map has target the original index (I) (Hub #2106).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

private def transposeFamily {I T C : SSet.{v}} (f : T ⟶ (ihom I).obj C) :
    I ⟶ (ihom T).obj C :=
  curry ((β_ T I).hom ≫ uncurry f)

set_option backward.isDefEq.respectTransparency false in
private theorem transposeFamily_apply {I T C : SSet.{v}} (f : T ⟶ (ihom I).obj C)
    (t : T _⦋0⦌) :
    transposeFamily f ≫ evalAtVertex t C = (SSet.functionSpaceVertexEquiv I C).symm
      (f.app (op ⦋0⦌) t) := by
  change (curry ((β_ T I).hom ≫ uncurry f) : I ⟶ (ihom T).obj C) ≫ evalAtVertex t C = _
  rw [comp_evalAtVertex, uncurry_curry]
  apply (SSet.functionSpaceVertexEquiv I C).injective
  rw [Equiv.apply_symm_apply]
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.yonedaEquiv_symm_comp]
  let e := CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀
  change SSet.yonedaEquiv.symm (SSet.yonedaEquiv
    (e.inv ≫ curry' (lift (SSet.const t) (𝟙 I) ≫ (β_ T I).hom ≫ uncurry f) ≫ 𝟙 _)) =
      SSet.yonedaEquiv.symm t ≫ f
  rw [Equiv.symm_apply_apply, Category.comp_id]
  apply uncurry_injective
  rw [uncurry_natural_left, curry', uncurry_curry, uncurry_natural_left]
  simp only [← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp [rightUnitor_hom]
  · simp [SSet.yonedaEquiv_symm_zero, SSet.comp_const]

set_option backward.isDefEq.respectTransparency false in
private theorem transposeFamily_pre {I J T C : SSet.{v}} (i : J ⟶ I)
    (f : I ⟶ (ihom T).obj C) :
    transposeFamily (i ≫ f) = transposeFamily f ≫ (pre i).app C := by
  apply uncurry_injective
  rw [transposeFamily, uncurry_curry, uncurry_natural_left, uncurry_pre_app,
    transposeFamily, uncurry_curry]
  simp only [← Category.assoc]
  congr 1

set_option backward.isDefEq.respectTransparency false in
private theorem transposeFamily_twice {I T C : SSet.{v}} (f : T ⟶ (ihom I).obj C) :
    transposeFamily (transposeFamily f) = f := by
  apply uncurry_injective
  simp [transposeFamily, uncurry_curry, ← Category.assoc]

private theorem diagramVertexEquiv_eq {K C : SSet.{v}} (x : (functorSimplicialSet K C) _⦋0⦌) :
    functorSimplicialSetVertexEquiv K C x = (SSet.functionSpaceVertexEquiv K C).symm x := by
  apply (SSet.functionSpaceVertexEquiv K C).injective
  exact (functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv K C _).symm.trans
    (((functorSimplicialSetVertexEquiv K C).symm_apply_apply x).trans
      ((SSet.functionSpaceVertexEquiv K C).apply_symm_apply x).symm)

private def universalEvaluation (I C : SSet.{v}) :
    I ⟶ (ihom ((ihom I).obj C)).obj C :=
  transposeFamily (𝟙 ((ihom I).obj C))

/-- A colimit of the universal evaluation diagram is a family of colimit
cocones for all diagrams of the given shape, including their morphisms. -/
theorem exists_universalColimitCone {I C : SSet.{v}} [C.Quasicategory]
    (h : ∀ f : I ⟶ C, ∃ c : simplicialRightCone I ⟶ C,
      simplicialRightConeDiagram.app I ≫ c = f ∧ IsColimitDiagram c) :
    ∃ q : simplicialRightCone I ⟶ functorSimplicialSet (functorSimplicialSet I C) C,
      simplicialRightConeDiagram.app I ≫ q =
        curry ((β_ ((ihom I).obj C) I).hom ≫ (ihom.ev I).app C) ∧ IsColimitDiagram q := by
  have hEval : ∀ t : ((ihom I).obj C) _⦋0⦌,
      ∃ c : simplicialRightCone I ⟶ C, simplicialRightConeDiagram.app I ≫ c =
        universalEvaluation I C ≫ evalAtVertex t C ∧ IsColimitDiagram c := by
    intro t
    rw [universalEvaluation, transposeFamily_apply]
    exact h _
  obtain ⟨q, hq, hcolim⟩ := exists_colimitDiagram_functorSimplicialSet (universalEvaluation I C) hEval
  refine ⟨q, ?_, hcolim⟩
  change simplicialRightConeDiagram.app I ≫ q = curry ((β_ ((ihom I).obj C) I).hom ≫ _)
  rw [hq, universalEvaluation, transposeFamily, uncurry_id_eq_ev]

/-- The chosen colimit cone on universal space-valued evaluation. -/
def spaceColimitCone (I : SSet.{u + 1}) [FunctorToTypes.Small.{u} I] :
    simplicialRightCone I ⟶ functorSimplicialSet (functorSimplicialSet I spaces.{u}) spaces.{u} :=
  (exists_universalColimitCone (fun f ↦ exists_colimitDiagram_spaces f)).choose

/-- The chosen cone extends the universal evaluation map. -/
theorem spaceColimitCone_base (I : SSet.{u + 1}) [FunctorToTypes.Small.{u} I] :
    simplicialRightConeDiagram.app I ≫ spaceColimitCone I =
      curry ((β_ ((ihom I).obj spaces.{u}) I).hom ≫ (ihom.ev I).app spaces.{u}) :=
  (exists_universalColimitCone (fun f ↦ exists_colimitDiagram_spaces f)).choose_spec.1

/-- The chosen universal cone is colimiting in the functor quasicategory. -/
theorem isColimitDiagram_spaceColimitCone (I : SSet.{u + 1}) [FunctorToTypes.Small.{u} I] :
    IsColimitDiagram (spaceColimitCone I) :=
  (exists_universalColimitCone (fun f ↦ exists_colimitDiagram_spaces f)).choose_spec.2

/-- The colimit of space-valued diagrams as a map of quasicategories. It
is the apex of the colimiting cone on the universal evaluation diagram. -/
def spaceColimitFunctor (I : SSet.{u + 1}) [FunctorToTypes.Small.{u} I] :
    functorSimplicialSet I spaces.{u} ⟶ spaces.{u} :=
  (SSet.functionSpaceVertexEquiv _ _).symm
    (SSet.yonedaEquiv (simplicialRightConePoint.app I ≫ spaceColimitCone I))

set_option backward.isDefEq.respectTransparency false in
private theorem evalAtVertex_app_zero {T C : SSet.{v}} (t : T _⦋0⦌) (z : ((ihom T).obj C) _⦋0⦌) :
    (evalAtVertex t C).app (op ⦋0⦌) z = ((SSet.functionSpaceVertexEquiv T C).symm z).app (op ⦋0⦌) t := by
  let e := SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, comp_evalAtVertex,
    SSet.yonedaEquiv_symm_zero t, ← diagramVertexEquiv_eq]
  change lift (SSet.const t) (𝟙 Δ[0]) ≫ uncurry (SSet.yonedaEquiv.symm z) =
    SSet.const t ≫ ((Iso.refl T ⊗ᵢ e) ≪≫ ρ_ T).inv ≫ uncurry (SSet.yonedaEquiv.symm z) ≫ 𝟙 _
  simp only [Category.comp_id, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Iso.trans_inv, tensorIso_inv, Iso.refl_inv, id_tensorHom, Category.assoc,
      whiskerLeft_fst, ← rightUnitor_hom, Iso.inv_hom_id, Category.comp_id, lift_fst]
  · apply stdSimplex.isTerminalObj₀.hom_ext

set_option backward.isDefEq.respectTransparency false in
/-- At a diagram, the colimit functor gives the apex of the evaluated
universal cone, whose base is that diagram. -/
theorem spaceColimitFunctor_vertex {I : SSet.{u + 1}} [FunctorToTypes.Small.{u} I]
    (b : I ⟶ spaces.{u}) :
    let q := spaceColimitCone I ≫ evalAtVertex (SSet.functionSpaceVertexEquiv _ _ b) spaces.{u}
    simplicialRightConeDiagram.app I ≫ q = b ∧ IsColimitDiagram q ∧
      (spaceColimitFunctor I).app (op ⦋0⦌) (SSet.functionSpaceVertexEquiv _ _ b) =
        colimitConeApex q := by
  dsimp only
  refine ⟨?_, (isColimitDiagram_functorSpaces_iff _).1 (isColimitDiagram_spaceColimitCone I) _, ?_⟩
  · rw [← Category.assoc, spaceColimitCone_base]
    change transposeFamily (𝟙 ((ihom I).obj spaces.{u})) ≫ evalAtVertex _ _ = _
    rw [transposeFamily_apply]
    exact Equiv.symm_apply_apply _ _
  · unfold spaceColimitFunctor
    rw [show colimitConeApex (spaceColimitCone I ≫ evalAtVertex
      (SSet.functionSpaceVertexEquiv I spaces.{u} b) spaces.{u}) =
        (evalAtVertex (SSet.functionSpaceVertexEquiv I spaces.{u} b) spaces.{u}).app
          (op ⦋0⦌) (SSet.yonedaEquiv (simplicialRightConePoint.app I ≫ spaceColimitCone I)) from by
      rw [← SSet.yonedaEquiv_comp, Category.assoc]
      rfl]
    exact (evalAtVertex_app_zero _ _).symm

/-- The given space colimit of a corepresentable diagram is contractible.
Corepresentability in the larger classifier is the comparison from HTT
Lemma 5.3.3.2. -/
theorem isWeaklyContractible_spaceColimitFunctor_of_corepresentable
    {I : SSet.{u + 1}} [FunctorToTypes.Small.{u} I] (x : I _⦋0⦌) (b : I ⟶ spaces.{u})
    (hb : AreHomotopic
      ((SSet.uliftFunctor.{u + 2, u + 1}).map b ≫ spacesValueUniverseLift)
      (printedCovariantYonedaRestriction x)) :
    IsWeaklyContractible (spaces.vertexEquiv
      ((spaceColimitFunctor I).app (op ⦋0⦌) (SSet.functionSpaceVertexEquiv _ _ b))).obj := by
  have ⟨hbase, hcolim, hapex⟩ := spaceColimitFunctor_vertex b
  rw [hapex]
  exact isWeaklyContractible_colimitApex_of_enlargedPrintedYoneda x _ hcolim
    (by rwa [hbase])

set_option backward.isDefEq.respectTransparency false in
private theorem evalAtVertex_pre {I J C : SSet.{v}} (i : J ⟶ I) (t : J _⦋0⦌) :
    (pre i).app C ≫ evalAtVertex t C = evalAtVertex (i.app (op ⦋0⦌) t) C := by
  let F := (ihom I).obj C
  have h : uncurry ((pre i).app C) = (i ▷ F) ≫ (ihom.ev I).app C := by
    rw [← Category.id_comp ((pre i).app C), uncurry_pre_app, uncurry_id_eq_ev]
  rw [comp_evalAtVertex, h, ← Category.id_comp (evalAtVertex (i.app (op ⦋0⦌) t) C),
    comp_evalAtVertex]
  simp only [uncurry_id_eq_ev, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_fst, SSet.const_comp]
  · simp

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of a family of colimit cones along the actual precomposition
map is colimiting for any new parameter simplicial set. -/
theorem isColimitDiagram_spaceFamily_pre {I A B : SSet.{u + 1}} [FunctorToTypes.Small.{u} I]
    (i : A ⟶ B) {q : simplicialRightCone I ⟶ functorSimplicialSet B spaces.{u}}
    (hq : IsColimitDiagram q) :
    IsColimitDiagram (q ≫ (pre i).app spaces.{u}) := by
  apply (isColimitDiagram_functorSpaces_iff (q ≫ (pre i).app spaces.{u})).2
  intro a
  change IsColimitDiagram (q ≫ ((pre i).app spaces.{u} ≫ evalAtVertex a spaces.{u}))
  rw [evalAtVertex_pre]
  exact (isColimitDiagram_functorSpaces_iff q).1 hq _

set_option backward.isDefEq.respectTransparency false in
private theorem universalEvaluation_naturality {I J C : SSet.{v}} (i : J ⟶ I) :
    i ≫ universalEvaluation I C = universalEvaluation J C ≫ (pre ((pre i).app C)).app C := by
  have h := transposeFamily_pre i (universalEvaluation I C)
  change transposeFamily (i ≫ universalEvaluation I C) =
    transposeFamily (transposeFamily (𝟙 ((ihom I).obj C))) ≫ (pre i).app C at h
  rw [transposeFamily_twice, Category.id_comp] at h
  have h' := congrArg (fun g ↦ transposeFamily g) h
  rw [transposeFamily_twice] at h'
  exact h'.trans (by simpa only [Category.comp_id, universalEvaluation] using
    transposeFamily_pre ((pre i).app C) (𝟙 ((ihom J).obj C)))

set_option backward.isDefEq.respectTransparency false in
private theorem isomorphic_colimitConeApex_of_same_base {I C : SSet.{v}} [C.Quasicategory]
    {q r : simplicialRightCone I ⟶ C} (hq : IsColimitDiagram q) (hr : IsColimitDiagram r)
    (hb : simplicialRightConeDiagram.app I ≫ q = simplicialRightConeDiagram.app I ≫ r) :
    Nonempty (SSet.HomotopyCategory.mk (colimitConeApex q) ≅
      SSet.HomotopyCategory.mk (colimitConeApex r)) := by
  let b := simplicialRightConeDiagram.app I ≫ r
  let e := simplicialUndercategoryVertexEquiv b
  let x := e.symm ⟨q, hb⟩
  let y := e.symm ⟨r, rfl⟩
  have hx : IsInfinityColimit b x := (isInfinityColimit_iff_isColimitDiagram b x).2
    (by simpa [x, e] using hq)
  have hy : IsInfinityColimit b y := hr
  obtain ⟨hx'⟩ := ((isInfinityColimit_iff_isHInitial b x).1 hx).isInitial_homotopyCategory
  obtain ⟨hy'⟩ := ((isInfinityColimit_iff_isHInitial b y).1 hy).isInitial_homotopyCategory
  let p := simplicialUndercategoryProjection b
  have happ (w : (simplicialUndercategory b) _⦋0⦌) :
      p.app (op ⦋0⦌) w = colimitConeApex (e w).val := by
    have h := (SSet.yonedaEquiv_comp (SSet.yonedaEquiv.symm w) p).symm
    rw [Equiv.apply_symm_apply] at h
    rw [h]
    change SSet.yonedaEquiv (SSet.yonedaEquiv.symm w ≫ p) =
      SSet.yonedaEquiv (simplicialJoinInr I Δ[0] ≫ (simplicialUndercategoryVertexEquiv b w).val)
    rw [simplicialUndercategoryProjection_homEquiv, simplicialUndercategoryVertexEquiv_apply_val]
    rfl
  have hxApex : p.app (op ⦋0⦌) x = colimitConeApex q := by simp [happ, x, e]
  have hyApex : p.app (op ⦋0⦌) y = colimitConeApex r := by simp [happ, y, e]
  let hIso := (SSet.mapHomotopyCategory p).mapIso (hx'.uniqueUpToIso hy')
  exact ⟨eqToIso (congrArg SSet.HomotopyCategory.mk hxApex.symm) ≪≫ hIso ≪≫
    eqToIso (congrArg SSet.HomotopyCategory.mk hyApex)⟩

set_option backward.isDefEq.respectTransparency false in
/-- The colimit functor for the original index factors, up to equivalence,
through restriction along a cofinal map and the colimit functor of the new
index. This compares the simplicial maps on the full functor quasicategory. -/
theorem areHomotopic_spaceColimitFunctor_cofinal {I J : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} I] [FunctorToTypes.Small.{u} J] {i : J ⟶ I} (hi : IsCofinal i) :
    AreHomotopic (spaceColimitFunctor I) ((pre i).app spaces.{u} ≫ spaceColimitFunctor J) := by
  let C := spaces.{u}
  let T := (ihom I).obj C
  let a := (pre i).app C
  let q := simplicialRightConeFunctor.map i ≫ spaceColimitCone I
  let r := spaceColimitCone J ≫ (pre a).app C
  let : (functorSimplicialSet (functorSimplicialSet I spaces.{u}) spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have hq : IsColimitDiagram q :=
    (hi.isColimitDiagram_reindex_iff (spaceColimitCone I)).2 (isColimitDiagram_spaceColimitCone I)
  have hr : IsColimitDiagram r :=
    isColimitDiagram_spaceFamily_pre a (isColimitDiagram_spaceColimitCone J)
  have hb : simplicialRightConeDiagram.app J ≫ q = simplicialRightConeDiagram.app J ≫ r := by
    dsimp only [q, r]
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc,
      ← Category.assoc (simplicialRightConeDiagram.app J) (spaceColimitCone J),
      spaceColimitCone_base, spaceColimitCone_base]
    exact universalEvaluation_naturality i
  have hqApex : colimitConeApex q = SSet.yonedaEquiv (simplicialRightConePoint.app I ≫ spaceColimitCone I) := by
    unfold colimitConeApex
    change SSet.yonedaEquiv ((simplicialRightConePoint.app J ≫ simplicialRightConeFunctor.map i) ≫
      spaceColimitCone I) = _
    have h := (simplicialRightConePoint.naturality i).symm
    change simplicialRightConePoint.app J ≫ simplicialRightConeFunctor.map i =
      𝟙 (Δ[0] : SSet.{u + 1}) ≫ simplicialRightConePoint.app I at h
    rw [h, Category.id_comp]
  have hrApex : colimitConeApex r = SSet.functionSpaceVertexEquiv T C (a ≫ spaceColimitFunctor J) := by
    unfold colimitConeApex
    change SSet.yonedaEquiv (simplicialRightConePoint.app J ≫
      spaceColimitCone J ≫ (pre a).app C) = _
    rw [← Category.assoc, SSet.yonedaEquiv_comp, ← SSet.functionSpaceVertexEquiv_pre]
    have h : SSet.functionSpaceVertexEquiv ((ihom J).obj C) C (spaceColimitFunctor J) =
        SSet.yonedaEquiv (simplicialRightConePoint.app J ≫ spaceColimitCone J) :=
      Equiv.apply_symm_apply _ _
    exact congrArg (fun z ↦ ((pre a).app C).app (op ⦋0⦌) z) h.symm
  obtain ⟨e⟩ := isomorphic_colimitConeApex_of_same_base hq hr hb
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  have h : SSet.functionSpaceVertexEquiv T C (spaceColimitFunctor I) = colimitConeApex q :=
    (Equiv.apply_symm_apply _ _).trans hqApex.symm
  change Nonempty (SSet.HomotopyCategory.mk (SSet.functionSpaceVertexEquiv T C (spaceColimitFunctor I)) ≅
    SSet.HomotopyCategory.mk (SSet.functionSpaceVertexEquiv T C (a ≫ spaceColimitFunctor J)))
  rw [h, ← hrApex]
  exact ⟨e⟩

private theorem isLimitDiagram_iff_sectionRestriction_isIso {K : SSet.{u + 1}}
    (q : simplicialLeftCone K ⟶ spaces.{u}) :
    IsLimitDiagram q ↔ IsIso ((diagramSectionRestriction pointedSpacesProjection
      leftFibrations_pointedSpacesProjection (simplicialLeftConeDiagram.app K)).app
        (diagramHomotopyObject q)) := by
  let p := pointedSpacesProjection.{u}
  let hp := leftFibrations_pointedSpacesProjection.{u}
  let i := simplicialLeftConeDiagram.app K
  let e := diagramSectionRestrictionTargetIso p hp i q
  rw [isLimitDiagram_iff_pointedSectionRestriction]
  change _ ↔ IsIso ((diagramSectionRestriction p hp i).app (diagramHomotopyObject q))
  rw [← isIso_comp_right_iff _ e.hom, diagramSectionRestriction_app]
  exact (LeanFormalizations.Quasicategories.KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse
    (X := (diagramSectionTransport p hp (simplicialLeftCone K)).obj (diagramHomotopyObject q))
    (Y := diagramSectionKanObject p hp (i ≫ q)) _).symm

/-- The actual space-valued limit predicate is invariant under an
equivalence of the whole cone diagram. -/
theorem isLimitDiagram_iff_of_areHomotopic_spaces {K : SSet.{u + 1}}
    {q r : simplicialLeftCone K ⟶ spaces.{u}} (h : AreHomotopic q r) :
    IsLimitDiagram q ↔ IsLimitDiagram r := by
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at h
  obtain ⟨e⟩ := h
  let p := pointedSpacesProjection.{u}
  let hp := leftFibrations_pointedSpacesProjection.{u}
  let i := simplicialLeftConeDiagram.app K
  let t := diagramSectionRestriction p hp i
  let E : diagramHomotopyObject q ≅ diagramHomotopyObject r := e
  let F := diagramSectionTransport p hp (simplicialLeftCone K)
  let G := SSet.mapHomotopyCategory ((pre i).app spaces.{u}) ⋙ diagramSectionTransport p hp K
  rw [isLimitDiagram_iff_sectionRestriction_isIso, isLimitDiagram_iff_sectionRestriction_isIso]
  change IsIso (t.app (diagramHomotopyObject q)) ↔ IsIso (t.app (diagramHomotopyObject r))
  rw [← isIso_comp_right_iff _ (G.mapIso E).hom, ← isIso_comp_left_iff (F.mapIso E).hom (t.app _)]
  exact (congrArg (fun f ↦ IsIso f) (t.naturality E.hom)).symm.to_iff

/-- A map to spaces preserves κ-small limits if it carries every actual
limiting cone on a simplicial shape with fewer than κ nondegenerate
simplices to a limiting cone. -/
@[expose] def PreservesKappaSmallSpaceLimits {C : SSet.{u + 1}} (F : C ⟶ spaces.{u})
    (κ : Cardinal.{v}) : Prop :=
  ∀ ⦃K : SSet.{u + 1}⦄, HasCardinalLT K.N κ →
    ∀ q : simplicialLeftCone K ⟶ C, IsLimitDiagram q → IsLimitDiagram (q ≫ F)

set_option backward.isDefEq.respectTransparency false in
/-- The cofinal comparison transfers limit preservation on each actual
cone. The input to the colimit functor for `J` is the cone restricted along
the original map `J ⟶ I`. -/
theorem IsCofinal.isLimitDiagram_spaceColimitFunctor_iff {I J K : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} I] [FunctorToTypes.Small.{u} J] {i : J ⟶ I} (hi : IsCofinal i)
    (q : simplicialLeftCone K ⟶ functorSimplicialSet I spaces.{u}) :
    IsLimitDiagram (q ≫ spaceColimitFunctor I) ↔
      IsLimitDiagram ((q ≫ (pre i).app spaces.{u}) ≫ spaceColimitFunctor J) := by
  rw [Category.assoc]
  exact isLimitDiagram_iff_of_areHomotopic_spaces
    ((areHomotopic_spaceColimitFunctor_cofinal hi).comp_left q)

set_option backward.isDefEq.respectTransparency false in
private theorem exists_colimitDiagram_opSpaces {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (f : K.op ⟶ spaces.{u}.op) :
    ∃ c : simplicialRightCone K.op ⟶ spaces.{u}.op,
      simplicialRightConeDiagram.app K.op ≫ c = f ∧ IsColimitDiagram c := by
  let b := SSet.opEquivalence.fullyFaithfulFunctor.preimage f
  have hb : opFunctor.map b = f := SSet.opEquivalence.fullyFaithfulFunctor.map_preimage _
  obtain ⟨q, hq, _, hlim⟩ := exists_limitDiagram_spaces b
  refine ⟨oppositeLimitConeDiagram q, ?_, (isLimitDiagram_iff_isColimitDiagram_opposite _).1 hlim⟩
  rw [oppositeLimitConeDiagram, simplicialLeftConeOpIso_inv_diagram_assoc, ← opFunctor.map_comp,
    hq, hb]

set_option backward.isDefEq.respectTransparency false in
/-- Precomposition preserves limit cones of degreewise-small shape in
space-valued functor quasicategories. The opposite exponential comparison
identifies this with restriction of the actual pointwise colimit cone. -/
theorem isLimitDiagram_spaceFamily_pre {I J K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (i : J ⟶ I) {q : simplicialLeftCone K ⟶ functorSimplicialSet I spaces.{u}}
    (hq : IsLimitDiagram q) :
    IsLimitDiagram (q ≫ (pre i).app spaces.{u}) := by
  let O := SSet.opFunctor.{u + 1}
  let C := spaces.{u}
  let : O.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let : MonoidalClosedFunctor O :=
    cartesianClosedFunctorOfLeftAdjointPreservesBinaryProducts O SSet.opEquivalence.toAdjunction
  let eI := (expComparison O I).app C
  let eJ := (expComparison O J).app C
  let : IsIso eI := NatIso.isIso_app_of_isIso _ _
  let : IsIso eJ := NatIso.isIso_app_of_isIso _ _
  let : C.op.Quasicategory := quasicategory_op (X := C)
  let : ((ihom I ⋙ O).obj C).Quasicategory :=
    quasicategory_op (X := (ihom I).obj C)
  let : ((ihom J ⋙ O).obj C).Quasicategory :=
    quasicategory_op (X := (ihom J).obj C)
  let : ((O ⋙ ihom (O.obj I)).obj C).Quasicategory := functorSimplicialSet_quasicategory I.op C.op
  let : ((O ⋙ ihom (O.obj J)).obj C).Quasicategory := functorSimplicialSet_quasicategory J.op C.op
  let r := oppositeLimitConeDiagram q ≫ eI
  have hr : IsColimitDiagram r :=
    (isColimitDiagram_comp_iff_of_isCategoricalEquivalence (SimplicialMap.IsCategoricalEquivalence.of_isIso eI)
      (oppositeLimitConeDiagram q)).2 ((isLimitDiagram_iff_isColimitDiagram_opposite q).1 hq)
  have hcol {A : SSet.{u + 1}} (s : simplicialRightCone K.op ⟶ functorSimplicialSet A C.op) :
      IsColimitDiagram s ↔ ∀ a : A _⦋0⦌, IsColimitDiagram (s ≫ evalAtVertex a C.op) :=
    isColimitDiagram_functorSimplicialSet_iff s (fun _ ↦ exists_colimitDiagram_opSpaces _)
  have ht := (hcol (r ≫ (pre (O.map i)).app C.op)).2 (fun a ↦ by
    rw [Category.assoc, evalAtVertex_pre]
    exact (hcol r).1 hr _)
  have hnat : eI ≫ (pre (O.map i)).app C.op = O.map ((pre i).app C) ≫ eJ :=
    congr_app (expComparison_whiskerLeft O i) C
  rw [show r ≫ (pre (O.map i)).app C.op = oppositeLimitConeDiagram (q ≫ (pre i).app C) ≫ eJ by
    change (oppositeLimitConeDiagram q ≫ eI) ≫ (pre (O.map i)).app C.op =
      ((simplicialLeftConeOpIso K).inv ≫ O.map (q ≫ (pre i).app C)) ≫ eJ
    rw [Functor.map_comp]
    simp only [oppositeLimitConeDiagram, Category.assoc, hnat]
    rfl] at ht
  exact (isLimitDiagram_iff_isColimitDiagram_opposite _).2
    ((isColimitDiagram_comp_iff_of_isCategoricalEquivalence (SimplicialMap.IsCategoricalEquivalence.of_isIso eJ)
      _).1 ht)

/-- A bound on nondegenerate simplices in the value universe gives the
degreewise smallness used to construct limits of spaces. -/
theorem small_simplicialSet_of_hasCardinalLT {K : SSet.{v}} {κ : Cardinal.{u}}
    (hK : HasCardinalLT K.N κ) : FunctorToTypes.Small.{u} K := by
  let : Small.{u} K.N := hK.small
  rintro ⟨n⟩
  induction n using SimplexCategory.rec with
  | _ n =>
    apply small_of_surjective (f := fun s : Σ x : K.N, ⦋n⦌ ⟶ ⦋x.dim⦌ ↦
      K.map s.2.op s.1.simplex)
    intro x
    obtain ⟨m, f, _, y, rfl⟩ := K.exists_nonDegenerate x
    exact ⟨⟨SSet.N.mk y.val y.property, f⟩, rfl⟩

/-- Limit preservation for the colimit functor descends along a cofinal
change of index, using the pointwise restriction of the given limit cone. -/
theorem IsCofinal.preservesKappaSmallSpaceLimits_of_cofinal {I J : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} I] [FunctorToTypes.Small.{u} J] {i : J ⟶ I} (hi : IsCofinal i)
    {κ : Cardinal.{u}} (h : PreservesKappaSmallSpaceLimits (spaceColimitFunctor J) κ) :
    PreservesKappaSmallSpaceLimits (spaceColimitFunctor I) κ := by
  intro K hK q hq
  let : FunctorToTypes.Small.{u} K := small_simplicialSet_of_hasCardinalLT hK
  exact (hi.isLimitDiagram_spaceColimitFunctor_iff q).2
    (h hK _ (isLimitDiagram_spaceFamily_pre i hq))

private theorem small_nerve_of_thin (A : Type v) [Category.{w} A] [Quiver.IsThin A]
    [Small.{u} A] : FunctorToTypes.Small.{u} (nerve A) := by
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    change Small.{u} (ComposableArrows A n)
    apply small_of_injective (f := fun (x : ComposableArrows A n) (i : Fin (n + 1)) ↦ x.obj i)
    intro a b h
    exact ComposableArrows.ext (congrFun h) (by subsingleton)

set_option backward.isDefEq.respectTransparency false in
private theorem small_subcomplexes (X : SSet.{v}) [FunctorToTypes.Small.{u} X] :
    Small.{u} X.Subcomplex := by
  apply small_of_injective (f := fun (S : X.Subcomplex) ↦ S.obj)
  intro A B h
  exact Subfunctor.ext h

set_option backward.isDefEq.respectTransparency false in
/-- For an index small in the space-value universe, the staged cofinal
poset construction can be made small in that universe as well. Its
actual map lands in the original index. -/
theorem exists_small_cofinal_filteredPoset {I : SSet.{u + 1}} [FunctorToTypes.Small.{u} I]
    {κ : Cardinal.{u}} (hI : IsKappaFiltered I κ) :
    ∃ (A : Type (u + 1)) (_ : PartialOrder A) (_ : Small.{u} A) (i : nerve A ⟶ I),
      IsKappaFiltered (nerve A) κ ∧ IsCofinal i := by
  let κ' := Cardinal.lift.{u + 1} κ
  let D := ULift.{u + 1} κ.out
  let X := I ⊗ nerve (Codiscrete D)
  let A := LeanFormalizations.Quasicategories.SmallFinalSubcomplex X κ'
  let : Small.{u} (Codiscrete D) :=
    small_of_injective (f := fun x : Codiscrete D ↦ (codiscreteEquiv x).down)
      (ULift.down_injective.comp codiscreteEquiv.injective)
  let : FunctorToTypes.Small.{u} (nerve (Codiscrete D)) := small_nerve_of_thin _
  let : FunctorToTypes.Small.{u} X := fun _ ↦ (inferInstance : Small (_ × _))
  let : Small.{u} X.Subcomplex := small_subcomplexes X
  have hD : κ' ≤ Cardinal.mk D := by simp [κ', D]
  have hI' : IsKappaFiltered I κ' := (isKappaFiltered_lift_iff I κ).2 hI
  let : Nonempty D := Cardinal.mk_ne_zero_iff.1 (ne_of_gt
    (Cardinal.aleph0_pos.trans_le (hI'.2.1.aleph0_le.trans hD)))
  obtain ⟨j, hj⟩ := exists_cofinal_smallFinalSubcomplexMap hI' hD
  have hA : IsKappaFiltered (nerve A) κ' :=
    (isKappaFiltered_iff_shared _ _).2
      (((isKappaFiltered_iff_shared _ _).1 hI').nerve_smallFinalSubcomplex hD)
  exact ⟨A, inferInstance, inferInstance, j ≫ fst _ _, (isKappaFiltered_lift_iff _ _).1 hA,
    hj.comp (isCofinal_of_trivialKanFibrations (SSet.trivialKanFibration_fst_nerveCodiscrete I D))⟩

/-- The poset reduction of HTT 5.3.3.3. To prove preservation on a
κ-filtered index, it suffices to prove preservation for small filtered
poset nerves, with the same space classifier and simplicial limit shapes. -/
theorem preservesKappaSmallSpaceLimits_of_filteredPosets {I : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} I] {κ : Cardinal.{u}} (hI : IsKappaFiltered I κ)
    (h : ∀ (A : Type (u + 1)) [PartialOrder A] [Small.{u} A]
      [FunctorToTypes.Small.{u} (nerve A)], IsKappaFiltered (nerve A) κ →
        PreservesKappaSmallSpaceLimits (spaceColimitFunctor (nerve A)) κ) :
    PreservesKappaSmallSpaceLimits (spaceColimitFunctor I) κ := by
  obtain ⟨A, hA, hsmall, i, hfiltered, hi⟩ := exists_small_cofinal_filteredPoset hI
  let : FunctorToTypes.Small.{u} (nerve A) := small_nerve_of_thin A
  exact hi.preservesKappaSmallSpaceLimits_of_cofinal (h A hfiltered)

end

end HigherToposTheory
