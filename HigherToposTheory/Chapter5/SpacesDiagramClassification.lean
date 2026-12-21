module

public import HigherToposTheory.Chapter3.SmallLeftFibrationClassification
public import HigherToposTheory.Chapter2.HomotopicMorphisms
import all HigherToposTheory.Chapter3.SmallLeftFibrationClassification
import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
import all HigherToposTheory.Chapter2.CoherentDiagramKanReplacement

/-!
# The classifying diagram of a left fibration is unique

Let `p : X ⟶ S` be a small left fibration. The Book constructs a diagram
`smallLeftFibrationDiagram p : S ⟶ spaces` such that `p` is equivalent to the pullback of pointed
spaces along it ([HTT Corollary 3.3.2.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=231)).
Here we show that every diagram `F` with this property is equivalent to it, as an object of the
infinity-category of diagrams (`areHomotopic_smallLeftFibrationDiagram`).

## Proof

Let `C[S]` be the coherent realization. A diagram `F : S ⟶ spaces` is the nerve of a simplicial
presheaf `Φ` of Kan complexes on `C[Sᵒᵖ]` (`exists_presheaf`), and the pullback of pointed spaces
along `F` is the opposite of the unstraightening of `Φ` (`pointedPullbackIso`). So a map `v` over
`S` from `X` to this pullback is a map `Xᵒᵖ ⟶ Un Φ`, and has an adjoint `St Xᵒᵖ ⟶ Φ`. If `v` is an
equivalence on the fibres, then this adjoint is a weak equivalence at each object, since the
comparison of the fibre of a right fibration with the value of its straightening is one
([HTT Proposition 2.2.3.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=105)). Now the
diagram `smallLeftFibrationDiagram p` is the nerve of the Kan replacement of `St Xᵒᵖ`, and a
weak equivalence between presheaves of Kan complexes gives an equivalence of their nerves
(`areHomotopic_of_transformation`).
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private abbrev L := SSet.uliftFunctor.{u + 1, u}
private abbrev O := SSet.opFunctor
private abbrev N := simplicialNerveFunctor

private instance : O.{u}.IsEquivalence := opEquivalence.isEquivalence_functor

section Presheaves

variable {S : SSet.{u}}

private abbrev Base (S : SSet.{u}) := coherentRealization.obj S.op

private abbrev oppIso := (simplicialNerveOppositeIso KanCat.{u})

private abbrev baseUnit (S : SSet.{u}) : S.op ⟶ N.obj (Base S) :=
  coherentRealizationAdjunction.unit.app S.op

/-- The opposite diagram of a presheaf is the nerve of its label. -/
private theorem diagram_label (Φ : SimplicialPresheafDiagram (Base S))
    (hΦ : ∀ x, (Φ.presheaf.value x).KanComplex) :
    coherentKanOppositeSpacesDiagram (𝟙 _) Φ hΦ ≫ oppIso.hom =
      L.map (baseUnit S) ≫ liftedSimplicialNerveMap (coherentKanPresheafLabel Φ.presheaf hΦ) := by
  let P := Φ.presheaf
  let i := SimplicialPresheaf.Correspondence.inclusion P
  let a : SimplicialPresheaf.Correspondence.asSCat P := SimplicialPresheaf.Correspondence.apex P
  have h (x : SimplicialPresheaf.Correspondence.asSCat P) :
      (x ⟶[SSet.{u}] a).KanComplex := by
    change Option (Base S) at x
    cases x with
    | none =>
      change (a ⟶[SSet.{u}] a).KanComplex
      have : IsIso (terminal.from (a ⟶[SSet.{u}] a)) :=
        isIso_of_isTerminal (SimplicialPresheaf.Correspondence.apexHomIsTerminal P)
          terminalIsTerminal _
      exact (rightFibrations_terminal_iff_kanComplex _).1 (rightFibrations.of_isIso _)
    | some x => exact hΦ x
  have hψ : (coherentRealizationAdjunction.homEquiv S.op _) (𝟙 (Base S) ≫ i) =
      baseUnit S ≫ N.map i := by
    rw [Category.id_comp, Adjunction.homEquiv_unit]
  have hl : (coherentRealizationAdjunction.homEquiv (L.obj S.op) _)
      (liftLabel (𝟙 (Base S) ≫ i)) =
        L.map (baseUnit S ≫ N.map i) ≫ (coherentYonedaLiftNerveIso _).hom := by
    rw [liftLabel, Equiv.apply_symm_apply, hψ]
  change ((coherentRealizationAdjunction.homEquiv (L.obj S.op) _)
    (liftLabel (𝟙 (Base S) ≫ i) ≫ coherentRepresentableKanLabel a h) ≫
      (simplicialNerveEnrichmentULiftIso.{u, u + 1} (KanCat.{u}ᵒᵖ)).hom ≫ oppIso.inv) ≫
        oppIso.hom = _
  rw [Adjunction.homEquiv_naturality_right, hl]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [liftedRepresentableNerve, L.map_comp, Category.assoc, liftedNerve_precomp]
  exact congrArg (L.map (baseUnit S) ≫ liftedSimplicialNerveMap ·)
    (correspondencePresheafLabel P hΦ h)

/-- The opposite `S ⟶ N(C[Sᵒᵖ]ᵒᵖ)` of the unit `Sᵒᵖ ⟶ N(C[Sᵒᵖ])`. -/
private abbrev index (S : SSet.{u}) : S ⟶ N.obj (NativeCoherentOpposite.O (Base S)) :=
  (opFunctorCompOpFunctorIso.app S).inv ≫ O.map (baseUnit S) ≫ (reversedNerveIso (Base S)).hom

/-- The diagram of a presheaf in covariant form. -/
private theorem preimage_diagram (Φ : SimplicialPresheafDiagram (Base S))
    (hΦ : ∀ x, (Φ.presheaf.value x).KanComplex) :
    O.map (L.map (index S) ≫ liftedSimplicialNerveMap (kanLabel Φ.presheaf hΦ)) =
      coherentKanOppositeSpacesDiagram (𝟙 _) Φ hΦ := by
  apply (cancel_mono oppIso.hom).1
  refine Eq.trans ?_ (diagram_label Φ hΦ).symm
  refine Eq.trans ?_ (reversedPresheaf_from_label (baseUnit S)
    (coherentKanPresheafLabel Φ.presheaf hΦ))
  rfl

/-- Every diagram of spaces of small shape is the nerve of a simplicial presheaf of Kan
complexes. -/
private theorem exists_presheaf (F : L.obj S ⟶ spaces.{u}) :
    ∃ (Φ : SimplicialPresheafDiagram (Base S)) (hΦ : ∀ x, (Φ.presheaf.value x).KanComplex),
      coherentKanOppositeSpacesDiagram (𝟙 _) Φ hΦ = O.map F := by
  let b : L.obj S.op ⟶ SimplicialNerve (KanCat.{u}ᵒᵖ) := O.map F ≫ oppIso.hom
  refine ⟨⟨underlyingPresheaf (initialDiagramLabel b)⟩, underlyingPresheaf_kan _, ?_⟩
  apply (cancel_mono oppIso.hom).1
  refine (diagram_label _ _).trans ?_
  exact (congrArg (L.map (baseUnit S) ≫ liftedSimplicialNerveMap ·)
    (underlyingPresheaf_label _)).trans (initialDiagramLabel_nerve b)

/-- A weak equivalence between presheaves of Kan complexes gives an equivalence of diagrams. -/
private theorem areHomotopic_of_transformation {Φ Ψ : SimplicialPresheafDiagram (Base S)}
    (hΦ : ∀ x, (Φ.presheaf.value x).KanComplex) (hΨ : ∀ x, (Ψ.presheaf.value x).KanComplex)
    (α : Φ ⟶ Ψ)
    (hα : ∀ x, simplicialGeometricWeakEquivalences (SimplicialPresheafDiagram.component α x))
    {F G : L.obj S ⟶ spaces.{u}} (hF : O.map F = coherentKanOppositeSpacesDiagram (𝟙 _) Φ hΦ)
    (hG : O.map G = coherentKanOppositeSpacesDiagram (𝟙 _) Ψ hΨ) : AreHomotopic F G := by
  have h := AreHomotopic.comp_left (L.map (index S)) (kanLabelPrism_homotopic hΦ hΨ α hα)
  rwa [O.map_injective ((preimage_diagram Φ hΦ).trans hF.symm),
    O.map_injective ((preimage_diagram Ψ hΨ).trans hG.symm)] at h

private theorem replacement_square {H X X' Y Y' : SSet.{u}} (a : H ⊗ X ⟶ Y) (a' : H ⊗ X' ⟶ Y')
    (f : X ⟶ X') (g : Y ⟶ Y') (h : a ≫ g = H ◁ f ≫ a') :
    (strength H X ≫ kanReplacementFunctor.map a) ≫ kanReplacementFunctor.map g =
      H ◁ kanReplacementFunctor.map f ≫ strength H X' ≫ kanReplacementFunctor.map a' := by
  rw [Category.assoc, ← Functor.map_comp, h, ← id_tensorHom, ← id_tensorHom,
    strength_naturality_assoc, Functor.map_comp]

/-- The pointwise Kan replacement of a transformation of simplicial presheaves. -/
private def replacementMap {B : SmallSimplicialCategory.{u}} {Φ Ψ : SimplicialPresheafDiagram B}
    (α : Φ ⟶ Ψ) : Φ.kanReplacement ⟶ Ψ.kanReplacement :=
  SimplicialPresheaf.Transformation.ofAction
    (fun x ↦ kanReplacementFunctor.map (SimplicialPresheafDiagram.component α x)) (fun x y ↦ by
      have h (P : SimplicialPresheaf B) : P.pointwiseKanReplacement.action x y =
          P.pointwiseKanReplacementAction x y := SimplicialPresheaf.ofAction_action _ _ _ _ x y
      change Φ.presheaf.pointwiseKanReplacement.action x y ≫ _ =
        _ ≫ Ψ.presheaf.pointwiseKanReplacement.action x y
      rw [h, h]
      exact replacement_square _ _ _ _
        (SimplicialPresheaf.Transformation.action_naturality α x y))

private theorem replacementMap_component {B : SmallSimplicialCategory.{u}}
    {Φ Ψ : SimplicialPresheafDiagram B} (α : Φ ⟶ Ψ) (x : B) :
    SimplicialPresheafDiagram.component (replacementMap α) x =
      kanReplacementFunctor.map (SimplicialPresheafDiagram.component α x) :=
  SimplicialPresheaf.Transformation.mapValue_ofAction _ _ _

private instance : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

private theorem replacementMap_weakEquivalence {B : SmallSimplicialCategory.{u}}
    {Φ Ψ : SimplicialPresheafDiagram B} (α : Φ ⟶ Ψ) (x : B)
    (h : simplicialGeometricWeakEquivalences (SimplicialPresheafDiagram.component α x)) :
    simplicialGeometricWeakEquivalences
      (SimplicialPresheafDiagram.component (replacementMap α) x) := by
  have hΦ := Φ.kanReplacementUnit_component_weakEquivalence x
  have hΨ := Ψ.kanReplacementUnit_component_weakEquivalence x
  apply simplicialGeometricWeakEquivalences.of_precomp _ _ hΦ
  rw [replacementMap_component, SimplicialPresheafDiagram.kanReplacementUnit_component]
  rw [SimplicialPresheafDiagram.kanReplacementUnit_component] at hΨ
  exact (cgGeometricRealizationAdjunction.unit.naturality
    (SimplicialPresheafDiagram.component α x)) ▸
      simplicialGeometricWeakEquivalences.comp_mem _ _ h hΨ

/-- If a map from a right fibration to an unstraightening is an equivalence on a fibre, then its
adjoint is a weak equivalence at the corresponding object. -/
private theorem adjunct_weakEquivalence {R Y : SSet.{u}} (q : Y ⟶ R) (hq : rightFibrations q)
    (Φ : SimplicialPresheafDiagram (coherentRealization.obj R))
    (hΦ : ∀ x, (Φ.presheaf.value x).KanComplex)
    (α : (coherentStraighteningFunctor (𝟙 _)).obj (Over.mk q) ⟶ Φ) (s : R _⦋0⦌)
    (h : simplicialGeometricWeakEquivalences (coherentFirstFiberMap s
      ((coherentStraighteningAdjunction (𝟙 _)).homEquiv (Over.mk q) Φ α))) :
    simplicialGeometricWeakEquivalences (SimplicialPresheafDiagram.component α
      (coherentUnstraighteningLabel (𝟙 _) s)) := by
  let j := (coherentUnstraighteningFunctorFiberIso (𝟙 _) Φ s).hom
  have hj : simplicialGeometricWeakEquivalences j := MorphismProperty.of_isIso _ _
  let : (Φ.presheaf.value (coherentUnstraighteningLabel (𝟙 _) s)).KanComplex := hΦ _
  have h' := (coherentRightMappingAdjunction_geometricWeakEquivalence_iff _).2
    (simplicialGeometricWeakEquivalences.comp_mem _ _ h hj)
  rw [coherentFirstFiberComparison_comp] at h'
  exact simplicialGeometricWeakEquivalences.of_precomp _ _
    (simplicialGeometricWeakEquivalences_coherentFirstFiberComparison q hq s) h'

private theorem label_surjective {R : SSet.{u}} :
    Function.Surjective (coherentUnstraighteningLabel (𝟙 (coherentRealization.obj R))) :=
  fun x ↦ ⟨coherentRealizationObjectsIso.hom.app R x,
    ConcreteCategory.congr_hom (coherentRealizationObjectsIso.hom_inv_id_app R) x⟩

end Presheaves

section Uniqueness

variable {X S : SSet.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- The pullback of pointed spaces along a diagram given by a presheaf. -/
private def pointedPullbackIso (F : L.obj S ⟶ spaces.{u})
    (Φ : SimplicialPresheafDiagram (Base S)) (hΦ : ∀ x, (Φ.presheaf.value x).KanComplex)
    (hF : coherentKanOppositeSpacesDiagram (𝟙 _) Φ hΦ = O.map F) :
    (reverseLift S).obj ((coherentUnstraighteningFunctor (𝟙 _)).obj Φ) ≅
      Over.mk (pullback.snd pointedSpacesProjection F) := by
  let e := coherentKanOppositeSpacesDiagramIso (𝟙 _) Φ hΦ
  rw [hF] at e
  exact (reverseLarge S).mapIso e ≪≫ reverseCoherentPointedIso F ≪≫
    coherentPointedLeftUnstraighteningIso F

private theorem reverseLift_full {P Q : Over S.op}
    (f : (reverseLift S).obj P ⟶ (reverseLift S).obj Q) :
    ∃ g : P ⟶ Q, (reverseLift S).map g = f := by
  let hR : (O.{u} ⋙ L).FullyFaithful :=
    (Functor.FullyFaithful.ofFullyFaithful O.{u}).comp fullyFaithfulSSetULift
  let g := hR.preimage f.left
  have hg : (O.{u} ⋙ L).map g = f.left := hR.map_preimage _
  refine ⟨Over.homMk g (hR.map_injective ?_), Over.OverMorphism.ext hg⟩
  rw [Functor.map_comp, hg]
  exact (cancel_mono (L.map (opFunctorCompOpFunctorIso.app S).hom)).1
    ((Category.assoc _ _ _).trans (Over.w f))

/-- **The classifying diagram is unique.** Let `p : X ⟶ S` be a small left fibration and let
`F : S ⟶ spaces` be a diagram. If there is a map over `S` from `X` to the pullback of pointed spaces
along `F` which is a weak homotopy equivalence on each fibre, then `F` is equivalent to the
classifying diagram of `p` in the infinity-category of diagrams. -/
theorem areHomotopic_smallLeftFibrationDiagram (p : X ⟶ S) (hp : leftFibrations p)
    (F : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ spaces.{u})
    (v : Over.mk ((SSet.uliftFunctor.{u + 1, u}).map p) ⟶
      Over.mk (pullback.snd pointedSpacesProjection F))
    (hv : ∀ t : (Δ[0] : SSet.{u + 1}) ⟶ _,
      simplicialGeometricWeakEquivalences ((Over.pullback t).map v).left) :
    AreHomotopic F (smallLeftFibrationDiagram p) := by
  obtain ⟨Φ, hΦ, hF⟩ := exists_presheaf F
  have hq := (leftFibrations_iff_op_rightFibrations p).1 hp
  obtain ⟨m, hm⟩ := reverseLift_full
    ((originalMapIso p).inv ≫ v ≫ (pointedPullbackIso F Φ hΦ hF).inv)
  let A := coherentStraighteningAdjunction (𝟙 (Base S))
  let α := (A.homEquiv (Over.mk (O.map p)) Φ).symm m
  have hα (x : Base S) :
      simplicialGeometricWeakEquivalences (SimplicialPresheafDiagram.component α x) := by
    obtain ⟨s, rfl⟩ := label_surjective x
    apply adjunct_weakEquivalence (O.map p) hq Φ hΦ α s
    rw [Equiv.apply_symm_apply]
    apply (reverseLiftFiberMap_iff m (SSet.const s)).1
    rw [hm, Functor.map_comp, Functor.map_comp, Over.comp_left, Over.comp_left,
      simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso,
      simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso]
    exact hv _
  let G : L.obj S ⟶ spaces.{u} := O.preimage (coherentKanOppositeSpacesDiagram (𝟙 _)
    Φ.kanReplacement Φ.kanReplacement_value_kanComplex)
  have hG : O.map G = _ := O.map_preimage _
  exact (areHomotopic_of_transformation hΦ Φ.kanReplacement_value_kanComplex
    Φ.kanReplacementUnit Φ.kanReplacementUnit_component_weakEquivalence hF.symm hG).trans
    (areHomotopic_of_transformation _ _ (replacementMap α)
      (fun x ↦ replacementMap_weakEquivalence α x (hα x))
      (smallLeftFibrationDiagram_op p) hG).symm

end Uniqueness

end

end HigherToposTheory
