module

public import HigherToposTheory.Chapter5.AdjointCompactObjects
public import HigherToposTheory.Chapter5.ProductColimits
import HigherToposTheory.Chapter5.CardinalFilteredColimitLimits
import HigherToposTheory.Chapter5.KanEnrichedProducts
import HigherToposTheory.Chapter5.FilteredCofinalPoset.StageCompatibleMap
import HigherToposTheory.Chapter4.StrictFilteredRightCones
import HigherToposTheory.Chapter4.CofinalityColimitCharacterization
import HigherToposTheory.Chapter2.CovariantQuillenBaseChange
import all HigherToposTheory.Chapter4.ClassifiedLeftFibrationColimits
import all HigherToposTheory.Chapter5.AdjointCompactObjects
import all HigherToposTheory.Chapter3.RelativeNerveQuillen
import LeanFormalizations.InfinityCosmos.SimultaneousPrescribedExtensions

/-!
# Compact objects in products of quasicategories

[HTT Lemma 5.3.4.10, April 2017, printed p. 398](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=416).
Colimits in the original product are computed at each projection. The
compactness assertion uses the product of the original corepresentables and
the comparison from the ordinary filtered colimit of a family of Kan diagrams.
-/

@[expose] public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Cardinal CategoryTheory.Join CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe u v w

namespace HigherToposTheory

noncomputable section

private theorem leftFibrations_productInSlice {I : Type u} {S : SSet.{u}}
    (P : I → Over S) (hP : ∀ i, leftFibrations (P i).hom) :
    leftFibrations (∏ᶜ P).hom := by
  classical
  intro A B i hi
  refine ⟨fun {a b} sq ↦ ?_⟩
  let h : Over.mk (i ≫ b) ⟶ ∏ᶜ P := Over.homMk a sq.w
  have exists_lift (j : I) : ∃ t : B ⟶ (P j).left,
      i ≫ t = (h ≫ Pi.π P j).left ∧ t ≫ (P j).hom = b := by
    let : HasLiftingProperty i (P j).hom := hP j i hi
    have sqj : CommSq (h ≫ Pi.π P j).left i (P j).hom b := ⟨(h ≫ Pi.π P j).w⟩
    exact ⟨sqj.lift, sqj.fac_left, sqj.fac_right⟩
  choose t ht₁ ht₂ using exists_lift
  let g : Over.mk b ⟶ ∏ᶜ P := Pi.lift fun j ↦ Over.homMk (t j) (ht₂ j)
  have hg : (Over.homMk i rfl : Over.mk (i ≫ b) ⟶ Over.mk b) ≫ g = h := by
    apply Pi.hom_ext
    intro j
    rw [Category.assoc, Pi.lift_comp_π]
    exact Over.OverMorphism.ext (ht₁ j)
  exact ⟨⟨⟨g.left, congrArg Over.Hom.left hg, g.w⟩⟩⟩

set_option backward.isDefEq.respectTransparency false in
private theorem covariantHEquivalences_productInSlice {I : Type u} {S : SSet.{u}}
    {P Q : I → Over S} (f : ∀ i, P i ⟶ Q i)
    (hP : ∀ i, leftFibrations (P i).hom) (hQ : ∀ i, leftFibrations (Q i).hom)
    (hf : ∀ i, covariantHEquivalences S (f i)) :
    covariantHEquivalences S (Limits.Pi.map f) := by
  apply (covariantHEquivalences_iff_geometric_vertexFibres _
    (leftFibrations_productInSlice P hP) (leftFibrations_productInSlice Q hQ)).2
  intro v
  let V := Over.pullback v ⋙ Over.forget (Δ[0] : SSet.{u})
  let : (Over.pullback v).IsRightAdjoint := (Over.mapPullbackAdj v).isRightAdjoint
  let : (Over.forget (Δ[0] : SSet.{u})).IsEquivalence :=
    (Over.equivalenceOfIsTerminal stdSimplex.isTerminalObj₀).isEquivalence_functor
  let eP := PreservesProduct.iso V P
  let eQ := PreservesProduct.iso V Q
  have hc : V.map (Limits.Pi.map f) ≫ eQ.hom = eP.hom ≫ Limits.Pi.map (fun i ↦ V.map (f i)) := by
    apply Pi.hom_ext
    intro i
    rw [Category.assoc, show eQ.hom ≫ Pi.π (fun j ↦ V.obj (Q j)) i = V.map (Pi.π Q i) from
      piComparison_comp_π V Q i, ← V.map_comp, Limits.Pi.map_π, V.map_comp,
      Category.assoc, Limits.Pi.map_π, ← Category.assoc,
      show eP.hom ≫ Pi.π (fun j ↦ V.obj (P j)) i = V.map (Pi.π P i) from
        piComparison_comp_π V P i]
  have hKanP (i : I) : (V.obj (P i)).KanComplex := by
    let : (Δ[0] : SSet.{u}).KanComplex :=
      (isFibrant_iff_of_isTerminal (𝟙 (Δ[0] : SSet.{u})) stdSimplex.isTerminalObj₀).2 inferInstance
    exact kanComplex_pullback_of_leftFibrations (P i).hom (hP i) v
  have hKanQ (i : I) : (V.obj (Q i)).KanComplex := by
    let : (Δ[0] : SSet.{u}).KanComplex :=
      (isFibrant_iff_of_isTerminal (𝟙 (Δ[0] : SSet.{u})) stdSimplex.isTerminalObj₀).2 inferInstance
    exact kanComplex_pullback_of_leftFibrations (Q i).hom (hQ i) v
  have hw := simplicialGeometricWeakEquivalences_piMap_of_kan hKanP hKanQ (fun i ↦ V.map (f i))
    (fun i ↦ (covariantHEquivalences_iff_geometric_vertexFibres (f i) (hP i) (hQ i)).1 (hf i) v)
  change simplicialGeometricWeakEquivalences (V.map (Limits.Pi.map f))
  apply (simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ eQ.hom).1
  rw [hc, simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]
  exact hw

private theorem exists_relativeNerveKanComparison {J : Type u} [SmallCategory J]
    (P : Over (nerve J)) :
    ∃ (F : J ⥤ SSet.{u}) (m : P ⟶ relativeNerveFunctor.obj F),
      (∀ j, (F.obj j).KanComplex) ∧ covariantHEquivalences (nerve J) m := by
  let A := RelativeNerve.adjunction (C := J)
  let : ModelCategory (J ⥤ SSet.{u}) := projectiveKanQuillenModelCategory J
  let D := J ⥤ SSet.{u}
  let X := (RelativeNerve.leftAdjointFunctor (C := J)).obj P
  let r := factorizationData (trivialCofibrations D) (fibrations D) (terminal.from X)
  let : Fibration r.p := (fibration_iff _).2 r.hp
  let : IsFibrant (⊤_ D) := (isFibrant_iff_of_isTerminal (𝟙 (⊤_ D)) terminalIsTerminal).2 inferInstance
  let : IsFibrant r.Z := isFibrant_of_fibration r.p
  have hF : ∀ j, (r.Z.obj j).KanComplex := RelativeNerve.kanComplex_obj_of_projectiveFibrant r.Z
  let m := A.homEquiv P r.Z r.i
  refine ⟨r.Z, m, hF, (RelativeNerve.covariantHEquivalences_iff_geometric_mate hF m).2 ?_⟩
  rw [Equiv.symm_apply_apply]
  have hW := (mem_trivialCofibrations_iff r.i).1 r.hi |>.2
  have hf := (weakEquivalence_iff r.i).1 hW
  rw [projectiveKanQuillenModelCategory_geometricWeakEquivalences] at hf
  exact hf

set_option backward.isDefEq.respectTransparency false in
private def coconeOfRightCone {J : Type u} [SmallCategory J]
    (F : OrdinaryRightCone J ⥤ SSet.{u}) : Cocone (OrdinaryRightCone.incl J ⋙ F) where
  pt := F.obj (OrdinaryRightCone.apex J)
  ι :=
    { app := fun j ↦ F.map ((OrdinaryRightCone.apexIsTerminal J).from (Join.left j))
      naturality := by
        intro j k f
        change F.map ((OrdinaryRightCone.incl J).map f) ≫
            F.map ((OrdinaryRightCone.apexIsTerminal J).from (Join.left k)) =
          F.map ((OrdinaryRightCone.apexIsTerminal J).from (Join.left j)) ≫ 𝟙 _
        rw [Category.comp_id, ← F.map_comp]
        exact congrArg F.map ((OrdinaryRightCone.apexIsTerminal J).hom_ext _ _) }

private abbrev restrictionGeometric {S T : SSet.{u}} (i : T ⟶ S) (P : Over S) : Prop :=
  simplicialGeometricWeakEquivalences ((Over.mapPullbackAdj i).counit.app P).left

set_option backward.isDefEq.respectTransparency false in
private theorem geometric_restrict_relativeNerve_iff_colimit_desc {J : Type u} [SmallCategory J]
    [CategoryTheory.IsFiltered J] (F : OrdinaryRightCone J ⥤ SSet.{u})
    (hF : ∀ j, (F.obj j).KanComplex) :
    restrictionGeometric (nerveMap (OrdinaryRightCone.incl J)) (relativeNerveFunctor.obj F) ↔
      simplicialGeometricWeakEquivalences (colimit.desc _ (coconeOfRightCone F)) := by
  let B := OrdinaryRightCone.incl J
  let c := coconeOfRightCone F
  let W := simplicialGeometricWeakEquivalences.{u}
  let : W.HasTwoOutOfThreeProperty := by
    change simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  let e := (isPullback_relativeNerveReindex B F).isoPullback
  let i := pullback.fst (relativeNerveProjection F) (nerveMap B)
  let v := RelativeNerve.terminalEvaluation F (OrdinaryRightCone.apexIsTerminal J)
  have he : e.hom ≫ i = relativeNerveReindex B F := (isPullback_relativeNerveReindex B F).isoPullback_hom_fst
  have hv : W v := simplicialGeometricWeakEquivalences_relativeNerve_terminalEvaluation F hF _
  have hcomp : relativeNerveReindex B F ≫ v = relativeNerveCoconeMap c.ι := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    rcases d with ⟨⟨n⟩⟩
    change _ = (relativeNerveCoconeMap c.ι).app (op ⦋n⦌) x
    erw [relativeNerveCoconeMap_app]
    rfl
  have hcol := simplicialGeometricWeakEquivalences_relativeNerveCoconeMap_of_isColimit
    (colimit.isColimit (B ⋙ F))
  change W i ↔ W (colimit.desc _ c)
  calc
    W i ↔ W (e.hom ≫ i) := (W.cancel_left_of_respectsIso e.hom i).symm
    _ ↔ W ((e.hom ≫ i) ≫ v) := (W.postcomp_iff _ _ hv).symm
    _ ↔ W (relativeNerveCoconeMap (colimit.cocone (B ⋙ F)).ι ≫ colimit.desc _ c) := by
      rw [he, hcomp, relativeNerveCoconeMap_colimit_desc]
    _ ↔ W (colimit.desc _ c) := W.precomp_iff _ _ hcol

set_option backward.isDefEq.respectTransparency false in
private def productKanCocone {I : Type u} {J : Type v} [SmallCategory J]
    {F : I → J ⥤ SSet.{u}} (c : ∀ i, Cocone (F i)) : Cocone (∏ᶜ F) where
  pt := ∏ᶜ fun i ↦ (c i).pt
  ι :=
    { app := fun j ↦ Pi.lift fun i ↦ (Pi.π F i).app j ≫ (c i).ι.app j
      naturality := by
        intro j k f
        apply Pi.hom_ext
        intro i
        change (((∏ᶜ F).map f) ≫ Pi.lift (fun i ↦ (Pi.π F i).app k ≫ (c i).ι.app k)) ≫ _ =
          (Pi.lift (fun i ↦ (Pi.π F i).app j ≫ (c i).ι.app j) ≫ 𝟙 _) ≫ _
        rw [Category.comp_id, Category.assoc]
        have h (a : J) :
            Pi.lift (fun i ↦ (Pi.π F i).app a ≫ (c i).ι.app a) ≫ Pi.π (fun i ↦ (c i).pt) i =
              (Pi.π F i).app a ≫ (c i).ι.app a := Pi.lift_comp_π _ _
        rw [h, h, ← Category.assoc, NatTrans.naturality, Category.assoc, Cocone.w] }

set_option backward.isDefEq.respectTransparency false in
private theorem productKanCocone_desc {I : Type u} {J : Type v} [SmallCategory J]
    {κ : Cardinal.{v}} [Fact κ.IsRegular] [IsCardinalFiltered J κ]
    [HasColimitsOfShape J (Type u)] (hI : HasCardinalLT I κ)
    {F : I → J ⥤ SSet.{u}} (c : ∀ i, Cocone (F i)) :
    colimit.desc _ (productKanCocone c) =
      (cardinalFilteredSimplicialColimProductIso hI F).hom ≫ Limits.Pi.map (fun i ↦ colimit.desc _ (c i)) := by
  apply colimit.hom_ext
  intro j
  apply Pi.hom_ext
  intro i
  rw [colimit.ι_desc]
  change Pi.lift (fun i ↦ (Pi.π F i).app j ≫ (c i).ι.app j) ≫ _ = _
  refine (Pi.lift_comp_π _ _).trans ?_
  symm
  simp only [Category.assoc, Limits.Pi.map_π, cardinalFilteredSimplicialColimProductIso_ι_π_assoc,
    colimit.ι_desc]

private theorem geometric_colimit_desc_productKanCocone {I : Type u} {J : Type u} [SmallCategory J]
    {κ : Cardinal.{u}} [Fact κ.IsRegular] [IsCardinalFiltered J κ]
    (hI : HasCardinalLT I κ) {F : I → J ⥤ SSet.{u}} (c : ∀ i, Cocone (F i))
    (hF : ∀ i j, ((F i).obj j).KanComplex) (hC : ∀ i, (c i).pt.KanComplex)
    (h : ∀ i, simplicialGeometricWeakEquivalences (colimit.desc _ (c i))) :
    simplicialGeometricWeakEquivalences (colimit.desc _ (productKanCocone c)) := by
  rw [productKanCocone_desc hI]
  apply simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences.of_isIso _)
  let : CategoryTheory.IsFiltered J := isFiltered_of_isCardinalFiltered J κ
  exact simplicialGeometricWeakEquivalences_piMap_of_kan
    (fun i ↦ kanComplex_colimit_of_filtered (F i) (hF i)) hC _ h

set_option backward.isDefEq.respectTransparency false in
private theorem geometric_colimit_desc_rightConeProduct {I J : Type u} [SmallCategory J]
    {κ : Cardinal.{u}} [Fact κ.IsRegular] [IsCardinalFiltered J κ]
    (hI : HasCardinalLT I κ) (F : I → OrdinaryRightCone J ⥤ SSet.{u})
    (hF : ∀ i j, ((F i).obj j).KanComplex)
    (h : ∀ i, simplicialGeometricWeakEquivalences (colimit.desc _ (coconeOfRightCone (F i)))) :
    simplicialGeometricWeakEquivalences (colimit.desc _ (coconeOfRightCone (∏ᶜ F))) := by
  let V := (Functor.whiskeringLeft J (OrdinaryRightCone J) SSet.{u}).obj (OrdinaryRightCone.incl J)
  let E := (evaluation (OrdinaryRightCone J) SSet.{u}).obj (OrdinaryRightCone.apex J)
  let c := fun i ↦ coconeOfRightCone (F i)
  let d := coconeOfRightCone (∏ᶜ F)
  let eV := PreservesProduct.iso V F
  let eE := PreservesProduct.iso E F
  have hcomp : colimit.desc _ d ≫ eE.hom = colim.map eV.hom ≫ colimit.desc _ (productKanCocone c) := by
    apply colimit.hom_ext
    intro j
    apply Pi.hom_ext
    intro i
    simp only [Category.assoc, colimit.ι_desc_assoc, colimit.ι_map_assoc]
    rw [show eE.hom ≫ Pi.π (fun i ↦ E.obj (F i)) i = (Pi.π F i).app (OrdinaryRightCone.apex J) from
      piComparison_comp_π E F i]
    have hι : colimit.ι (∏ᶜ fun i ↦ V.obj (F i)) j ≫ colimit.desc _ (productKanCocone c) =
        (productKanCocone c).ι.app j := colimit.ι_desc _ _
    rw [← Category.assoc (colimit.ι _ j), hι]
    have hp : (productKanCocone c).ι.app j ≫ Pi.π (fun i ↦ E.obj (F i)) i =
        (Pi.π (fun i ↦ V.obj (F i)) i).app j ≫ (c i).ι.app j := Pi.lift_comp_π _ _
    rw [hp, ← Category.assoc, show eV.hom.app j ≫ (Pi.π (fun i ↦ V.obj (F i)) i).app j =
      (Pi.π F i).app (Join.left j) from NatTrans.congr_app (piComparison_comp_π V F i) j]
    exact (NatTrans.naturality (Pi.π F i) ((OrdinaryRightCone.apexIsTerminal J).from (Join.left j)))
  apply (simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ eE.hom).1
  rw [hcomp, simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]
  exact geometric_colimit_desc_productKanCocone hI c
    (fun i j ↦ hF i (Join.left j)) (fun i ↦ hF i (OrdinaryRightCone.apex J)) h

set_option backward.isDefEq.respectTransparency false in
private theorem geometric_restrict_productInSlice_nerve {I J : Type u} [SmallCategory J]
    {κ : Cardinal.{u}} [Fact κ.IsRegular] [IsCardinalFiltered J κ]
    (hI : HasCardinalLT I κ) (P : I → Over (nerve (OrdinaryRightCone J)))
    (hP : ∀ i, leftFibrations (P i).hom)
    (h : ∀ i, restrictionGeometric (nerveMap (OrdinaryRightCone.incl J)) (P i)) :
    restrictionGeometric (nerveMap (OrdinaryRightCone.incl J)) (∏ᶜ P) := by
  let a := nerveMap (OrdinaryRightCone.incl J)
  let : CategoryTheory.IsFiltered J := isFiltered_of_isCardinalFiltered J κ
  choose F m hF hm using fun i ↦ exists_relativeNerveKanComparison (P i)
  let R := relativeNerveFunctor (C := OrdinaryRightCone J)
  let Q := fun i ↦ R.obj (F i)
  have hQ (i : I) : leftFibrations (Q i).hom := leftFibrations_relativeNerveProjection (F i) (hF i)
  have hc (i : I) : simplicialGeometricWeakEquivalences (colimit.desc _ (coconeOfRightCone (F i))) :=
    (geometric_restrict_relativeNerve_iff_colimit_desc (F i) (hF i)).1
      ((geometric_restriction_iff_of_covariantHEquivalences a
        (m i) (hP i) (hQ i) (hm i)).1 (h i))
  apply (geometric_restriction_iff_of_covariantHEquivalences a
    (Limits.Pi.map m) (leftFibrations_productInSlice P hP) (leftFibrations_productInSlice Q hQ)
    (covariantHEquivalences_productInSlice m hP hQ hm)).2
  let : R.IsRightAdjoint := (RelativeNerve.adjunction (C := OrdinaryRightCone J)).isRightAdjoint
  let e := PreservesProduct.iso R F
  have hprod j : ((∏ᶜ F).obj j).KanComplex := by
    let ev := (evaluation (OrdinaryRightCone J) SSet.{u}).obj j
    let e := PreservesProduct.iso ev F
    have hkan := kanComplex_pi _ (fun i ↦ hF i j)
    let : (∏ᶜ fun i ↦ ev.obj (F i)).KanComplex := hkan
    exact (isFibrant_iff_of_isTerminal (e.hom ≫ terminal.from _) terminalIsTerminal).2 inferInstance
  have he := leftFibrations_relativeNerveProjection (∏ᶜ F) hprod
  exact ((LeftFibrationCovariantZigzag.of_iso e.symm he).geometric_restriction_iff a).2
    ((geometric_restrict_relativeNerve_iff_colimit_desc (∏ᶜ F) hprod).2
      (geometric_colimit_desc_rightConeProduct hI F hF hc))

set_option backward.isDefEq.respectTransparency false in
private theorem restrictionGeometric_overMapIso {B S T : SSet.{u}} (e : B ≅ S)
    (i : T ⟶ B) (P : Over S) :
    restrictionGeometric i ((Over.map e.inv).obj P) ↔ restrictionGeometric (i ≫ e.hom) P := by
  let hP : IsPullback (𝟙 P.left) (P.hom ≫ e.inv) P.hom e.hom :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  let h := (IsPullback.of_hasPullback (P.hom ≫ e.inv) i).paste_horiz hP
  have h' : IsPullback (pullback.fst (P.hom ≫ e.inv) i)
      (pullback.snd (P.hom ≫ e.inv) i) P.hom (i ≫ e.hom) := by
    simpa only [Category.comp_id] using h
  let e' := h'.isoPullback
  change simplicialGeometricWeakEquivalences (pullback.fst (P.hom ≫ e.inv) i) ↔
    simplicialGeometricWeakEquivalences (pullback.fst P.hom (i ≫ e.hom))
  rw [← h'.isoPullback_hom_fst, simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]

set_option backward.isDefEq.respectTransparency false in
private theorem geometric_restrict_productInSlice_ordinaryCone {I J : Type u} [SmallCategory J]
    {κ : Cardinal.{u}} [Fact κ.IsRegular] [IsCardinalFiltered J κ]
    (hI : HasCardinalLT I κ) (P : I → Over (simplicialRightCone (nerve J)))
    (hP : ∀ i, leftFibrations (P i).hom)
    (h : ∀ i, restrictionGeometric (simplicialRightConeDiagram.app (nerve J)) (P i)) :
    restrictionGeometric (simplicialRightConeDiagram.app (nerve J)) (∏ᶜ P) := by
  let e := OrdinaryRightCone.nerveIso J
  let a := nerveMap (OrdinaryRightCone.incl J)
  let V := Over.map e.inv
  let Q := fun i ↦ V.obj (P i)
  have ha : a ≫ e.hom = simplicialRightConeDiagram.app (nerve J) := OrdinaryRightCone.nerveIso_hom_base J
  have hQ (i : I) : leftFibrations (Q i).hom :=
    leftFibrations.comp_mem _ _ (hP i) (leftFibrations.of_isIso e.inv)
  have hq (i : I) : restrictionGeometric a (Q i) :=
    (restrictionGeometric_overMapIso e a (P i)).2 (ha ▸ h i)
  have hg := geometric_restrict_productInSlice_nerve hI Q hQ hq
  let eQ := PreservesProduct.iso V P
  have hz := LeftFibrationCovariantZigzag.of_iso eQ (leftFibrations_productInSlice Q hQ)
  have hw := (hz.geometric_restriction_iff a).2 hg
  simpa only [ha] using (restrictionGeometric_overMapIso e a (∏ᶜ P)).1 hw

set_option backward.isDefEq.respectTransparency false in
private def compactSliceProductIso {I : Type u} {C : I → SSet.{u}} {A S : SSet.{u}}
    (p : A ⟶ ∏ᶜ C) (q : S ⟶ ∏ᶜ C) :
    sliceRestriction p q ≅ ∏ᶜ fun i ↦ sliceRestriction (p ≫ Pi.π C i) (q ≫ Pi.π C i) := by
  let p' := fun i ↦ p ≫ Pi.π C i
  let P := sliceRestriction p q
  let Q := fun i ↦ sliceRestriction (p' i) (q ≫ Pi.π C i)
  let U := simplicialUndercategory p
  let U' := fun i ↦ simplicialUndercategory (p' i)
  let e : U ≅ ∏ᶜ U' := simplicialUndercategoryPiIso p
  let d := fun i ↦ simplicialUndercategoryProjection (p' i)
  let π := simplicialUndercategoryProjection p
  have he (i : I) : e.hom ≫ Pi.π U' i ≫ d i = π ≫ Pi.π C i := by
    have hh := simplicialUndercategoryHomEquiv_postcomp p (Pi.π C i) (𝟙 U)
    rw [Category.id_comp] at hh
    rw [← Category.assoc, show e.hom ≫ Pi.π U' i = simplicialUndercategoryPostcomp p (Pi.π C i)
      from simplicialUndercategoryPiIso_hom_π p i, simplicialUndercategoryProjection_homEquiv,
      hh, ← Category.assoc]
    have hπ := simplicialUndercategoryProjection_homEquiv p (𝟙 U)
    rw [Category.id_comp] at hπ
    exact congrArg (· ≫ Pi.π C i) hπ.symm
  let f (i : I) : P ⟶ Q i := Over.homMk (pullback.lift (pullback.fst _ _ ≫ e.hom ≫ Pi.π U' i)
    P.hom (by
      change (pullback.fst π q ≫ e.hom ≫ Pi.π U' i) ≫ d i = pullback.snd π q ≫ (q ≫ Pi.π C i)
      rw [Category.assoc, Category.assoc, he i, ← Category.assoc, pullback.condition, Category.assoc]))
    (pullback.lift_snd ..)
  let ι := Fan.mk P f
  let assemble (s : Fan Q) : s.pt.left ⟶ U :=
    Pi.lift (fun i ↦ (s.proj i).left ≫ pullback.fst (d i) (q ≫ Pi.π C i)) ≫ e.inv
  have hproj (s : Fan Q) (i : I) : assemble s ≫ e.hom ≫ Pi.π U' i =
      (s.proj i).left ≫ pullback.fst (d i) (q ≫ Pi.π C i) := by
    change (Pi.lift (fun i ↦ (s.proj i).left ≫ pullback.fst (d i) (q ≫ Pi.π C i)) ≫
      e.inv) ≫ e.hom ≫ _ = _
    rw [Category.assoc, Iso.inv_hom_id_assoc]
    exact Pi.lift_comp_π _ _
  have ha (s : Fan Q) : assemble s ≫ π = s.pt.hom ≫ q := by
    apply Pi.hom_ext
    intro i
    calc
      (assemble s ≫ π) ≫ Pi.π C i = (assemble s ≫ e.hom ≫ Pi.π U' i) ≫ d i := by
        simp only [Category.assoc, he i]
      _ = (s.pt.hom ≫ q) ≫ Pi.π C i := by
        have hw : (s.proj i).left ≫ pullback.snd (d i) (q ≫ Pi.π C i) = s.pt.hom := (s.proj i).w
        rw [hproj s i, Category.assoc, pullback.condition, ← Category.assoc, hw, Category.assoc]
  let lift (s : Fan Q) : s.pt ⟶ P :=
    Over.homMk (pullback.lift (assemble s) s.pt.hom (ha s)) (pullback.lift_snd ..)
  have hlift (s : Fan Q) (i : I) : lift s ≫ f i = s.proj i := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · simp only [Over.comp_left, lift, f, Over.homMk_left, Category.assoc, pullback.lift_fst,
        pullback.lift_fst_assoc]
      exact hproj s i
    · exact (lift s ≫ f i).w.trans (s.proj i).w.symm
  have hlim : IsLimit ι := Fan.IsLimit.mk ι lift hlift fun s m hm ↦ by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · rw [show (lift s).left ≫ pullback.fst π q = assemble s from pullback.lift_fst ..]
      apply (cancel_mono e.hom).1
      apply Pi.hom_ext
      intro i
      rw [Category.assoc (assemble s) e.hom, hproj s i]
      have hf : (f i).left ≫ pullback.fst (d i) (q ≫ Pi.π C i) =
          pullback.fst π q ≫ e.hom ≫ Pi.π U' i := pullback.lift_fst ..
      rw [Category.assoc (m.left ≫ pullback.fst π q) e.hom, Category.assoc m.left, ← hf,
        ← Category.assoc, ← Over.comp_left]
      exact congrArg (fun g : s.pt ⟶ Q i ↦ g.left ≫ pullback.fst (d i) (q ≫ Pi.π C i)) (hm i)
    · exact m.w.trans (lift s).w.symm
  exact hlim.conePointUniqueUpToIso (productIsProduct Q)

set_option backward.isDefEq.respectTransparency false in
private theorem compactTestCone_reindex {J K C : SSet.{u}} (f : J ⟶ K)
    (x : C _⦋0⦌) (c : simplicialRightCone K ⟶ C) :
    compactTestCone x (simplicialRightConeFunctor.map f ≫ c) =
      simplicialRightConeFunctor.map ((SSet.uliftFunctor.{u + 1, u}).map f) ≫ compactTestCone x c := by
  let L := SSet.uliftFunctor.{u + 1, u}
  have h : L.map (simplicialRightConeFunctor.map f) ≫ (uliftJoinStdIso.{u,u + 1} K ⦋0⦌).hom =
      (uliftJoinStdIso.{u,u + 1} J ⦋0⦌).hom ≫ simplicialRightConeFunctor.map (L.map f) := by
    change L.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (f ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫ _ = _ ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (L.map f ×ₘ 𝟙 (Δ[0] : SSet.{u + 1}))
    simp only [uliftJoinStdIso, Iso.trans_hom, Functor.mapIso_hom]
    have hj := uliftJoinIso_naturality.{u,u + 1} f (𝟙 (Δ[0] : SSet.{u}))
    rw [← Category.assoc, show L.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫
      (uliftJoinIso K Δ[0]).hom = _ from hj, Category.assoc, Category.assoc,
      ← Functor.map_comp, ← Functor.map_comp]
    apply congrArg ((uliftJoinIso.{u,u + 1} J Δ[0]).hom ≫ ·)
    apply congrArg LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
    change (L.map f ≫ 𝟙 _ ×ₘ L.map (𝟙 (Δ[0] : SSet.{u})) ≫ (uliftStdIso ⦋0⦌).hom) =
      (𝟙 _ ≫ L.map f ×ₘ (uliftStdIso ⦋0⦌).hom ≫ 𝟙 _)
    rw [Category.comp_id, Category.id_comp, Category.comp_id,
      show L.map (𝟙 (Δ[0] : SSet.{u})) = 𝟙 _ from L.map_id _, Category.id_comp]
  let e := uliftJoinStdIso.{u,u + 1} J ⦋0⦌
  let e' := uliftJoinStdIso.{u,u + 1} K ⦋0⦌
  have hinv : e.inv ≫ L.map (simplicialRightConeFunctor.map f) =
      simplicialRightConeFunctor.map (L.map f) ≫ e'.inv := by
    apply (cancel_mono e'.hom).1
    rw [Category.assoc, h, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simp only [compactTestCone, Functor.map_comp, Category.assoc]
  exact congrArg (· ≫ L.map c ≫ printedCovariantYonedaRestriction x) hinv

private theorem isCardinalFiltered_of_poset_condition {J : Type u} [PartialOrder J] {κ : Cardinal.{u}}
    [Fact κ.IsRegular] (h : ∀ U : Set J, HasCardinalLT U κ → ∃ b : J, ∀ a ∈ U, a ≤ b) :
    IsCardinalFiltered J κ where
  nonempty_cocone F hF := by
    have hs := (hasCardinalLT_of_hasCardinalLT_arrow hF).of_surjective
      (Set.rangeFactorization F.obj) Set.rangeFactorization_surjective
    obtain ⟨b, hb⟩ := h (Set.range F.obj) hs
    exact ⟨Cocone.mk b
      { app := fun j ↦ homOfLE (hb _ ⟨j, rfl⟩)
        naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }⟩

/-- The product has all small filtered colimits, with the size bound of the
factor categories, and they are computed by the actual projections. -/
theorem hasSmallKappaFilteredColimits_pi {I : Type u} {C : I → SSet.{u}}
    {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    (h : ∀ i, HasSmallKappaFilteredColimits.{u, v, w} (C i) κ) :
    HasSmallKappaFilteredColimits.{u, v, w} (∏ᶜ C) κ where
  isRegular := hκ
  quasicategory := quasicategory_pi_of_factors fun i ↦ (h i).quasicategory
  exists_colimit {K} _ hK p := by
    choose c hc hcol using fun i ↦ (h i).exists_colimit hK (p ≫ Pi.π C i)
    refine ⟨Pi.lift c, ?_, (isColimitDiagram_pi_iff _).2 fun i ↦ ?_⟩
    · apply Pi.hom_ext
      intro i
      rw [Category.assoc, Pi.lift_comp_π, hc i]
    · exact (congrArg (fun q : simplicialRightCone K ⟶ C i ↦ IsColimitDiagram q)
        (Pi.lift_comp_π c i)).mpr (hcol i)


-- The strict product calculation needs a regular bound in the ambient simplicial
-- universe. The original compactness tests still use the supplied cardinal `κ`.
private theorem exists_ambient_product_bound {I : Type u} {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) (hI : HasCardinalLT I κ) :
    ∃ τ : Cardinal.{u}, τ.IsRegular ∧ HasCardinalLT I τ ∧
      Cardinal.lift.{v} τ ≤ Cardinal.lift.{u} κ := by
  by_cases h : Cardinal.mk I < Cardinal.aleph0
  · exact ⟨Cardinal.aleph0, Cardinal.isRegular_aleph0, (hasCardinalLT_iff_cardinal_mk_lt _ _).2 h,
      by simpa only [Cardinal.lift_aleph0] using hκ.lift.aleph0_le⟩
  · refine ⟨Order.succ (Cardinal.mk I), Cardinal.isRegular_succ (le_of_not_gt h),
      (hasCardinalLT_iff_cardinal_mk_lt _ _).2 (Order.lt_succ _), ?_⟩
    rw [Cardinal.lift_succ]
    exact Order.succ_le_of_lt hI

/-- An object of a `κ`-small product is `κ`-compact if each of its actual
projections is `κ`-compact. The cardinal, ambient category and small-index
bound may lie in distinct universes. -/
theorem isKappaCompactObject_pi_of_projections {I : Type u} {C : I → SSet.{u}}
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) (hI : HasCardinalLT I κ)
    (hC : ∀ i, HasSmallKappaFilteredColimits.{u, v, w} (C i) κ)
    (x : (∏ᶜ C) _⦋0⦌)
    (hx : ∀ i, IsKappaCompactObject.{u, v, w} κ ((Pi.π C i).app (op ⦋0⦌) x)) :
    IsKappaCompactObject.{u, v, w} κ x := by
  let : (∏ᶜ C).Quasicategory := quasicategory_pi_of_factors fun i ↦ (hC i).quasicategory
  refine ⟨hasSmallKappaFilteredColimits_pi hκ hC, ?_⟩
  intro K inst hK c hc
  obtain ⟨τ, hτ, hIτ, hτκ⟩ := exists_ambient_product_bound hκ hI
  have hKτ : IsKappaFiltered K τ := by
    have hLift : IsKappaFiltered K (Cardinal.lift.{u} κ) :=
      (isKappaFiltered_lift_iff K κ).2 hK
    exact (isKappaFiltered_lift_iff K τ).1 (hLift.of_le hτ.lift hτκ)
  let : Fact τ.IsRegular := ⟨hτ⟩
  obtain ⟨J, hJ, i, b, hi⟩ := exists_cofinal_filteredPoset hKτ
  let : IsCardinalFiltered J τ := isCardinalFiltered_of_poset_condition b
  let d := simplicialRightConeFunctor.map i ≫ c
  let p := fun j ↦ (Pi.π C j).app (op ⦋0⦌) x
  let Q := fun j ↦ sliceRestriction (point (p j)) (d ≫ Pi.π C j)
  let a := simplicialRightConeDiagram.app (nerve J)
  have hc' j : IsColimitDiagram (c ≫ Pi.π C j) := (isColimitDiagram_pi_iff c).1 hc j
  have hi' : IsCofinal ((SSet.uliftFunctor.{u + 1, u}).map i) :=
    (isCofinal_cofinalLift_iff i).2 hi
  have hg (j : I) : restrictionGeometric a (Q j) := by
    let : (C j).Quasicategory := (hC j).quasicategory
    apply (compactTestCone_iff_geometric (p j) (d ≫ Pi.π C j)).1
    rw [show d ≫ Pi.π C j = simplicialRightConeFunctor.map i ≫ (c ≫ Pi.π C j) from Category.assoc _ _ _,
      compactTestCone_reindex]
    exact (hi'.isColimitDiagram_reindex_iff (compactTestCone (p j) (c ≫ Pi.π C j))).2
      ((hx j).2 hK _ (hc' j))
  have hQ (j : I) : leftFibrations (Q j).hom := by
    let : (C j).Quasicategory := (hC j).quasicategory
    exact leftFibrations_sliceRestriction (point (p j)) (d ≫ Pi.π C j)
  have hp := geometric_restrict_productInSlice_ordinaryCone hIτ Q hQ hg
  have e : sliceRestriction (point x) d ≅ ∏ᶜ Q := by
    refine (compactSliceProductIso (point x) d).trans ?_
    exact Pi.mapIso fun j ↦ eqToIso (congrArg (fun y ↦ sliceRestriction y (d ≫ Pi.π C j))
      (SSet.const_comp x (Pi.π C j)))
  have hz := LeftFibrationCovariantZigzag.of_iso e (leftFibrations_productInSlice Q hQ)
  have hd : IsColimitDiagram (compactTestCone x d) :=
    (compactTestCone_iff_geometric x d).2 ((hz.geometric_restriction_iff a).2 hp)
  apply (hi'.isColimitDiagram_reindex_iff (compactTestCone x c)).1
  exact (congrArg (fun q ↦ IsColimitDiagram q) (compactTestCone_reindex i x c)).mp hd

/-- HTT Lemma 5.3.4.10. The product has small `κ`-filtered colimits and the
actual projections detect the stated sufficient condition for compactness. -/
theorem hasSmallKappaFilteredColimits_and_isKappaCompactObject_pi
    {I : Type u} {C : I → SSet.{u}} {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) (hI : HasCardinalLT I κ)
    (hC : ∀ i, HasSmallKappaFilteredColimits.{u, v, w} (C i) κ) :
    HasSmallKappaFilteredColimits.{u, v, w} (∏ᶜ C) κ ∧
      ∀ x : (∏ᶜ C) _⦋0⦌,
        (∀ i, IsKappaCompactObject.{u, v, w} κ ((Pi.π C i).app (op ⦋0⦌) x)) →
        IsKappaCompactObject.{u, v, w} κ x :=
  ⟨hasSmallKappaFilteredColimits_pi hκ hC, isKappaCompactObject_pi_of_projections hκ hI hC⟩

end

end HigherToposTheory
