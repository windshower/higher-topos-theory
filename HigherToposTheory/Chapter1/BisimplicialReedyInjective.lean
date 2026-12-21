module

public import HigherToposTheory.Chapter1.BisimplicialMatchingLimits
public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
import HigherToposTheory.Chapter1.CartesianKanMonoidalModel
import HigherToposTheory.Chapter1.DiagramModelStructures
import HigherToposTheory.Chapter1.SimplicialRelativeDegeneracies
import LeanFormalizations.CompleteSegalSpaces.ReedyExternalProductLifting
import LeanFormalizations.CompleteSegalSpaces.ReedyLiftIteration
import Mathlib.AlgebraicTopology.ModelCategory.Transport
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type

/-!
# The Reedy and injective models of bisimplicial sets

[HTT Example A.2.9.21](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=862)
uses the original Kan–Quillen model in the inner simplicial direction.
The three Reedy classes on the actual diagram category identify with the
classes of its native injective model.
-/

public section

open CategoryTheory Limits Opposite HomotopicalAlgebra MonoidalCategory
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.BisimplicialReedy

open LeanFormalizations.CompleteSegalSpaces
  (horizontalColumn relativeLatchingStage IsReedyFibration relativeMatchingMap
    isReedyFibration_iff_reedyGeneratingTrivialCofibrations_rlp simplicialSpaceExternalProduct
    hasLiftingProperty_of_relativeLatching_relativeMatching)

variable {X Y : SimplicialObject SSet.{u}}

/-- Evaluation of a simplicial set at an inner simplex. -/
abbrev innerEvaluation (d : SimplexCategoryᵒᵖ) := (evaluation _ (Type u)).obj d
private abbrev index (n : ℕ) := R.latchingObjects (op ⦋n⦌)
private noncomputable abbrev latchingOf (f : X ⟶ Y) (n : ℕ) := ReedyCategory.rightSieveColimitMap f (index n)

private noncomputable def latchingEvalIso (X : SimplicialObject SSet.{u}) (n : ℕ)
    (d : SimplexCategoryᵒᵖ) :
    (colimit (ReedyCategory.rightSieveDiagram X (index n))).obj d ≅
      colimit (ReedyCategory.rightSieveDiagram (horizontalColumn X d) (index n)) :=
  preservesColimitIso (innerEvaluation.{u} d) _

private theorem latchingEvalIso_inv_ι (X : SimplicialObject SSet.{u}) (n : ℕ)
    (d : SimplexCategoryᵒᵖ) (a : (R.latchingObjects (op ⦋n⦌)).FullSubcategory) :
    colimit.ι (ReedyCategory.rightSieveDiagram (horizontalColumn X d) (index n)) a ≫
      (latchingEvalIso X n d).inv =
        (innerEvaluation.{u} d).map (colimit.ι (ReedyCategory.rightSieveDiagram X (index n)) a) :=
  ι_preservesColimitIso_inv (innerEvaluation.{u} d) _ a

private theorem latchingEvalIso_hom_ι (X : SimplicialObject SSet.{u}) (n : ℕ)
    (d : SimplexCategoryᵒᵖ) (a : (R.latchingObjects (op ⦋n⦌)).FullSubcategory) :
    (innerEvaluation.{u} d).map (colimit.ι (ReedyCategory.rightSieveDiagram X (index n)) a) ≫
      (latchingEvalIso X n d).hom =
        colimit.ι (ReedyCategory.rightSieveDiagram (horizontalColumn X d) (index n)) a :=
  ι_preservesColimitIso_hom (innerEvaluation.{u} d) _ a

private theorem latchingEvalIso_comp (X : SimplicialObject SSet.{u}) (n : ℕ)
    (d : SimplexCategoryᵒᵖ) :
    (innerEvaluation.{u} d).map (ReedyCategory.latchingMap X R (op ⦋n⦌)) =
      (latchingEvalIso X n d).hom ≫ ReedyCategory.latchingMap (horizontalColumn X d) R (op ⦋n⦌) := by
  apply (cancel_epi (latchingEvalIso X n d).inv).1
  rw [Iso.inv_hom_id_assoc]
  apply colimit.hom_ext
  intro a
  change colimit.ι _ a ≫ (latchingEvalIso X n d).inv ≫ (innerEvaluation.{u} d).map (ReedyCategory.latchingMap X R _) = _
  rw [← Category.assoc, latchingEvalIso_inv_ι, ← Functor.map_comp,
    ReedyCategory.latchingMap_ι, ReedyCategory.latchingMap_ι]
  rfl

private theorem latchingEvalIso_natural (f : X ⟶ Y) (n : ℕ) (d : SimplexCategoryᵒᵖ) :
    (latchingOf f n).app d ≫ (latchingEvalIso Y n d).hom =
      (latchingEvalIso X n d).hom ≫ ReedyCategory.rightSieveColimitMap
        (Functor.whiskerRight f (innerEvaluation.{u} d)) (index n) := by
  apply (cancel_epi (latchingEvalIso X n d).inv).1
  rw [Iso.inv_hom_id_assoc]
  apply colimit.hom_ext
  intro a
  change colimit.ι _ a ≫ (latchingEvalIso X n d).inv ≫ (innerEvaluation.{u} d).map (latchingOf f n) ≫ _ = _
  rw [← Category.assoc, latchingEvalIso_inv_ι,
    ← Category.assoc ((innerEvaluation.{u} d).map (colimit.ι _ a)),
    ← Functor.map_comp, ReedyCategory.rightSieveColimitMap_ι]
  erw [Functor.map_comp, Category.assoc, latchingEvalIso_hom_ι, ReedyCategory.rightSieveColimitMap_ι]
  rfl

/-- Evaluating the original relative latching pushout in the inner degree
preserves both its summands and its two gluing maps. -/
noncomputable def relativeLatchingEvaluationIso (f : X ⟶ Y) (n : ℕ) (d : SimplexCategoryᵒᵖ) :
    (pushout (ReedyCategory.latchingMap X R (op ⦋n⦌))
      (ReedyCategory.rightSieveColimitMap f (R.latchingObjects (op ⦋n⦌)))).obj d ≅
      pushout (ReedyCategory.latchingMap (horizontalColumn X d) R (op ⦋n⦌))
        (ReedyCategory.rightSieveColimitMap (Functor.whiskerRight f (innerEvaluation.{u} d)) (R.latchingObjects (op ⦋n⦌))) :=
  (PreservesPushout.iso (innerEvaluation.{u} d) _ _).symm ≪≫
    asIso (pushout.map _ _ _ _ (𝟙 _) (latchingEvalIso Y n d).hom (latchingEvalIso X n d).hom
      (by simpa only [Category.comp_id] using latchingEvalIso_comp X n d)
      (latchingEvalIso_natural f n d))

/-- The evaluation comparison commutes with the original relative map. -/
@[reassoc]
theorem relativeLatchingEvaluationIso_comp (f : X ⟶ Y) (n : ℕ) (d : SimplexCategoryᵒᵖ) :
    (relativeLatchingEvaluationIso f n d).hom ≫
      ReedyCategory.relativeLatchingMap (Functor.whiskerRight f (innerEvaluation.{u} d)) R (op ⦋n⦌) =
        (ReedyCategory.relativeLatchingMap f R (op ⦋n⦌)).app d := by
  apply (cancel_epi (PreservesPushout.iso (innerEvaluation.{u} d) (ReedyCategory.latchingMap X R (op ⦋n⦌))
    (latchingOf f n)).hom).1
  apply pushout.hom_ext
  · erw [relativeLatchingEvaluationIso, Iso.trans_hom, Category.assoc,
      Iso.hom_inv_id_assoc, pushout.inl_desc_assoc, Category.id_comp, ReedyCategory.relativeLatchingMap,
      pushout.inl_desc, ← Category.assoc, PreservesPushout.inl_iso_hom,
      ← Functor.map_comp, ReedyCategory.relativeLatchingMap, pushout.inl_desc]
    rfl
  · erw [relativeLatchingEvaluationIso, Iso.trans_hom, Category.assoc,
      Iso.hom_inv_id_assoc, pushout.inr_desc_assoc, ReedyCategory.relativeLatchingMap,
      Category.assoc, pushout.inr_desc, ← Category.assoc, PreservesPushout.inr_iso_hom,
      ← Functor.map_comp, ReedyCategory.relativeLatchingMap, pushout.inr_desc]
    exact (latchingEvalIso_comp Y n d).symm

private theorem mono_iff_relativeLatchingEvaluation (f : X ⟶ Y) (n : ℕ) (d : SimplexCategoryᵒᵖ) :
    Mono ((ReedyCategory.relativeLatchingMap f R (op ⦋n⦌)).app d) ↔
      Mono (ReedyCategory.relativeLatchingMap (Functor.whiskerRight f (innerEvaluation.{u} d)) R (op ⦋n⦌)) := by
  rw [← relativeLatchingEvaluationIso_comp]
  constructor
  · intro h
    let e := relativeLatchingEvaluationIso f n d
    have hc : Mono (e.inv ≫ e.hom ≫ ReedyCategory.relativeLatchingMap
        (Functor.whiskerRight f (innerEvaluation.{u} d)) R (op ⦋n⦌)) := inferInstance
    rwa [Iso.inv_hom_id_assoc] at hc
  · intro h
    infer_instance

private theorem mono_iff_columnwise (f : X ⟶ Y) :
    Mono f ↔ ∀ d : SimplexCategoryᵒᵖ, Mono (Functor.whiskerRight f (innerEvaluation.{u} d)) := by
  simp only [NatTrans.mono_iff_mono_app]
  exact forall_comm

/-- HTT A.2.9.21, first clause. A bisimplicial map is mono exactly when its
original relative Reedy latching maps are mono. -/
theorem mono_iff_literalRelativeLatching_mono (f : X ⟶ Y) :
    Mono f ↔ ∀ n : ℕ, Mono (ReedyCategory.relativeLatchingMap f R (op ⦋n⦌)) := by
  rw [mono_iff_columnwise]
  have h : (∀ d : SimplexCategoryᵒᵖ, Mono (Functor.whiskerRight f (innerEvaluation.{u} d))) ↔
      ∀ d : SimplexCategoryᵒᵖ, ∀ n : ℕ,
        Mono (ReedyCategory.relativeLatchingMap (Functor.whiskerRight f (innerEvaluation.{u} d)) R
          (op ⦋n⦌)) := forall_congr' fun d ↦
    SimplicialRelativeDegeneracies.mono_iff_mono_relativeLatchingMap _
  rw [h]
  simp only [NatTrans.mono_iff_mono_app, mono_iff_relativeLatchingEvaluation]
  exact forall_comm

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

private theorem mono_of_trivialCofibration {A B : SSet.{u}} {i : A ⟶ B}
    (h : trivialCofibrations SSet.{u} i) : Mono i :=
  (SSet.modelCategoryQuillen.cofibration_iff i).1 ((cofibration_iff i).2 h.1)

private theorem trivialCofibration_relativeLatchingStage {A B : SimplicialObject SSet.{u}} (f : A ⟶ B)
    (hf : ∀ n : ℕ, trivialCofibrations SSet.{u} (f.app (op ⦋n⦌))) (n k : ℕ) (hk : k ≤ n) :
    trivialCofibrations SSet.{u} (LeanFormalizations.CompleteSegalSpaces.relativeLatchingStage f n k).ι := by
  have hzero (d : ℕ) : trivialCofibrations SSet.{u} (relativeLatchingStage f d 0).ι := by
    rw [LeanFormalizations.CompleteSegalSpaces.relativeLatchingStage_zero]
    have : Mono (f.app (op ⦋d⦌)) := mono_of_trivialCofibration (hf d)
    refine ⟨(cofibration_iff _).1 ((SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance), ?_⟩
    exact (weakEquivalences SSet.{u}).of_precomp (SSet.Subcomplex.toRange (f.app (op ⦋d⦌))) _
      ((weakEquivalences SSet.{u}).of_isIso _) (hf d).2
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    exact hzero _
  | succ n ih =>
    induction k with
    | zero => exact hzero _
    | succ k step =>
      let i : Fin (n + 1) := ⟨k, hk⟩
      have hstep := (trivialCofibrations SSet.{u}).of_isPushout (relativeLatchingStage.isPushout f i)
        (ih k (by omega))
      refine ⟨(cofibration_iff _).1 ((SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance), ?_⟩
      apply (weakEquivalences SSet.{u}).of_precomp (relativeLatchingStage.step f i) _ hstep.2
      rw [relativeLatchingStage.step_ι]
      exact (step (by omega)).2

private abbrev discreteColumn (K : SSet.{u}) (d : SimplexCategoryᵒᵖ) : SSet.{u} :=
  (Functor.const SimplexCategoryᵒᵖ).obj (K.obj d)

private abbrev discreteColumnMap {K L : SSet.{u}} (i : K ⟶ L) (d : SimplexCategoryᵒᵖ) :
    discreteColumn K d ⟶ discreteColumn L d := (Functor.const _).map (i.app d)

/-- Evaluating a horizontal exterior pushout product gives the ordinary
Cartesian pushout product with the discrete horizontal row. -/
private noncomputable def exteriorEvaluationPushoutProduct {K L A B : SSet.{u}} {i : K ⟶ L} {j : A ⟶ B}
    (s : LeanFormalizations.CompleteSegalSpaces.simplicialSpaceExternalProduct.PushoutObjObj i j)
    (d : SimplexCategoryᵒᵖ) : (curriedTensor SSet.{u}).PushoutObjObj (discreteColumnMap i d) j where
  pt := s.pt.obj d
  inl := s.inl.app d
  inr := s.inr.app d
  isPushout := ((evaluation _ SSet.{u}).obj d).map_isPushout s.isPushout
  ι := s.ι.app d
  inl_ι := NatTrans.congr_app s.inl_ι d
  inr_ι := NatTrans.congr_app s.inr_ι d

private theorem trivialCofibration_exteriorEvaluation {K L A B : SSet.{u}}
    {i : K ⟶ L} {j : A ⟶ B} [Mono i] (hj : trivialCofibrations SSet.{u} j)
    (s : LeanFormalizations.CompleteSegalSpaces.simplicialSpaceExternalProduct.PushoutObjObj i j)
    (d : SimplexCategoryᵒᵖ) : trivialCofibrations SSet.{u} (s.ι.app d) := by
  have hd : Mono (discreteColumnMap i d) := (NatTrans.mono_iff_mono_app _).2
    (fun _ ↦ (NatTrans.mono_iff_mono_app i).1 inferInstance d)
  have hi := (SSet.modelCategoryQuillen.cofibration_iff _).2 hd
  exact (kanQuillen_cartesian_pushoutProduct (exteriorEvaluationPushoutProduct s d) hi
    ((cofibration_iff _).2 hj.1)).2 (Or.inr ((weakEquivalence_iff _).2 hj.2))

private theorem trivialCofibration_horn {n : ℕ} [NeZero n] (i : Fin (n + 1)) :
    trivialCofibrations SSet.{u} ((SSet.horn.{u} n i).ι) :=
  (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1
    (SSet.anodyneExtensions.horn_ι i)

/-- The native injective fibrations are exactly the specialized Reedy
fibrations of bisimplicial sets. -/
theorem injectiveFibrations_iff_boundaryMatching (f : X ⟶ Y) :
    injectiveFibrations SimplexCategoryᵒᵖ SSet.{u} f ↔
      LeanFormalizations.CompleteSegalSpaces.IsReedyFibration f := by
  constructor
  · intro hf
    apply (isReedyFibration_iff_reedyGeneratingTrivialCofibrations_rlp f).2
    rintro A B g ⟨⟨n, m, i⟩⟩
    let P := Functor.PushoutObjObj.ofHasPushout simplicialSpaceExternalProduct
      (SSet.boundary.{u} n).ι (SSet.horn.{u} (m + 1) i).ι
    have h (d : SimplexCategoryᵒᵖ) : trivialCofibrations SSet.{u} (P.ι.app d) :=
      trivialCofibration_exteriorEvaluation (trivialCofibration_horn i) P d
    exact hf _ ⟨fun d ↦ (h d).1, fun d ↦ (h d).2⟩
  · intro hf A B g hg
    have h (n : ℕ) : trivialCofibrations SSet.{u} (g.app (op ⦋n⦌)) :=
      ⟨hg.1 _, hg.2 _⟩
    apply hasLiftingProperty_of_relativeLatching_relativeMatching (fun n ↦ mono_of_trivialCofibration (h n))
    intro n
    let : Fibration (relativeMatchingMap f n) := hf n
    obtain ⟨hi, hw⟩ := (mem_trivialCofibrations_iff _).1
      (trivialCofibration_relativeLatchingStage g h n n le_rfl)
    infer_instance

/-- The injective fibrations are characterized by the original relative
matching pullbacks of A.2.9.7. -/
theorem injectiveFibrations_iff_literalRelativeMatching (f : X ⟶ Y) :
    injectiveFibrations SimplexCategoryᵒᵖ SSet.{u} f ↔
      ∀ n : ℕ, Fibration (literalRelativeMatchingMap f n) := by
  rw [injectiveFibrations_iff_boundaryMatching]
  unfold LeanFormalizations.CompleteSegalSpaces.IsReedyFibration
  apply forall_congr'
  intro n
  simp only [fibration_iff]
  let e : Arrow.mk (literalRelativeMatchingMap f n) ≅ Arrow.mk (relativeMatchingMap f n) :=
    Arrow.isoMk (Iso.refl _) (literalRelativeMatchingIso f n) (by
      rw [Iso.refl_hom, Category.id_comp]
      exact (literalRelativeMatchingMap_comp_iso f n).symm)
  exact ((fibrations SSet.{u}).arrow_mk_iso_iff e).symm

/-- Injective cofibrations, and hence the original Reedy cofibrations, are
exactly the bisimplicial monomorphisms. -/
theorem injectiveCofibrations_iff_mono (f : X ⟶ Y) :
    injectiveCofibrations SimplexCategoryᵒᵖ SSet.{u} f ↔ Mono f := by
  rw [HigherToposTheory.injectiveCofibrations_iff, NatTrans.mono_iff_mono_app]
  exact forall_congr' (fun d ↦ SSet.modelCategoryQuillen.cofibration_iff (f.app d))

/-- The common weak equivalences are the original geometric weak equivalences
at every outer simplicial degree. -/
theorem diagramWeakEquivalences_iff_geometric (f : X ⟶ Y) :
    diagramWeakEquivalences SimplexCategoryᵒᵖ SSet.{u} f ↔
      ∀ d : SimplexCategoryᵒᵖ, simplicialGeometricWeakEquivalences (f.app d) := by
  exact Iff.rfl

/-- HTT A.2.9.21. The original injective model on bisimplicial sets has all
three original Reedy classes, with the actual relative latching and matching
maps and the same objectwise geometric weak equivalences. -/
theorem exists_bisimplicialReedyInjectiveModel :
    ∃ M : ModelCategory (SimplicialObject SSet.{u}), letI := M
      cofibrations (SimplicialObject SSet.{u}) = injectiveCofibrations SimplexCategoryᵒᵖ SSet.{u} ∧
      fibrations (SimplicialObject SSet.{u}) = injectiveFibrations SimplexCategoryᵒᵖ SSet.{u} ∧
      weakEquivalences (SimplicialObject SSet.{u}) =
        diagramWeakEquivalences SimplexCategoryᵒᵖ SSet.{u} ∧
      (∀ ⦃A B : SimplicialObject SSet.{u}⦄ (f : A ⟶ B),
        Cofibration f ↔ Mono f ∧ ∀ n : ℕ, Mono (ReedyCategory.relativeLatchingMap f R (op ⦋n⦌))) ∧
      (∀ ⦃A B : SimplicialObject SSet.{u}⦄ (f : A ⟶ B),
        Fibration f ↔ ∀ n : ℕ, Fibration (literalRelativeMatchingMap f n)) := by
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let : IsLocallyPresentable.{u} SSet.{u} := ⟨Cardinal.aleph0, inferInstance, inferInstance⟩
  let : MorphismProperty.IsSmall.{u} SSet.modelCategoryQuillen.I.{u} := MorphismProperty.isSmall_ofHoms _
  have hI : SSet.modelCategoryQuillen.I.rlp = trivialFibrations SSet.{u} := by
    rw [← SSet.rlp_monomorphisms, ← SSet.modelCategoryQuillen.cofibrations_eq, cofibrations_rlp]
  -- Match the generating-cardinal universe, then descend the three classes.
  let J := AsSmall.{u} SimplexCategoryᵒᵖ
  let e : SimplicialObject SSet.{u} ≌ J ⥤ SSet.{u} := AsSmall.equiv.congrLeft
  obtain ⟨N, _, _, _, _, hcN, hwN, hfN, _⟩ := exists_injectiveDiagramModelCategory J SSet.{u}
    SSet.modelCategoryQuillen.I SSet.modelCategoryQuillen.J hI SSet.modelCategoryQuillen.fibrations_eq.symm
  let : ModelCategory (J ⥤ SSet.{u}) := N
  have componentwise (P : MorphismProperty SSet.{u}) :
      P.functorCategory SimplexCategoryᵒᵖ = (P.functorCategory J).inverseImage e.functor := by
    ext A B f
    constructor
    · intro h j
      exact h (AsSmall.down.obj j)
    · intro h j
      exact h (AsSmall.up.obj j)
  let : CategoryWithCofibrations (SimplicialObject SSet.{u}) :=
    ⟨injectiveCofibrations SimplexCategoryᵒᵖ SSet.{u}⟩
  let : CategoryWithFibrations (SimplicialObject SSet.{u}) :=
    ⟨injectiveFibrations SimplexCategoryᵒᵖ SSet.{u}⟩
  let : CategoryWithWeakEquivalences (SimplicialObject SSet.{u}) :=
    ⟨diagramWeakEquivalences SimplexCategoryᵒᵖ SSet.{u}⟩
  have hc : cofibrations (SimplicialObject SSet.{u}) =
      (cofibrations (J ⥤ SSet.{u})).inverseImage e.functor := by
    rw [hcN]
    exact componentwise (cofibrations SSet.{u})
  have hw : weakEquivalences (SimplicialObject SSet.{u}) =
      (weakEquivalences (J ⥤ SSet.{u})).inverseImage e.functor := by
    rw [hwN]
    exact componentwise (weakEquivalences SSet.{u})
  have hf : fibrations (SimplicialObject SSet.{u}) =
      (fibrations (J ⥤ SSet.{u})).inverseImage e.functor := by
    rw [hfN]
    ext A B f
    constructor
    · intro h C D g hg
      have hLift := h (e.inverse.map g) ⟨fun j ↦ hg.1 (AsSmall.up.obj j),
        fun j ↦ hg.2 (AsSmall.up.obj j)⟩
      have hLift' := (e.functor.hasLiftingProperty_iff_of_isEquivalence _ _).2 hLift
      let eg : Arrow.mk (e.functor.map (e.inverse.map g)) ≅ Arrow.mk g :=
        Arrow.isoMk (e.counitIso.app C) (e.counitIso.app D) (e.counitIso.hom.naturality g).symm
      exact (HasLiftingProperty.iff_of_arrow_iso_left eg _).1 hLift'
    · intro h C D g hg
      apply (e.functor.hasLiftingProperty_iff_of_isEquivalence _ _).1
      exact h _ ⟨fun j ↦ hg.1 (AsSmall.down.obj j), fun j ↦ hg.2 (AsSmall.down.obj j)⟩
  refine ⟨ModelCategory.transport e hc hf hw, rfl, rfl, rfl, ?_, ?_⟩
  · intro A B f
    refine (cofibration_iff f).trans ?_
    change injectiveCofibrations SimplexCategoryᵒᵖ SSet.{u} f ↔ _
    rw [injectiveCofibrations_iff_mono, ← mono_iff_literalRelativeLatching_mono, and_self]
  · intro A B f
    exact (fibration_iff f).trans (injectiveFibrations_iff_literalRelativeMatching f)

end HigherToposTheory.BisimplicialReedy
