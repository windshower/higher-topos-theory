module

public import HigherToposTheory.Chapter1.SimplicialModelCriterion
public import HigherToposTheory.Chapter1.CartesianKanMonoidalModel
public import HigherToposTheory.Chapter1.ClosedSelfEnrichment
public import LeanFormalizations.InfinityCosmos.LeibnizCotensor
public import Mathlib.CategoryTheory.Enriched.FunctorCategory
public import Mathlib.CategoryTheory.Adjunction.Whiskering
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
import all Mathlib.CategoryTheory.Limits.HasLimits

/-!
# Simplicial compatibility for product-preserving diagrams

The full subcategory has pointwise cotensors. Given the original reflection, its
simplicial tensor is the reflection of the pointwise tensor. Both enriched
universal maps and the pushout-product axiom concern these chosen constructions.

This supplies the simplicial part of HTT Proposition 5.5.9.1, April 2017,
printed p. 516, for the transferred model in `ProductPreservingDiagramModel`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor Limits Opposite MonoidalCategory MonoidalClosed
open HomotopicalAlgebra MorphismProperty SSet HigherToposTheory
open BraidedCategory
open scoped MonoidalClosed

universe u

namespace HigherToposTheory.ProductPreservingDiagramModel

/-- The literal full subcategory of covariant diagrams preserving all finite products. -/
abbrev Diagram (C : Type u) [SmallCategory C] :=
  (show ObjectProperty (C ⥤ SSet.{u}) from PreservesFiniteProducts).FullSubcategory

/-- The original inclusion of strict diagrams. -/
abbrev inclusion (C : Type u) [SmallCategory C] : Diagram C ⥤ (C ⥤ SSet.{u}) :=
  ObjectProperty.ι (show ObjectProperty (C ⥤ SSet.{u}) from PreservesFiniteProducts)

end HigherToposTheory.ProductPreservingDiagramModel

namespace HigherToposTheory.ProductPreservingDiagramSimplicial

open ProductPreservingDiagramModel

variable {J : Type u} [SmallCategory J]

abbrev strictPredicate (J : Type u) [SmallCategory J] : ObjectProperty (J ⥤ SSet.{u}) :=
  PreservesFiniteProducts

noncomputable local instance (priority := 2000) :
    EnrichedOrdinaryCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}

noncomputable local instance ambientEnrichment (J : Type u) [SmallCategory J] :
    EnrichedOrdinaryCategory SSet.{u} (J ⥤ SSet.{u}) :=
  Enriched.FunctorCategory.enrichedOrdinaryCategory SSet.{u} SSet.{u} J

noncomputable abbrev postcompose (H : SSet.{u} ⥤ SSet.{u}) :
    (J ⥤ SSet.{u}) ⥤ J ⥤ SSet.{u} :=
  (whiskeringRight J SSet.{u} SSet.{u}).obj H

noncomputable abbrev cotensorAt (K : SSet.{u}) : Diagram J ⥤ Diagram J :=
  (strictPredicate J).lift (inclusion J ⋙ postcompose (ihom K)) (fun X ↦ by
    change PreservesFiniteProducts (X.obj ⋙ ihom K)
    let : PreservesFiniteProducts X.obj := X.property
    infer_instance)

noncomputable abbrev cotensor : SSet.{u}ᵒᵖ ⥤ Diagram J ⥤ Diagram J where
  obj K := cotensorAt K.unop
  map f :=
    { app X := ⟨whiskerLeft X.obj (internalHom.map f)⟩
      naturality := by
        intro X Y g
        apply (inclusion J).map_injective
        exact NatTrans.ext (funext fun x ↦ (internalHom.map f).naturality (g.hom.app x)) }

noncomputable abbrev ambientTensorAt (K : SSet.{u}) :
    (J ⥤ SSet.{u}) ⥤ J ⥤ SSet.{u} :=
  postcompose ((curriedTensor SSet.{u}).obj K)

/-- The reflector of the pointwise product, with the simplicial factor first. -/
noncomputable abbrev reflectedTensorFirst (R : (J ⥤ SSet.{u}) ⥤ Diagram J) :
    SSet.{u} ⥤ Diagram J ⥤ Diagram J where
  obj K := inclusion J ⋙ ambientTensorAt K ⋙ R
  map f := whiskerRight (whiskerLeft (inclusion J)
    ((whiskeringRight J SSet.{u} SSet.{u}).map ((curriedTensor SSet.{u}).map f))) R

noncomputable abbrev reflectedTensor (R : (J ⥤ SSet.{u}) ⥤ Diagram J) :
    Diagram J ⥤ SSet.{u} ⥤ Diagram J :=
  (reflectedTensorFirst R).flip

variable {R : (J ⥤ SSet.{u}) ⥤ Diagram J}

/-- Reflection followed by the pointwise currying adjunction. -/
private noncomputable def tensorCotensor (a : R ⊣ inclusion J) :
    (reflectedTensor R).flip ⊣₂ cotensor (J := J) := by
  let pointwise : ∀ K : SSet.{u}, ambientTensorAt (J := J) K ⊣ postcompose (ihom K) :=
    fun K ↦ (ihom.adjunction K).whiskerRight J
  let fiber (K : SSet.{u}) :
      ((reflectedTensor R).flip.obj K) ⊣ (cotensor.obj (op K)) :=
    Adjunction.mkOfHomEquiv
      { homEquiv X Y := ((a.homEquiv _ _).trans ((pointwise K).homEquiv _ _)).trans
          ((strictPredicate J).fullyFaithfulι.homEquiv (X := X)
            (Y := (cotensor.obj (op K)).obj Y)).symm
        homEquiv_naturality_left_symm := by
          intro X X' Y f g
          change (a.homEquiv _ _).symm ((pointwise K).homEquiv _ _ |>.symm
              ((inclusion J).map f ≫ (inclusion J).map g)) =
            R.map ((ambientTensorAt K).map ((inclusion J).map f)) ≫
              (a.homEquiv _ _).symm ((pointwise K).homEquiv _ _ |>.symm ((inclusion J).map g))
          rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_left_symm]
        homEquiv_naturality_right := by
          intro X Y Y' f g
          apply (strictPredicate J).fullyFaithfulι.map_injective
          change (pointwise K).homEquiv _ _ (a.homEquiv _ _ (f ≫ g)) =
            (pointwise K).homEquiv _ _ (a.homEquiv _ _ f) ≫ (postcompose (ihom K)).map
              ((inclusion J).map g)
          rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right] }
  refine ParametrizedAdjunction.mk' fiber ?_
  intro K L f X Y g
  apply (strictPredicate J).fullyFaithfulι.map_injective
  simp only [fiber, Adjunction.mkOfHomEquiv_homEquiv]
  change (pointwise K).homEquiv _ _
      (a.homEquiv _ _ (R.map (whiskerLeft X.obj ((curriedTensor SSet.{u}).map f)) ≫ g)) =
    (pointwise L).homEquiv _ _ (a.homEquiv _ _ g) ≫ whiskerLeft Y.obj (internalHom.map f.op)
  rw [Adjunction.homEquiv_naturality_left]
  exact NatTrans.ext (funext fun x ↦
    internalHomAdjunction₂.homEquiv_naturality_one f ((a.homEquiv _ _ g).app x))


section TensorHom

open Enriched.FunctorCategory

private noncomputable abbrev endHom (X Y : J ⥤ SSet.{u}) :=
  Enriched.FunctorCategory.enrichedHom SSet.{u} X Y

private noncomputable abbrev endπ (X Y : J ⥤ SSet.{u}) (x : J) :=
  enrichedHomπ SSet.{u} X Y x

private noncomputable def rightCurry {K X Y : SSet.{u}} :
    (K ⊗ X ⟶ Y) ≃ (K ⟶ (ihom X).obj Y) where
  toFun f := curry ((β_ X K).hom ≫ f)
  invFun f := (β_ X K).inv ≫ uncurry f
  left_inv f := by simp
  right_inv f := by simp

private theorem rightCurry_post {K X Y Z : SSet.{u}} (f : K ⊗ X ⟶ Y) (g : Y ⟶ Z) :
    rightCurry (f ≫ g) = rightCurry f ≫ (ihom X).map g := by
  change curry ((β_ X K).hom ≫ (f ≫ g)) = curry ((β_ X K).hom ≫ f) ≫ _
  rw [← Category.assoc, curry_natural_right]

private theorem rightCurry_pre {K X Y Z : SSet.{u}} (g : X ⟶ Y) (f : K ⊗ Y ⟶ Z) :
    rightCurry (K ◁ g ≫ f) = rightCurry f ≫ (pre g).app Z := by
  change curry ((β_ X K).hom ≫ K ◁ g ≫ f) = curry ((β_ Y K).hom ≫ f) ≫ _
  rw [← braiding_naturality_left_assoc, curry_pre_app]

private theorem rightCurry_weight {K L X Y : SSet.{u}} (g : K ⟶ L) (f : L ⊗ X ⟶ Y) :
    rightCurry (g ▷ X ≫ f) = g ≫ rightCurry f := by
  change curry ((β_ X K).hom ≫ g ▷ X ≫ f) = g ≫ curry ((β_ X L).hom ≫ f)
  rw [← braiding_naturality_right_assoc, curry_natural_left]

/-- Currying componentwise identifies ordinary maps from a pointwise tensor
with maps from the parameter into the enriched end. -/
private noncomputable def endAdj {K : SSet.{u}} {X Y : J ⥤ SSet.{u}} :
    ((ambientTensorAt K).obj X ⟶ Y) ≃ (K ⟶ endHom X Y) where
  toFun f := end_.lift (fun x ↦ rightCurry (f.app x)) (by
    intro x y g
    change rightCurry (f.app x) ≫ eHomWhiskerLeft SSet.{u} (X.obj x) (Y.map g) =
      rightCurry (f.app y) ≫ eHomWhiskerRight SSet.{u} (X.map g) (Y.obj y)
    rw [enrichedOrdinaryCategorySelf_eHomWhiskerLeft, enrichedOrdinaryCategorySelf_eHomWhiskerRight,
      ← rightCurry_post, ← rightCurry_pre]
    exact congrArg rightCurry (f.naturality g).symm)
  invFun h :=
    { app x := rightCurry.symm (h ≫ endπ X Y x)
      naturality := by
        intro x y g
        apply rightCurry.injective
        change rightCurry (K ◁ X.map g ≫ _) = _
        rw [rightCurry_pre, rightCurry_post, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        have eq := enrichedHom_condition SSet.{u} X Y g
        rw [enrichedOrdinaryCategorySelf_eHomWhiskerLeft,
          enrichedOrdinaryCategorySelf_eHomWhiskerRight] at eq
        simpa only [Category.assoc] using (congrArg (h ≫ ·) eq).symm }
  left_inv f := by
    apply NatTrans.ext
    funext x
    exact (congrArg rightCurry.symm
      (end_.lift_π (F := diagram SSet.{u} X Y) _ _ x)).trans (Equiv.symm_apply_apply _ _)
  right_inv h := by
    apply end_.hom_ext
    intro x
    exact (end_.lift_π (F := diagram SSet.{u} X Y) _ _ x).trans
      (Equiv.apply_symm_apply _ _)

set_option backward.isDefEq.respectTransparency false in
private theorem endAdj_π {K : SSet.{u}} {X Y : J ⥤ SSet.{u}}
    (f : (ambientTensorAt K).obj X ⟶ Y) (x : J) :
    endAdj f ≫ endπ X Y x = rightCurry (f.app x) := by
  dsimp [endAdj, endπ, enrichedHomπ]
  apply end_.lift_π

set_option backward.isDefEq.respectTransparency false in
private theorem post_π {X Y Z : J ⥤ SSet.{u}} (g : Y ⟶ Z) (x : J) :
    eHomWhiskerLeft SSet.{u} X g ≫ endπ X Z x =
      endπ X Y x ≫ (ihom (X.obj x)).map (g.app x) := by
  rw [← enrichedOrdinaryCategorySelf_eHomWhiskerLeft]
  change (_ ≫ _ ◁ Enriched.FunctorCategory.homEquiv SSet.{u} g ≫
    enrichedComp SSet.{u} X Y Z) ≫ _ = _
  erw [Category.assoc, Category.assoc, enrichedComp_π]
  rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp]
  erw [homEquiv_apply_π SSet.{u} g x]
  erw [tensorHom_def]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem pre_π {X Y Z : J ⥤ SSet.{u}} (g : X ⟶ Y) (x : J) :
    eHomWhiskerRight SSet.{u} g Z ≫ endπ X Z x =
      endπ Y Z x ≫ (pre (g.app x)).app (Z.obj x) := by
  rw [← enrichedOrdinaryCategorySelf_eHomWhiskerRight]
  change (_ ≫ Enriched.FunctorCategory.homEquiv SSet.{u} g ▷ _ ≫
    enrichedComp SSet.{u} X Y Z) ≫ _ = _
  erw [Category.assoc, Category.assoc, enrichedComp_π]
  rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp]
  erw [homEquiv_apply_π SSet.{u} g x]
  erw [tensorHom_def']
  rfl

private theorem endAdj_weight {K L : SSet.{u}} {X Y : J ⥤ SSet.{u}} (f : K ⟶ L)
    (g : (ambientTensorAt L).obj X ⟶ Y) :
    endAdj (whiskerLeft X ((curriedTensor SSet.{u}).map f) ≫ g) = f ≫ endAdj g := by
  apply end_.hom_ext
  intro x
  change _ ≫ endπ X Y x = _ ≫ endπ X Y x
  rw [endAdj_π (whiskerLeft X ((curriedTensor SSet.{u}).map f) ≫ g) x,
    Category.assoc, endAdj_π g x]
  exact rightCurry_weight f (g.app x)

private theorem endAdj_post {K : SSet.{u}} {X Y Z : J ⥤ SSet.{u}}
    (f : (ambientTensorAt K).obj X ⟶ Y) (g : Y ⟶ Z) :
    endAdj (f ≫ g) = endAdj f ≫ eHomWhiskerLeft SSet.{u} X g := by
  apply end_.hom_ext
  intro x
  change _ ≫ endπ X Z x = _ ≫ endπ X Z x
  calc
    _ = rightCurry (f.app x ≫ g.app x) := endAdj_π (f ≫ g) x
    _ = rightCurry (f.app x) ≫ (ihom (X.obj x)).map (g.app x) := rightCurry_post _ _
    _ = _ := by
      rw [Category.assoc, post_π g x (X := X), ← Category.assoc, endAdj_π f x]

private theorem endAdj_pre {K : SSet.{u}} {X Y Z : J ⥤ SSet.{u}}
    (f : X ⟶ Y) (g : (ambientTensorAt K).obj Y ⟶ Z) :
    endAdj ((ambientTensorAt K).map f ≫ g) = endAdj g ≫ eHomWhiskerRight SSet.{u} f Z := by
  apply end_.hom_ext
  intro x
  change _ ≫ endπ X Z x = _ ≫ endπ X Z x
  calc
    _ = rightCurry (K ◁ f.app x ≫ g.app x) := endAdj_π ((ambientTensorAt K).map f ≫ g) x
    _ = rightCurry (g.app x) ≫ (pre (f.app x)).app (Z.obj x) := rightCurry_pre _ _
    _ = _ := by
      rw [Category.assoc, pre_π f x (Z := Z), ← Category.assoc, endAdj_π g x]

/-- The actual tensor–enriched-hom adjunction required by the Book record. -/
private noncomputable def tensorHom (a : R ⊣ inclusion J) :
    reflectedTensor R ⊣₂ eHomFunctor SSet.{u} (Diagram J) := by
  let adj (X : Diagram J) : (reflectedTensor R).obj X ⊣
      (eHomFunctor SSet.{u} (Diagram J)).obj (op X) :=
    Adjunction.mkOfHomEquiv
      { homEquiv K Y := (a.homEquiv _ Y).trans endAdj
        homEquiv_naturality_left_symm := by
          intro K L Y f g
          let e := endAdj (K := K) (X := X.obj) (Y := Y.obj)
          let e' := endAdj (K := L) (X := X.obj) (Y := Y.obj)
          let m := whiskerLeft X.obj ((curriedTensor SSet.{u}).map f)
          have h : e.symm (f ≫ g) = m ≫ e'.symm g := e.injective (by
            change e (e.symm _) = e (m ≫ e'.symm g)
            rw [Equiv.apply_symm_apply]
            exact ((endAdj_weight f (e'.symm g)).trans
              (congrArg (f ≫ ·) (Equiv.apply_symm_apply e' g))).symm)
          change (a.homEquiv ((ambientTensorAt K).obj X.obj) Y).symm (e.symm (f ≫ g)) =
            R.map m ≫ (a.homEquiv ((ambientTensorAt L).obj X.obj) Y).symm (e'.symm g)
          rw [h]
          exact a.homEquiv_naturality_left_symm m (e'.symm g)
        homEquiv_naturality_right := by
          intro K Y Z f g
          change endAdj (a.homEquiv _ _ (f ≫ g)) =
            endAdj (a.homEquiv _ _ f) ≫ eHomWhiskerLeft SSet.{u} X.obj g.hom
          rw [Adjunction.homEquiv_naturality_right]
          exact endAdj_post (a.homEquiv _ _ f) g.hom }
  refine ParametrizedAdjunction.mk' adj ?_
  intro X Y f K Z g
  simp only [adj, Adjunction.mkOfHomEquiv_homEquiv]
  change endAdj (a.homEquiv _ _ (R.map ((ambientTensorAt K).map f.hom) ≫ g)) =
    endAdj (a.homEquiv _ _ g) ≫ eHomWhiskerRight SSet.{u} f.hom Z.obj
  rw [Adjunction.homEquiv_naturality_left]
  exact endAdj_pre f.hom (a.homEquiv _ _ g)

private theorem curry_comp_right {K L X Y Z : SSet.{u}} (f : K ⊗ X ⟶ Y)
    (g : L ⊗ Y ⟶ Z) :
    rightCurry ((β_ K L).hom ▷ X ≫ (α_ L K X).hom ≫ L ◁ f ≫ g) =
      (rightCurry f ⊗ₘ rightCurry g) ≫ MonoidalClosed.comp X Y Z := by
  apply uncurry_injective
  rw [uncurry_natural_left, comp_eq, uncurry_curry]
  change uncurry (curry _) = _
  rw [uncurry_curry]
  change (β_ X (K ⊗ L)).hom ≫ (β_ K L).hom ▷ X ≫ (α_ L K X).hom ≫ L ◁ f ≫ g =
    X ◁ (rightCurry f ⊗ₘ rightCurry g) ≫ compTranspose X Y Z
  rw [compTranspose_eq, ← id_tensorHom X (rightCurry f ⊗ₘ rightCurry g),
    associator_inv_naturality_assoc, tensorHom_def (𝟙 X ⊗ₘ rightCurry f) (rightCurry g), id_tensorHom,
    Category.assoc, whisker_exchange_assoc, ← comp_whiskerRight_assoc,
    ← uncurry_eq]
  change _ = (α_ X K L).inv ≫ uncurry (rightCurry f) ▷ L ≫ Y ◁ rightCurry g ≫ _
  rw [← uncurry_eq]
  have hf : uncurry (rightCurry f) = (β_ X K).hom ≫ f := uncurry_curry _
  have hg : uncurry (rightCurry g) = (β_ Y L).hom ≫ g := uncurry_curry _
  rw [hf, hg]
  rw [comp_whiskerRight_assoc, braiding_naturality_left_assoc]
  simp only [braiding_tensor_right_hom, braiding_tensor_left_hom, Category.assoc]

/-- The ambient product with the composite parameter before reordering. -/
private noncomputable def pointwiseAssoc (K L : SSet.{u}) :
    ambientTensorAt (J := J) (K ⊗ L) ≅ ambientTensorAt L ⋙ ambientTensorAt K :=
  NatIso.ofComponents (fun X ↦ NatIso.ofComponents
    (fun x ↦ α_ K L (X.obj x)) (fun f ↦ associator_naturality_right K L (X.map f)))
    (fun f ↦ NatTrans.ext (funext fun x ↦ associator_naturality_right K L (f.app x)))

private noncomputable abbrev changeWeight {K L : SSet.{u}} (f : K ⟶ L) :
    ambientTensorAt (J := J) K ⟶ ambientTensorAt L :=
  (whiskeringRight J SSet.{u} SSet.{u}).map ((curriedTensor SSet.{u}).map f)

private noncomputable def swapAssoc (K L : SSet.{u}) :
    ambientTensorAt (J := J) (K ⊗ L) ≅ ambientTensorAt K ⋙ ambientTensorAt L :=
  (Functor.mapIso (whiskeringRight J SSet.{u} SSet.{u})
    ((curriedTensor SSet.{u}).mapIso (β_ K L))) ≪≫ pointwiseAssoc L K

set_option backward.isDefEq.respectTransparency false in
private theorem endAdj_comp {K L : SSet.{u}} {X Y Z : J ⥤ SSet.{u}}
    (f : (ambientTensorAt K).obj X ⟶ Y) (g : (ambientTensorAt L).obj Y ⟶ Z) :
    endAdj ((swapAssoc K L).hom.app X ≫ (ambientTensorAt L).map f ≫ g) =
      (endAdj f ⊗ₘ endAdj g) ≫ enrichedComp SSet.{u} X Y Z := by
  apply end_.hom_ext
  intro x
  change _ ≫ endπ X Z x = _ ≫ endπ X Z x
  calc
    _ = rightCurry ((β_ K L).hom ▷ X.obj x ≫
        (α_ L K (X.obj x)).hom ≫ L ◁ f.app x ≫ g.app x) := by
      erw [endAdj_π]
      simp only [NatTrans.comp_app]
      rfl
    _ = _ := by
      erw [Category.assoc, enrichedComp_π, tensorHom_comp_tensorHom_assoc,
        endAdj_π f x, endAdj_π g x]
      exact curry_comp_right (f.app x) (g.app x)

end TensorHom

/-- Base Leibniz cotensor bound, proved via the Cartesian pushout-product
and the Kan–Quillen lifting axioms. -/
theorem kanLeibniz {K L X Y : SSet.{u}} {j : K ⟶ L} {p : X ⟶ Y}
    (P : internalHom.PullbackObjObj j p) (hj : Mono j) :
    letI := kanQuillenModelCategory.{u}
    Fibration p → Fibration P.π ∧
      (WeakEquivalence p ∨ anodyneExtensions j → trivialFibrations SSet.{u} P.π) := by
  let := kanQuillenModelCategory.{u}
  intro hp
  let := hp
  have hjc : Cofibration j := (modelCategoryQuillen.cofibration_iff j).2 hj
  constructor
  · apply (fibration_iff _).2
    rw [← trivialCofibrations_rlp]
    intro A B i hi
    let Q := PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) j i
    apply (internalHomAdjunction₂.hasLiftingProperty_iff Q P).1
    have hQ := (kanQuillen_cartesian_pushoutProduct Q hjc
      ((cofibration_iff i).2 hi.1)).2 (Or.inr ((weakEquivalence_iff i).2 hi.2))
    have : Cofibration Q.ι := (cofibration_iff _).2 hQ.1
    have : WeakEquivalence Q.ι := (weakEquivalence_iff _).2 hQ.2
    exact ModelCategory.cm4a _ _
  · intro h
    rw [← cofibrations_rlp]
    intro A B i hi
    let Q := PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) j i
    apply (internalHomAdjunction₂.hasLiftingProperty_iff Q P).1
    have hQ := kanQuillen_cartesian_pushoutProduct Q hjc ((cofibration_iff i).2 hi)
    have : Cofibration Q.ι := hQ.1
    rcases h with hpw | hja
    · let := hpw
      exact ModelCategory.cm4b _ _
    · have hjw : WeakEquivalence j := (weakEquivalence_iff j).2
        ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences j).1 hja).2
      have : WeakEquivalence Q.ι := (weakEquivalence_iff _).2 (hQ.2 (Or.inl hjw)).2
      exact ModelCategory.cm4a _ _

abbrev evaluationAt (x : J) : Diagram J ⥤ SSet.{u} :=
  inclusion J ⋙ (evaluation J SSet.{u}).obj x

/-- Evaluating a supplied strict Leibniz pullback preserves its comparison map
and the universal square. -/
noncomputable def evaluateLeibniz (a : R ⊣ inclusion J)
    {K L : SSet.{u}} {X Y : Diagram J} {j : K ⟶ L} {p : X ⟶ Y}
    (P : (cotensor (J := J)).PullbackObjObj j p) (x : J) :
    internalHom.PullbackObjObj j ((evaluationAt x).map p) := by
  let : (inclusion J).IsRightAdjoint := a.isRightAdjoint
  exact
    { pt := (evaluationAt x).obj P.pt
      fst := (evaluationAt x).map P.fst
      snd := (evaluationAt x).map P.snd
      isPullback := P.isPullback.map (evaluationAt x)
      π := (evaluationAt x).map P.π
      π_fst := (Functor.map_comp _ _ _).symm.trans (congrArg (evaluationAt x).map P.π_fst)
      π_snd := (Functor.map_comp _ _ _).symm.trans (congrArg (evaluationAt x).map P.π_snd) }

/-- The enriched tensor comparison named in the Book record. -/
private noncomputable abbrev tensorComparison (a : R ⊣ inclusion J)
    (X Y : Diagram J) (K : SSet.{u}) :
    (((reflectedTensor R).obj X |>.obj K) ⟶[SSet.{u}] Y) ⟶
      (ihom K).obj (X ⟶[SSet.{u}] Y) :=
  curry ((((tensorHom a).adj X).unit.app K ⊗ₘ 𝟙 _) ≫
    eComp SSet.{u} X ((reflectedTensor R).obj X |>.obj K) Y)

/-- The enriched cotensor comparison named in the Book record. -/
private noncomputable abbrev cotensorComparison (a : R ⊣ inclusion J)
    (X Y : Diagram J) (K : SSet.{u}) :
    (X ⟶[SSet.{u}] (cotensor.obj (op K)).obj Y) ⟶ (ihom K).obj (X ⟶[SSet.{u}] Y) :=
  curry ((β_ K (X ⟶[SSet.{u}] (cotensor.obj (op K)).obj Y)).hom ≫
    (X ⟶[SSet.{u}] (cotensor.obj (op K)).obj Y) ◁
      (tensorHom a).homEquiv (((tensorCotensor a).adj K).counit.app Y) ≫
        eComp SSet.{u} X ((cotensor.obj (op K)).obj Y) Y)


private noncomputable abbrev ambientAdj (K : SSet.{u}) :=
  (ihom.adjunction K).whiskerRight J

private theorem tensorHom_apply (a : R ⊣ inclusion J) {X Y : Diagram J} {K : SSet.{u}}
    (f : ((reflectedTensor R).obj X).obj K ⟶ Y) :
    (tensorHom a).homEquiv f = endAdj (a.homEquiv _ _ f) := by
  simp only [ParametrizedAdjunction.homEquiv, tensorHom, ParametrizedAdjunction.mk'_adj,
    Adjunction.mkOfHomEquiv_homEquiv]
  rfl

private theorem tensorUnit_eq (a : R ⊣ inclusion J) (X : Diagram J) (K : SSet.{u}) :
    ((tensorHom a).adj X).unit.app K = endAdj (a.unit.app ((ambientTensorAt K).obj X.obj)) := by
  trans (tensorHom a).homEquiv (𝟙 (((reflectedTensor R).obj X).obj K))
  · change _ = ((tensorHom a).adj X).homEquiv K _ (𝟙 _)
    rw [Adjunction.homEquiv_unit]
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
  · rw [tensorHom_apply]
    exact congrArg endAdj (by
      rw [Adjunction.homEquiv_unit]
      exact Category.comp_id (a.unit.app ((ambientTensorAt K).obj X.obj)))

private theorem tensorCotensor_hom (a : R ⊣ inclusion J) {X Y : Diagram J} {K : SSet.{u}}
    (f : ((reflectedTensor R).obj X).obj K ⟶ Y) :
    ((tensorCotensor a).homEquiv f :
      X ⟶ (cotensor.obj (op K)).obj Y).hom =
      (ambientAdj (J := J) K).homEquiv _ _ (a.homEquiv _ _ f) := by
  simp only [ParametrizedAdjunction.homEquiv, tensorCotensor, ParametrizedAdjunction.mk'_adj,
    Adjunction.mkOfHomEquiv_homEquiv]
  rfl

private theorem eval_eq (a : R ⊣ inclusion J) (Y : Diagram J) (K : SSet.{u}) :
    a.homEquiv _ _ (((tensorCotensor a).adj K).counit.app Y) =
      (ambientAdj (J := J) K).counit.app Y.obj := by
  apply ((ambientAdj (J := J) K).homEquiv _ _).injective
  rw [← tensorCotensor_hom a]
  let adj := (tensorCotensor a).adj K
  have left : adj.homEquiv _ Y (adj.counit.app Y) = 𝟙 _ := by
    rw [← Equiv.eq_symm_apply, Adjunction.homEquiv_counit]
    erw [CategoryTheory.Functor.map_id]
    exact (Category.id_comp (adj.counit.app Y)).symm
  have right : (ambientAdj (J := J) K).homEquiv _ Y.obj
      ((ambientAdj (J := J) K).counit.app Y.obj) = 𝟙 _ := by
    rw [← Equiv.eq_symm_apply, Adjunction.homEquiv_counit]
    exact (Category.id_comp ((ambientAdj (J := J) K).counit.app Y.obj)).symm
  exact (congrArg (inclusion J).map left).trans right.symm

private noncomputable def cotensorTestEquiv (X Y : Diagram J) (K L : SSet.{u}) :
    (L ⟶ (X ⟶[SSet.{u}] (cotensor.obj (op K)).obj Y)) ≃
      (L ⟶ (ihom K).obj (X ⟶[SSet.{u}] Y)) :=
  endAdj.symm.trans (((ambientAdj (J := J) K).homEquiv ((ambientTensorAt L).obj X.obj)
    Y.obj).symm.trans ((Iso.homCongr ((pointwiseAssoc K L).app X.obj) (Iso.refl Y.obj)).symm.trans
      (endAdj.trans ((ihom.adjunction K).homEquiv L _))))

private noncomputable def tensorTestEquiv (a : R ⊣ inclusion J)
    (X Y : Diagram J) (K L : SSet.{u}) :
    (L ⟶ (((reflectedTensor R).obj X).obj K ⟶[SSet.{u}] Y)) ≃
      (L ⟶ (ihom K).obj (X ⟶[SSet.{u}] Y)) :=
  let TX := ((reflectedTensor R).obj X).obj K
  let CY := (cotensor.obj (op L)).obj Y
  let S := ((strictPredicate J).fullyFaithfulι.homEquiv (X := TX) (Y := CY)).symm
  let P := (ambientAdj (J := J) L).homEquiv TX.obj Y.obj
  let Q := (ambientAdj (J := J) L).homEquiv ((ambientTensorAt K).obj X.obj) Y.obj
  let I := Iso.homCongr ((swapAssoc K L).app X.obj) (Iso.refl Y.obj)
  ((((((endAdj.symm.trans P).trans S).trans (a.homEquiv _ _)).trans Q.symm).trans I.symm).trans
    endAdj).trans ((ihom.adjunction K).homEquiv L _)

private theorem uncurried_cotensor_comparison (a : R ⊣ inclusion J)
    (X Y : Diagram J) (K L : SSet.{u})
    (h : L ⟶ (X ⟶[SSet.{u}] (cotensor.obj (op K)).obj Y)) :
    uncurry (h ≫ cotensorComparison a X Y K) =
      (β_ K L).hom ≫ ((h ⊗ₘ endAdj ((ambientAdj (J := J) K).counit.app Y.obj)) ≫
        Enriched.FunctorCategory.enrichedComp SSet.{u} X.obj ((cotensor.obj (op K)).obj Y).obj Y.obj) := by
  unfold cotensorComparison
  rw [uncurry_natural_left, uncurry_curry, tensorHom_apply, eval_eq]
  erw [braiding_naturality_right_assoc K h]

private theorem uncurry_homEquiv {K L H : SSet.{u}} (f : K ⊗ L ⟶ H) :
    uncurry ((ihom.adjunction K).homEquiv L H f) = f := uncurry_curry f

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_cotensorComparison (a : R ⊣ inclusion J) (X Y : Diagram J) (K : SSet.{u}) :
    IsIso (cotensorComparison a X Y K) := by
  apply isIso_of_yoneda_map_bijective
  intro L
  convert (cotensorTestEquiv X Y K L).bijective using 1
  funext h
  apply uncurry_injective
  rw [uncurried_cotensor_comparison]
  let f : (ambientTensorAt L).obj X.obj ⟶ ((cotensor.obj (op K)).obj Y).obj :=
    endAdj.symm h
  have f_eq : endAdj f = h := Equiv.apply_symm_apply endAdj h
  rw [← f_eq]
  erw [← endAdj_comp f ((ambientAdj (J := J) K).counit.app Y.obj),
    ← endAdj_weight ((β_ K L).hom)]
  change endAdj (_ ≫ _ ≫ _ ≫ _) = _
  have swap_cancel :
      (changeWeight ((β_ K L).hom)).app X.obj ≫ (swapAssoc L K).hom.app X.obj =
        (pointwiseAssoc K L).hom.app X.obj := by
    apply NatTrans.ext
    funext x
    change (β_ K L).hom ▷ X.obj.obj x ≫ (β_ L K).hom ▷ X.obj.obj x ≫ _ = _
    rw [← comp_whiskerRight_assoc, SymmetricCategory.symmetry, MonoidalCategory.id_whiskerRight,
      Category.id_comp]
  erw [← Category.assoc, ← Category.assoc, swap_cancel]
  unfold cotensorTestEquiv
  simp only [Equiv.trans_apply]
  erw [uncurry_homEquiv, Equiv.symm_apply_apply]
  apply congrArg (endAdj (K := K ⊗ L) (X := X.obj) (Y := Y.obj))
  let q := (ambientAdj (J := J) K).homEquiv ((ambientTensorAt L).obj X.obj) Y.obj
  change ((pointwiseAssoc K L).hom.app X.obj ≫ (ambientTensorAt K).map f) ≫ _ =
    (pointwiseAssoc K L).hom.app X.obj ≫ (q.symm f ≫ 𝟙 Y.obj)
  have hq : q.symm f = (ambientTensorAt K).map f ≫
      (ambientAdj (J := J) K).counit.app Y.obj := (ambientAdj (J := J) K).homEquiv_counit _ _ f
  rw [hq, Category.comp_id, Category.assoc]

private theorem uncurried_tensor_comparison (a : R ⊣ inclusion J)
    (X Y : Diagram J) (K L : SSet.{u})
    (h : L ⟶ (((reflectedTensor R).obj X).obj K ⟶[SSet.{u}] Y)) :
    uncurry (h ≫ tensorComparison a X Y K) =
      (endAdj (a.unit.app ((ambientTensorAt K).obj X.obj)) ⊗ₘ h) ≫
        Enriched.FunctorCategory.enrichedComp SSet.{u} X.obj (((reflectedTensor R).obj X).obj K).obj
          Y.obj := by
  rw [uncurry_natural_left]
  unfold tensorComparison
  rw [uncurry_curry, tensorUnit_eq]
  erw [← id_tensorHom K h, tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_tensorComparison (a : R ⊣ inclusion J) (X Y : Diagram J) (K : SSet.{u}) :
    IsIso (tensorComparison a X Y K) := by
  apply isIso_of_yoneda_map_bijective
  intro L
  convert (tensorTestEquiv a X Y K L).bijective using 1
  funext h
  apply uncurry_injective
  rw [uncurried_tensor_comparison]
  let g : (ambientTensorAt L).obj (((reflectedTensor R).obj X).obj K).obj ⟶ Y.obj :=
    endAdj.symm h
  have g_eq : endAdj g = h := Equiv.apply_symm_apply endAdj h
  rw [← g_eq]
  erw [← endAdj_comp (a.unit.app ((ambientTensorAt K).obj X.obj)) g]
  unfold tensorTestEquiv
  simp only [Equiv.trans_apply]
  erw [uncurry_homEquiv, Equiv.symm_apply_apply]
  apply congrArg (endAdj (K := K ⊗ L) (X := X.obj) (Y := Y.obj))
  let CY := (cotensor.obj (op L)).obj Y
  let TX := ((reflectedTensor R).obj X).obj K
  let q := (ambientAdj (J := J) L).homEquiv ((ambientTensorAt K).obj X.obj) Y.obj
  let p := (ambientAdj (J := J) L).homEquiv TX.obj Y.obj
  have cancel : (endAdj (K := L) (X := TX.obj) (Y := Y.obj)).symm (endAdj g) = g :=
    Equiv.symm_apply_apply _ _
  erw [cancel]
  let gp : TX ⟶ CY := ⟨p g⟩
  change (swapAssoc K L).hom.app X.obj ≫ _ =
    (swapAssoc K L).hom.app X.obj ≫ (q.symm (a.homEquiv _ _ gp) ≫ 𝟙 Y.obj)
  rw [Category.comp_id]
  apply congrArg ((swapAssoc K L).hom.app X.obj ≫ ·)
  apply q.injective
  change (ambientAdj (J := J) L).homEquiv _ _ ((ambientTensorAt L).map (a.unit.app _) ≫ g) =
    q (q.symm (a.homEquiv _ _ gp))
  rw [Equiv.apply_symm_apply, Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_unit]
  rfl

@[no_expose] noncomputable def tensorCotensorWitness (a : R ⊣ inclusion J) :
    SimplicialTensorCotensor (C := Diagram J) where
  tensor := reflectedTensor R
  cotensor := cotensor
  tensorHom := tensorHom a
  tensorCotensor := tensorCotensor a
  isIso_tensor := isIso_tensorComparison a
  isIso_cotensor := isIso_cotensorComparison a

section Model

variable [ModelCategory (Diagram J)]

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}

variable
  (hfib : ∀ ⦃X Y : Diagram J⦄ (p : X ⟶ Y),
    Fibration p ↔ ∀ x : J, Fibration ((evaluationAt x).map p))
  (hwe : ∀ ⦃X Y : Diagram J⦄ (p : X ⟶ Y),
    WeakEquivalence p ↔ ∀ x : J, WeakEquivalence ((evaluationAt x).map p))

include hfib hwe in
theorem strictLeibniz (a : R ⊣ inclusion J)
    {K L : SSet.{u}} {X Y : Diagram J} {j : K ⟶ L} {p : X ⟶ Y}
    (P : (cotensor (J := J)).PullbackObjObj j p) (hj : Mono j) (hp : Fibration p) :
    Fibration P.π ∧
      (WeakEquivalence p ∨ anodyneExtensions j → trivialFibrations (Diagram J) P.π) := by
  have pointwise (x : J) := kanLeibniz (evaluateLeibniz a P x) hj ((hfib p).1 hp x)
  have hP : Fibration P.π := (hfib _).2 (fun x ↦ (pointwise x).1)
  refine ⟨hP, fun h ↦ (mem_trivialFibrations_iff _).2 ⟨hP, (hwe _).2 fun x ↦ ?_⟩⟩
  apply (weakEquivalence_iff _).2
  exact ((pointwise x).2 (h.imp (fun h ↦ (hwe p).1 h x) id)).2

include hfib hwe in
theorem strictPushoutProduct (a : R ⊣ inclusion J)
    {K L : SSet.{u}} {A B : Diagram J} {j : K ⟶ L} {i : A ⟶ B}
    (P : (reflectedTensor R).PushoutObjObj i j) (hi : Cofibration i) (hj : Mono j) :
    Cofibration P.ι ∧
      (WeakEquivalence i ∨ anodyneExtensions j → trivialCofibrations (Diagram J) P.ι) := by
  let := hi
  constructor
  · apply (cofibration_iff _).2
    rw [← trivialFibrations_llp]
    intro X Y p hp
    let Q := PullbackObjObj.ofHasPullback (cotensor (J := J)) j p
    apply ((tensorCotensor a).hasLiftingProperty_iff P.flip Q).2
    obtain ⟨hpf, hpw⟩ := (mem_trivialFibrations_iff _).1 hp
    obtain ⟨hQf, hQw⟩ := (mem_trivialFibrations_iff _).1
      ((strictLeibniz hfib hwe a Q hj hpf).2 (Or.inl hpw))
    let := hQf
    let := hQw
    exact ModelCategory.cm4b _ _
  · intro h
    rw [← fibrations_llp]
    intro X Y p hp
    let Q := PullbackObjObj.ofHasPullback (cotensor (J := J)) j p
    apply ((tensorCotensor a).hasLiftingProperty_iff P.flip Q).2
    have hQ := strictLeibniz hfib hwe a Q hj ((fibration_iff _).2 hp)
    let := hQ.1
    rcases h with hiw | hja
    · let := hiw
      exact ModelCategory.cm4a _ _
    · have hQw := (mem_trivialFibrations_iff _).1 (hQ.2 (Or.inr hja))
      let := hQw.2
      exact ModelCategory.cm4b _ _

include hfib hwe in
theorem isSimplicialModelCategory (a : R ⊣ inclusion J) :
    HigherToposTheory.IsSimplicialModelCategory.{u} (Diagram J) := by
  let T := tensorCotensorWitness a
  refine ⟨T, ?_, ?_⟩
  · intro A B K L i j hi hj
    exact (strictPushoutProduct hfib hwe a
      (PushoutObjObj.ofHasPushout T.tensor i j) hi hj).1
  · intro A B K L i j hi hj h
    exact (strictPushoutProduct hfib hwe a
      (PushoutObjObj.ofHasPushout T.tensor i j) hi hj).2 h

/-- The two model assumptions in the literal classes of HTT 5.5.9.1. -/
theorem isSimplicialModelCategory_of_objectwise (a : R ⊣ inclusion J)
    (hF : ∀ ⦃X Y : Diagram J⦄ (p : X ⟶ Y),
      fibrations (Diagram J) p ↔ ∀ x : J, modelCategoryQuillen.J.rlp (p.hom.app x))
    (hW : ∀ ⦃X Y : Diagram J⦄ (p : X ⟶ Y),
      weakEquivalences (Diagram J) p ↔
        ∀ x : J, simplicialGeometricWeakEquivalences (p.hom.app x)) :
    HigherToposTheory.IsSimplicialModelCategory.{u} (Diagram J) := by
  apply isSimplicialModelCategory (a := a)
  · intro X Y p
    exact (fibration_iff p).trans ((hF p).trans (forall_congr' fun x ↦
      (modelCategoryQuillen.fibration_iff ((evaluationAt x).map p)).symm))
  · intro X Y p
    refine (weakEquivalence_iff p).trans ((hW p).trans (forall_congr' fun x ↦ ?_))
    exact (weakEquivalence_iff ((evaluationAt x).map p)).symm


end Model

/-- The full-subcategory enrichment inherited from the simplicial diagram category. -/
noncomputable abbrev diagramEnrichment (J : Type u) [SmallCategory J] :
    EnrichedOrdinaryCategory SSet.{u} (Diagram J) := inferInstance

attribute [instance 1100] diagramEnrichment

end HigherToposTheory.ProductPreservingDiagramSimplicial
