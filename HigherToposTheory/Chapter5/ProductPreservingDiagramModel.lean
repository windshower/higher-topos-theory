module

public import HigherToposTheory.Chapter5.EnrichedProductReflection
public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
public import HigherToposTheory.Chapter5.ProductPreservingDiagramSimplicial
import all HigherToposTheory.Chapter2.CoherentUnstraighteningEnrichment
import HigherToposTheory.Chapter3.RelativeNerveUnstraightening
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
import Mathlib.CategoryTheory.ObjectProperty.FunctorCategory.ExactColimits
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter1.SimplicialMappingPathComparison
import LeanFormalizations.Quasicategories.CylinderMappingFiberEquivalence
import LeanFormalizations.Quasicategories.ExInfinityFibrant
import LeanFormalizations.Quasicategories.ExInfinityWeakEquivalence

/-!
# The model structure on finite-product-preserving diagrams

[HTT Proposition 5.5.9.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=534),
April 2017, printed p. 516.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open HomotopicalAlgebra MorphismProperty
open EnrichedCategory
open scoped Simplicial

universe u

namespace HigherToposTheory.ProductPreservingDiagramModel

noncomputable section

open scoped SSet.modelCategoryQuillen

set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [SmallCategory C]

private local instance (F : Diagram C) : PreservesFiniteProducts F.obj := F.property

open EnrichedProductReflection

private abbrev Base := RelativeNerve.OrdinaryOppositeBase C

/-- The discrete enrichment of the opposite of `C` has enriched products in
presheaf variance, given by the original product projections in `C`. -/
private def products [HasFiniteProducts C] : Products (Base (C := C)) where
  obj X := op (∏ᶜ fun i ↦ (X.obj i).unop)
  ι X i :=
    { app _ := ↾fun _ ↦ (Pi.π (fun j ↦ (X.obj j).unop) i).op
      naturality _ _ a := by
        apply ConcreteCategory.hom_ext
        intro t
        exact (discreteSimplicialHom_restrict (C := Cat.of Cᵒᵖ) (x := X.obj i)
          (y := op (∏ᶜ fun j ↦ (X.obj j).unop)) a
          (Pi.π (fun j ↦ (X.obj j).unop) i).op).symm }
  bijective X d n := by
    constructor
    · intro f g h
      apply Quiver.Hom.unop_inj
      apply Pi.hom_ext
      intro i
      exact congrArg Quiver.Hom.unop (congrFun h i)
    · intro f
      refine ⟨(Pi.lift fun i ↦ (f i).unop).op, funext fun i ↦ ?_⟩
      apply Quiver.Hom.unop_inj
      change Pi.lift (fun j ↦ (f j).unop) ≫ Pi.π (fun j ↦ (X.obj j).unop) i = (f i).unop
      exact Pi.lift_comp_π _ i

/-- An ordinary covariant diagram, seen as an enriched presheaf on the discrete
opposite. Its values are the original simplicial sets with their original variance. -/
private def enrich (F : C ⥤ SSet.{u}) : SimplicialPresheafDiagram (Base (C := C)) :=
  ⟨SimplicialPresheaf.ofAction (fun x ↦ F.obj x.unop)
    (fun x y ↦ {
      app n := ↾fun p ↦ (F.map p.1.unop).app n p.2
      naturality _ _ a := by
        apply ConcreteCategory.hom_ext
        rintro ⟨f, v⟩
        change (F.map (((x ⟶[SSet.{u}] y).map a f).unop)).app _ ((F.obj y.unop).map a v) =
          (F.obj x.unop).map a ((F.map f.unop).app _ v)
        rw [discreteSimplicialHom_restrict (C := Cat.of Cᵒᵖ) (x := x) (y := y) a f]
        exact (F.map f.unop).naturality_apply a v })
    (fun x ↦ by
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      intro v
      change (F.map (𝟙 x.unop)).app n v = v
      rw [F.map_id]
      rfl)
    (fun x y z ↦ by
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      rintro ⟨f, g, v⟩
      change (F.map (g.unop ≫ f.unop)).app n v = (F.map f.unop).app n ((F.map g.unop).app n v)
      rw [F.map_comp, NatTrans.comp_app]
      rfl)⟩

private theorem enrich_act (F : C ⥤ SSet.{u}) {d e : C} {n : SimplexCategoryᵒᵖ}
    (f : d ⟶ e) (v : (F.obj d).obj n) :
    EnrichedProductReflection.Diagram.act (enrich F) (n := n) (x := op e) (y := op d) f.op v =
      (F.map f).app n v := by
  unfold EnrichedProductReflection.Diagram.act enrich
  rw [SimplicialPresheaf.ofAction_action]
  rfl

/-- Read the enriched action of an ordinary arrow as a simplicial map. -/
private def ordinaryMap (P : SimplicialPresheafDiagram (Base (C := C))) {x y : C} (f : x ⟶ y) :
    P.presheaf.value (op x) ⟶ P.presheaf.value (op y) where
  app n := ↾fun v ↦ EnrichedProductReflection.Diagram.act P (x := op y) (y := op x) f.op v
  naturality _ _ a := by
    apply ConcreteCategory.hom_ext
    intro v
    have h := EnrichedProductReflection.Diagram.act_map P a
      (x := op y) (y := op x) f.op v
    rw [discreteSimplicialHom_restrict (C := Cat.of Cᵒᵖ) (x := op y) (y := op x) a f.op] at h
    exact h.symm

private def ordinaryDiagram (P : SimplicialPresheafDiagram (Base (C := C))) : C ⥤ SSet.{u} where
  obj x := P.presheaf.value (op x)
  map := ordinaryMap P
  map_id x := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro v
    exact EnrichedProductReflection.Diagram.act_id P (op x) v
  map_comp f g := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro v
    exact EnrichedProductReflection.Diagram.act_comp P (x := op _) (y := op _) (z := op _)
      g.op f.op v

set_option maxHeartbeats 1200000 in
private theorem ordinaryMap_component {P Q : SimplicialPresheafDiagram (Base (C := C))}
    (f : P ⟶ Q) {x y : C} (g : x ⟶ y) :
    ordinaryMap P g ≫ SimplicialPresheafDiagram.component f (op y) =
      SimplicialPresheafDiagram.component f (op x) ≫ ordinaryMap Q g := by
  apply NatTrans.ext
  funext n
  have h := NatTrans.congr_app
    (SimplicialPresheaf.Transformation.action_naturality f (op y) (op x)) n
  apply ConcreteCategory.hom_ext
  intro v
  change (SimplicialPresheafDiagram.component f (op y)).app n
      (EnrichedProductReflection.Diagram.act P (x := op y) (y := op x) g.op v) =
    EnrichedProductReflection.Diagram.act Q (x := op y) (y := op x) g.op
      ((SimplicialPresheafDiagram.component f (op x)).app n v)
  exact ConcreteCategory.congr_hom h ⟨g.op, v⟩

private def ordinaryTransformation {P Q : SimplicialPresheafDiagram (Base (C := C))} (f : P ⟶ Q) :
    ordinaryDiagram P ⟶ ordinaryDiagram Q where
  app x := SimplicialPresheafDiagram.component f (op x)
  naturality _ _ g := ordinaryMap_component f g

private def ordinaryFunctor : SimplicialPresheafDiagram (Base (C := C)) ⥤ (C ⥤ SSet.{u}) where
  obj := ordinaryDiagram
  map := ordinaryTransformation
  map_id F := by
    apply NatTrans.ext
    funext x
    change SimplicialPresheafDiagram.component (𝟙 F) (op x) = 𝟙 _
    exact SimplicialPresheafDiagram.component_id F (op x)
  map_comp f g := by
    apply NatTrans.ext
    funext x
    change SimplicialPresheafDiagram.component (f ≫ g) (op x) =
      SimplicialPresheafDiagram.component f (op x) ≫ SimplicialPresheafDiagram.component g (op x)
    exact SimplicialPresheafDiagram.component_comp f g (op x)


private def liftTransformation {P Q : SimplicialPresheafDiagram (Base (C := C))}
    (f : ordinaryDiagram P ⟶ ordinaryDiagram Q) : P ⟶ Q :=
  SimplicialPresheaf.Transformation.ofAction (fun x ↦ f.app x.unop) (fun x y ↦ by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    rintro ⟨g, v⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality g.unop) n) v)

set_option maxHeartbeats 800000 in
private def ordinaryHomEquiv (P Q : SimplicialPresheafDiagram (Base (C := C))) :
    (P ⟶ Q) ≃ (ordinaryDiagram P ⟶ ordinaryDiagram Q) where
  toFun := ordinaryTransformation
  invFun := liftTransformation
  left_inv f := by
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x
  right_inv f := by
    apply NatTrans.ext
    funext x
    change SimplicialPresheafDiagram.component (liftTransformation f) (op x) = f.app x
    exact SimplicialPresheaf.Transformation.mapValue_ofAction (P := P.presheaf)
      (Q := Q.presheaf) _ _ (op x)

private def ordinaryEnrichIso (F : C ⥤ SSet.{u}) : ordinaryDiagram (enrich F) ≅ F :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {x y} f ↦ by
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro v
    exact enrich_act F f v)

private def familyOf {k : ℕ} (X : Fin k → C) : Family (Base (C := C)) :=
  ⟨k, fun i ↦ op (X i)⟩

private def productMap [HasFiniteProducts C] (F : C ⥤ SSet.{u}) {k : ℕ} (X : Fin k → C) :
    F.obj (∏ᶜ X) ⟶ tuple (fun i ↦ F.obj (X i)) :=
  tupleLift fun i ↦ F.map (Pi.π X i)

private theorem preservesFiniteProducts_iff [HasFiniteProducts C] (F : C ⥤ SSet.{u}) :
    PreservesFiniteProducts F ↔ ∀ (k : ℕ) (X : Fin k → C), IsIso (productMap F X) := by
  constructor
  · intro h k X
    let := h
    let a := isLimitOfHasProductOfPreservesLimit F X
    let b := tupleIsLimit (fun i ↦ F.obj (X i))
    change IsIso (b.lift (Fan.mk _ (fun i ↦ F.map (Pi.π X i))))
    exact (a.conePointUniqueUpToIso b).isIso_hom
  · intro h
    constructor
    intro k
    constructor
    intro K
    let X : Fin k → C := fun i ↦ K.obj ⟨i⟩
    let e : Discrete.functor X ≅ K := Discrete.natIso fun _ ↦ Iso.refl _
    let : PreservesLimit (Discrete.functor X) F := by
      apply preservesLimit_of_preserves_limit_cone (productIsProduct X)
      refine (isLimitMapConeFanMkEquiv F X (Pi.π X)).symm ?_
      let t := tupleIsLimit (fun i ↦ F.obj (X i))
      let : IsIso (t.lift (Fan.mk _ (fun i ↦ F.map (Pi.π X i)))) := h k X
      exact IsLimit.ofPointIso t
    exact preservesLimit_of_iso_diagram F e

private theorem ordinaryDiagram_preserves_iff [HasFiniteProducts C]
    (P : SimplicialPresheafDiagram (Base (C := C))) :
    PreservesFiniteProducts (ordinaryDiagram P) ↔
      EnrichedProductReflection.Diagram.PreservesProducts products P := by
  rw [preservesFiniteProducts_iff]
  constructor
  · intro h X
    exact h X.size (fun i ↦ (X.obj i).unop)
  · intro h k X
    exact h (familyOf X)

private theorem enrich_preserves [HasFiniteProducts C] (F : C ⥤ SSet.{u})
    [PreservesFiniteProducts F] : EnrichedProductReflection.Diagram.PreservesProducts products (enrich F) :=
  (ordinaryDiagram_preserves_iff (enrich F)).1
    ⟨fun _ ↦ preservesLimitsOfShape_of_natIso (ordinaryEnrichIso F).symm⟩


open EnrichedProductReflection.Diagram (mapping mappingPrecomp mappingPrecomp_evaluate)

private theorem enrichedPrecomp_bijective
    {P Q T : SimplicialPresheafDiagram (Base (C := C))} (a : P ⟶ Q)
    [IsIso (mappingPrecomp (G := T) a)] : Function.Bijective (fun f : Q ⟶ T ↦ a ≫ f) := by
  let p := (mappingPrecomp (G := T) a).app (op ⦋0⦌)
  let h : IsIso p := inferInstanceAs (IsIso ((mappingPrecomp (G := T) a).app (op ⦋0⦌)))
  let e := (SimplicialPresheafDiagram.zeroHomEquiv Q T).trans
    ((Equiv.ofBijective p ((isIso_iff_bijective _).1 h)).trans
      (SimplicialPresheafDiagram.zeroHomEquiv P T).symm)
  convert e.bijective using 1
  funext f
  apply (SimplicialPresheafDiagram.zeroHomEquiv P T).injective
  change (SimplicialPresheafDiagram.zeroHomEquiv P T) (a ≫ f) =
    (SimplicialPresheafDiagram.zeroHomEquiv P T)
      ((SimplicialPresheafDiagram.zeroHomEquiv P T).symm
        (p (SimplicialPresheafDiagram.zeroHomEquiv Q T f)))
  rw [Equiv.apply_symm_apply]
  apply EnrichedProductReflection.Diagram.Param.ext
  intro d n k v
  rw [mappingPrecomp_evaluate]
  simp only [SimplicialPresheafDiagram.zeroHomEquiv, Equiv.coe_fn_mk,
    EnrichedProductReflection.Diagram.Param.evaluate,
    SimplicialPresheaf.ParameterizedTransformation.ofTransformation,
    SimplicialPresheafDiagram.component_comp, NatTrans.comp_app]
  rfl

/-- The original product reflection of a diagram. -/
def reflectionObj [HasFiniteProducts C] (F : C ⥤ SSet.{u}) : Diagram C :=
  ⟨ordinaryDiagram (EnrichedProductReflection.Diagram.LPlus products (enrich F)),
    (ordinaryDiagram_preserves_iff _).2
      (EnrichedProductReflection.Diagram.productReflection products (enrich F)).1⟩

/-- The ordinary unit is the original enriched finite-product unit evaluated
on the discrete opposite indexing category. -/
def reflectionUnit [HasFiniteProducts C] (F : C ⥤ SSet.{u}) : F ⟶ (reflectionObj F).obj :=
  (ordinaryEnrichIso F).inv ≫
    ordinaryFunctor.map (EnrichedProductReflection.Diagram.unit products (enrich F))

private theorem reflectionUnit_bijective [HasFiniteProducts C] (F : C ⥤ SSet.{u}) (G : Diagram C) :
    Function.Bijective (fun g : reflectionObj F ⟶ G ↦ reflectionUnit F ≫ (inclusion C).map g) := by
  let := (EnrichedProductReflection.Diagram.productReflection products (enrich F)).2
    (enrich G.obj) (enrich_preserves G.obj)
  let P := enrich F
  let Q := EnrichedProductReflection.Diagram.LPlus products P
  let T := enrich G.obj
  let a : P ⟶ Q := EnrichedProductReflection.Diagram.unit products P
  let r : (Q ⟶ T) ≃ (P ⟶ T) := Equiv.ofBijective _ (enrichedPrecomp_bijective (T := T) a)
  let e : (reflectionObj F ⟶ G) ≃ (F ⟶ G.obj) :=
    ((ObjectProperty.fullyFaithfulι
      (show ObjectProperty (C ⥤ SSet.{u}) from PreservesFiniteProducts)).homEquiv).trans
    (((Iso.refl _).homCongr (ordinaryEnrichIso G.obj).symm).trans
    ((ordinaryHomEquiv Q T).symm.trans (r.trans
    ((ordinaryHomEquiv P T).trans ((ordinaryEnrichIso F).homCongr (ordinaryEnrichIso G.obj))))))
  change Function.Bijective (fun g : reflectionObj F ⟶ G ↦ reflectionUnit F ≫ g.hom)
  convert e.bijective using 1
  funext g
  let f := (ordinaryHomEquiv Q T).symm
    (((inclusion C).map g) ≫ (ordinaryEnrichIso G.obj).inv)
  have hf : ordinaryFunctor.map f = (inclusion C).map g ≫ (ordinaryEnrichIso G.obj).inv :=
    (ordinaryHomEquiv Q T).apply_symm_apply _
  change reflectionUnit F ≫ (inclusion C).map g =
    (ordinaryEnrichIso F).inv ≫ ordinaryFunctor.map (a ≫ f) ≫ (ordinaryEnrichIso G.obj).hom
  rw [Functor.map_comp, hf]
  simp [reflectionUnit, a, P, Category.assoc]

private def reflectionHomEquiv [HasFiniteProducts C] (F : C ⥤ SSet.{u}) (G : Diagram C) :
    (reflectionObj F ⟶ G) ≃ (F ⟶ (inclusion C).obj G) :=
  Equiv.ofBijective _ (reflectionUnit_bijective F G)

private theorem reflectionHomEquiv_natural [HasFiniteProducts C] (F : C ⥤ SSet.{u})
    (G G' : Diagram C) (g : G ⟶ G') (h : reflectionObj F ⟶ G) :
    reflectionHomEquiv F G' (h ≫ g) = reflectionHomEquiv F G h ≫ (inclusion C).map g := by
  change reflectionUnit F ≫ (inclusion C).map (h ≫ g) = _
  rw [Functor.map_comp, ← Category.assoc]
  rfl

/-- The actual reflector of ordinary diagrams to product-preserving diagrams. -/
def reflection [HasFiniteProducts C] : (C ⥤ SSet.{u}) ⥤ Diagram C :=
  Adjunction.leftAdjointOfEquiv reflectionHomEquiv reflectionHomEquiv_natural

/-- The ordinary reflection adjunction has the original precomposition map on Hom. -/
def reflectionAdjunction [HasFiniteProducts C] : reflection (C := C) ⊣ inclusion C :=
  Adjunction.adjunctionOfEquivLeft reflectionHomEquiv reflectionHomEquiv_natural


section Transfer

variable [HasFiniteProducts C]

private instance reflectiveInclusion : Reflective (inclusion C) :=
  ⟨reflection, reflectionAdjunction⟩

private instance diagramLimits : HasLimitsOfSize.{u, u} (Diagram C) :=
  hasLimits_of_reflective (inclusion C)

private instance diagramColimits : HasColimitsOfSize.{u, u} (Diagram C) :=
  hasColimits_of_reflective (inclusion C)

private instance closedUnderFilteredColimits (J : Type u) [SmallCategory J] [IsFiltered J] :
    (show ObjectProperty (C ⥤ SSet.{u}) from PreservesFiniteProducts).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le _ := by
    rintro ⟨h⟩
    constructor
    intro k
    let p : ObjectProperty (C ⥤ SSet.{u}) := ObjectProperty.preservesLimitsOfShape (Discrete (Fin k))
    apply p.prop_of_isColimit h.isColimit
    intro j
    exact (h.prop_diag_obj j).preserves k

private instance inclusionPreservesFiltered (κ : Cardinal.{u}) [Fact κ.IsRegular] :
    (inclusion C).IsCardinalAccessible κ where
  preservesColimitOfShape J _ _ := by
    let : IsFiltered J := isFiltered_of_isCardinalFiltered J κ
    infer_instance

private instance diagramLocallyPresentable : IsLocallyPresentable.{u} (Diagram C) := by
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  exact ⟨Cardinal.aleph0, inferInstance, (reflectionAdjunction (C := C)).isCardinalLocallyPresentable _⟩

/-- The geometric weak equivalences on the original components. -/
def weakEquivalenceClass : MorphismProperty (Diagram C) :=
  (simplicialGeometricWeakEquivalences.functorCategory C).inverseImage (inclusion C)

/-- The original Kan horn lifting tests on the actual components. -/
def fibrationClass : MorphismProperty (Diagram C) :=
  (modelCategoryQuillen.J.rlp.functorCategory C).inverseImage (inclusion C)

private instance weakEquivalenceClass_twoOfThree : (weakEquivalenceClass (C := C)).HasTwoOutOfThreeProperty := by
  let : ModelCategory (C ⥤ SSet.{u}) := projectiveKanQuillenModelCategory C
  unfold weakEquivalenceClass
  rw [← projectiveKanQuillenModelCategory_geometricWeakEquivalences C]
  infer_instance

/-- The free diagram generating maps, followed by the original reflector. -/
def reflectedGenerators (G : MorphismProperty SSet.{u}) : MorphismProperty (Diagram C) :=
  ofHoms (fun a : C × G.toSet ↦
    reflection.map ((evaluationLeftAdjoint SSet.{u} a.1).map (G.homFamily a.2)))

private instance reflectedGenerators_small (G : MorphismProperty SSet.{u}) [IsSmall.{u} G] :
    IsSmall.{u} (reflectedGenerators (C := C) G) := by
  unfold reflectedGenerators
  infer_instance

private theorem reflectedGenerators_rlp (G : MorphismProperty SSet.{u}) :
    (reflectedGenerators (C := C) G).rlp = (G.rlp.functorCategory C).inverseImage (inclusion C) := by
  rw [← projectiveGenerators_rlp, projectiveGenerators_eq_ofHoms]
  ext X Y p
  constructor
  · intro hp A B i hi
    obtain ⟨⟨j, g⟩⟩ := hi
    exact (reflectionAdjunction.hasLiftingProperty_iff _ p).1
      (hp _ (ofHoms.mk ((j, g) : C × G.toSet)))
  · intro hp A B i hi
    obtain ⟨⟨j, g⟩⟩ := hi
    exact (reflectionAdjunction.hasLiftingProperty_iff _ p).2
      (hp _ (ofHoms.mk ((j, g) : C × G.toSet)))

private theorem reflectedHorns_rlp :
    (reflectedGenerators (C := C) modelCategoryQuillen.J).rlp = fibrationClass :=
  reflectedGenerators_rlp _

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

private theorem reflectedBoundaries_rlp :
    (reflectedGenerators (C := C) modelCategoryQuillen.I).rlp = fibrationClass ⊓ weakEquivalenceClass := by
  have hi : modelCategoryQuillen.I.{u}.rlp = trivialFibrations SSet.{u} := by
    rw [← SSet.rlp_monomorphisms, ← modelCategoryQuillen.cofibrations_eq, cofibrations_rlp]
  rw [reflectedGenerators_rlp, hi]
  ext X Y f
  exact forall_and

private theorem generatedWfs (G : MorphismProperty (Diagram C)) [IsSmall.{u} G] :
    IsWeakFactorizationSystem G.rlp.llp G.rlp := by
  have := hasFunctorialFactorization_smallObject G
  refine ⟨rlp_llp_rlp _, rfl, ?_⟩
  rw [← weakSaturation_eq_llp_rlp_of_isLocallyPresentable]
  infer_instance

@[instance_reducible]
private def transferredModel
    (acyclic : (fibrationClass (C := C)).llp ≤ weakEquivalenceClass) : ModelCategory (Diagram C) := by
  let : CategoryWithFibrations (Diagram C) := ⟨fibrationClass⟩
  let : CategoryWithWeakEquivalences (Diagram C) := ⟨weakEquivalenceClass⟩
  let : CategoryWithCofibrations (Diagram C) := ⟨(fibrationClass ⊓ weakEquivalenceClass).llp⟩
  have htriv : (fibrationClass (C := C)).llp = trivialCofibrations (Diagram C) := by
    apply le_antisymm
    · exact le_inf (antitone_llp inf_le_left) acyclic
    · intro X Y f hf
      let G := reflectedGenerators (C := C) modelCategoryQuillen.J
      let := generatedWfs G
      let d := factorizationData G.rlp.llp G.rlp f
      have hi : (fibrationClass (C := C)).llp d.i := by
        rw [← reflectedHorns_rlp]
        exact d.hi
      have hp : fibrationClass d.p := by
        rw [← reflectedHorns_rlp]
        exact d.hp
      have hw : weakEquivalenceClass d.p := (weakEquivalenceClass (C := C)).of_precomp d.i d.p
        (acyclic _ hi) (by rw [d.fac]; exact hf.2)
      have : HasLiftingProperty f d.p := hf.1 _ ⟨hp, hw⟩
      exact (fibrationClass (C := C)).llp.of_retract (RetractArrow.ofLeftLiftingProperty d.fac) hi
  let : IsSmall.{u} modelCategoryQuillen.I.{u} := isSmall_ofHoms _
  let : IsWeakFactorizationSystem (cofibrations (Diagram C)) (trivialFibrations (Diagram C)) := by
    change IsWeakFactorizationSystem (fibrationClass ⊓ weakEquivalenceClass).llp
      (fibrationClass ⊓ weakEquivalenceClass : MorphismProperty (Diagram C))
    rw [← reflectedBoundaries_rlp]
    exact generatedWfs _
  let : IsWeakFactorizationSystem (trivialCofibrations (Diagram C)) (fibrations (Diagram C)) := by
    change IsWeakFactorizationSystem (trivialCofibrations (Diagram C)) fibrationClass
    rw [← htriv, ← reflectedHorns_rlp]
    exact generatedWfs _
  let : (weakEquivalences (Diagram C)).HasTwoOutOfThreeProperty :=
    weakEquivalenceClass_twoOfThree
  exact ModelCategory.mk' _

open MonoidalClosed LeanFormalizations.Quasicategories

/-- Postcomposition with any finite-product-preserving simplicial-set functor restricts. -/
private abbrev postcompose (F : SSet.{u} ⥤ SSet.{u}) [PreservesFiniteProducts F] :
    Diagram C ⥤ Diagram C :=
  (show ObjectProperty (C ⥤ SSet.{u}) from PreservesFiniteProducts).lift ((show ObjectProperty (C ⥤ SSet.{u}) from PreservesFiniteProducts).ι ⋙ (Functor.whiskeringRight _ _ _).obj F)
    (fun X ↦ by
      let : PreservesFiniteProducts X.obj := X.property
      change PreservesFiniteProducts (X.obj ⋙ F)
      infer_instance)

/-- Pointwise Ex∞ preserves strict diagrams. -/
private abbrev replace : Diagram C ⥤ Diagram C := postcompose exInfinity

/-- Pointwise cotensor with the standard interval preserves strict diagrams. -/
private def path : Diagram C ⥤ Diagram C := postcompose (ihom (Δ[1] : SSet.{u}))

/-- The constant terminal diagram is itself product-preserving. -/
private def terminalDiagram : Diagram C :=
  ⟨(Functor.const C).obj (⊤_ SSet.{u}), by
    refine ⟨fun _ ↦ ⟨fun {_} ↦ ⟨fun {_} _ ↦ ⟨?_⟩⟩⟩⟩
    exact IsLimit.mk (fun _ ↦ terminalIsTerminal.from _)
      (fun _ _ ↦ terminalIsTerminal.hom_ext _ _)
      (fun _ _ _ ↦ terminalIsTerminal.hom_ext _ _)⟩

private def toTerminal (X : Diagram C) : X ⟶ terminalDiagram :=
  ObjectProperty.homMk ((Functor.isTerminalConst C terminalIsTerminal).from X.obj)

/-- Pointwise cartesian square, with the same product as simultaneous endpoint evaluation. -/
private abbrev squareFunctor : SSet.{u} ⥤ SSet.{u} where
  obj X := X ⊗ X
  map f := f ⊗ₘ f
  map_id X := by simp
  map_comp f g := by simp

private def squareFst : squareFunctor.{u} ⟶ 𝟭 SSet.{u} where
  app X := fst X X
  naturality _ _ f := tensorHom_fst f f

private def squareSnd : squareFunctor.{u} ⟶ 𝟭 SSet.{u} where
  app X := snd X X
  naturality _ _ f := tensorHom_snd f f

private instance : PreservesFiniteProducts squareFunctor.{u} := by
  refine ⟨fun _ ↦ ⟨fun {F} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩⟩
  let left : Cone (F ⋙ squareFunctor) ⥤ Cone F :=
    Cone.postcompose (Functor.whiskerLeft F squareFst)
  let right : Cone (F ⋙ squareFunctor) ⥤ Cone F :=
    Cone.postcompose (Functor.whiskerLeft F squareSnd)
  refine IsLimit.mk
    (fun s ↦ CartesianMonoidalCategory.lift (hc.lift (left.obj s)) (hc.lift (right.obj s)))
    (fun s j ↦ ?_) (fun s m hm ↦ ?_)
  · change CartesianMonoidalCategory.lift _ _ ≫ (c.π.app j ⊗ₘ c.π.app j) = _
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, tensorHom_fst, lift_fst_assoc]
      exact hc.fac (left.obj s) j
    · simp only [Category.assoc, tensorHom_snd, lift_snd_assoc]
      exact hc.fac (right.obj s) j
  · apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst]
      refine hc.uniq (left.obj s) _ (fun j ↦ ?_)
      have h := congrArg (· ≫ fst (F.obj j) (F.obj j)) (hm j)
      change (m ≫ (c.π.app j ⊗ₘ c.π.app j)) ≫ fst _ _ = _ at h
      change m ≫ fst _ _ ≫ c.π.app j = s.π.app j ≫ fst _ _
      simpa only [Category.assoc, tensorHom_fst] using h
    · rw [lift_snd]
      refine hc.uniq (right.obj s) _ (fun j ↦ ?_)
      have h := congrArg (· ≫ snd (F.obj j) (F.obj j)) (hm j)
      change (m ≫ (c.π.app j ⊗ₘ c.π.app j)) ≫ snd _ _ = _ at h
      change m ≫ snd _ _ ≫ c.π.app j = s.π.app j ≫ snd _ _
      simpa only [Category.assoc, tensorHom_snd] using h

private abbrev square : Diagram C ⥤ Diagram C := postcompose squareFunctor

/-- The unit of the pointwise replacement. -/
private def replaceUnit (X : Diagram C) : X ⟶ replace.obj X :=
  ObjectProperty.homMk (Functor.whiskerLeft X.obj exInfinityUnit)

/-- Constant paths in the pointwise interval cotensor. -/
private def constantPath (X : Diagram C) : X ⟶ path.obj X :=
  ObjectProperty.homMk
    { app c := SimplicialMappingPath.constantPath (X.obj.obj c)
      naturality _ _ f := (SimplicialMappingPath.constantPath_naturality (X.obj.map f)).symm }

/-- The pointwise pair of endpoints of a path. -/
private def endpoints (X : Diagram C) : path.obj X ⟶ square.obj X :=
  ObjectProperty.homMk
    { app c := arrowEndpoints (X.obj.obj c)
      naturality _ _ f := arrowEndpoints_postcomp (X.obj.map f) }

private def pair {X Y : Diagram C} (l r : X ⟶ Y) : X ⟶ square.obj Y :=
  ObjectProperty.homMk
    { app c := CartesianMonoidalCategory.lift (l.hom.app c) (r.hom.app c)
      naturality c d f := by
        change X.obj.map f ≫ CartesianMonoidalCategory.lift (l.hom.app d) (r.hom.app d) =
          CartesianMonoidalCategory.lift (l.hom.app c) (r.hom.app c) ≫
            (Y.obj.map f ⊗ₘ Y.obj.map f)
        apply CartesianMonoidalCategory.hom_ext
        · simpa only [Category.assoc, lift_fst_assoc, lift_fst, tensorHom_fst]
            using l.hom.naturality f
        · simpa only [Category.assoc, lift_snd_assoc, lift_snd, tensorHom_snd]
            using r.hom.naturality f }

private theorem geom_of_extension_and_homotopy {X Y : SSet.{u}} (i : X ⟶ Y)
    (r : Y ⟶ exInfinity.obj X) (hr : i ≫ r = exInfinityUnit.app X)
    (H : SSet.Homotopy (r ≫ exInfinity.map i) (exInfinityUnit.app Y)) :
    simplicialGeometricWeakEquivalences i := by
  let L := toKanHomotopyCategory.{u}
  let : (exInfinity.obj Y).KanComplex := kanComplex_exInfinity Y
  let : IsIso (L.map (exInfinityUnit.app X)) := isIso_toKanHomotopyCategory_map_exInfinityUnit X
  let : IsIso (L.map (exInfinityUnit.app Y)) := isIso_toKanHomotopyCategory_map_exInfinityUnit Y
  have hleft : L.map i ≫ L.map r = L.map (exInfinityUnit.app X) := by
    rw [← L.map_comp, hr]
  have hright : L.map r ≫ L.map (exInfinity.map i) = L.map (exInfinityUnit.app Y) := by
    rw [← L.map_comp]
    exact (toKanHomotopyCategory_map_eq_iff_homotopy _ _).2 ⟨H⟩
  have hnat : L.map i ≫ L.map (exInfinityUnit.app Y) =
      L.map (exInfinityUnit.app X) ≫ L.map (exInfinity.map i) := by
    simpa only [Functor.map_comp, Functor.id_map] using congrArg L.map (exInfinityUnit.naturality i)
  refine (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map i).2 ?_
  change IsIso (L.map i)
  refine ⟨⟨L.map r ≫ inv (L.map (exInfinityUnit.app X)), ?_, ?_⟩⟩
  · rw [← Category.assoc, hleft, IsIso.hom_inv_id]
  · apply (cancel_mono (L.map (exInfinityUnit.app Y))).1
    simp only [Category.assoc, Category.id_comp, hnat, IsIso.inv_hom_id_assoc, hright]

omit [HasFiniteProducts C] in
/-- A map of strict diagrams with the LLP against all objectwise Kan fibrations
is a geometric weak equivalence at each object. -/
private theorem transferAcyclic :
    (fibrationClass (C := C)).llp ≤ weakEquivalenceClass := by
  intro X Y i hi
  have hterminal : fibrationClass (toTerminal (replace.obj X)) := by
    intro c
    let := kanComplex_exInfinity (X.obj.obj c)
    apply (modelCategoryQuillen.fibration_iff _).1
    change Fibration (terminal.from (exInfinity.obj (X.obj.obj c)))
    infer_instance
  let first : CommSq (replaceUnit X) i (toTerminal (replace.obj X)) (toTerminal Y) :=
    ⟨by
      apply ObjectProperty.hom_ext
      exact (Functor.isTerminalConst C terminalIsTerminal).hom_ext _ _⟩
  obtain ⟨fill⟩ := ((hi _ hterminal).sq_hasLift first).exists_lift
  let r := fill.l
  have hr : i ≫ r = replaceUnit X := fill.fac_left
  let l := r ≫ replace.map i
  let g := replaceUnit Y
  have agree (c : C) : i.hom.app c ≫ l.hom.app c = i.hom.app c ≫ g.hom.app c := by
    have hr' : i.hom.app c ≫ r.hom.app c = exInfinityUnit.app (X.obj.obj c) :=
      congrArg (fun f : X ⟶ replace.obj X ↦ f.hom.app c) hr
    change i.hom.app c ≫ r.hom.app c ≫ exInfinity.map (i.hom.app c) =
      i.hom.app c ≫ exInfinityUnit.app (Y.obj.obj c)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ exInfinity.map (i.hom.app c)) hr').trans
        (exInfinityUnit.naturality (i.hom.app c)).symm)
  let second : CommSq (i ≫ g ≫ constantPath (replace.obj Y))
      i (endpoints (replace.obj Y)) (pair l g) :=
    ⟨by
      apply ObjectProperty.hom_ext
      apply NatTrans.ext
      funext c
      change (i.hom.app c ≫ g.hom.app c ≫ SimplicialMappingPath.constantPath _) ≫
        arrowEndpoints _ = i.hom.app c ≫
        CartesianMonoidalCategory.lift (l.hom.app c) (g.hom.app c)
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, arrowEndpoints, lift_fst,
          SimplicialMappingPath.constantPath_endpoint, Category.comp_id]
        exact (agree c).symm
      · simp only [Category.assoc, arrowEndpoints, lift_snd,
          SimplicialMappingPath.constantPath_endpoint, Category.comp_id]⟩
  have hendpoints : fibrationClass (endpoints (replace.obj Y)) := by
    intro c
    let := kanComplex_exInfinity (Y.obj.obj c)
    exact (modelCategoryQuillen.fibration_iff _).1
      (fibration_arrowEndpoints (exInfinity.obj (Y.obj.obj c)))
  obtain ⟨liftedPath⟩ := ((hi _ hendpoints).sq_hasLift second).exists_lift
  intro c
  let h : Y.obj.obj c ⟶ SimplicialMappingPath.paths (exInfinity.obj (Y.obj.obj c)) :=
    liftedPath.l.hom.app c
  let f₀ : Y.obj.obj c ⟶ exInfinity.obj (Y.obj.obj c) := l.hom.app c
  let f₁ : Y.obj.obj c ⟶ exInfinity.obj (Y.obj.obj c) := g.hom.app c
  have hpair : h ≫ arrowEndpoints (exInfinity.obj (Y.obj.obj c)) =
      CartesianMonoidalCategory.lift f₀ f₁ := by
    have hp := congrArg (fun f : Y ⟶ square.obj (replace.obj Y) ↦ f.hom.app c)
      liftedPath.fac_right
    change h ≫ arrowEndpoints _ = CartesianMonoidalCategory.lift f₀ f₁ at hp
    exact hp
  have h₀ : h ≫ arrowEndpoint _ 0 = f₀ := by
    simpa only [Category.assoc, arrowEndpoints, lift_fst]
      using congrArg (· ≫ fst _ _) hpair
  have h₁ : h ≫ arrowEndpoint _ 1 = f₁ := by
    simpa only [Category.assoc, arrowEndpoints, lift_snd]
      using congrArg (· ≫ snd _ _) hpair
  refine geom_of_extension_and_homotopy (i.hom.app c) (r.hom.app c)
    (congrArg (fun f : X ⟶ replace.obj X ↦ f.hom.app c) hr) ?_
  refine simplicialHomotopyOfCylinder
    ((β_ (Y.obj.obj c) (Δ[1] : SSet.{u})).hom ≫ uncurry h) ?_ ?_
  · rw [← Category.assoc, ι₀_braiding_eq_leftCylinderEndpoint, ← curry_arrowEndpoint, curry_uncurry]
    exact h₀
  · rw [← Category.assoc, ι₁_braiding_eq_leftCylinderEndpoint, ← curry_arrowEndpoint, curry_uncurry]
    exact h₁


/-- The transferred model on the original finite-product-preserving diagrams. -/
@[instance_reducible] def modelCategory : ModelCategory (Diagram C) :=
  transferredModel transferAcyclic

/-- The weak equivalences are the original componentwise weak homotopy equivalences. -/
theorem weakEquivalences_eq :
    letI := modelCategory (C := C)
    weakEquivalences (Diagram C) = weakEquivalenceClass := by rfl

/-- The fibrations are the original componentwise Kan fibrations. -/
theorem fibrations_eq :
    letI := modelCategory (C := C)
    fibrations (Diagram C) = fibrationClass := by rfl


/-- A strict diagram map is a weak equivalence exactly when each component is. -/
theorem weakEquivalences_iff {X Y : Diagram C} (p : X ⟶ Y) :
    letI := modelCategory (C := C)
    weakEquivalences (Diagram C) p ↔
      ∀ c : C, simplicialGeometricWeakEquivalences (p.hom.app c) := by
  exact Iff.of_eq (congrArg (fun P : MorphismProperty (Diagram C) ↦ P p)
    (weakEquivalences_eq (C := C)))

/-- A strict diagram map is a fibration exactly when each component is a Kan fibration. -/
theorem fibrations_iff {X Y : Diagram C} (p : X ⟶ Y) :
    letI := modelCategory (C := C)
    fibrations (Diagram C) p ↔ ∀ c : C, modelCategoryQuillen.J.rlp (p.hom.app c) := by
  exact Iff.of_eq (congrArg (fun P : MorphismProperty (Diagram C) ↦ P p)
    (fibrations_eq (C := C)))

/-- The original reflector is left Quillen for the ambient projective Kan model. -/
theorem reflection_isQuillenAdjunction :
    letI := projectiveKanQuillenModelCategory C
    letI := modelCategory (C := C)
    IsQuillenAdjunction (reflectionAdjunction (C := C)) := by
  let ambient := projectiveKanQuillenModelCategory C
  let strict := modelCategory (C := C)
  let : CategoryWithWeakEquivalences (Diagram C) := strict.categoryWithWeakEquivalences
  have hFib : fibrations (Diagram C) = (fibrations (C ⥤ SSet.{u})).inverseImage (inclusion C) :=
    (fibrations_eq (C := C)).trans (congrArg (fun P ↦ P.inverseImage (inclusion C))
      (projectiveKanQuillenModelCategory_fibrations_eq_hornRlp C)).symm
  have hWE : weakEquivalences (Diagram C) =
      (weakEquivalences (C ⥤ SSet.{u})).inverseImage (inclusion C) :=
    (weakEquivalences_eq (C := C)).trans (congrArg (fun P ↦ P.inverseImage (inclusion C))
      (projectiveKanQuillenModelCategory_geometricWeakEquivalences C)).symm
  have mapFibration {X Y : Diagram C} (p : X ⟶ Y) (hp : fibrations (Diagram C) p) :
      fibrations (C ⥤ SSet.{u}) ((inclusion C).map p) := by
    change ((fibrations (C ⥤ SSet.{u})).inverseImage (inclusion C)) p
    rw [← hFib]
    exact hp
  have mapWeakEquivalence {X Y : Diagram C} (p : X ⟶ Y)
      (hp : weakEquivalences (Diagram C) p) :
      weakEquivalences (C ⥤ SSet.{u}) ((inclusion C).map p) := by
    change ((weakEquivalences (C ⥤ SSet.{u})).inverseImage (inclusion C)) p
    rw [← hWE]
    exact hp
  constructor
  · intro X Y i hi
    rw [← trivialFibrations_llp (C := C ⥤ SSet.{u})] at hi
    rw [← trivialFibrations_llp (C := Diagram C)]
    intro U V p hp
    exact (reflectionAdjunction.hasLiftingProperty_iff i p).2
      (hi _ ⟨mapFibration p hp.1, mapWeakEquivalence p hp.2⟩)
  · intro X Y i hi
    rw [← fibrations_llp (C := C ⥤ SSet.{u})] at hi
    rw [← fibrations_llp (C := Diagram C)]
    intro U V p hp
    exact (reflectionAdjunction.hasLiftingProperty_iff i p).2 (hi _ (mapFibration p hp))


end Transfer

end


noncomputable section

variable {C : Type u} [SmallCategory C] [HasFiniteProducts C]

/-- The cotensor of a strict diagram is the pointwise simplicial cotensor. -/
abbrev cotensor : SSet.{u}ᵒᵖ ⥤ Diagram C ⥤ Diagram C := ProductPreservingDiagramSimplicial.cotensor

/-- The tensor is obtained by reflecting the pointwise Cartesian product. -/
abbrev tensor : Diagram C ⥤ SSet.{u} ⥤ Diagram C :=
  ProductPreservingDiagramSimplicial.reflectedTensor (reflection (C := C))

/-- HTT Proposition 5.5.9.1, with the original simplicial enrichment and classes. -/
theorem isSimplicialModelCategory :
    letI := modelCategory (C := C)
    IsSimplicialModelCategory.{u} (Diagram C) := by
  let := modelCategory (C := C)
  apply ProductPreservingDiagramSimplicial.isSimplicialModelCategory_of_objectwise
    (reflectionAdjunction (C := C))
  · intro X Y p
    exact fibrations_iff p
  · intro X Y p
    exact weakEquivalences_iff p

end

end HigherToposTheory.ProductPreservingDiagramModel
