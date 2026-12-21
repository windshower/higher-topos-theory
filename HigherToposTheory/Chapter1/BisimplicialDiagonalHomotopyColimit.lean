module

public import HigherToposTheory.Chapter1.CartesianKanMonoidalModel
public import HigherToposTheory.Chapter1.FunctorSimplicialSets
public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
import HigherToposTheory.Chapter1.SimplicialLocalizedVertices
public import HigherToposTheory.Chapter4.CategoryOfSimplicesComma
import HigherToposTheory.Chapter4.LastVertexMap
import HigherToposTheory.Chapter1.SimplicialGeometricEnrichment
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Limits.Shapes.End
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction

/-!
# The diagonal and the homotopy colimit of a bisimplicial set

[HTT Example A.2.9.31](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=868).
The original diagonal computes the homotopy colimit of the simplicial
diagram of simplicial sets. The two legs in Corollary A.2.9.30 are checked
before forming the comparison in the Kan homotopy category.

The augmentation is a weak equivalence on projectively cofibrant objects by
the derived adjunctions for diagonal and colimit. The replacement map gives
a weak equivalence on diagonal by Theorem A for the categories of bisimplices.
The explicit coend isomorphism identifies the diagonal with the standard
weighted realization and tracks both original maps. Proposition 5.5.9.14
uses the resulting weighted comparison objectwise.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HomotopicalAlgebra
open LeanFormalizations.Quasicategories (toKanHomotopyCategory)
open CartesianMonoidalCategory (fst snd tensorProductIsBinaryProduct)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory.BisimplicialDiagonal

noncomputable section

/-- The original simplicial diagrams of simplicial sets. -/
abbrev Diagram := SimplexCategoryᵒᵖ ⥤ SSet.{u}

/-- Restriction of a bisimplicial set along the simplex diagonal. -/
@[expose]
def diagonal : Diagram.{u} ⥤ SSet.{u} :=
  Functor.uncurry ⋙ (Functor.whiskeringLeft SimplexCategoryᵒᵖ
    (SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ) (Type u)).obj (Functor.diag SimplexCategoryᵒᵖ)

@[simp]
theorem diagonal_obj_obj (F : Diagram.{u}) (n : SimplexCategoryᵒᵖ) :
    (diagonal.obj F).obj n = (F.obj n).obj n := rfl

/-- The diagonal operator is the composite of the two original operators. -/
theorem diagonal_obj_map (F : Diagram.{u}) {m n : SimplexCategoryᵒᵖ} (a : m ⟶ n) :
    (diagonal.obj F).map a =
      (F.map a).app m ≫ (F.obj n).map a := rfl

@[simp]
theorem diagonal_map_app {F G : Diagram.{u}} (q : F ⟶ G) (n : SimplexCategoryᵒᵖ) :
    (diagonal.map q).app n = (q.app n).app n := rfl

/-- On diagonal simplices, the augmentation to the ordinary colimit is
the original colimit structure map. -/
def augmentation (F : Diagram.{u}) : diagonal.obj F ⟶ colimit F where
  app n := (colimit.ι F n).app n
  naturality {m n} a := by
    change (F.map a).app m ≫ (F.obj n).map a ≫ (colimit.ι F n).app n =
      (colimit.ι F m).app m ≫ (colimit F).map a
    rw [NatTrans.naturality, ← Category.assoc, ← NatTrans.comp_app, colimit.w]

/-- The right adjoint of diagonal evaluates at the original standard-simplex
cotensor in each outer degree. -/
@[expose]
def cotensorDiagram : SSet.{u} ⥤ Diagram.{u} :=
  (SSet.stdSimplex.{u}.op ⋙ MonoidalClosed.internalHom).flip

@[simp]
theorem cotensorDiagram_obj_obj (Y : SSet.{u}) (n : SimplexCategoryᵒᵖ) :
    (cotensorDiagram.obj Y).obj n = (ihom (SSet.stdSimplex.obj n.unop)).obj Y := rfl

/-- Restriction of a bisimplex in its two original directions. -/
private def restrict {F : Diagram.{u}} {m n d : SimplexCategoryᵒᵖ}
    (x : (F.obj m).obj n) (l : m ⟶ d) (r : n ⟶ d) : (diagonal.obj F).obj d :=
  (Functor.uncurry.obj F).map (l ×ₘ r) x

private theorem restrict_map {F : Diagram.{u}} {m n d e : SimplexCategoryᵒᵖ}
    (x : (F.obj m).obj n) (l : m ⟶ d) (r : n ⟶ d) (a : d ⟶ e) :
    (diagonal.obj F).map a (restrict x l r) = restrict x (l ≫ a) (r ≫ a) := by
  change (Functor.uncurry.obj F).map (a ×ₘ a) ((Functor.uncurry.obj F).map (l ×ₘ r) x) = _
  rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, prod_comp]
  rfl

private theorem restrict_id {F : Diagram.{u}} {d : SimplexCategoryᵒᵖ}
    (x : (F.obj d).obj d) : restrict x (𝟙 d) (𝟙 d) = x := by
  rw [restrict, ← prod_id, CategoryTheory.Functor.map_id]
  rfl

private def mateProductMap {F : Diagram.{u}} {Y : SSet.{u}} (f : diagonal.obj F ⟶ Y)
    {m n : SimplexCategoryᵒᵖ} (x : (F.obj m).obj n) :
    SSet.stdSimplex.obj m.unop ⊗ SSet.stdSimplex.obj n.unop ⟶ Y where
  app d := ↾fun z ↦ f.app d (restrict x (SSet.stdSimplex.objEquiv z.1).op
    (SSet.stdSimplex.objEquiv z.2).op)
  naturality {d e} t := by
    apply ConcreteCategory.hom_ext
    rintro ⟨α, β⟩
    change f.app e (restrict x (SSet.stdSimplex.objEquiv
      ((SSet.stdSimplex.obj m.unop).map t α)).op (SSet.stdSimplex.objEquiv
      ((SSet.stdSimplex.obj n.unop).map t β)).op) =
      Y.map t (f.app d (restrict x (SSet.stdSimplex.objEquiv α).op
        (SSet.stdSimplex.objEquiv β).op))
    rw [← NatTrans.naturality_apply f t, restrict_map]
    simp only [SSet.stdSimplex.map_apply, Equiv.apply_symm_apply, op_comp, Quiver.Hom.op_unop]

private theorem mateProductMap_natural_outer {F : Diagram.{u}} {Y : SSet.{u}}
    (f : diagonal.obj F ⟶ Y) {m m' n : SimplexCategoryᵒᵖ} (a : m ⟶ m')
    (x : (F.obj m).obj n) :
    mateProductMap f ((F.map a).app n x) =
      SSet.stdSimplex.map a.unop ▷ SSet.stdSimplex.obj n.unop ≫ mateProductMap f x := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨α, β⟩
  change f.app d (restrict ((F.map a).app n x) (SSet.stdSimplex.objEquiv α).op
      (SSet.stdSimplex.objEquiv β).op) =
    f.app d (restrict x (SSet.stdSimplex.objEquiv
      ((SSet.stdSimplex.map a.unop).app d α)).op (SSet.stdSimplex.objEquiv β).op)
  congr 1
  have ha : (Functor.uncurry.obj F).map (a ×ₘ 𝟙 n) = (F.map a).app n := by
    change (F.map a).app n ≫ (F.obj m').map (𝟙 n) = _
    simp
  rw [← ha]
  change (Functor.uncurry.obj F).map ((SSet.stdSimplex.objEquiv α).op ×ₘ
      (SSet.stdSimplex.objEquiv β).op) ((Functor.uncurry.obj F).map (a ×ₘ 𝟙 n) x) = _
  rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp]
  rfl

private theorem mateProductMap_natural_inner {F : Diagram.{u}} {Y : SSet.{u}}
    (f : diagonal.obj F ⟶ Y) {m n n' : SimplexCategoryᵒᵖ} (a : n ⟶ n')
    (x : (F.obj m).obj n) :
    mateProductMap f ((F.obj m).map a x) =
      SSet.stdSimplex.obj m.unop ◁ SSet.stdSimplex.map a.unop ≫ mateProductMap f x := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨α, β⟩
  change f.app d (restrict ((F.obj m).map a x) (SSet.stdSimplex.objEquiv α).op
      (SSet.stdSimplex.objEquiv β).op) =
    f.app d (restrict x (SSet.stdSimplex.objEquiv α).op (SSet.stdSimplex.objEquiv
      ((SSet.stdSimplex.map a.unop).app d β)).op)
  congr 1
  have ha : (Functor.uncurry.obj F).map (𝟙 m ×ₘ a) = (F.obj m).map a := by
    change (F.map (𝟙 m)).app n ≫ (F.obj m).map a = _
    simp
  rw [← ha]
  change (Functor.uncurry.obj F).map ((SSet.stdSimplex.objEquiv α).op ×ₘ
      (SSet.stdSimplex.objEquiv β).op) ((Functor.uncurry.obj F).map (𝟙 m ×ₘ a) x) = _
  rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp]
  rfl

private theorem simplexEquiv_pre {A B Y : SSet.{u}} (a : A ⟶ B) (n : SimplexCategory)
    (x : ((ihom B).obj Y).obj (op n)) :
    functorSimplicialSetSimplexEquiv A Y n ((MonoidalClosed.pre a).app Y |>.app (op n) x) =
      a ▷ SSet.stdSimplex.obj n ≫ functorSimplicialSetSimplexEquiv B Y n x := by
  change uncurry (SSet.yonedaEquiv.symm (((MonoidalClosed.pre a).app Y).app (op n) x)) =
    a ▷ SSet.stdSimplex.obj n ≫ uncurry (SSet.yonedaEquiv.symm x)
  rw [show SSet.yonedaEquiv.symm (((MonoidalClosed.pre a).app Y).app (op n) x) =
      SSet.yonedaEquiv.symm x ≫ (MonoidalClosed.pre a).app Y by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]]
  rw [uncurry_pre_app]

private theorem simplexEquiv_post {A Y Z : SSet.{u}} (g : Y ⟶ Z) (n : SimplexCategory)
    (x : ((ihom A).obj Y).obj (op n)) :
    functorSimplicialSetSimplexEquiv A Z n (((ihom A).map g).app (op n) x) =
      functorSimplicialSetSimplexEquiv A Y n x ≫ g := by
  change uncurry (SSet.yonedaEquiv.symm (((ihom A).map g).app (op n) x)) =
    uncurry (SSet.yonedaEquiv.symm x) ≫ g
  rw [show SSet.yonedaEquiv.symm (((ihom A).map g).app (op n) x) =
      SSet.yonedaEquiv.symm x ≫ (ihom A).map g by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]]
  rw [uncurry_natural_right]

private abbrev diagramSimplexEquiv (Y : SSet.{u}) (m n : SimplexCategoryᵒᵖ) :=
  functorSimplicialSetSimplexEquiv (SSet.stdSimplex.obj m.unop) Y n.unop

set_option backward.isDefEq.respectTransparency false in
private def toCotensor {F : Diagram.{u}} {Y : SSet.{u}} (f : diagonal.obj F ⟶ Y) :
    F ⟶ cotensorDiagram.obj Y where
  app m :=
    { app n := ↾fun x ↦ (diagramSimplexEquiv Y m n).symm (mateProductMap f x)
      naturality {n n'} a := by
        apply ConcreteCategory.hom_ext
        intro x
        apply (diagramSimplexEquiv Y m n').injective
        change diagramSimplexEquiv Y m n' ((diagramSimplexEquiv Y m n').symm
          (mateProductMap f ((F.obj m).map a x))) =
          diagramSimplexEquiv Y m n' (((ihom (SSet.stdSimplex.obj m.unop)).obj Y).map a
            ((diagramSimplexEquiv Y m n).symm (mateProductMap f x)))
        rw [Equiv.apply_symm_apply]
        rw [show diagramSimplexEquiv Y m n' (((ihom (SSet.stdSimplex.obj m.unop)).obj Y).map a
              ((diagramSimplexEquiv Y m n).symm (mateProductMap f x))) =
            SSet.stdSimplex.obj m.unop ◁ SSet.stdSimplex.map a.unop ≫ mateProductMap f x by
          erw [functorSimplicialSetSimplexEquiv_naturality _ _ a.unop, Equiv.apply_symm_apply]]
        exact mateProductMap_natural_inner f a x }
  naturality {m m'} a := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    apply (diagramSimplexEquiv Y m' n).injective
    change diagramSimplexEquiv Y m' n ((diagramSimplexEquiv Y m' n).symm
      (mateProductMap f ((F.map a).app n x))) =
      diagramSimplexEquiv Y m' n (((MonoidalClosed.pre (SSet.stdSimplex.map a.unop)).app Y).app n
        ((diagramSimplexEquiv Y m n).symm (mateProductMap f x)))
    erw [Equiv.apply_symm_apply, simplexEquiv_pre, Equiv.apply_symm_apply]
    exact mateProductMap_natural_outer f a x

private abbrev identitySimplex (n : SimplexCategoryᵒᵖ) :
    (SSet.stdSimplex.{u}.obj n.unop).obj n := SSet.stdSimplex.objEquiv.symm (𝟙 n.unop)

private def diagonalEvaluation (Y : SSet.{u}) (n : SimplexCategoryᵒᵖ)
    (x : (diagonal.obj (cotensorDiagram.obj Y)).obj n) : Y.obj n :=
  (diagramSimplexEquiv Y n n x).app n (identitySimplex n, identitySimplex n)

private theorem diagonalEvaluation_restrict (Y : SSet.{u})
    {m n d : SimplexCategoryᵒᵖ} (x : ((cotensorDiagram.obj Y).obj m).obj n)
    (a : m ⟶ d) (b : n ⟶ d) :
    diagonalEvaluation Y d (restrict x a b) =
      (diagramSimplexEquiv Y m n x).app d
        (SSet.stdSimplex.objEquiv.symm a.unop, SSet.stdSimplex.objEquiv.symm b.unop) := by
  unfold diagonalEvaluation
  change (diagramSimplexEquiv Y d d (((ihom (SSet.stdSimplex.obj d.unop)).obj Y).map b
    (((MonoidalClosed.pre (SSet.stdSimplex.map a.unop)).app Y).app n x))).app d
      (identitySimplex d, identitySimplex d) = _
  erw [functorSimplicialSetSimplexEquiv_naturality _ _ b.unop, simplexEquiv_pre]
  change (diagramSimplexEquiv Y m n x).app d
    ((SSet.stdSimplex.map a.unop).app d (identitySimplex d),
      (SSet.stdSimplex.map b.unop).app d (identitySimplex d)) = _
  rw [identitySimplex, ← SSet.stdSimplex.objEquiv_symm_comp,
    ← SSet.stdSimplex.objEquiv_symm_comp, Category.id_comp, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private def diagonalCounit (Y : SSet.{u}) : diagonal.obj (cotensorDiagram.obj Y) ⟶ Y where
  app n := ↾diagonalEvaluation Y n
  naturality {m n} a := by
    apply ConcreteCategory.hom_ext
    intro x
    change diagonalEvaluation Y n (restrict x a a) = Y.map a (diagonalEvaluation Y m x)
    rw [diagonalEvaluation_restrict, diagonalEvaluation, ← NatTrans.naturality_apply]
    change _ = (diagramSimplexEquiv Y m m x).app n
      ((SSet.stdSimplex.obj m.unop).map a (identitySimplex m),
        (SSet.stdSimplex.obj m.unop).map a (identitySimplex m))
    simp only [identitySimplex, SSet.stdSimplex.map_objEquiv_symm, Category.comp_id]
    rfl

set_option backward.isDefEq.respectTransparency false in
private theorem diagonalCounit_natural {Y Z : SSet.{u}} (g : Y ⟶ Z) :
    diagonal.map (cotensorDiagram.map g) ≫ diagonalCounit Z = diagonalCounit Y ≫ g := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  change (diagramSimplexEquiv Z d d (((ihom (SSet.stdSimplex.obj d.unop)).map g).app d x)).app d
    (identitySimplex d, identitySimplex d) = g.app d
      ((diagramSimplexEquiv Y d d x).app d (identitySimplex d, identitySimplex d))
  erw [simplexEquiv_post]
  rfl

set_option backward.isDefEq.respectTransparency false in
private def homEquiv (F : Diagram.{u}) (Y : SSet.{u}) :
    (diagonal.obj F ⟶ Y) ≃ (F ⟶ cotensorDiagram.obj Y) where
  toFun := toCotensor
  invFun g := diagonal.map g ≫ diagonalCounit Y
  left_inv f := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro x
    change (diagramSimplexEquiv Y d d ((diagramSimplexEquiv Y d d).symm (mateProductMap f x))).app d
      (identitySimplex d, identitySimplex d) = f.app d x
    rw [Equiv.apply_symm_apply]
    change f.app d (restrict x (SSet.stdSimplex.objEquiv.{u} (identitySimplex.{u} d)).op
      (SSet.stdSimplex.objEquiv.{u} (identitySimplex.{u} d)).op) = f.app d x
    simp only [identitySimplex, Equiv.apply_symm_apply, op_id]
    exact congrArg (fun z : (diagonal.obj F).obj d ↦ f.app d z) (restrict_id (F := F) (d := d) x)
  right_inv g := by
    apply NatTrans.ext
    funext m
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    apply (diagramSimplexEquiv Y m n).injective
    change diagramSimplexEquiv Y m n ((diagramSimplexEquiv Y m n).symm
      (mateProductMap (diagonal.map g ≫ diagonalCounit Y) x)) = diagramSimplexEquiv Y m n ((g.app m).app n x)
    rw [Equiv.apply_symm_apply]
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨α, β⟩
    change diagonalEvaluation Y d ((g.app d).app d
      (restrict x (SSet.stdSimplex.objEquiv α).op (SSet.stdSimplex.objEquiv β).op)) =
      (diagramSimplexEquiv Y m n ((g.app m).app n x)).app d (α, β)
    have he : (g.app d).app d (restrict x (SSet.stdSimplex.objEquiv α).op
          (SSet.stdSimplex.objEquiv β).op) =
        restrict ((g.app m).app n x) (SSet.stdSimplex.objEquiv α).op
          (SSet.stdSimplex.objEquiv β).op :=
      NatTrans.naturality_apply (Functor.uncurry.map g)
        ((SSet.stdSimplex.objEquiv α).op ×ₘ (SSet.stdSimplex.objEquiv β).op) x
    rw [he, diagonalEvaluation_restrict]
    simp only [Quiver.Hom.unop_op, Equiv.symm_apply_apply]

private def diagonalAdjunction : diagonal.{u} ⊣ cotensorDiagram.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := homEquiv
      homEquiv_naturality_left_symm := by simp [homEquiv, CategoryTheory.Functor.map_comp, Category.assoc]
      homEquiv_naturality_right := by
        intro F Y Z f g
        apply (homEquiv F Z).symm.injective
        rw [Equiv.symm_apply_apply]
        change f ≫ g = diagonal.map (homEquiv F Y f ≫ cotensorDiagram.map g) ≫ diagonalCounit Z
        rw [CategoryTheory.Functor.map_comp, Category.assoc, diagonalCounit_natural,
          ← Category.assoc]
        exact congrArg (fun k ↦ k ≫ g) ((homEquiv F Y).left_inv f).symm }

/-! The small indexing copy used by the projective Kan model. -/

/-- The original indexing category with its objects and arrows lifted to the universe of the
simplicial sets. -/
abbrev SmallIndex := AsSmall.{u} SimplexCategoryᵒᵖ

/-- A universe-lifted index does not change the original bisimplex pulled out by diagonal. -/
abbrev SmallDiagram := SmallIndex.{u} ⥤ SSet.{u}

private def reindex : Diagram.{u} ≌ SmallDiagram.{u} :=
  (AsSmall.equiv : SimplexCategoryᵒᵖ ≌ SmallIndex.{u}).congrLeft

private abbrev smallDiagonal : SmallDiagram.{u} ⥤ SSet.{u} :=
  reindex.inverse ⋙ diagonal

private abbrev smallCotensor : SSet.{u} ⥤ SmallDiagram.{u} :=
  cotensorDiagram ⋙ reindex.functor

private def smallDiagonalAdjunction : smallDiagonal.{u} ⊣ smallCotensor.{u} :=
  reindex.symm.toAdjunction.comp diagonalAdjunction

attribute [local instance] kanQuillenModelCategory

local instance : ModelCategory SmallDiagram.{u} :=
  projectiveKanQuillenModelCategory _

private theorem tensorLeft_classes (A : SSet.{u}) {X Y : SSet.{u}} (i : X ⟶ Y)
    (hi : Cofibration i) : Cofibration (((curriedTensor SSet.{u}).obj A).map i) ∧
      (WeakEquivalence i → trivialCofibrations SSet.{u} (((curriedTensor SSet.{u}).obj A).map i)) := by
  let (K : SSet.{u}) : PreservesColimitsOfSize.{0, 0} ((curriedTensor SSet.{u}).flip.obj K) :=
    ((internalHomAdjunction₂.adj K).ofNatIsoLeft
      ((BraidedCategory.curriedBraidingNatIso SSet.{u}).app K)).leftAdjoint_preservesColimits
  let j := initial.to A
  let P := Functor.PushoutObjObj.ofIsInitialLeft (curriedTensor SSet.{u}) j i initialIsInitial
  have hj : Cofibration j := (modelCategoryQuillen.cofibration_iff j).2 inferInstance
  exact ⟨(kanQuillen_cartesian_pushoutProduct P hj hi).1,
    fun hiw ↦ (kanQuillen_cartesian_pushoutProduct P hj hi).2 (Or.inr hiw)⟩

private theorem ihom_fibration (A : SSet.{u}) {X Y : SSet.{u}} (p : X ⟶ Y)
    (hp : fibrations SSet.{u} p) : fibrations SSet.{u} ((ihom A).map p) := by
  rw [← trivialCofibrations_rlp] at hp ⊢
  intro U V i hi
  exact ((internalHomAdjunction₂.adj A).hasLiftingProperty_iff i p).1
    (hp _ ((tensorLeft_classes A i (mem_trivialCofibrations_iff i |>.1 hi).1).2
      (mem_trivialCofibrations_iff i |>.1 hi).2))

private theorem ihom_trivialFibration (A : SSet.{u}) {X Y : SSet.{u}} (p : X ⟶ Y)
    (hp : trivialFibrations SSet.{u} p) : trivialFibrations SSet.{u} ((ihom A).map p) := by
  rw [← cofibrations_rlp] at hp ⊢
  intro U V i hi
  exact ((internalHomAdjunction₂.adj A).hasLiftingProperty_iff i p).1
    (hp _ ((cofibration_iff _).1 ((tensorLeft_classes A i ((cofibration_iff i).2 hi)).1)))

private theorem projective_fibration_iff {F G : SmallDiagram.{u}} (p : F ⟶ G) :
    fibrations SmallDiagram.{u} p ↔ ∀ n, fibrations SSet.{u} (p.app n) := by
  rw [projectiveKanQuillenModelCategory_fibrations]
  exact Iff.rfl

private theorem projective_weakEquivalence_iff {F G : SmallDiagram.{u}} (p : F ⟶ G) :
    weakEquivalences SmallDiagram.{u} p ↔ ∀ n, weakEquivalences SSet.{u} (p.app n) := by
  rw [projectiveKanQuillenModelCategory_weakEquivalences]
  exact Iff.rfl

private theorem projective_trivialFibration_iff {F G : SmallDiagram.{u}} (p : F ⟶ G) :
    trivialFibrations SmallDiagram.{u} p ↔ ∀ n, trivialFibrations SSet.{u} (p.app n) := by
  change (fibrations SmallDiagram.{u} p ∧ weakEquivalences SmallDiagram.{u} p) ↔ _
  simp only [projective_fibration_iff, projective_weakEquivalence_iff, ← forall_and]
  rfl

private theorem isQuillen_of_right {L : SmallDiagram.{u} ⥤ SSet.{u}}
    {R : SSet.{u} ⥤ SmallDiagram.{u}} (adj : L ⊣ R)
    (hf : ∀ ⦃X Y : SSet.{u}⦄ (p : X ⟶ Y),
      fibrations SSet.{u} p → fibrations SmallDiagram.{u} (R.map p))
    (ht : ∀ ⦃X Y : SSet.{u}⦄ (p : X ⟶ Y),
      trivialFibrations SSet.{u} p → trivialFibrations SmallDiagram.{u} (R.map p)) :
    IsQuillenAdjunction adj where
  map_cofibration := by
    intro U V i hi
    rw [← trivialFibrations_llp] at hi ⊢
    intro X Y p hp
    exact (adj.hasLiftingProperty_iff i p).2 (hi _ (ht p hp))
  map_trivialCofibration := by
    intro U V i hi
    rw [← fibrations_llp] at hi ⊢
    intro X Y p hp
    exact (adj.hasLiftingProperty_iff i p).2 (hi _ (hf p hp))

private theorem smallDiagonal_quillen : IsQuillenAdjunction smallDiagonalAdjunction.{u} :=
  isQuillen_of_right smallDiagonalAdjunction
    (fun {_ _} p hp ↦ (projective_fibration_iff _).2 fun _ ↦ ihom_fibration _ p hp)
    (fun {_ _} p hp ↦ (projective_trivialFibration_iff _).2 fun _ ↦ ihom_trivialFibration _ p hp)

private def smallColimAdjunction :
    (colim : SmallDiagram.{u} ⥤ SSet.{u}) ⊣ Functor.const SmallIndex.{u} :=
  colimConstAdj

private theorem smallColim_quillen : IsQuillenAdjunction smallColimAdjunction.{u} :=
  isQuillen_of_right smallColimAdjunction.{u}
    (fun {_ _} _p hp ↦ (projective_fibration_iff _).2 fun _ ↦ hp)
    (fun {_ _} _p hp ↦ (projective_trivialFibration_iff _).2 fun _ ↦ hp)

private theorem pre_trivialFibration {A B Y : SSet.{u}} (i : A ⟶ B)
    (hi : Cofibration i) (hw : WeakEquivalence i) [IsFibrant Y] :
    trivialFibrations SSet.{u} ((MonoidalClosed.pre i).app Y) := by
  let (K : SSet.{u}) : (ihom K).IsRightAdjoint := (ihom.adjunction K).isRightAdjoint
  let Q := Functor.PullbackObjObj.ofIsTerminal (MonoidalClosed.internalHom : SSet.{u}ᵒᵖ ⥤ _)
    i (terminal.from Y) terminalIsTerminal
  rw [← cofibrations_rlp]
  intro U V j hj
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i j
  apply (internalHomAdjunction₂.hasLiftingProperty_iff P Q).1
  have hP := (kanQuillen_cartesian_pushoutProduct P hi ((cofibration_iff j).2 hj)).2 (Or.inl hw)
  exact (show (fibrations SSet.{u}) (terminal.from Y) from mem_fibrations _)
    |> fun h ↦ (trivialCofibrations_rlp (C := SSet.{u}) ▸ h) _ hP

private def constantIntoCotensor (A Y : SSet.{u}) : Y ⟶ (ihom A).obj Y :=
  curry (snd A Y)

private theorem constantIntoCotensor_pre {A B Y : SSet.{u}} (i : A ⟶ B) :
    constantIntoCotensor B Y ≫ (MonoidalClosed.pre i).app Y = constantIntoCotensor A Y := by
  apply uncurry_injective
  rw [uncurry_pre_app, constantIntoCotensor, uncurry_curry, constantIntoCotensor, uncurry_curry]
  simp

private theorem isIso_constIntoCotensor_point (Y : SSet.{u}) :
    IsIso (constantIntoCotensor (Δ[0] : SSet.{u}) Y) := by
  let A := (Δ[0] : SSet.{u})
  let e : tensorLeft A ≅ 𝟭 SSet.{u} := NatIso.ofComponents
    (fun Z ↦ by
      haveI : IsIso (snd A Z) :=
        (BinaryFan.isLimit_iff_isIso_snd SSet.stdSimplex.isTerminalObj₀ _).1
          ⟨tensorProductIsBinaryProduct A Z⟩
      exact asIso (snd A Z))
    (by intro X Z f; simp)
  let mate := conjugateIsoEquiv (Adjunction.id (C := SSet.{u})) (ihom.adjunction A) e
  change IsIso (curry (snd A Y))
  have hm : mate.hom.app Y = curry (snd A Y) := by
    change (conjugateEquiv (Adjunction.id (C := SSet.{u})) (ihom.adjunction A) e.hom).app Y = _
    rw [conjugateEquiv_apply_app, curry_eq]
    simp [e]
  rw [← hm]
  infer_instance

private theorem constantIntoCotensor_weak (n : SimplexCategory) (Y : SSet.{u}) [IsFibrant Y] :
    WeakEquivalence (constantIntoCotensor (SSet.stdSimplex.obj n) Y) := by
  let v : (Δ[0] : SSet.{u}) ⟶ SSet.stdSimplex.obj n :=
    SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ n 0)
  have hi : Cofibration v :=
    (modelCategoryQuillen.cofibration_iff _).2 (SSet.stdSimplex.isTerminalObj₀.mono_from _)
  have hv : WeakEquivalence v :=
    (weakEquivalence_iff _).2 (simplicialGeometricWeakEquivalences_stdSimplex _)
  have : WeakEquivalence ((MonoidalClosed.pre v).app Y) :=
    ((mem_trivialFibrations_iff _).1 (pre_trivialFibration v hi hv)).2
  have := isIso_constIntoCotensor_point Y
  exact weakEquivalence_of_postcomp_of_fac (constantIntoCotensor_pre v)

private def smallAugmentation (F : SmallDiagram.{u}) : smallDiagonal.obj F ⟶ colimit F where
  app n := (colimit.ι F (AsSmall.up.obj n)).app n
  naturality {m n} a := by
    change (F.map (AsSmall.up.map a)).app m ≫ (F.obj _).map a ≫
      (colimit.ι F (AsSmall.up.obj n)).app n =
      (colimit.ι F (AsSmall.up.obj m)).app m ≫ (colimit F).map a
    rw [NatTrans.naturality, ← Category.assoc, ← NatTrans.comp_app, colimit.w]

private def constantToSmallCotensor (Y : SSet.{u}) :
    (Functor.const SmallIndex.{u}).obj Y ⟶ smallCotensor.obj Y where
  app n := constantIntoCotensor (SSet.stdSimplex.obj (AsSmall.down.obj n).unop) Y
  naturality {m n} a := by
    change 𝟙 Y ≫ constantIntoCotensor _ Y =
      constantIntoCotensor _ Y ≫ (MonoidalClosed.pre (SSet.stdSimplex.map a.down.unop)).app Y
    rw [Category.id_comp, constantIntoCotensor_pre]

private theorem constantToSmallCotensor_weak (Y : SSet.{u}) [IsFibrant Y] :
    WeakEquivalence (constantToSmallCotensor Y) := by
  rw [weakEquivalence_iff, projective_weakEquivalence_iff]
  exact fun n ↦ (weakEquivalence_iff _).1
    (constantIntoCotensor_weak (AsSmall.down.obj n).unop Y)

private theorem yonedaSimplex_post {Y Z : SSet.{u}} (g : Y ⟶ Z)
    {m : SimplexCategoryᵒᵖ} (x : Y.obj m) :
    SSet.yonedaEquiv.symm (g.app m x) = SSet.yonedaEquiv.symm x ≫ g := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
private theorem smallAugmentation_mates {F : SmallDiagram.{u}} {Y : SSet.{u}}
    (g : colimit F ⟶ Y) :
    smallDiagonalAdjunction.homEquiv F Y (smallAugmentation F ≫ g) =
      smallColimAdjunction.homEquiv F Y g ≫ constantToSmallCotensor Y := by
  apply NatTrans.ext
  funext m
  have hlift :
      (smallDiagonalAdjunction.homEquiv F Y (smallAugmentation F ≫ g)).app m =
        (toCotensor (smallAugmentation F ≫ g)).app (AsSmall.down.obj m) := by
    rcases m with ⟨m⟩
    rw [smallDiagonalAdjunction, Adjunction.comp_homEquiv]
    change (reindex.symm.toAdjunction.homEquiv F _ ((diagonalAdjunction.homEquiv _ _) _)).app _ = _
    rw [Adjunction.homEquiv_unit]
    change F.map (𝟙 (AsSmall.up.obj m)) ≫
      ((diagonalAdjunction.homEquiv (reindex.inverse.obj F) Y) (smallAugmentation F ≫ g)).app m = _
    exact (congrArg
      (fun f : F.obj (AsSmall.up.obj m) ⟶ F.obj (AsSmall.up.obj m) ↦
        f ≫ (toCotensor (smallAugmentation F ≫ g)).app m) (F.map_id (AsSmall.up.obj m))).trans
        (Category.id_comp _)
  rw [hlift]
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  let m₀ : SimplexCategoryᵒᵖ := AsSmall.down.obj m
  apply (diagramSimplexEquiv Y m₀ n).injective
  change diagramSimplexEquiv Y m₀ n ((diagramSimplexEquiv Y m₀ n).symm
      (mateProductMap (smallAugmentation F ≫ g) x)) =
    uncurry (SSet.yonedaEquiv.symm ((constantIntoCotensor (SSet.stdSimplex.obj m₀.unop) Y).app n
      (((colimit.ι F m) ≫ g).app n x)))
  rw [Equiv.apply_symm_apply, yonedaSimplex_post, uncurry_natural_left,
    constantIntoCotensor, uncurry_curry]
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨α, β⟩
  let a := (SSet.stdSimplex.objEquiv α).op
  let b := (SSet.stdSimplex.objEquiv β).op
  change (((colimit.ι F (AsSmall.up.obj d)) ≫ g).app d)
      ((F.obj (AsSmall.up.obj d)).map b ((F.map (AsSmall.up.map a)).app n x)) =
    (SSet.yonedaEquiv.symm (((colimit.ι F m) ≫ g).app n x)).app d β
  have hb : β = (SSet.stdSimplex.obj n.unop).map b (identitySimplex n) := by
    simp only [b, identitySimplex, SSet.stdSimplex.map_objEquiv_symm,
      Quiver.Hom.unop_op, Category.comp_id, Equiv.symm_apply_apply]
  conv_rhs => rw [hb, NatTrans.naturality_apply]
  rw [show (SSet.yonedaEquiv.symm (((colimit.ι F m) ≫ g).app n x)).app n
    (identitySimplex n) = ((colimit.ι F m) ≫ g).app n x from
      Equiv.apply_symm_apply SSet.yonedaEquiv _]
  rw [NatTrans.naturality_apply]
  have ha := NatTrans.congr_app (colimit.w F (AsSmall.up.map a)) n
  change (F.map (AsSmall.up.map a)).app n ≫ (colimit.ι F (AsSmall.up.obj d)).app n =
    (colimit.ι F m).app n at ha
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
  rw [← ConcreteCategory.comp_apply (f := (F.map (AsSmall.up.map a)).app n), ha]
  rfl

private abbrev Qₛ := MorphismProperty.Q (weakEquivalences SSet.{u})
private abbrev QDiagram := MorphismProperty.Q (weakEquivalences SmallDiagram.{u})

private def quillenMates {L : SmallDiagram.{u} ⥤ SSet.{u}} {R : SSet.{u} ⥤ SmallDiagram.{u}}
    {adj : L ⊣ R} (h : IsQuillenAdjunction adj) (F : SmallDiagram.{u}) (Y : SSet.{u})
    [IsCofibrant F] [IsFibrant Y] :
    (Qₛ.obj (L.obj F) ⟶ Qₛ.obj Y) ≃ (QDiagram.obj F ⟶ QDiagram.obj (R.obj Y)) :=
  ((asIso (h.leftComparison.app F)).symm.homCongr (Iso.refl _)).trans
    ((h.derivedAdjunction.homEquiv (QDiagram.obj F) (Qₛ.obj Y)).trans
      ((Iso.refl _).homCongr (asIso (h.rightComparison.app Y)).symm))

private theorem quillenMates_map {L : SmallDiagram.{u} ⥤ SSet.{u}}
    {R : SSet.{u} ⥤ SmallDiagram.{u}} {adj : L ⊣ R} (h : IsQuillenAdjunction adj)
    {F : SmallDiagram.{u}} {Y : SSet.{u}} [IsCofibrant F] [IsFibrant Y] (g : L.obj F ⟶ Y) :
    quillenMates h F Y (Qₛ.map g) = QDiagram.map (adj.homEquiv F Y g) := by
  simp only [quillenMates, Equiv.trans_apply, Iso.homCongr_apply, Iso.symm_inv,
    Iso.refl_hom, Iso.refl_inv, asIso_hom, Category.id_comp, Category.comp_id]
  rw [h.derived_homEquiv, Category.assoc, Iso.symm_hom]
  simp

private theorem localized_smallAugmentation_bijective (F : SmallDiagram.{u}) (Y : SSet.{u})
    [IsCofibrant F] [IsFibrant Y] :
    Function.Bijective (fun g : Qₛ.obj (colimit F) ⟶ Qₛ.obj Y ↦
      Qₛ.map (smallAugmentation F) ≫ g) := by
  have (Z : SSet.{u}) : IsCofibrant Z := by
    rw [isCofibrant_iff, modelCategoryQuillen.cofibration_iff]
    infer_instance
  have hτ := constantToSmallCotensor_weak Y
  have : IsIso (QDiagram.map (constantToSmallCotensor Y)) :=
    (weakEquivalence_iff_localization_isIso _).1 hτ
  let e := (quillenMates smallColim_quillen F Y).trans
    (((Iso.refl _).homCongr (asIso (QDiagram.map (constantToSmallCotensor Y)))).trans
      (quillenMates smallDiagonal_quillen F Y).symm)
  convert e.bijective using 1
  funext g
  obtain ⟨f, rfl⟩ := map_surjective_of_isLocalization
    (X := colimit F) (Y := Y) Qₛ g
  apply (quillenMates smallDiagonal_quillen F Y).injective
  rw [← Functor.map_comp, quillenMates_map, smallAugmentation_mates, Functor.map_comp]
  change _ = quillenMates smallDiagonal_quillen F Y
    ((quillenMates smallDiagonal_quillen F Y).symm
      (𝟙 _ ≫ quillenMates smallColim_quillen F Y (Qₛ.map f) ≫ QDiagram.map (constantToSmallCotensor Y)))
  rw [Equiv.apply_symm_apply, Category.id_comp, quillenMates_map]

private theorem smallAugmentation_weak (F : SmallDiagram.{u}) [IsCofibrant F] :
    WeakEquivalence (smallAugmentation F) := by
  apply (weakEquivalence_iff_localization_isIso _).2
  apply isIso_of_coyoneda_map_bijective
  intro Z
  let Y₀ := Qₛ.objPreimage Z
  let Y := FibrantObject.HoCat.resolutionObj Y₀
  let e₀ : Qₛ.obj Y₀ ≅ Z := Qₛ.objObjPreimageIso Z
  have : IsIso (Qₛ.map (FibrantObject.HoCat.iResolutionObj Y₀)) :=
    (weakEquivalence_iff_localization_isIso _).1 inferInstance
  let e : Z ≅ Qₛ.obj Y := e₀.symm ≪≫ asIso (Qₛ.map (FibrantObject.HoCat.iResolutionObj Y₀))
  have H := localized_smallAugmentation_bijective F Y
  let d₁ := (Iso.refl (Qₛ.obj (colimit F))).homCongr e
  let d₂ := (Iso.refl (Qₛ.obj (smallDiagonal.obj F))).homCongr e.symm
  convert d₂.bijective.comp (H.comp d₁.bijective) using 1
  funext f
  simp [d₁, d₂, Category.assoc]

/-! The diagonal inverts the projective trivial-fibration comparison.

We use the diagonal inclusion into the category of all bisimplices, where an arrow
restricts a bisimplex in two independent directions. -/

private abbrev smallPresheaf (K : SSet.{u}) : SmallIndex.{u} ⥤ Type u :=
  AsSmall.down ⋙ K

private abbrev SmallElements (K : SSet.{u}) := (smallPresheaf K).Elements

private abbrev smallElementsMap {K L : SSet.{u}} (f : K ⟶ L) :
    SmallElements K ⥤ SmallElements L :=
  (Functor.whiskerLeft AsSmall.down f).mapElements

set_option backward.isDefEq.respectTransparency false in
private def smallElementsToComma (K : SSet.{u}) :
    (SmallElements K)ᵒᵖ ⥤ CategoryOfSimplices.SmallComma K where
  obj x := (ULiftHom.up).obj <|
    CostructuredArrow.mk (SSet.yonedaEquiv.symm x.unop.val)
  map {x y} f := (ULiftHom.up).map <| CostructuredArrow.homMk
    (AsSmall.down.map f.unop.hom).unop (by
      change SSet.stdSimplex.map (AsSmall.down.map f.unop.hom).unop ≫
        SSet.yonedaEquiv.symm y.unop.val = SSet.yonedaEquiv.symm x.unop.val
      erw [SSet.yonedaEquiv_symm_naturality_left]
      exact congrArg SSet.yonedaEquiv.symm f.unop.map_val)
  map_id x := by
    apply ULift.ext
    apply CostructuredArrow.hom_ext
    rfl
  map_comp f g := by
    apply ULift.ext
    apply CostructuredArrow.hom_ext
    rfl

set_option backward.isDefEq.respectTransparency false in
private instance smallElementsToComma_equivalence (K : SSet.{u}) :
    (smallElementsToComma K).IsEquivalence where
  faithful := ⟨fun {x y} f g h ↦ Quiver.Hom.unop_inj <| Functor.Elements.hom_ext <|
    ULift.ext <| Quiver.Hom.unop_inj <| congrArg (fun a ↦ a.down.left) h⟩
  full := ⟨fun {x y} f ↦ by
    have hf : SSet.stdSimplex.map f.down.left ≫ SSet.yonedaEquiv.symm y.unop.val =
        SSet.yonedaEquiv.symm x.unop.val := f.down.w
    let a : y.unop.obj ⟶ x.unop.obj := ⟨f.down.left.op⟩
    have w : (smallPresheaf K).map a y.unop.val = x.unop.val := by
      apply SSet.yonedaEquiv.symm.injective
      erw [← SSet.yonedaEquiv_symm_naturality_left f.down.left]
      exact hf
    exact ⟨(Functor.Elements.homMk a w).op, ULift.ext (CostructuredArrow.hom_ext _ _ rfl)⟩⟩
  essSurj := ⟨fun x ↦ by
    let x₀ := (ULiftHom.down).obj x
    let d := op x₀.left
    refine ⟨op (Functor.elementsMk _ (AsSmall.up.obj d) (SSet.yonedaEquiv x₀.hom)), ⟨?_⟩⟩
    let e : ULiftHom.objDown ((smallElementsToComma K).obj
        (op (Functor.elementsMk _ (AsSmall.up.obj d) (SSet.yonedaEquiv x₀.hom)))) ≅ x₀ :=
      CostructuredArrow.isoMk (Iso.refl x₀.left) (by
        change SSet.stdSimplex.map (𝟙 x₀.left) ≫ x₀.hom =
          SSet.yonedaEquiv.symm (SSet.yonedaEquiv x₀.hom)
        simp)
    exact (ULiftHom.up : CostructuredArrow SSet.stdSimplex.{u} K ⥤
      CategoryOfSimplices.SmallComma K).mapIso e⟩

private theorem isWeaklyContractible_smallElements_iff (K : SSet.{u}) :
    IsWeaklyContractible (nerve (SmallElements K)) ↔ IsWeaklyContractible K :=
  (isWeaklyContractible_nerve_op_iff _).symm.trans
    ((isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
      (simplicialGeometricWeakEquivalences_nerveMap_of_isEquivalence
        (smallElementsToComma K))).trans
      ((CategoryOfSimplices.isWeaklyContractible_nerve_smallComma_iff K).trans
        (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
          (simplicialGeometricWeakEquivalences_categoryOfSimplicesLastVertex K))))

private abbrev smallBiPresheaf (F : SmallDiagram.{u}) :
    (SmallIndex.{u} × SmallIndex.{u}) ⥤ Type u :=
  Functor.uncurry.obj (F ⋙ (Functor.whiskeringLeft _ _ _).obj AsSmall.down)

private abbrev BiElements (F : SmallDiagram.{u}) := (smallBiPresheaf F).Elements

private abbrev smallBiPresheafMap {F G : SmallDiagram.{u}} (q : F ⟶ G) :
    smallBiPresheaf F ⟶ smallBiPresheaf G :=
  Functor.uncurry.map (Functor.whiskerRight q ((Functor.whiskeringLeft _ _ _).obj AsSmall.down))

private abbrev biElementsMap {F G : SmallDiagram.{u}} (q : F ⟶ G) :
    BiElements F ⥤ BiElements G :=
  (smallBiPresheafMap q).mapElements

private def diagonalElementsInclusion (F : SmallDiagram.{u}) :
    SmallElements (smallDiagonal.obj F) ⥤ BiElements F where
  obj x := Functor.elementsMk _ (x.obj, x.obj) x.val
  map f := Functor.Elements.homMk (f.hom ×ₘ f.hom) f.map_val
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem diagonalElementsInclusion_naturality {F G : SmallDiagram.{u}} (q : F ⟶ G) :
    smallElementsMap (smallDiagonal.map q) ⋙ diagonalElementsInclusion G =
      diagonalElementsInclusion F ⋙ biElementsMap q :=
  rfl

private abbrev standardAt (n : SmallIndex.{u}) : SSet.{u} :=
  SSet.stdSimplex.obj (AsSmall.down.obj n).unop

private abbrev simplexOfArrow {m n : SmallIndex.{u}} (a : m ⟶ n) :
    (standardAt m).obj (AsSmall.down.obj n) :=
  SSet.stdSimplex.objEquiv.symm (AsSmall.down.map a).unop

private abbrev arrowOfSimplex {m n : SmallIndex.{u}}
    (x : (standardAt m).obj (AsSmall.down.obj n)) : m ⟶ n :=
  ⟨(SSet.stdSimplex.objEquiv x).op⟩

private theorem arrowOfSimplex_simplexOfArrow {m n : SmallIndex.{u}} (a : m ⟶ n) :
    arrowOfSimplex (simplexOfArrow a) = a := by
  apply ULift.ext
  exact congrArg Quiver.Hom.op (Equiv.apply_symm_apply SSet.stdSimplex.objEquiv _)

private theorem simplexOfArrow_arrowOfSimplex {m n : SmallIndex.{u}}
    (x : (standardAt m).obj (AsSmall.down.obj n)) :
    simplexOfArrow (arrowOfSimplex x) = x :=
  Equiv.symm_apply_apply SSet.stdSimplex.objEquiv x

private theorem simplexOfArrow_comp {m n d : SmallIndex.{u}} (a : m ⟶ n) (b : n ⟶ d) :
    simplexOfArrow (a ≫ b) = (standardAt m).map (AsSmall.down.map b) (simplexOfArrow a) := by
  change SSet.stdSimplex.objEquiv.symm ((AsSmall.down.map b).unop ≫ (AsSmall.down.map a).unop)
    = _
  rw [SSet.stdSimplex.map_objEquiv_symm]

private theorem arrowOfSimplex_map {m n d : SmallIndex.{u}} (b : n ⟶ d)
    (x : (standardAt m).obj (AsSmall.down.obj n)) :
    arrowOfSimplex ((standardAt m).map (AsSmall.down.map b) x) = arrowOfSimplex x ≫ b := by
  rw [← simplexOfArrow_arrowOfSimplex x, ← simplexOfArrow_comp, arrowOfSimplex_simplexOfArrow,
    arrowOfSimplex_simplexOfArrow]

private abbrev DiagonalComma {F : SmallDiagram.{u}} (y : BiElements F) :=
  StructuredArrow y (diagonalElementsInclusion F)

set_option backward.isDefEq.respectTransparency false in
private def diagonalCommaToProduct {F : SmallDiagram.{u}} (y : BiElements F) :
    DiagonalComma y ⥤ SmallElements (standardAt y.obj.1 ⊗ standardAt y.obj.2) where
  obj c := Functor.elementsMk _ c.right.obj
    (simplexOfArrow c.hom.hom.1, simplexOfArrow c.hom.hom.2)
  map {c d} f := Functor.Elements.homMk f.right.hom (by
    have h := congrArg Functor.Elements.Hom.hom (StructuredArrow.w f)
    change c.hom.hom ≫ (f.right.hom ×ₘ f.right.hom) = d.hom.hom at h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change (c.hom.hom.1 ≫ f.right.hom) = d.hom.hom.1 at h₁
    change (c.hom.hom.2 ≫ f.right.hom) = d.hom.hom.2 at h₂
    change ((standardAt y.obj.1).map (AsSmall.down.map f.right.hom) (simplexOfArrow c.hom.hom.1),
      (standardAt y.obj.2).map (AsSmall.down.map f.right.hom) (simplexOfArrow c.hom.hom.2)) = _
    rw [← simplexOfArrow_comp, ← simplexOfArrow_comp, h₁, h₂])
  map_id _ := rfl
  map_comp _ _ := rfl

set_option backward.isDefEq.respectTransparency false in
private instance diagonalCommaToProduct_equivalence {F : SmallDiagram.{u}} (y : BiElements F) :
    (diagonalCommaToProduct y).IsEquivalence where
  faithful := ⟨fun {_ _} {_ _} h ↦ StructuredArrow.hom_ext _ _ <|
    Functor.Elements.hom_ext (congrArg (fun f ↦ f.hom) h)⟩
  full := ⟨fun {c d} f ↦ by
    have h₁ : c.hom.hom.1 ≫ f.hom = d.hom.hom.1 := by
      have h := congrArg Prod.fst f.map_val
      change (standardAt y.obj.1).map (AsSmall.down.map f.hom) (simplexOfArrow c.hom.hom.1) =
        simplexOfArrow d.hom.hom.1 at h
      rw [← simplexOfArrow_comp] at h
      simpa only [arrowOfSimplex_simplexOfArrow] using congrArg arrowOfSimplex h
    have h₂ : c.hom.hom.2 ≫ f.hom = d.hom.hom.2 := by
      have h := congrArg Prod.snd f.map_val
      change (standardAt y.obj.2).map (AsSmall.down.map f.hom) (simplexOfArrow c.hom.hom.2) =
        simplexOfArrow d.hom.hom.2 at h
      rw [← simplexOfArrow_comp] at h
      simpa only [arrowOfSimplex_simplexOfArrow] using congrArg arrowOfSimplex h
    have h : c.hom.hom ≫ (f.hom ×ₘ f.hom) = d.hom.hom := Prod.ext h₁ h₂
    have hv : (smallPresheaf (smallDiagonal.obj F)).map f.hom c.right.val = d.right.val := by
      change (smallBiPresheaf F).map (f.hom ×ₘ f.hom) c.right.val = d.right.val
      have hc : (smallBiPresheaf F).map c.hom.hom y.val = c.right.val := c.hom.map_val
      have hd : (smallBiPresheaf F).map d.hom.hom y.val = d.right.val := d.hom.map_val
      erw [← hc, ← ConcreteCategory.comp_apply, ← Functor.map_comp, h, hd]
    exact ⟨StructuredArrow.homMk (Functor.Elements.homMk f.hom hv) (Functor.Elements.hom_ext h),
      Functor.Elements.hom_ext rfl⟩⟩
  essSurj := ⟨fun x ↦ by
    let a : y.obj ⟶ (x.obj, x.obj) := arrowOfSimplex x.val.1 ×ₘ arrowOfSimplex x.val.2
    let z := Functor.elementsMk (smallPresheaf (smallDiagonal.obj F)) x.obj
      ((smallBiPresheaf F).map a y.val)
    let c : DiagonalComma y := StructuredArrow.mk (Y := z) (Functor.Elements.homMk a rfl)
    refine ⟨c, ⟨Functor.Elements.isoMk (Iso.refl _) ?_⟩⟩
    change (smallPresheaf (standardAt y.obj.1 ⊗ standardAt y.obj.2)).map (𝟙 x.obj)
      ((simplexOfArrow (arrowOfSimplex x.val.1), simplexOfArrow (arrowOfSimplex x.val.2))) = x.val
    have h := (smallPresheaf (standardAt y.obj.1 ⊗ standardAt y.obj.2)).map_id x.obj
    rw [h]
    change (simplexOfArrow (arrowOfSimplex x.val.1), simplexOfArrow (arrowOfSimplex x.val.2)) = x.val
    rw [simplexOfArrow_arrowOfSimplex, simplexOfArrow_arrowOfSimplex]
    exact Prod.eta _⟩

private theorem contractible_standardProduct (m n : SmallIndex.{u}) :
    IsWeaklyContractible (standardAt m ⊗ standardAt n) := by
  let p : standardAt m ⟶ (Δ[0] : SSet.{u}) := SSet.stdSimplex.isTerminalObj₀.from _
  let q : standardAt n ⟶ (Δ[0] : SSet.{u}) := SSet.stdSimplex.isTerminalObj₀.from _
  have h := simplicialGeometricWeakEquivalences_tensor p q
    (simplicialGeometricWeakEquivalences_stdSimplex p)
    (simplicialGeometricWeakEquivalences_stdSimplex q)
  have ht : IsTerminal ((Δ[0] : SSet.{u}) ⊗ (Δ[0] : SSet.{u})) := by
    let K := (Δ[0] : SSet.{u})
    let I := tensorProductIsBinaryProduct K K
    exact IsTerminal.ofUniqueHom
      (fun X ↦ BinaryFan.IsLimit.lift I (SSet.stdSimplex.isTerminalObj₀.from X)
        (SSet.stdSimplex.isTerminalObj₀.from X))
      (fun _ f ↦ BinaryFan.IsLimit.hom_ext I
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
  exact (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences h).2
    ((isWeaklyContractible_iff_of_iso (ht.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀)).2
      (isWeaklyContractible_stdSimplex ⦋0⦌))

private theorem diagonalElementsInclusion_weak (F : SmallDiagram.{u}) :
    simplicialGeometricWeakEquivalences (nerveMap (diagonalElementsInclusion F)) := by
  apply simplicialGeometricWeakEquivalences_nerveMap_of_isWeaklyContractible_nerve_structuredArrow
  intro y
  exact (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences_nerveMap_of_isEquivalence
      (diagonalCommaToProduct y))).2
    ((isWeaklyContractible_smallElements_iff _).2 (contractible_standardProduct _ _))

private abbrev ReplacementComma {F G : SmallDiagram.{u}} (q : F ⟶ G) (y : BiElements G) :=
  StructuredArrow y (biElementsMap q)

private def verticalPin {G : SmallDiagram.{u}} (y : BiElements G) (a : Under y.obj.1) :
    standardAt y.obj.2 ⟶ G.obj a.right :=
  SSet.yonedaEquiv.symm y.val ≫ G.map a.hom

private def replacementFibers {F G : SmallDiagram.{u}} (q : F ⟶ G) (y : BiElements G) :
    Under y.obj.1 ⥤ SSet.{u} where
  obj a := pullback (q.app a.right) (verticalPin y a)
  map {a b} f := pullback.map (q.app a.right) (verticalPin y a) (q.app b.right) (verticalPin y b)
    (F.map f.right) (𝟙 _) (G.map f.right) (q.naturality f.right).symm (by
      simp [verticalPin, Category.assoc, ← Functor.map_comp])
  map_id a := by
    apply pullback.hom_ext <;> simp
  map_comp f g := by
    apply pullback.hom_ext <;> simp

private abbrev replacementFiberFst {F G : SmallDiagram.{u}} (q : F ⟶ G) (y : BiElements G)
    (a : Under y.obj.1) : (replacementFibers q y).obj a ⟶ F.obj a.right :=
  pullback.fst _ _

private abbrev replacementFiberSnd {F G : SmallDiagram.{u}} (q : F ⟶ G) (y : BiElements G)
    (a : Under y.obj.1) : (replacementFibers q y).obj a ⟶ standardAt y.obj.2 :=
  pullback.snd _ _

set_option backward.isDefEq.respectTransparency false in
private theorem fiberFst_map {F G : SmallDiagram.{u}} (q : F ⟶ G) (y : BiElements G)
    {a b : Under y.obj.1} (f : a ⟶ b) (d : SimplexCategoryᵒᵖ)
    (x : ((replacementFibers q y).obj a).obj d) :
    (replacementFiberFst q y b).app d (((replacementFibers q y).map f).app d x) =
      (F.map f.right).app d ((replacementFiberFst q y a).app d x) := by
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app]
  unfold replacementFibers
  delta pullback.map
  erw [pullback.lift_fst]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem fiberSnd_map {F G : SmallDiagram.{u}} (q : F ⟶ G) (y : BiElements G)
    {a b : Under y.obj.1} (f : a ⟶ b) (d : SimplexCategoryᵒᵖ)
    (x : ((replacementFibers q y).obj a).obj d) :
    (replacementFiberSnd q y b).app d (((replacementFibers q y).map f).app d x) =
      (replacementFiberSnd q y a).app d x := by
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app]
  unfold replacementFibers
  delta pullback.map
  erw [pullback.lift_snd, Category.comp_id]

private theorem pullbackSimplex_ext {A B C : SSet.{u}} {p : A ⟶ C} {q : B ⟶ C}
    {d : SimplexCategoryᵒᵖ} {x x' : (pullback p q).obj d}
    (h₁ : (pullback.fst p q).app d x = (pullback.fst p q).app d x')
    (h₂ : (pullback.snd p q).app d x = (pullback.snd p q).app d x') : x = x' := by
  let e : (SSet.stdSimplex.obj d.unop ⟶ pullback p q) ≃
      (pullback p q).obj d := SSet.yonedaEquiv
  apply e.symm.injective
  apply pullback.hom_ext <;>
    apply SSet.yonedaEquiv.injective <;>
    simp only [e, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, h₁, h₂]

private def replacementCommaBase {F G : SmallDiagram.{u}} {q : F ⟶ G} {y : BiElements G}
    (c : ReplacementComma q y) : Under y.obj.1 := Under.mk c.hom.hom.1

set_option backward.isDefEq.respectTransparency false in
private def replacementCommaSimplex {F G : SmallDiagram.{u}} {q : F ⟶ G} {y : BiElements G}
    (c : ReplacementComma q y) :
    ((replacementFibers q y).obj (replacementCommaBase c)).obj
      (AsSmall.down.obj c.right.obj.2) :=
  SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm c.right.val)
    (SSet.stdSimplex.map (AsSmall.down.map c.hom.hom.2).unop) (by
      apply SSet.yonedaEquiv.injective
      change SSet.yonedaEquiv (SSet.yonedaEquiv.symm c.right.val ≫ q.app c.right.obj.1) =
        SSet.yonedaEquiv (SSet.stdSimplex.map (AsSmall.down.map c.hom.hom.2).unop ≫
          (SSet.yonedaEquiv.symm y.val ≫ G.map c.hom.hom.1))
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality,
        SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact c.hom.map_val.symm))

private theorem replacementCommaSimplex_fst {F G : SmallDiagram.{u}} {q : F ⟶ G}
    {y : BiElements G} (c : ReplacementComma q y) :
    (replacementFiberFst q y (replacementCommaBase c)).app _ (replacementCommaSimplex c) =
      c.right.val := by
  unfold replacementCommaSimplex
  erw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

private theorem replacementCommaSimplex_snd {F G : SmallDiagram.{u}} {q : F ⟶ G}
    {y : BiElements G} (c : ReplacementComma q y) :
    (replacementFiberSnd q y (replacementCommaBase c)).app _ (replacementCommaSimplex c) =
      simplexOfArrow c.hom.hom.2 := by
  unfold replacementCommaSimplex
  erw [← SSet.yonedaEquiv_comp, pullback.lift_snd]
  exact SSet.yonedaEquiv_map _

private abbrev GrothendieckReplacement {F G : SmallDiagram.{u}} (q : F ⟶ G) (y : BiElements G) :=
  Grothendieck (replacementFibers q y ⋙
    ((Functor.whiskeringLeft _ _ _).obj AsSmall.down ⋙ Functor.elementsFunctor))

private theorem elements_eqToHom_hom {C : Type*} [Category* C] {K : C ⥤ Type u}
    {x z : K.Elements} (e : x = z) :
    (eqToHom e).hom = eqToHom (congrArg Functor.Elements.obj e) := by
  cases e
  rfl

private theorem elements_transport_comp {C : Type*} [Category* C] {K : C ⥤ Type u}
    {x x' y z : K.Elements} (e : x = x') (f : x' ⟶ y) (g : y ⟶ z) :
    (eqToHom e ≫ f ≫ g).hom = eqToHom (congrArg Functor.Elements.obj e) ≫ f.hom ≫ g.hom := by
  cases e
  simp

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
private def replacementCommaToGrothendieck {F G : SmallDiagram.{u}} (q : F ⟶ G)
    (y : BiElements G) : ReplacementComma q y ⥤ GrothendieckReplacement q y where
  obj c := ⟨replacementCommaBase c, Functor.elementsMk _ c.right.obj.2 (replacementCommaSimplex c)⟩
  map {c d} f :=
    let w := congrArg Functor.Elements.Hom.hom (StructuredArrow.w f)
    let b : replacementCommaBase c ⟶ replacementCommaBase d :=
      Under.homMk f.right.hom.1 (congrArg Prod.fst w)
    ⟨b, Functor.Elements.homMk f.right.hom.2 (by
      change ((replacementFibers q y).obj (replacementCommaBase d)).map
        (AsSmall.down.map f.right.hom.2)
        (((replacementFibers q y).map b).app _ (replacementCommaSimplex c)) = replacementCommaSimplex d
      apply pullbackSimplex_ext
      · change (replacementFiberFst q y (replacementCommaBase d)).app _ _ = _
        erw [replacementCommaSimplex_fst, NatTrans.naturality_apply, fiberFst_map,
          replacementCommaSimplex_fst]
        exact f.right.map_val
      · change (replacementFiberSnd q y (replacementCommaBase d)).app _ _ = _
        erw [replacementCommaSimplex_snd, NatTrans.naturality_apply, fiberSnd_map,
          replacementCommaSimplex_snd, ← simplexOfArrow_comp]
        exact congrArg simplexOfArrow (congrArg Prod.snd w))⟩
  map_id c := by
    refine Grothendieck.ext _ _ ?_ ?_
    · apply StructuredArrow.hom_ext
      rfl
    · apply Functor.Elements.hom_ext
      simp only [Functor.Elements.comp_hom, Grothendieck.id_fiber, eqToHom_refl, Category.id_comp]
      symm
      refine (elements_eqToHom_hom
        (K := smallPresheaf ((replacementFibers q y).obj (replacementCommaBase c))) _).trans ?_
      rfl
  map_comp {c d e} f g := by
    refine Grothendieck.ext _ _ ?_ ?_
    · apply StructuredArrow.hom_ext
      rfl
    · apply Functor.Elements.hom_ext
      simp only [Functor.Elements.comp_hom, Grothendieck.comp_fiber, eqToHom_refl, Category.id_comp]
      symm
      refine (elements_transport_comp
        (K := smallPresheaf ((replacementFibers q y).obj (replacementCommaBase e))) _ _ _).trans ?_
      exact Category.id_comp _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
private instance replacementCommaToGrothendieck_equivalence {F G : SmallDiagram.{u}}
    (q : F ⟶ G) (y : BiElements G) : (replacementCommaToGrothendieck q y).IsEquivalence where
  faithful := ⟨fun {c d} {_ _} h ↦ StructuredArrow.hom_ext _ _ <|
    Functor.Elements.hom_ext <| congrArg
      (fun f : (replacementCommaToGrothendieck q y).obj c ⟶
          (replacementCommaToGrothendieck q y).obj d ↦ f.base.right ×ₘ f.fiber.hom) h⟩
  full := ⟨fun {c d} f ↦ by
    let a := f.base.right
    let b := f.fiber.hom
    have hf : ((replacementFibers q y).obj (replacementCommaBase d)).map
        (AsSmall.down.map b)
        (((replacementFibers q y).map f.base).app _ (replacementCommaSimplex c)) =
          replacementCommaSimplex d := f.fiber.map_val
    have h₁ := congrArg ((replacementFiberFst q y (replacementCommaBase d)).app
      (AsSmall.down.obj d.right.obj.2)) hf
    have h₂ := congrArg ((replacementFiberSnd q y (replacementCommaBase d)).app
      (AsSmall.down.obj d.right.obj.2)) hf
    erw [replacementCommaSimplex_fst, NatTrans.naturality_apply, fiberFst_map,
      replacementCommaSimplex_fst] at h₁
    erw [replacementCommaSimplex_snd, NatTrans.naturality_apply, fiberSnd_map,
      replacementCommaSimplex_snd, ← simplexOfArrow_comp] at h₂
    have h₂' : c.hom.hom.2 ≫ b = d.hom.hom.2 := by
      simpa only [arrowOfSimplex_simplexOfArrow] using congrArg arrowOfSimplex h₂
    let g : c ⟶ d := StructuredArrow.homMk
      (Functor.Elements.homMk (a ×ₘ b) h₁)
      (Functor.Elements.hom_ext (Prod.ext (Under.w f.base) h₂'))
    refine ⟨g, Grothendieck.ext _ _ (StructuredArrow.hom_ext _ _ rfl) ?_⟩
    apply Functor.Elements.hom_ext
    simp only [eqToHom_refl, Category.id_comp]
    rfl⟩
  essSurj := ⟨fun x ↦ by
    let d := AsSmall.down.obj x.fiber.obj
    let a := x.base.hom
    let ξ := (replacementFiberFst q y x.base).app d x.fiber.val
    let β := (replacementFiberSnd q y x.base).app d x.fiber.val
    let b : y.obj.2 ⟶ x.fiber.obj := arrowOfSimplex β
    let z := Functor.elementsMk (smallBiPresheaf F) (x.base.right, x.fiber.obj) ξ
    have hw : (smallBiPresheaf G).map (a ×ₘ b) y.val = ((biElementsMap q).obj z).val := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.condition (f := q.app x.base.right) (g := verticalPin y x.base)) d) x.fiber.val
      change (q.app x.base.right).app d ξ = (verticalPin y x.base).app d β at h
      change (G.obj x.base.right).map (AsSmall.down.map b) ((G.map a).app _ y.val) =
        (q.app x.base.right).app d ξ
      rw [h, verticalPin, NatTrans.comp_app, ConcreteCategory.comp_apply,
        ← NatTrans.naturality_apply]
      congr 1
    let c : ReplacementComma q y :=
      StructuredArrow.mk (Y := z) (Functor.Elements.homMk (a ×ₘ b) hw)
    refine ⟨c, ⟨eqToIso ?_⟩⟩
    cases x with
    | mk x₀ x₁ =>
      rcases x₀ with ⟨⟨⟨⟩⟩, x₀, p⟩
      change SmallElements ((replacementFibers q y).obj (Under.mk p)) at x₁
      change @Grothendieck.mk _ _ _ (Under.mk p)
        (Functor.elementsMk _ x₁.obj (replacementCommaSimplex c)) =
          @Grothendieck.mk _ _ (replacementFibers q y ⋙
            ((Functor.whiskeringLeft _ _ _).obj AsSmall.down ⋙ Functor.elementsFunctor))
            (Under.mk p) x₁
      congr 1
      refine Functor.Elements.ext (F := smallPresheaf ((replacementFibers q y).obj (Under.mk p)))
        _ _ rfl ?_
      erw [eqToHom_refl]
      change (smallPresheaf ((replacementFibers q y).obj (Under.mk p))).map
        (𝟙 x₁.obj) (replacementCommaSimplex c) = x₁.val
      rw [(smallPresheaf ((replacementFibers q y).obj (Under.mk p))).map_id x₁.obj]
      change replacementCommaSimplex c = x₁.val
      apply pullbackSimplex_ext
      · exact replacementCommaSimplex_fst c
      · erw [replacementCommaSimplex_snd, simplexOfArrow_arrowOfSimplex]
        rfl⟩

private theorem biElementsMap_weak {F G : SmallDiagram.{u}} (q : F ⟶ G)
    (hq : trivialFibrations SmallDiagram.{u} q) :
    simplicialGeometricWeakEquivalences (nerveMap (biElementsMap q)) := by
  apply simplicialGeometricWeakEquivalences_nerveMap_of_isWeaklyContractible_nerve_structuredArrow
  intro y
  have hg := simplicialGeometricWeakEquivalences_nerveMap_grothendieckForget
    (replacementFibers q y ⋙
      ((Functor.whiskeringLeft _ _ _).obj AsSmall.down ⋙ Functor.elementsFunctor))
    (fun a ↦ (isWeaklyContractible_smallElements_iff _).2 (by
      have hp : trivialKanFibrations (q.app a.right) := by
        have hh := (projective_trivialFibration_iff q).1 hq a.right
        rw [← cofibrations_rlp, modelCategoryQuillen.cofibrations_eq, SSet.rlp_monomorphisms] at hh
        exact hh
      exact (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
        (simplicialGeometricWeakEquivalences_of_trivialKanFibrations
          (trivialKanFibrations.pullback_snd _ (verticalPin y a) hp))).2
        (isWeaklyContractible_stdSimplex _)))
  exact (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences_nerveMap_of_isEquivalence
      (replacementCommaToGrothendieck q y))).2
    ((isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences hg).2
      (isWeaklyContractible_nerve_of_isInitial (Under.mkIdInitial (X := y.obj.1))))

private abbrev smallElementsToSimplices (K : SSet.{u}) :
    (SmallElements K)ᵒᵖ ⥤ CategoryOfSimplices K :=
  smallElementsToComma K ⋙ (CategoryOfSimplices.smallCommaEquivalence K).inverse

set_option backward.isDefEq.respectTransparency false in
private theorem smallElementsToSimplices_natural {K L : SSet.{u}} (f : K ⟶ L) :
    (smallElementsMap f).op ⋙ smallElementsToSimplices L =
      smallElementsToSimplices K ⋙ CategoryOfSimplices.map f := by
  let E : (SmallElements K)ᵒᵖ ⥤ CostructuredArrow SSet.stdSimplex.{u} L :=
    (smallElementsMap f).op ⋙ smallElementsToComma L ⋙ ULiftHom.down
  let E' : (SmallElements K)ᵒᵖ ⥤ CostructuredArrow SSet.stdSimplex.{u} L :=
    smallElementsToComma K ⋙ ULiftHom.down ⋙ CostructuredArrow.map f
  have he (x) : (E.obj x).hom = (E'.obj x).hom := by
    change SSet.yonedaEquiv.symm (f.app _ x.unop.val) = SSet.yonedaEquiv.symm x.unop.val ≫ f
    exact yonedaSimplex_post f _
  have eobj (x : (SmallElements K)ᵒᵖ) : E.obj x = E'.obj x :=
    CostructuredArrow.obj_ext _ _ rfl (by simpa using (he x).symm)
  let e : E ≅ E' := NatIso.ofComponents (fun x ↦ eqToIso (eobj x)) (by
    intro x z a
    apply CostructuredArrow.hom_ext
    simp [E, E', smallElementsToComma])
  have heq : E = E' := Functor.ext_of_iso e eobj (by intro x; rfl)
  change E ⋙ CategoryOfSimplices.fromComma L =
    smallElementsToComma K ⋙ ULiftHom.down ⋙ CategoryOfSimplices.fromComma K ⋙ CategoryOfSimplices.map f
  rw [heq]
  exact congrArg (fun H ↦ (smallElementsToComma K ⋙ ULiftHom.down) ⋙ H)
    (CategoryOfSimplices.fromComma_comp_map f).symm

private theorem nerveMap_comp_eq {A B C : Type u} [SmallCategory A] [SmallCategory B]
    [SmallCategory C] (F : A ⥤ B) (G : B ⥤ C) :
    nerveMap (F ⋙ G) = nerveMap F ≫ nerveMap G := rfl

local instance : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

private theorem weak_of_smallElementsMap {K L : SSet.{u}} (f : K ⟶ L)
    (h : simplicialGeometricWeakEquivalences (nerveMap (smallElementsMap f))) :
    simplicialGeometricWeakEquivalences f := by
  have hop : simplicialGeometricWeakEquivalences (nerveMap (smallElementsMap f).op) := by
    rw [← MorphismProperty.cancel_right_of_respectsIso simplicialGeometricWeakEquivalences _
      (nerveOpIso _).hom, nerveMap_op_comp_nerveOpIso_hom,
      MorphismProperty.cancel_left_of_respectsIso simplicialGeometricWeakEquivalences]
    exact (simplicialGeometricWeakEquivalences_opFunctor_map_iff _).2 h
  have hK : simplicialGeometricWeakEquivalences (nerveMap (smallElementsToSimplices K)) :=
    simplicialGeometricWeakEquivalences_nerveMap_of_isEquivalence _
  have hL : simplicialGeometricWeakEquivalences (nerveMap (smallElementsToSimplices L)) :=
    simplicialGeometricWeakEquivalences_nerveMap_of_isEquivalence _
  have hmap : simplicialGeometricWeakEquivalences (nerveMap (CategoryOfSimplices.map f)) := by
    apply simplicialGeometricWeakEquivalences.of_precomp _ _ hK
    rw [← nerveMap_comp_eq, ← smallElementsToSimplices_natural, nerveMap_comp_eq]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _ hop hL
  have hlastK := simplicialGeometricWeakEquivalences_categoryOfSimplicesLastVertex K
  have hlastL := simplicialGeometricWeakEquivalences_categoryOfSimplicesLastVertex L
  apply simplicialGeometricWeakEquivalences.of_precomp _ _ hlastK
  rw [← categoryOfSimplicesLastVertex_naturality]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ hmap hlastL

private theorem smallDiagonal_weak_of_trivialFibration {F G : SmallDiagram.{u}} (q : F ⟶ G)
    (hq : trivialFibrations SmallDiagram.{u} q) :
    simplicialGeometricWeakEquivalences (smallDiagonal.map q) := by
  apply weak_of_smallElementsMap
  apply simplicialGeometricWeakEquivalences.of_postcomp _ _ (diagonalElementsInclusion_weak G)
  rw [← nerveMap_comp_eq, diagonalElementsInclusion_naturality, nerveMap_comp_eq]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ (diagonalElementsInclusion_weak F)
    (biElementsMap_weak q hq)

/-! The canonical weighted realization is the literal diagonal. -/

/-- The bifunctor for the coend with the original standard-simplex weights. -/
@[expose]
def realizationWeight (F : Diagram.{u}) : SimplexCategoryᵒᵖ ⥤ SimplexCategory ⥤ SSet.{u} :=
  F ⋙ curriedTensor SSet.{u} ⋙ (Functor.whiskeringLeft _ _ _).obj SSet.stdSimplex

/-- The original realization coend using the standard cosimplicial simplex. -/
abbrev realization (F : Diagram.{u}) := coend (realizationWeight F)

/-- Changing the diagram induces the coend map on the original weights. -/
def realizationMap {F G : Diagram.{u}} (q : F ⟶ G) : realization F ⟶ realization G :=
  coend.map (Functor.whiskerRight q
    (curriedTensor SSet.{u} ⋙ (Functor.whiskeringLeft _ _ _).obj SSet.stdSimplex))

set_option backward.isDefEq.respectTransparency false in
private def realizationLeg (F : Diagram.{u}) (m : SimplexCategory) :
    F.obj (op m) ⊗ SSet.stdSimplex.obj m ⟶ diagonal.obj F where
  app n := ↾fun z ↦ (F.map (SSet.stdSimplex.objEquiv z.2).op).app n z.1
  naturality {n d} a := by
    apply ConcreteCategory.hom_ext
    rintro ⟨x, α⟩
    change (F.map (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.obj m).map a α)).op).app d
      ((F.obj (op m)).map a x) = (F.obj d).map a
        ((F.map a).app n ((F.map (SSet.stdSimplex.objEquiv α).op).app n x))
    rw [SSet.stdSimplex.map_apply, Equiv.apply_symm_apply, op_comp, Functor.map_comp,
      NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.naturality_apply,
      NatTrans.naturality_apply]
    rfl

private theorem realizationLeg_dinatural (F : Diagram.{u}) ⦃i j : SimplexCategory⦄ (f : i ⟶ j) :
    ((realizationWeight F).map f.op).app i ≫ realizationLeg F i =
      ((realizationWeight F).obj (op j)).map f ≫ realizationLeg F j := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  rintro ⟨x, α⟩
  change (F.map (SSet.stdSimplex.objEquiv α).op).app n ((F.map f.op).app n x) =
    (F.map (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm
      (SSet.stdSimplex.objEquiv α ≫ f))).op).app n x
  rw [Equiv.apply_symm_apply, op_comp, Functor.map_comp,
    NatTrans.comp_app, ConcreteCategory.comp_apply]

set_option backward.isDefEq.respectTransparency false in
private theorem realization_relation (F : Diagram.{u}) {i j : SimplexCategory} (f : i ⟶ j)
    (d : SimplexCategoryᵒᵖ) (x : (F.obj (op j)).obj d) (α : (SSet.stdSimplex.obj i).obj d) :
    (coend.ι (realizationWeight F) i).app d ((F.map f.op).app d x, α) =
      (coend.ι (realizationWeight F) j).app d (x, (SSet.stdSimplex.map f).app d α) :=
  congrArg (fun k : ((F.obj (op j) ⊗ SSet.stdSimplex.obj i : SSet.{u}).obj d) ⟶
    (realization F).obj d ↦ k (x, α))
    (NatTrans.congr_app (coend.condition (realizationWeight F) f) d)

set_option backward.isDefEq.respectTransparency false in
private def realizationInverse (F : Diagram.{u}) : diagonal.obj F ⟶ realization F where
  app n := ↾fun x ↦ (coend.ι (realizationWeight F) n.unop).app n (x, identitySimplex n)
  naturality {n d} a := by
    apply ConcreteCategory.hom_ext
    intro x
    change (coend.ι (realizationWeight F) d.unop).app d
        ((F.obj d).map a ((F.map a).app n x), identitySimplex d) =
      (realization F).map a ((coend.ι (realizationWeight F) n.unop).app n (x, identitySimplex n))
    erw [← NatTrans.naturality_apply (coend.ι (realizationWeight F) n.unop) a,
      ← NatTrans.naturality_apply (F.map a) a]
    change (coend.ι (realizationWeight F) d.unop).app d
      ((F.map a.unop.op).app d ((F.obj n).map a x), identitySimplex d) =
        (coend.ι (realizationWeight F) n.unop).app d
          ((F.obj n).map a x, (SSet.stdSimplex.obj n.unop).map a (identitySimplex n))
    refine (realization_relation F a.unop d ((F.obj n).map a x) (identitySimplex d)).trans ?_
    congr 1

set_option backward.isDefEq.respectTransparency false in
/-- The inverse maps a diagonal simplex to its coend representative with identity weight. -/
def realizationIso (F : Diagram.{u}) : realization F ≅ diagonal.obj F where
  hom := coend.desc (realizationLeg F) (realizationLeg_dinatural F)
  inv := realizationInverse F
  hom_inv_id := by
    apply coend.hom_ext
    intro m
    rw [coend.ι_desc_assoc, Category.comp_id]
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    rintro ⟨x, α⟩
    let f := SSet.stdSimplex.objEquiv α
    change (coend.ι (realizationWeight F) n.unop).app n ((F.map f.op).app n x, identitySimplex n) =
      (coend.ι (realizationWeight F) m).app n (x, α)
    rw [realization_relation F f, identitySimplex, ← SSet.stdSimplex.objEquiv_symm_comp,
      Category.id_comp]
    exact congrArg (fun β ↦ (coend.ι (realizationWeight F) m).app n (x, β))
      (Equiv.symm_apply_apply SSet.stdSimplex.objEquiv α)
  inv_hom_id := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    change ((coend.ι (realizationWeight F) n.unop ≫
      coend.desc (realizationLeg F) (realizationLeg_dinatural F)).app n) (x, identitySimplex n) = x
    rw [coend.ι_desc]
    change (F.map (SSet.stdSimplex.objEquiv.{u} (identitySimplex.{u} n)).op).app n x = x
    simp [identitySimplex]

set_option backward.isDefEq.respectTransparency false in
/-- The coend-to-diagonal comparison sends the original weighted representative to its
horizontal restriction. -/
theorem realizationIso_hom_representative (F : Diagram.{u}) (m : SimplexCategory)
    (n : SimplexCategoryᵒᵖ) (x : (F.obj (op m)).obj n) (a : (SSet.stdSimplex.obj m).obj n) :
    ((coend.ι (realizationWeight F) m ≫ (realizationIso F).hom).app n) (x, a) =
      (F.map (SSet.stdSimplex.objEquiv a).op).app n x := by
  change ((coend.ι (realizationWeight F) m ≫
    coend.desc (realizationLeg F) (realizationLeg_dinatural F)).app n) (x, a) = _
  erw [coend.ι_desc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The actual map induced on realization agrees with diagonal on the original map. -/
theorem realizationIso_natural {F G : Diagram.{u}} (q : F ⟶ G) :
    realizationMap q ≫ (realizationIso G).hom = (realizationIso F).hom ≫ diagonal.map q := by
  apply coend.hom_ext
  intro m
  unfold realizationMap
  rw [← Category.assoc]
  erw [coend.ι_map, Category.assoc, ← Category.assoc (coend.ι (realizationWeight F) m)]
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  rintro ⟨x, a⟩
  change ((coend.ι (realizationWeight G) m ≫ (realizationIso G).hom).app n)
      ((q.app (op m)).app n x, a) =
    (q.app n).app n (((coend.ι (realizationWeight F) m ≫ (realizationIso F).hom).app n) (x, a))
  erw [realizationIso_hom_representative, realizationIso_hom_representative]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (q.naturality
    (SSet.stdSimplex.objEquiv a).op) n) x |>.symm

/-! The comparison in the ordinary weak-equivalence localization. -/

/-- The projectively cofibrant resolution of the original diagram, reindexed back along
the equivalence of simplex categories. -/
def projectiveResolution (F : Diagram.{u}) : Diagram.{u} :=
  reindex.inverse.obj (CofibrantObject.HoCat.resolutionObj (reindex.functor.obj F))

/-- The original projective trivial fibration, transported back to the original simplex
category. -/
def projectiveResolutionTo (F : Diagram.{u}) : projectiveResolution F ⟶ F :=
  reindex.inverse.map (CofibrantObject.HoCat.pResolutionObj (reindex.functor.obj F)) ≫
    reindex.unitIso.inv.app F

/-- The objectwise projective trivial fibration still gives the original map in each
unlifted simplex degree. -/
theorem projectiveResolutionTo_trivialKanFibration (F : Diagram.{u}) (n : SimplexCategoryᵒᵖ) :
    trivialKanFibrations ((projectiveResolutionTo F).app n) := by
  let p := CofibrantObject.HoCat.pResolutionObj (reindex.functor.obj F)
  have hp : trivialFibrations SmallDiagram.{u} p :=
    (mem_trivialFibrations_iff _).2 ⟨inferInstance, inferInstance⟩
  have h := (projective_trivialFibration_iff p).1 hp (AsSmall.up.obj n)
  rw [← cofibrations_rlp, modelCategoryQuillen.cofibrations_eq, SSet.rlp_monomorphisms] at h
  have hi : IsIso ((reindex.unitIso.inv.app F).app n) :=
    (((CategoryTheory.evaluation SimplexCategoryᵒᵖ SSet.{u}).obj n).mapIso
      (reindex.unitIso.app F).symm).isIso_hom
  change trivialKanFibrations (p.app (AsSmall.up.obj n) ≫ (reindex.unitIso.inv.app F).app n)
  exact trivialKanFibrations.comp_mem _ _ h
    (MorphismProperty.isomorphisms_le_of_containsIdentities trivialKanFibrations _ hi)

/-- The homotopy colimit is represented by the actual colimit of the projectively
cofibrant resolution. -/
abbrev homotopyColimit (F : Diagram.{u}) :=
  toKanHomotopyCategory.obj (colimit (projectiveResolution F))

/-- The left leg of the source comparison is induced by the maps from standard simplices
to the point. -/
def realizationToColimit (F : Diagram.{u}) : realization F ⟶ colimit F :=
  (realizationIso F).hom ≫ augmentation F

set_option backward.isDefEq.respectTransparency false in
/-- On a weighted representative, this leg sends the simplex through its original colimit
structure map. -/
theorem realizationToColimit_representative (F : Diagram.{u}) (m : SimplexCategory)
    (n : SimplexCategoryᵒᵖ) (x : (F.obj (op m)).obj n) (a : (SSet.stdSimplex.obj m).obj n) :
    ((coend.ι (realizationWeight F) m ≫ realizationToColimit F).app n) (x, a) =
      (colimit.ι F (op m)).app n x := by
  erw [realizationToColimit, ← Category.assoc, NatTrans.comp_app, ConcreteCategory.comp_apply,
    realizationIso_hom_representative]
  change (colimit.ι F n).app n ((F.map (SSet.stdSimplex.objEquiv a).op).app n x) = _
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, colimit.w]

private theorem augmentation_projectiveResolution_weak (F : Diagram.{u}) :
    simplicialGeometricWeakEquivalences (augmentation (projectiveResolution F)) := by
  let P := CofibrantObject.HoCat.resolutionObj (reindex.functor.obj F)
  let : (AsSmall.up : SimplexCategoryᵒᵖ ⥤ SmallIndex.{u}).IsEquivalence :=
    (AsSmall.equiv : SimplexCategoryᵒᵖ ≌ SmallIndex.{u}).isEquivalence_functor
  let e : colimit (projectiveResolution F) ≅ colimit P :=
    Functor.Final.colimitIso (AsSmall.up : SimplexCategoryᵒᵖ ⥤ SmallIndex.{u}) P
  have he : augmentation (projectiveResolution F) ≫ e.hom = smallAugmentation P := by
    apply NatTrans.ext
    funext n
    change ((colimit.ι (AsSmall.up ⋙ P) n ≫ colimit.pre P AsSmall.up).app n) = _
    exact NatTrans.congr_app (colimit.ι_pre P AsSmall.up n) n
  apply simplicialGeometricWeakEquivalences.of_postcomp _ e.hom
    (simplicialGeometricWeakEquivalences.of_isIso _)
  rw [he]
  exact (weakEquivalence_iff _).1 (smallAugmentation_weak P)

set_option backward.isDefEq.respectTransparency false in
private theorem diagonal_projectiveResolutionTo_weak (F : Diagram.{u}) :
    simplicialGeometricWeakEquivalences (diagonal.map (projectiveResolutionTo F)) := by
  let p := CofibrantObject.HoCat.pResolutionObj (reindex.functor.obj F)
  have hp : trivialFibrations SmallDiagram.{u} p :=
    (mem_trivialFibrations_iff _).2 ⟨inferInstance, inferInstance⟩
  rw [projectiveResolutionTo, Functor.map_comp]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (smallDiagonal_weak_of_trivialFibration p hp) (simplicialGeometricWeakEquivalences.of_isIso _)

/-- For a projectively cofibrant resolution, the augmentation from weighted realization to
ordinary colimit is a geometric weak equivalence. -/
theorem realizationToColimit_projectiveResolution_weak (F : Diagram.{u}) :
    simplicialGeometricWeakEquivalences (realizationToColimit (projectiveResolution F)) :=
  simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences.of_isIso _)
    (augmentation_projectiveResolution_weak F)

/-- The right leg of the canonical comparison follows the replacement map on the weighted
coend and the canonical identification with the original diagonal. -/
def realizationToDiagonal (F : Diagram.{u}) :
    realization (projectiveResolution F) ⟶ diagonal.obj F :=
  realizationMap (projectiveResolutionTo F) ≫ (realizationIso F).hom

/-- The right leg of the canonical comparison is a geometric weak equivalence. -/
theorem realizationToDiagonal_weak (F : Diagram.{u}) :
    simplicialGeometricWeakEquivalences (realizationToDiagonal F) := by
  rw [realizationToDiagonal, realizationIso_natural]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences.of_isIso _) (diagonal_projectiveResolutionTo_weak F)

private instance realizationToColimit_isIso (F : Diagram.{u}) :
    IsIso (toKanHomotopyCategory.map (realizationToColimit (projectiveResolution F))) :=
  (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
    (realizationToColimit_projectiveResolution_weak F)

/-- The comparison `γ` of Corollary A.2.9.30 on the original weighted coend. -/
def weightedGamma (F : Diagram.{u}) :
    homotopyColimit F ⟶ toKanHomotopyCategory.obj (realization F) :=
  inv (toKanHomotopyCategory.map (realizationToColimit (projectiveResolution F))) ≫
    toKanHomotopyCategory.map (realizationMap (projectiveResolutionTo F))

/-- The original comparison from the homotopy colimit to the weighted realization,
identified with the diagonal. This is the right leg after inversion of the left leg. -/
def gamma (F : Diagram.{u}) : homotopyColimit F ⟶ toKanHomotopyCategory.obj (diagonal.obj F) :=
  weightedGamma F ≫ toKanHomotopyCategory.map (realizationIso F).hom

/-- The comparison composes with the actual left leg to give the actual right leg. -/
theorem gamma_fac (F : Diagram.{u}) :
    toKanHomotopyCategory.map (realizationToColimit (projectiveResolution F)) ≫ gamma F =
      toKanHomotopyCategory.map (realizationToDiagonal F) := by
  simp [gamma, weightedGamma, realizationToDiagonal, Functor.map_comp]

/-- HTT A.2.9.31. The original homotopy-colimit comparison with the literal diagonal of a
bisimplicial set is invertible. -/
theorem isIso_gamma (F : Diagram.{u}) : IsIso (gamma F) := by
  have := (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
    (realizationToDiagonal_weak F)
  have h : gamma F = inv (toKanHomotopyCategory.map
      (realizationToColimit (projectiveResolution F))) ≫
        toKanHomotopyCategory.map (realizationToDiagonal F) := by
    simp [gamma, weightedGamma, Category.assoc, realizationToDiagonal, Functor.map_comp]
  rw [h]
  infer_instance

/-- HTT A.2.9.31 in the weighted-coend form of Corollary A.2.9.30. -/
theorem isIso_weightedGamma (F : Diagram.{u}) : IsIso (weightedGamma F) := by
  exact (isIso_comp_right_iff (weightedGamma F)
    (toKanHomotopyCategory.map (realizationIso F).hom)).1 (isIso_gamma F)

end

end HigherToposTheory.BisimplicialDiagonal
