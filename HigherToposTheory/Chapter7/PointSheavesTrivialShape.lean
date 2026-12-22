module

public import HigherToposTheory.Chapter1.CoherentRealizationHoms
public import HigherToposTheory.Chapter1.GeometricEnrichedComparison
public import HigherToposTheory.Chapter2.FinalVertexSubcategory
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter3.PointedSpacesClassifier
public import HigherToposTheory.Chapter5.AdjunctionUnit
public import HigherToposTheory.Chapter5.Presheaves
public import HigherToposTheory.Chapter5.RightExact
public import Mathlib.Topology.Irreducible
public import Mathlib.Topology.Sets.Opens

import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter1.FunctorSimplicialSetEdges
import HigherToposTheory.Chapter1.SimplicialJoin
import HigherToposTheory.Chapter2.ArrowBifibrations
import HigherToposTheory.Chapter2.BifibrationBaseChangeEquivalence
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter4.FilteredDiagramSimplices
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter4.SpacesLimitExistence
import HigherToposTheory.Chapter4.WeaklyContractibleColimits
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import HigherToposTheory.Chapter5.ArrowLimits
import all HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import HigherToposTheory.Chapter5.KappaClosed
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.PrintedYonedaLimits
import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport
import HigherToposTheory.Chapter5.SmallLimitsOpposite
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection
import LeanFormalizations.Quasicategories.CylinderMappingFiber
import all LeanFormalizations.Quasicategories.EnrichedEquivalence
import LeanFormalizations.Quasicategories.FinalVertexRightAnodyne
import LeanFormalizations.Quasicategories.NerveJoin
import LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks
import LeanFormalizations.Quasicategories.SubdivisionRightCone

/-!
# Point sheaves, trivial shape, and irreducible spaces

Formalization of **HTT Remark 7.1.6.10**, **HTT Definition 7.1.6.11**,
and **HTT Remark 7.1.6.12**, together with the left-exact trivial-shape application to
irreducible spaces (**HTT Lemma 7.3.6.11**, complementing `IrreducibleSpaceShape`)
([April 9, 2017, PDF pp. 733, 802–803](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=733),
printed pp. 715, 784–785).

## Main definitions and results

* **Topological sheaves (`spaceSheaves`)**: For a topological space `X` and a quasicategory `C`,
  `spaceSheaves X C` is the full subcomplex of `presheavesWith C (nerve (Opens X))` spanned by
  presheaves turning every covering sieve on every open subset into a limit diagram.
* **HTT Remark 7.1.6.10 (`Shv(*)`)**:
  - `pointSheavesIsoFinalTargetArrows`: identifies `spaceSheaves PUnit C` with the full
    subcategory `finalTargetArrows C` of `Fun(Δ¹, C)` spanned by arrows `X ⟶ Y` whose target `Y`
    is final in `C`.
  - `isCategoricalEquivalence_fixedTargetArrowsToFinalTarget`: for any final object `t` of `C`,
    including the strict target-`t` fiber into `finalTargetArrows C` is a categorical equivalence.
  - `fixedTargetArrowsSpacesIso`: for `C = spaces` and `t = onePointSpace`, the strict
    target-`onePointSpace` fiber is isomorphic to `spaces` itself.
  - `isCategoricalEquivalence_pointSheavesEvalTop`: evaluating a point sheaf at `⊤` gives a
    categorical equivalence `spaceSheaves PUnit spaces ⟶ spaces`.
* **HTT Definition 7.1.6.11 & Remark 7.1.6.12 (trivial shape)**:
  - `isFullyFaithful_leftAdjoint_iff_isIso_unit`: for any quasicategory adjunction `f ⊣ g` with
    unit `η`, `f` is fully faithful if and only if every component of `η` is an equivalence.
  - `HasTrivialShape`: an ∞-category `X` admits a geometric morphism `q^* ⊣ q_* : spaces ⇄ X`
    whose left adjoint `q^*` is left exact and fully faithful (equivalently, left exact with
    invertible unit `id ⟶ q_* ∘ q^*`).
* **HTT Lemma 7.3.6.11 (irreducible spaces have trivial shape)**:
  - For any `IrreducibleSpace X` and any quasicategory `C`, `piStarUpper ⊣ piStarLower` is a
    quasicategory adjunction `spaceSheaves PUnit C ⇄ spaceSheaves X C` with
    `piStarUpper ≫ piStarLower = 𝟙 _`, hence `piStarUpper` is fully faithful.
  - Specializing to `C = spaces` yields `isLeftExact_constSpaceSheaf` and
    `hasTrivialShape_spaceSheaves_of_irreducibleSpace`.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open TopologicalSpace
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u v

namespace HigherToposTheory.PointSheavesTrivialShape

noncomputable section

/-! ### Section 1: Open sieves and sheaves on a topological space -/

/-- A sieve on an open subset `U` of a topological space `X`: a downward-closed family of open
subsets of `U`. -/
structure OpenSieve (X : Type u) [TopologicalSpace X] (U : Opens X) where
  /-- The underlying set of open subsets in the sieve. -/
  carrier : Set (Opens X)
  /-- Every open set in the sieve is contained in `U`. -/
  le_top : ∀ V ∈ carrier, V ≤ U
  /-- Downward closure under open inclusions. -/
  downward : ∀ ⦃V W : Opens X⦄, V ∈ carrier → W ≤ V → W ∈ carrier

/-- An open sieve `S` on `U` covers `U` when every point of `U` lies in some member of `S`. -/
@[expose] def OpenSieve.IsCovering {X : Type u} [TopologicalSpace X] {U : Opens X}
    (S : OpenSieve X U) : Prop :=
  ∀ x ∈ U, ∃ V ∈ S.carrier, x ∈ V

/-- The empty sieve on `⊥ : Opens X`. -/
@[expose] def OpenSieve.empty (X : Type u) [TopologicalSpace X] : OpenSieve X (⊥ : Opens X) where
  carrier := ∅
  le_top _ h := False.elim h
  downward _ _ h _ := False.elim h

theorem OpenSieve.empty_isCovering (X : Type u) [TopologicalSpace X] :
    (OpenSieve.empty X).IsCovering :=
  fun _ hx ↦ False.elim hx

/-- The lifted opposite poset of open sets `ULift (Opens X)ᵒᵖ`, living in `Type (max u v)`.
Defined as a semireducible `def` rather than an `abbrev` so its reverse-inclusion `PartialOrder`
instance does not leak onto `ULift (Opens X)ᵒᵖ`. -/
@[expose] def LiftedOpensOp (X : Type u) [TopologicalSpace X] : Type (max u v) :=
  ULift.{v, u} (Opens X)ᵒᵖ

/-- Constructor for `LiftedOpensOp X` from an open subset `U : Opens X`. -/
@[expose] def LiftedOpensOp.of {X : Type u} [TopologicalSpace X] (U : Opens X) :
    LiftedOpensOp.{u, v} X :=
  ULift.up (op U)

/-- Reverse-inclusion partial order on `LiftedOpensOp X`. -/
instance liftedOpensOpPartialOrder (X : Type u) [TopologicalSpace X] :
    PartialOrder (LiftedOpensOp.{u, v} X) where
  le a b := b.down.unop ≤ a.down.unop
  le_refl _ := le_rfl
  le_trans _ _ _ hab hbc := le_trans hbc hab
  le_antisymm a b hab hba := by
    cases a with | up ao =>
    cases b with | up bo =>
    cases ao with | op U =>
    cases bo with | op V =>
    exact congrArg ULift.up (congrArg op (le_antisymm hba hab))

/-- The subposet of `LiftedOpensOp X` corresponding to an open sieve `S`. -/
abbrev OpenSieve.LiftedOpPoset {X : Type u} [TopologicalSpace X] {U : Opens X}
    (S : OpenSieve X U) : Type (max u v) :=
  {V : LiftedOpensOp.{u, v} X // V.down.unop ∈ S.carrier}

/-- The 0-simplex of `nerve (LiftedOpensOp X)` corresponding to an open set `U : Opens X`. -/
@[expose] def liftedOpensVertex {X : Type u} [TopologicalSpace X] (U : Opens X) :
    (nerve (LiftedOpensOp.{u, v} X)) _⦋0⦌ :=
  ComposableArrows.mk₀ (ULift.up (op U) : LiftedOpensOp.{u, v} X)

/-- Functor `ULift (Fin (0 + 1)) ⋆ S.LiftedOpPoset ⥤ LiftedOpensOp X` sending the cone point to
`op U` and each sieve element to itself. -/
private def sieveJoinFunctor {X : Type u} [TopologicalSpace X] {U : Opens X}
    (S : OpenSieve X U) :
    Join (ULift.{max u v} (Fin (0 + 1))) (S.LiftedOpPoset.{u, v}) ⥤ LiftedOpensOp.{u, v} X where
  obj
    | Join.left _ => LiftedOpensOp.of U
    | Join.right V => V.val
  map {a b} f :=
    match a, b, f with
    | Join.left _, Join.left _, _ => 𝟙 _
    | Join.left _, Join.right V, _ =>
        homOfLE (show LiftedOpensOp.of U ≤ V.val from
          S.le_top _ V.property)
    | Join.right V, Join.right W, g =>
        homOfLE (show V.val ≤ W.val from leOfHom (g.down : V ⟶ W))
  map_id a := by cases a <;> exact Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The canonical left cone `Δ⁰ ⋆ N(Sᵒᵖ) ⟶ N((Opens X)ᵒᵖ)` in universe `max u v` associated to
an open sieve `S` on `U`. -/
def sieveLeftCone {X : Type u} [TopologicalSpace X] {U : Opens X} (S : OpenSieve X U) :
    simplicialJoin (Δ[0] : SSet.{max u v}) (nerve S.LiftedOpPoset.{u, v}) ⟶
      nerve (LiftedOpensOp.{u, v} X) :=
  simplicialJoinBifunctor.map ((stdSimplex.isoNerve 0).hom ×ₘ 𝟙 _) ≫
    (nerveJoinIso (ULift.{max u v} (Fin (0 + 1))) S.LiftedOpPoset.{u, v}).inv ≫
      nerveMap (sieveJoinFunctor S)

/-- The cone point of `sieveLeftCone S` maps to `liftedOpensVertex U`. -/
theorem sieveLeftCone_inl {X : Type u} [TopologicalSpace X] {U : Opens X}
    (S : OpenSieve X U) :
    simplicialJoinInl (Δ[0] : SSet.{max u v}) (nerve S.LiftedOpPoset.{u, v}) ≫
        sieveLeftCone.{u, v} S =
      SSet.const (liftedOpensVertex.{u, v} U) := by
  dsimp only [sieveLeftCone]
  have hInl := reassoc_of% (nerveJoinIso_inl (ULift.{max u v} (Fin (0 + 1))) S.LiftedOpPoset.{u, v})
  rw [← Category.assoc, ← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
    Category.assoc]
  erw [hInl]
  apply (SSet.yonedaEquiv (X := nerve (LiftedOpensOp.{u, v} X))).injective
  rw [SSet.yonedaEquiv_const]
  exact ComposableArrows.ext₀ rfl

/-- Restricting `sieveLeftCone S` to the base `nerve S.LiftedOpPoset` is the nerve of the
inclusion of the sieve subposet into `LiftedOpensOp X`. -/
theorem sieveLeftCone_inr {X : Type u} [TopologicalSpace X] {U : Opens X}
    (S : OpenSieve X U) :
    simplicialJoinInr (Δ[0] : SSet.{max u v}) (nerve S.LiftedOpPoset.{u, v}) ≫
        sieveLeftCone.{u, v} S =
      nerveMap (Subtype.mono_coe _).functor := by
  dsimp only [sieveLeftCone]
  have hInr := reassoc_of% (nerveJoinIso_inr (ULift.{max u v} (Fin (0 + 1))) S.LiftedOpPoset.{u, v})
  rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
  erw [hInr]
  change nerveMap (Join.inclRight _ _ ⋙ sieveJoinFunctor S) = _
  congr 1

/-- Restricting `sieveLeftCone S` to a single vertex `V` of the sieve produces the inclusion edge
`op U ⟶ V` in `nerve (LiftedOpensOp X)`. -/
theorem sieveLeftCone_edge {X : Type u} [TopologicalSpace X] {U : Opens X}
    (S : OpenSieve X U) (V : S.LiftedOpPoset.{u, v}) :
    SSet.yonedaEquiv ((simplicialJoinStdIso.{max u v} 0 0).inv ≫
        simplicialJoinBifunctor.map
          (𝟙 (Δ[0] : SSet.{max u v}) ×ₘ
            SSet.const (ComposableArrows.mk₀ V : (nerve S.LiftedOpPoset.{u, v}) _⦋0⦌)) ≫
        sieveLeftCone.{u, v} S) =
      ComposableArrows.mk₁
        (X₀ := LiftedOpensOp.of.{u, v} U)
        (X₁ := V.val)
        (homOfLE (show LiftedOpensOp.of.{u, v} U ≤ V.val from
          S.le_top _ V.property)) := by
  let v₀ : (nerve S.LiftedOpPoset.{u, v}) _⦋0⦌ := ComposableArrows.mk₀ V
  let v₁ : (nerve (LiftedOpensOp.{u, v} X)) _⦋0⦌ := ComposableArrows.mk₀ V.val
  let f : (Δ[1] : SSet.{max u v}) ⟶ nerve (LiftedOpensOp.{u, v} X) :=
    (simplicialJoinStdIso.{max u v} 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{max u v}) ×ₘ SSet.const v₀) ≫
      sieveLeftCone.{u, v} S
  let α : ComposableArrows (LiftedOpensOp.{u, v} X) 1 := SSet.yonedaEquiv f
  have hYonδ (i : Fin 2) :
      (nerve (LiftedOpensOp.{u, v} X)).δ i α = SSet.yonedaEquiv (stdSimplex.δ i ≫ f) := by
    rw [SSet.yonedaEquiv_comp]
    exact (ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ i).op)
      (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{max u v})))).symm
  have h0 : stdSimplex.δ (1 : Fin 2) ≫ f = SSet.const (liftedOpensVertex.{u, v} U) := by
    have hInl0 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{max u v} 0 0).inv =
        simplicialJoinInl (Δ[0] : SSet.{max u v}) Δ[0] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
      apply congrArg stdSimplex.map
      ext i
      fin_cases i
      rfl
    dsimp only [f]
    rw [← Category.assoc, hInl0, ← Category.assoc, simplicialJoinInl_naturality,
      Category.id_comp, sieveLeftCone_inl]
  have h1 : stdSimplex.δ (0 : Fin 2) ≫ f = SSet.const v₁ := by
    have hInr0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{max u v} 0 0).inv =
        simplicialJoinInr (Δ[0] : SSet.{max u v}) Δ[0] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
      apply congrArg stdSimplex.map
      ext i
      fin_cases i
      rfl
    dsimp only [f]
    rw [← Category.assoc, hInr0, ← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
      sieveLeftCone_inr, SSet.const_comp]
    congr 1
  have hObj0 : α.obj 0 = ULift.up (op U) := by
    have h := congrArg (fun c : ComposableArrows (LiftedOpensOp.{u, v} X) 0 ↦ c.obj 0)
      ((hYonδ 1).trans (congrArg SSet.yonedaEquiv h0))
    rw [SSet.yonedaEquiv_const] at h
    exact h
  have hObj1 : α.obj 1 = V.val := by
    have h := congrArg (fun c : ComposableArrows (LiftedOpensOp.{u, v} X) 0 ↦ c.obj 0)
      ((hYonδ 0).trans (congrArg SSet.yonedaEquiv h1))
    rw [SSet.yonedaEquiv_const] at h
    exact h
  exact ComposableArrows.ext (fun i ↦ by fin_cases i; exact hObj0; exact hObj1)
    (fun _ _ ↦ Subsingleton.elim _ _)

/-- Canonical isomorphism `nerve (LiftedOpensOp X) ≅ uliftFunctor (nerve (Opens X)).op`. -/
def uliftNerveOpensOpIso (X : Type u) [TopologicalSpace X] :
    nerve (LiftedOpensOp.{u, v} X) ≅
      (SSet.uliftFunctor.{v, u}).obj (nerve (Opens X)).op :=
  let toOp : LiftedOpensOp.{u, v} X ⥤ (Opens X)ᵒᵖ :=
    { obj := ULift.down
      map := fun {a b} (f : a ⟶ b) ↦
        (homOfLE (show b.down.unop ≤ a.down.unop from
          leOfHom (X := LiftedOpensOp.{u, v} X) f)).op
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  let fromOp : (Opens X)ᵒᵖ ⥤ LiftedOpensOp.{u, v} X :=
    { obj := fun a ↦ LiftedOpensOp.of a.unop
      map := fun {a b} (f : a ⟶ b) ↦
        homOfLE (show LiftedOpensOp.of.{u, v} a.unop ≤ LiftedOpensOp.of.{u, v} b.unop from
          leOfHom (X := Opens X) f.unop)
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  let eLift : nerve (LiftedOpensOp.{u, v} X) ≅ (SSet.uliftFunctor.{v, u}).obj (nerve (Opens X)ᵒᵖ) :=
    { hom :=
        { app d := ↾fun f ↦ ULift.up (f ⋙ toOp)
          naturality _ _ _ := by
            apply ConcreteCategory.hom_ext; intro f
            apply ULift.ext
            exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _) }
      inv :=
        { app d := ↾fun f ↦ f.down ⋙ fromOp
          naturality _ _ _ := by
            apply ConcreteCategory.hom_ext; intro f
            exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _) }
      hom_inv_id := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro f
        exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)
      inv_hom_id := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro f
        apply ULift.ext
        exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _) }
  eLift ≪≫ (SSet.uliftFunctor.{v, u}).mapIso (nerveOpIso (A := Opens X))

/-- The value of a presheaf `F` on an open set `U : Opens X`. -/
@[expose] def presheafEval {X : Type u} [TopologicalSpace X] {C : SSet.{max u v}}
    (F : (SSet.uliftFunctor.{v, u}).obj (nerve (Opens X)).op ⟶ C) (U : Opens X) : C _⦋0⦌ :=
  F.app (op ⦋0⦌) ((uliftNerveOpensOpIso.{u, v} X).hom.app (op ⦋0⦌) (liftedOpensVertex.{u, v} U))

/-- The cone `Δ⁰ ⋆ N(Sᵒᵖ) ⟶ C` obtained by restricting a presheaf `F` along an open sieve `S`. -/
@[expose] def sieveCone {X : Type u} [TopologicalSpace X] {C : SSet.{max u v}}
    {U : Opens X} (S : OpenSieve X U)
    (F : (SSet.uliftFunctor.{v, u}).obj (nerve (Opens X)).op ⟶ C) :
    simplicialJoin (Δ[0] : SSet.{max u v}) (nerve S.LiftedOpPoset.{u, v}) ⟶ C :=
  sieveLeftCone.{u, v} S ≫ (uliftNerveOpensOpIso.{u, v} X).hom ≫ F

/-- A `C`-valued presheaf on a topological space `X` is a sheaf if every covering sieve on every
open set induces a limit diagram in `C`. -/
@[expose] def IsSpaceSheaf {X : Type u} [TopologicalSpace X] {C : SSet.{max u v}}
    (F : (SSet.uliftFunctor.{v, u}).obj (nerve (Opens X)).op ⟶ C) : Prop :=
  ∀ (U : Opens X) (S : OpenSieve X U), S.IsCovering → IsLimitDiagram (sieveCone S F)

/-- The full subcategory `Shv(X; C)` of `C`-valued sheaves inside
`presheavesWith C (nerve (Opens X))`. -/
@[expose] def spaceSheaves (X : Type u) [TopologicalSpace X] (C : SSet.{max u v}) :
    (presheavesWith.{v, u} C (nerve (Opens X))).Subcomplex :=
  fullSubcategory (presheavesWith.{v, u} C (nerve (Opens X)))
    (fun F ↦ IsSpaceSheaf (functorSimplicialSetVertexEquiv _ _ (HomotopyCategory.objEquiv F)))

instance spaceSheaves.quasicategory (X : Type u) [TopologicalSpace X]
    (C : SSet.{max u v}) [C.Quasicategory] :
    (spaceSheaves.{u, v} X C : SSet.{max u v}).Quasicategory :=
  fullSubcategory_quasicategory _

theorem mem_spaceSheaves_vertex_iff {X : Type u} [TopologicalSpace X] {C : SSet.{max u v}}
    (F : (presheavesWith.{v, u} C (nerve (Opens X))) _⦋0⦌) :
    F ∈ (spaceSheaves.{u, v} X C).obj (op ⦋0⦌) ↔
      IsSpaceSheaf (functorSimplicialSetVertexEquiv _ _ F) :=
  mem_fullSubcategory_obj_zero _ F

/-! ### Section 2: Point sheaves `Shv(*)` (HTT Remark 7.1.6.10) -/

private theorem isLimitDiagram_of_empty {K C : SSet.{u}} (hK : IsEmpty (K _⦋0⦌))
    (f : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) :
    IsLimitDiagram f ↔
      IsFinal C (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) K ≫ f)) := by
  have hEmpty : IsInitial K :=
    IsInitial.ofUniqueHom
      (fun Y ↦
        { app d := ↾fun x ↦ False.elim (hK.false (K.map (SimplexCategory.const ⦋0⦌ d.unop 0).op x))
          naturality _ _ _ := by
            ext x
            exact False.elim (hK.false (K.map (SimplexCategory.const ⦋0⦌ _ 0).op x)) })
      (fun Y g ↦ by
        ext d x
        exact False.elim (hK.false (K.map (SimplexCategory.const ⦋0⦌ d.unop 0).op x)))
  let p : K ⟶ C := simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ f
  let π : simplicialOvercategory p ⟶ C := simplicialOvercategoryProjection p
  have hπIso : IsIso π := by
    refine (NatTrans.isIso_iff_isIso_app π).2 fun d ↦ ?_
    refine (isIso_iff_bijective _).2 ⟨?_, ?_⟩
    · intro x y hxy
      apply (SSet.yonedaEquiv (X := simplicialOvercategory p)).symm.injective
      apply (simplicialOvercategoryHomEquiv p Δ[d.unop.len]).injective
      apply Subtype.ext
      have hLeft : IsIso (simplicialJoinInl (Δ[d.unop.len] : SSet.{u}) K) := by
        rw [← simplicialJoinRightUnitIso_hom hEmpty Δ[d.unop.len]]
        infer_instance
      have hx' : simplicialJoinInl Δ[d.unop.len] K ≫
          (simplicialOvercategoryHomEquiv p Δ[d.unop.len] (SSet.yonedaEquiv.symm x)).val =
          simplicialJoinInl Δ[d.unop.len] K ≫
            (simplicialOvercategoryHomEquiv p Δ[d.unop.len] (SSet.yonedaEquiv.symm y)).val := by
        rw [← simplicialOvercategoryProjection_homEquiv, ← simplicialOvercategoryProjection_homEquiv]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]
        exact hxy
      exact (cancel_epi _).1 hx'
    · intro z
      let eJoin : (Δ[d.unop.len] : SSet.{u}) ≅ simplicialJoin (Δ[d.unop.len] : SSet.{u}) K :=
        simplicialJoinRightUnitIso hEmpty Δ[d.unop.len]
      have heInl : simplicialJoinInl (Δ[d.unop.len] : SSet.{u}) K = eJoin.hom :=
        (simplicialJoinRightUnitIso_hom hEmpty Δ[d.unop.len]).symm
      let g : simplicialJoin (Δ[d.unop.len] : SSet.{u}) K ⟶ C :=
        eJoin.inv ≫ SSet.yonedaEquiv.symm z
      have hg : simplicialJoinInr (Δ[d.unop.len] : SSet.{u}) K ≫ g = p := hEmpty.hom_ext _ _
      refine ⟨SSet.yonedaEquiv ((simplicialOvercategoryHomEquiv p Δ[d.unop.len]).symm ⟨g, hg⟩), ?_⟩
      have h1 : π.app d
          (SSet.yonedaEquiv ((simplicialOvercategoryHomEquiv p Δ[d.unop.len]).symm ⟨g, hg⟩)) =
          SSet.yonedaEquiv ((simplicialOvercategoryHomEquiv p Δ[d.unop.len]).symm ⟨g, hg⟩ ≫ π) :=
        (SSet.yonedaEquiv_comp _ _).symm
      rw [h1, simplicialOvercategoryProjection_homEquiv]
      change SSet.yonedaEquiv (simplicialJoinInl Δ[d.unop.len] K ≫
        ((simplicialOvercategoryHomEquiv p Δ[d.unop.len])
          ((simplicialOvercategoryHomEquiv p Δ[d.unop.len]).symm ⟨g, hg⟩)).val) = z
      rw [Equiv.apply_symm_apply, heInl]
      dsimp only [g]
      rw [Iso.hom_inv_id_assoc, Equiv.apply_symm_apply]
  let e : simplicialOvercategory p ≅ C := asIso π
  let c : (simplicialOvercategory p) _⦋0⦌ := (simplicialOvercategoryVertexEquiv p).symm ⟨f, rfl⟩
  have hec : e.hom.app (op ⦋0⦌) c =
      SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) K ≫ f) := by
    have h1 : π.app (op ⦋0⦌) c = SSet.yonedaEquiv (SSet.yonedaEquiv.symm c ≫ π) := by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    change π.app (op ⦋0⦌) c = _
    rw [h1, simplicialOvercategoryProjection_homEquiv]
    rw [← simplicialOvercategoryVertexEquiv_apply_val]
    dsimp only [c]
    rw [Equiv.apply_symm_apply]
  change IsFinal (simplicialOvercategory p) c ↔ _
  rw [← hec]
  refine ⟨fun h ↦ h.map_iso e, fun h ↦ ?_⟩
  have h' := h.map_iso e.symm
  change IsFinal (simplicialOvercategory p) (e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) c)) at h'
  rwa [Iso.hom_inv_id_app_apply] at h'

private theorem isIso_homMk_of_edge_eq_id {C : SSet.{u}} [C.Quasicategory] {x y c : C _⦋0⦌}
    (e : SSet.Edge x y) (hx : x = c) (hy : y = c) (he : e.edge = (SSet.Edge.id c).edge) :
    IsIso (SSet.HomotopyCategory.homMk e) := by
  subst hx; subst hy
  have hEq : e = SSet.Edge.id y := SSet.Edge.ext he
  rw [hEq, SSet.HomotopyCategory.homMk_id]
  infer_instance

private theorem isIso_homMk_const_edge {K C : SSet.{u}} [C.Quasicategory] (c : C _⦋0⦌)
    (e : K _⦋1⦌) :
    IsIso (SSet.HomotopyCategory.homMk
      (SSet.Edge.mk' ((SSet.const c : K ⟶ C).app (op ⦋1⦌) e))) := by
  have hSimp : ((SSet.const c : K ⟶ C).app (op ⦋1⦌) e) = (SSet.Edge.id c).edge := by
    rw [SSet.const_app]
    have h1 : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ by fin_cases i <;> rfl))
    change C.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op c = C.map (SimplexCategory.σ (0 : Fin 1)).op c
    rw [h1]
  have hSrc : C.δ 1 ((SSet.const c : K ⟶ C).app (op ⦋1⦌) e) = c := by
    rw [hSimp]; exact (SSet.Edge.id c).src_eq
  have hTgt : C.δ 0 ((SSet.const c : K ⟶ C).app (op ⦋1⦌) e) = c := by
    rw [hSimp]; exact (SSet.Edge.id c).tgt_eq
  exact isIso_homMk_of_edge_eq_id _ hSrc hTgt hSimp

private theorem isColimitDiagram_constPoint {C : SSet.{u}} [C.Quasicategory] (c : C _⦋0⦌) :
    IsColimitDiagram (SSet.const c : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ C) :=
  (isColimitDiagram_iff_forall_isIso_edge_of_isWeaklyContractible
    (isWeaklyContractible_stdSimplex ⦋0⦌) (SSet.const c) (isIso_homMk_const_edge c)
    (SSet.const c) (SSet.comp_const _ _)).2 (isIso_homMk_const_edge c)

/-- If a poset `P` has a least element `b`, the left cone from `b` over `N(P)` followed by any
functor `F : N(P) ⟶ C` into a quasicategory is a limit diagram. -/
private theorem isLimitDiagram_initialPosetCone {P : Type u} [PartialOrder P] {b : P}
    (hb : ∀ p : P, b ≤ p) {C : SSet.{u}} [C.Quasicategory]
    (q : simplicialLeftCone (nerve P) ⟶ nerve P)
    (hqInl : simplicialJoinInl (Δ[0] : SSet.{u}) (nerve P) ≫ q =
      SSet.const (ComposableArrows.mk₀ b : (nerve P) _⦋0⦌))
    (hqInr : simplicialJoinInr (Δ[0] : SSet.{u}) (nerve P) ≫ q = 𝟙 (nerve P))
    (F : nerve P ⟶ C) :
    IsLimitDiagram (q ≫ F) := by
  let : C.op.Quasicategory := quasicategory_op
  refine (isLimitDiagram_iff_isColimitDiagram_opposite (q ≫ F)).2 ?_
  let bOp : Pᵒᵖ := op b
  have hbTerm : IsTerminal bOp :=
    IsTerminal.ofUniqueHom (fun x ↦ (homOfLE (hb x.unop)).op)
      (fun _ _ ↦ Subsingleton.elim _ _)
  let pt : (Δ[0] : SSet.{u}) ⟶ (nerve P).op :=
    SSet.const (opObjEquiv.symm (ComposableArrows.mk₀ b : (nerve P) _⦋0⦌))
  have hCof : IsCofinal pt := by
    let bVert : (nerve Pᵒᵖ) _⦋0⦌ := ComposableArrows.mk₀ bOp
    have h1 : IsCofinal (SSet.const bVert : (Δ[0] : SSet.{u}) ⟶ nerve Pᵒᵖ) :=
      isCofinal_of_isRightAnodyne ((isRightAnodyne_iff_rightAnodyneExtensions _).2
        ((isFinal_nerve_iff_nonempty_isTerminal bOp).2 ⟨hbTerm⟩).rightAnodyneExtensions_point)
    have hEq : pt = SSet.const bVert ≫ (nerveOpIso (A := P)).hom := by
      rw [SSet.const_comp]
      apply congrArg SSet.const
      have hInv : (nerveOpIso (A := P)).inv.app (op ⦋0⦌)
          (opObjEquiv.symm (ComposableArrows.mk₀ b : (nerve P) _⦋0⦌)) = bVert := by
        rw [nerveOpIso_inv_app]
        exact ComposableArrows.ext₀ rfl
      calc opObjEquiv.symm (ComposableArrows.mk₀ b : (nerve P) _⦋0⦌)
          = (nerveOpIso (A := P)).hom.app (op ⦋0⦌)
              ((nerveOpIso (A := P)).inv.app (op ⦋0⦌)
                (opObjEquiv.symm (ComposableArrows.mk₀ b : (nerve P) _⦋0⦌))) :=
            (ConcreteCategory.congr_hom (NatTrans.congr_app (nerveOpIso (A := P)).inv_hom_id (op ⦋0⦌)) _).symm
        _ = (nerveOpIso (A := P)).hom.app (op ⦋0⦌) bVert := congrArg _ hInv
    rw [hEq]
    exact IsCofinal.comp h1 (isCofinal_of_isIso (nerveOpIso (A := P)).hom)
  apply (isColimitDiagram_restrict_iff hCof _).2
  have hConst : simplicialJoinBifunctor.map (pt ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      oppositeLimitConeDiagram (q ≫ F) =
      SSet.const (opObjEquiv.symm (F.app (op ⦋0⦌) (ComposableArrows.mk₀ b : (nerve P) _⦋0⦌))) := by
    let jMap : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ (nerve P).op :=
      simplicialJoinBifunctor.map (pt ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (simplicialLeftConeOpIso (nerve P)).inv ≫ opFunctor.map q
    have hJoin : jMap = SSet.const (opObjEquiv.symm (ComposableArrows.mk₀ b : (nerve P) _⦋0⦌)) := by
      have hBase : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ jMap = pt := by
        dsimp only [jMap]
        rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
        change pt ≫ (simplicialRightConeDiagram.app (nerve P).op ≫
          (simplicialLeftConeOpIso (nerve P)).inv) ≫ opFunctor.map q = pt
        rw [simplicialLeftConeOpIso_inv_diagram, ← CategoryTheory.Functor.map_comp,
          show simplicialLeftConeDiagram.app (nerve P) ≫ q = 𝟙 (nerve P) from hqInr]
        simp
      have hApex : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ jMap = pt := by
        dsimp only [jMap]
        rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
        let iR : (Δ[0] : SSet.{u}) ⟶ simplicialRightCone (nerve P).op :=
          simplicialJoinInr (nerve P).op (Δ[0] : SSet.{u})
        let iL : (Δ[0] : SSet.{u}) ⟶ simplicialLeftCone (nerve P) :=
          simplicialJoinInl (Δ[0] : SSet.{u}) (nerve P)
        have hInr : iR ≫ (simplicialLeftConeOpIso (nerve P)).inv =
            (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map iL := by
          rw [Iso.comp_inv_eq]
          change simplicialJoinInr (nerve P).op (Δ[0] : SSet.{u}) =
            ((stdSimplex.opIso ⦋0⦌).inv ≫
              opFunctor.map (simplicialJoinInl (Δ[0] : SSet.{u}) (nerve P))) ≫
            (simplicialJoinOpIso Δ[0] (nerve P)).hom ≫
            simplicialJoinBifunctor.map (𝟙 (nerve P).op ×ₘ (stdSimplex.opIso ⦋0⦌).hom)
          calc simplicialJoinInr (nerve P).op (Δ[0] : SSet.{u})
              = ((stdSimplex.opIso ⦋0⦌).inv ≫ (stdSimplex.opIso ⦋0⦌).hom) ≫
                  simplicialJoinInr (nerve P).op (Δ[0] : SSet.{u}) := by
                rw [Iso.inv_hom_id, Category.id_comp]
            _ = (stdSimplex.opIso ⦋0⦌).inv ≫
                  (simplicialJoinInr (nerve P).op (Δ[0] : SSet.{u}).op ≫
                    simplicialJoinBifunctor.map (𝟙 (nerve P).op ×ₘ (stdSimplex.opIso ⦋0⦌).hom)) := by
                rw [Category.assoc, simplicialJoinInr_naturality]
            _ = (stdSimplex.opIso ⦋0⦌).inv ≫
                  (opFunctor.map (simplicialJoinInl (Δ[0] : SSet.{u}) (nerve P)) ≫
                    (simplicialJoinOpIso Δ[0] (nerve P)).hom) ≫
                  simplicialJoinBifunctor.map (𝟙 (nerve P).op ×ₘ (stdSimplex.opIso ⦋0⦌).hom) := by
                congr 1
                exact congrArg (· ≫ simplicialJoinBifunctor.map (𝟙 (nerve P).op ×ₘ (stdSimplex.opIso ⦋0⦌).hom))
                  (simplicialJoinOpIso_inl (Δ[0] : SSet.{u}) (nerve P)).symm
            _ = ((stdSimplex.opIso ⦋0⦌).inv ≫
                  opFunctor.map (simplicialJoinInl (Δ[0] : SSet.{u}) (nerve P))) ≫
                (simplicialJoinOpIso Δ[0] (nerve P)).hom ≫
                simplicialJoinBifunctor.map (𝟙 (nerve P).op ×ₘ (stdSimplex.opIso ⦋0⦌).hom) := by
                change _ = (stdSimplex.opIso ⦋0⦌).inv ≫
                  opFunctor.map (simplicialJoinInl (Δ[0] : SSet.{u}) (nerve P)) ≫
                  (simplicialJoinOpIso Δ[0] (nerve P)).hom ≫
                  simplicialJoinBifunctor.map (𝟙 (nerve P).op ×ₘ (stdSimplex.opIso ⦋0⦌).hom)
                congr 1
        change (iR ≫ (simplicialLeftConeOpIso (nerve P)).inv) ≫ opFunctor.map q = pt
        rw [hInr, Category.assoc, ← CategoryTheory.Functor.map_comp,
          show iL ≫ q = SSet.const (ComposableArrows.mk₀ b : (nerve P) _⦋0⦌) from hqInl]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const]
        rfl
      apply (cancel_mono (nerveOpIso (A := P)).inv).1
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      intro s
      apply ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
      let vi : (Δ[0] : SSet.{u}) ⟶ simplicialJoin (Δ[0] : SSet.{u}) Δ[0] :=
        stdSimplex.map (SimplexCategory.const ⦋0⦌ d.unop i) ≫ SSet.yonedaEquiv.symm s
      have hv : vi = simplicialJoinInl Δ[0] Δ[0] ∨ vi = simplicialJoinInr Δ[0] Δ[0] := by
        let e1 : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ≅ Δ[1] := simplicialJoinStdIso.{u} 0 0
        have h0 : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ e1.hom = stdSimplex.δ (1 : Fin 2) := by
          rw [simplicialJoinStdIso_inl]
          apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
          ext k; fin_cases k; rfl
        have h1 : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ e1.hom = stdSimplex.δ (0 : Fin 2) := by
          rw [simplicialJoinStdIso_inr]
          apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
          ext k; fin_cases k; rfl
        generalize hviEq : stdSimplex.obj₀Equiv (SSet.yonedaEquiv (vi ≫ e1.hom)) = v
        fin_cases v
        · left
          apply (cancel_mono e1.hom).1
          rw [h0]
          apply SSet.yonedaEquiv.injective
          apply stdSimplex.obj₀Equiv.injective
          exact hviEq
        · right
          apply (cancel_mono e1.hom).1
          rw [h1]
          apply SSet.yonedaEquiv.injective
          apply stdSimplex.obj₀Equiv.injective
          exact hviEq
      have hComp : vi ≫ jMap ≫ (nerveOpIso (A := P)).inv =
          SSet.const ((nerveOpIso (A := P)).inv.app (op ⦋0⦌)
            (opObjEquiv.symm (ComposableArrows.mk₀ b : (nerve P) _⦋0⦌))) := by
        rw [← Category.assoc]
        rcases hv with hv | hv <;> rw [hv]
        · rw [hBase]; exact SSet.const_comp _ _
        · rw [hApex]; exact SSet.const_comp _ _
      have hLHS : ((jMap ≫ (nerveOpIso (A := P)).inv).app d s).obj i =
          (SSet.yonedaEquiv (vi ≫ jMap ≫ (nerveOpIso (A := P)).inv)).obj 0 := by
        have hY : SSet.yonedaEquiv (vi ≫ jMap ≫ (nerveOpIso (A := P)).inv) =
            (nerve Pᵒᵖ).map (SimplexCategory.const ⦋0⦌ d.unop i).op
              ((jMap ≫ (nerveOpIso (A := P)).inv).app d s) := by
          dsimp only [vi]
          rw [Category.assoc, ← SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_comp,
            Equiv.apply_symm_apply]
        rw [hY]; rfl
      rw [hLHS, hComp, SSet.yonedaEquiv_const]
      have hRHS : ((SSet.const (opObjEquiv.symm (ComposableArrows.mk₀ b : (nerve P) _⦋0⦌)) ≫
            (nerveOpIso (A := P)).inv).app d s).obj i =
          ((nerveOpIso (A := P)).inv.app (op ⦋0⦌)
            (opObjEquiv.symm (ComposableArrows.mk₀ b : (nerve P) _⦋0⦌))).obj 0 := by
        rw [SSet.const_comp]
        rfl
      exact hRHS.symm
    dsimp only [oppositeLimitConeDiagram]
    rw [CategoryTheory.Functor.map_comp]
    change simplicialJoinBifunctor.map (pt ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      ((simplicialLeftConeOpIso (nerve P)).inv ≫ opFunctor.map q) ≫ opFunctor.map F = _
    have hAssoc : simplicialJoinBifunctor.map (pt ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        ((simplicialLeftConeOpIso (nerve P)).inv ≫ opFunctor.map q) ≫ opFunctor.map F =
        jMap ≫ opFunctor.map F := by
      dsimp only [jMap]
      simp only [Category.assoc]
    rw [hAssoc, hJoin, SSet.const_comp]
    rfl
  rw [hConst]
  exact isColimitDiagram_constPoint _

/-- Order isomorphism `LiftedOpensOp PUnit ≃o ULift (Fin 2)` sending `op ⊤ ↦ 0` and `op ⊥ ↦ 1`. -/
private def opensPUnitOpOrderIso :
    LiftedOpensOp.{u, v} PUnit.{u + 1} ≃o ULift.{max u v} (Fin 2) := by
  classical
  exact
    { toFun := fun x ↦ ULift.up (if x.down.unop = ⊥ then 1 else 0)
      invFun := fun i ↦ ULift.up (if i.down = 0 then op ⊤ else op ⊥)
      left_inv := fun x ↦ by
        cases x with | up ao =>
        cases ao with | op U =>
        by_cases h : U = ⊥
        · simp [h]; rfl
        · have hTop : U = ⊤ := by
            ext p
            simp only [Opens.coe_top, Set.mem_univ, iff_true]
            obtain ⟨q, hq⟩ : (U : Set PUnit.{u + 1}).Nonempty := by
              by_contra hne
              rw [Set.not_nonempty_iff_eq_empty] at hne
              exact h (Opens.ext hne)
            cases p; cases q; exact hq
          have hne : (⊤ : Opens PUnit.{u + 1}) ≠ ⊥ := by
            intro hbot
            have : PUnit.unit ∈ (⊥ : Opens PUnit.{u + 1}) := hbot ▸ trivial
            exact this
          subst hTop
          simp [hne]; rfl
      right_inv := fun i ↦ by
        cases i with | up k =>
        fin_cases k
        · have hne : (⊤ : Opens PUnit.{u + 1}) ≠ ⊥ := by
            intro h
            have : PUnit.unit ∈ (⊥ : Opens PUnit.{u + 1}) := h ▸ trivial
            exact this
          simp [hne]
        · simp
      map_rel_iff' := by
        intro a b
        cases a with | up ao =>
        cases b with | up bo =>
        cases ao with | op U =>
        cases bo with | op V =>
        change (if U = ⊥ then (1 : Fin 2) else 0) ≤ (if V = ⊥ then 1 else 0) ↔ V ≤ U
        by_cases hU : U = ⊥ <;> by_cases hV : V = ⊥
        · subst hU hV; simp
        · have hVTop : V = ⊤ := by
            ext p; simp only [Opens.coe_top, Set.mem_univ, iff_true]
            obtain ⟨q, hq⟩ : (V : Set PUnit.{u + 1}).Nonempty := by
              by_contra hne; rw [Set.not_nonempty_iff_eq_empty] at hne; exact hV (Opens.ext hne)
            cases p; cases q; exact hq
          subst hU hVTop
          have hne : (⊤ : Opens PUnit.{u + 1}) ≠ ⊥ := fun h ↦ by
            have : PUnit.unit ∈ (⊥ : Opens PUnit.{u + 1}) := h ▸ trivial
            exact this
          simp only [ite_true, hne, ite_false]
          constructor
          · intro h; exact False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) h)
          · intro hle
            have : PUnit.unit ∈ (⊥ : Opens PUnit.{u + 1}) := hle trivial
            exact False.elim this
        · subst hV; simp [hU]
        · have hUTop : U = ⊤ := by
            ext p; simp only [Opens.coe_top, Set.mem_univ, iff_true]
            obtain ⟨q, hq⟩ : (U : Set PUnit.{u + 1}).Nonempty := by
              by_contra hne; rw [Set.not_nonempty_iff_eq_empty] at hne; exact hU (Opens.ext hne)
            cases p; cases q; exact hq
          have hVTop : V = ⊤ := by
            ext p; simp only [Opens.coe_top, Set.mem_univ, iff_true]
            obtain ⟨q, hq⟩ : (V : Set PUnit.{u + 1}).Nonempty := by
              by_contra hne; rw [Set.not_nonempty_iff_eq_empty] at hne; exact hV (Opens.ext hne)
            cases p; cases q; exact hq
          subst hUTop hVTop; simp }

/-- Canonical isomorphism `nerve (LiftedOpensOp PUnit) ≅ Δ¹` in universe `max u v`, sending
`op ⊤ ↦ 0` and `op ⊥ ↦ 1`. -/
def opensPUnitOpNerveIso :
    nerve (LiftedOpensOp.{u, v} PUnit.{u + 1}) ≅ (Δ[1] : SSet.{max u v}) :=
  let eOrd := opensPUnitOpOrderIso.{u, v}
  { hom := nerveMap eOrd.monotone.functor ≫ (stdSimplex.isoNerve 1).inv
    inv := (stdSimplex.isoNerve 1).hom ≫ nerveMap eOrd.symm.monotone.functor
    hom_inv_id := by
      rw [Category.assoc, Iso.inv_hom_id_assoc]
      change nerveMap (eOrd.monotone.functor ⋙ eOrd.symm.monotone.functor) = 𝟙 _
      have : eOrd.monotone.functor ⋙ eOrd.symm.monotone.functor =
          𝟭 (LiftedOpensOp.{u, v} PUnit.{u + 1}) :=
        CategoryTheory.Functor.ext (by intro x; exact eOrd.left_inv x)
          (fun _ _ _ ↦ Subsingleton.elim _ _)
      rw [this]; rfl
    inv_hom_id := by
      rw [Category.assoc, ← Category.assoc (nerveMap _)]
      change (stdSimplex.isoNerve 1).hom ≫
        nerveMap (eOrd.symm.monotone.functor ⋙ eOrd.monotone.functor) ≫
        (stdSimplex.isoNerve 1).inv = 𝟙 _
      have : eOrd.symm.monotone.functor ⋙ eOrd.monotone.functor =
          𝟭 (ULift.{max u v} (Fin 2)) :=
        CategoryTheory.Functor.ext (by intro x; exact eOrd.right_inv x)
          (fun _ _ _ ↦ Subsingleton.elim _ _)
      rw [this]
      change (stdSimplex.isoNerve 1).hom ≫ 𝟙 _ ≫ (stdSimplex.isoNerve 1).inv = 𝟙 _
      rw [Category.id_comp, Iso.hom_inv_id] }

/-- Canonical isomorphism `uliftFunctor (nerve (Opens PUnit)).op ≅ Δ¹` in universe `max u v`. -/
def opensPUnitUliftOpIso :
    (SSet.uliftFunctor.{v, u}).obj (nerve (Opens PUnit.{u + 1})).op ≅ (Δ[1] : SSet.{max u v}) :=
  (uliftNerveOpensOpIso.{u, v} PUnit.{u + 1}).symm ≪≫ opensPUnitOpNerveIso.{u, v}

/-- **HTT Remark 7.1.6.10 (presheaves on a point).** `P(*; C)` is canonically isomorphic to the
arrow quasicategory `Fun(Δ¹, C)`. -/
def pointPresheavesIsoArrow (C : SSet.{max u v}) :
    presheavesWith.{v, u} C (nerve (Opens PUnit.{u + 1})) ≅ (ihom (Δ[1] : SSet.{max u v})).obj C :=
  (internalHom.mapIso (opensPUnitUliftOpIso.{u, v}).symm.op).app C

/-- A presheaf `F` on `PUnit` with values in a quasicategory `C` is a sheaf if and only if
`F(⊥)` is a final object of `C`. -/
theorem isSpaceSheaf_punit_iff_isFinal_bot {C : SSet.{max u v}} [C.Quasicategory]
    (F : (SSet.uliftFunctor.{v, u}).obj (nerve (Opens PUnit.{u + 1})).op ⟶ C) :
    IsSpaceSheaf F ↔ IsFinal C (presheafEval F (⊥ : Opens PUnit.{u + 1})) := by
  constructor
  · intro hSheaf
    have hEmpty := hSheaf (⊥ : Opens PUnit.{u + 1}) (OpenSieve.empty PUnit.{u + 1})
      (OpenSieve.empty_isCovering PUnit.{u + 1})
    have hIsEmpty : IsEmpty ((nerve (OpenSieve.empty PUnit.{u + 1}).LiftedOpPoset.{u, v}) _⦋0⦌) :=
      ⟨fun c ↦ c.obj 0 |>.property⟩
    have hFin := (isLimitDiagram_of_empty hIsEmpty (sieveCone (OpenSieve.empty PUnit.{u + 1}) F)).1
      hEmpty
    have hEq : SSet.yonedaEquiv
        (simplicialJoinInl (Δ[0] : SSet.{max u v}) _ ≫ sieveCone (OpenSieve.empty PUnit.{u + 1}) F) =
        presheafEval F (⊥ : Opens PUnit.{u + 1}) := by
      dsimp only [sieveCone, presheafEval]
      rw [← Category.assoc, ← Category.assoc, sieveLeftCone_inl, SSet.const_comp, SSet.const_comp,
        SSet.yonedaEquiv_const]
    rwa [hEq] at hFin
  · intro hFinal U S hCov
    by_cases hU : U = ⊥
    · subst hU
      by_cases hMem : (⊥ : Opens PUnit.{u + 1}) ∈ S.carrier
      · have hBot : ∀ p : S.LiftedOpPoset.{u, v},
            (⟨ULift.up (op (⊥ : Opens PUnit.{u + 1})), hMem⟩ : S.LiftedOpPoset.{u, v}) ≤ p := by
          intro p
          change p.val.down.unop ≤ ⊥
          exact S.le_top _ p.property
        let fInc : S.LiftedOpPoset.{u, v} ⥤ LiftedOpensOp.{u, v} PUnit.{u + 1} :=
          (Subtype.mono_coe _).functor
        let qF : Join (ULift.{max u v} (Fin (0 + 1))) S.LiftedOpPoset.{u, v} ⥤
            S.LiftedOpPoset.{u, v} :=
          { obj := fun x ↦ match x with
              | Join.left _ => ⟨ULift.up (op ⊥), hMem⟩
              | Join.right V => V
            map := fun {a b} f ↦ match a, b, f with
              | Join.left _, Join.left _, _ => 𝟙 _
              | Join.left _, Join.right V, _ => homOfLE (hBot V)
              | Join.right V, Join.right W, g => homOfLE (leOfHom (g.down : V ⟶ W))
            map_id := fun a ↦ by cases a <;> exact Subsingleton.elim _ _
            map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
        let q : simplicialJoin (Δ[0] : SSet.{max u v}) (nerve S.LiftedOpPoset.{u, v}) ⟶
            nerve S.LiftedOpPoset.{u, v} :=
          simplicialJoinBifunctor.map ((stdSimplex.isoNerve 0).hom ×ₘ 𝟙 _) ≫
            (nerveJoinIso (ULift.{max u v} (Fin (0 + 1))) S.LiftedOpPoset.{u, v}).inv ≫
            nerveMap qF
        let vBot : (nerve S.LiftedOpPoset.{u, v}) _⦋0⦌ :=
          ComposableArrows.mk₀ (⟨ULift.up (op ⊥), hMem⟩ : S.LiftedOpPoset.{u, v})
        have hqInl : simplicialJoinInl _ _ ≫ q = SSet.const vBot := by
          dsimp only [q]
          have hInl := reassoc_of% (nerveJoinIso_inl (ULift.{max u v} (Fin (0 + 1))) S.LiftedOpPoset.{u, v})
          rw [← Category.assoc, ← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
            Category.assoc]
          erw [hInl]
          apply (SSet.yonedaEquiv (X := nerve S.LiftedOpPoset.{u, v})).injective
          rw [SSet.yonedaEquiv_const]
          exact ComposableArrows.ext₀ rfl
        have hqInr : simplicialJoinInr _ _ ≫ q = 𝟙 _ := by
          dsimp only [q]
          have hInr := reassoc_of% (nerveJoinIso_inr (ULift.{max u v} (Fin (0 + 1))) S.LiftedOpPoset.{u, v})
          rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
          erw [hInr]
          change nerveMap (Join.inclRight _ _ ⋙ qF) = 𝟙 _
          have : Join.inclRight _ _ ⋙ qF = 𝟭 S.LiftedOpPoset.{u, v} :=
            CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
          rw [this]; rfl
        have hFac : sieveCone S F = q ≫ (nerveMap fInc ≫ (uliftNerveOpensOpIso.{u, v} PUnit.{u + 1}).hom ≫ F) := by
          dsimp only [sieveCone, sieveLeftCone, q]
          have hComp : qF ⋙ fInc = sieveJoinFunctor S :=
            CategoryTheory.Functor.ext (fun a ↦ by cases a <;> rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
          have hNerve : nerveMap qF ≫ nerveMap fInc = nerveMap (sieveJoinFunctor S) := by
            change nerveMap (qF ⋙ fInc) = nerveMap (sieveJoinFunctor S)
            exact congrArg nerveMap hComp
          simp only [Category.assoc]
          rw [← Category.assoc (nerveMap qF) (nerveMap fInc), hNerve]
        rw [hFac]
        exact isLimitDiagram_initialPosetCone hBot q hqInl hqInr _
      · have hIsEmpty : IsEmpty ((nerve S.LiftedOpPoset.{u, v}) _⦋0⦌) := by
          refine ⟨fun c ↦ hMem ?_⟩
          have hle : (c.obj 0).val.down.unop ≤ ⊥ := S.le_top _ (c.obj 0).property
          have hEq : (c.obj 0).val.down.unop = ⊥ := le_antisymm hle bot_le
          have hProp : (c.obj 0).val.down.unop ∈ S.carrier := (c.obj 0).property
          rwa [hEq] at hProp
        rw [isLimitDiagram_of_empty hIsEmpty]
        have hEq : SSet.yonedaEquiv
            (simplicialJoinInl (Δ[0] : SSet.{max u v}) _ ≫ sieveCone S F) =
            presheafEval F (⊥ : Opens PUnit.{u + 1}) := by
          dsimp only [sieveCone, presheafEval]
          rw [← Category.assoc, ← Category.assoc, sieveLeftCone_inl, SSet.const_comp, SSet.const_comp,
            SSet.yonedaEquiv_const]
        rwa [hEq]
    · have hUTop : U = ⊤ := by
        ext p; simp only [Opens.coe_top, Set.mem_univ, iff_true]
        obtain ⟨q, hq⟩ : (U : Set PUnit.{u + 1}).Nonempty := by
          by_contra hne; rw [Set.not_nonempty_iff_eq_empty] at hne; exact hU (Opens.ext hne)
        cases p; cases q; exact hq
      subst hUTop
      obtain ⟨V, hVS, hVMem⟩ := hCov PUnit.unit trivial
      have hVTop : V = ⊤ := by
        ext p; simp only [Opens.coe_top, Set.mem_univ, iff_true]
        cases p; exact hVMem
      have hMem : (⊤ : Opens PUnit.{u + 1}) ∈ S.carrier := hVTop ▸ hVS
      have hBot : ∀ p : S.LiftedOpPoset.{u, v},
          (⟨ULift.up (op (⊤ : Opens PUnit.{u + 1})), hMem⟩ : S.LiftedOpPoset.{u, v}) ≤ p := by
        intro p
        change p.val.down.unop ≤ ⊤
        exact le_top
      let fInc : S.LiftedOpPoset.{u, v} ⥤ LiftedOpensOp.{u, v} PUnit.{u + 1} :=
        (Subtype.mono_coe _).functor
      let qF : Join (ULift.{max u v} (Fin (0 + 1))) S.LiftedOpPoset.{u, v} ⥤
          S.LiftedOpPoset.{u, v} :=
        { obj := fun x ↦ match x with
            | Join.left _ => ⟨ULift.up (op ⊤), hMem⟩
            | Join.right V => V
          map := fun {a b} f ↦ match a, b, f with
            | Join.left _, Join.left _, _ => 𝟙 _
            | Join.left _, Join.right V, _ => homOfLE (hBot V)
            | Join.right V, Join.right W, g => homOfLE (leOfHom (g.down : V ⟶ W))
          map_id := fun a ↦ by cases a <;> exact Subsingleton.elim _ _
          map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
      let q : simplicialJoin (Δ[0] : SSet.{max u v}) (nerve S.LiftedOpPoset.{u, v}) ⟶
          nerve S.LiftedOpPoset.{u, v} :=
        simplicialJoinBifunctor.map ((stdSimplex.isoNerve 0).hom ×ₘ 𝟙 _) ≫
          (nerveJoinIso (ULift.{max u v} (Fin (0 + 1))) S.LiftedOpPoset.{u, v}).inv ≫
          nerveMap qF
      let vTop : (nerve S.LiftedOpPoset.{u, v}) _⦋0⦌ :=
        ComposableArrows.mk₀ (⟨ULift.up (op ⊤), hMem⟩ : S.LiftedOpPoset.{u, v})
      have hqInl : simplicialJoinInl _ _ ≫ q = SSet.const vTop := by
        dsimp only [q]
        have hInl := reassoc_of% (nerveJoinIso_inl (ULift.{max u v} (Fin (0 + 1))) S.LiftedOpPoset.{u, v})
        rw [← Category.assoc, ← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
          Category.assoc]
        erw [hInl]
        apply (SSet.yonedaEquiv (X := nerve S.LiftedOpPoset.{u, v})).injective
        rw [SSet.yonedaEquiv_const]
        exact ComposableArrows.ext₀ rfl
      have hqInr : simplicialJoinInr _ _ ≫ q = 𝟙 _ := by
        dsimp only [q]
        have hInr := reassoc_of% (nerveJoinIso_inr (ULift.{max u v} (Fin (0 + 1))) S.LiftedOpPoset.{u, v})
        rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
        erw [hInr]
        change nerveMap (Join.inclRight _ _ ⋙ qF) = 𝟙 _
        have : Join.inclRight _ _ ⋙ qF = 𝟭 S.LiftedOpPoset.{u, v} :=
          CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
        rw [this]; rfl
      have hFac : sieveCone S F =
          q ≫ (nerveMap fInc ≫ (uliftNerveOpensOpIso.{u, v} PUnit.{u + 1}).hom ≫ F) := by
        dsimp only [sieveCone, sieveLeftCone, q]
        have hComp : qF ⋙ fInc = sieveJoinFunctor S :=
          CategoryTheory.Functor.ext (fun a ↦ by cases a <;> rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
        have hNerve : nerveMap qF ≫ nerveMap fInc = nerveMap (sieveJoinFunctor S) := by
          change nerveMap (qF ⋙ fInc) = nerveMap (sieveJoinFunctor S)
          exact congrArg nerveMap hComp
        simp only [Category.assoc]
        rw [← Category.assoc (nerveMap qF) (nerveMap fInc), hNerve]
      rw [hFac]
      exact isLimitDiagram_initialPosetCone hBot q hqInl hqInr _

/-- The full subcategory of `Fun(Δ¹, C)` spanned by arrows `X ⟶ Y` whose target `Y` is final
in `C`. -/
@[expose] def finalTargetArrows (C : SSet.{u}) : ((ihom (Δ[1] : SSet.{u})).obj C).Subcomplex :=
  (fullSubcategory C (stronglyFinal C)).preimage (arrowEndpoint C 1)

/-- Target evaluation from `finalTargetArrows C` into the full subcategory of final vertices. -/
def finalTargetArrowsTarget (C : SSet.{u}) :
    (finalTargetArrows C : SSet.{u}) ⟶ (fullSubcategory C (stronglyFinal C) : SSet.{u}) :=
  (fullSubcategory C (stronglyFinal C)).fromPreimage (arrowEndpoint C 1)

/-- Source evaluation `finalTargetArrows C ⟶ C`. -/
@[expose] def finalTargetArrowsSource (C : SSet.{u}) :
    (finalTargetArrows C : SSet.{u}) ⟶ C :=
  (finalTargetArrows C).ι ≫ arrowEndpoint C 0

theorem isPullback_finalTargetArrows (C : SSet.{u}) :
    IsPullback (finalTargetArrows C).ι (finalTargetArrowsTarget C) (arrowEndpoint C 1)
      (fullSubcategory C (stronglyFinal C)).ι :=
  (SSet.Subcomplex.isPullback_fromPreimage _ _).flip

private theorem finalTargetArrows_eq_fullSubcategory (C : SSet.{u}) :
    finalTargetArrows C = fullSubcategory _ (fun x ↦
      stronglyFinal C ((mapHomotopyCategory (arrowEndpoint C 1)).obj x)) := by
  ext d x
  change (∀ v : ⦋0⦌ ⟶ d.unop,
      stronglyFinal C (HomotopyCategory.mk (C.map v.op ((arrowEndpoint C 1).app d x)))) ↔ _
  rw [mem_fullSubcategory_obj]
  exact forall_congr' (fun v ↦ by
    change stronglyFinal C (HomotopyCategory.mk (C.map v.op ((arrowEndpoint C 1).app d x))) ↔
      stronglyFinal C (HomotopyCategory.mk ((arrowEndpoint C 1).app (op ⦋0⦌)
        (((ihom (Δ[1] : SSet.{u})).obj C).map v.op x)))
    rw [← NatTrans.naturality_apply])

instance finalTargetArrows.quasicategory (C : SSet.{u}) [C.Quasicategory] :
    (finalTargetArrows C : SSet.{u}).Quasicategory := by
  rw [finalTargetArrows_eq_fullSubcategory]
  exact fullSubcategory_quasicategory _

private theorem sset_naturality_apply {X Y : SSet.{u}} (φ : X ⟶ Y)
    {d e : SimplexCategoryᵒᵖ} (f : d ⟶ e) (x : X.obj d) :
    φ.app e (X.map f x) = Y.map f (φ.app d x) :=
  ConcreteCategory.congr_hom (φ.naturality f) x

/-- **HTT Remark 7.1.6.10 (point sheaves as final-target arrows).** For every quasicategory `C`,
`spaceSheaves PUnit C` is isomorphic to `finalTargetArrows C`. -/
def pointSheavesIsoFinalTargetArrows (C : SSet.{max u v}) [C.Quasicategory] :
    (spaceSheaves.{u, v} PUnit.{u + 1} C : SSet.{max u v}) ≅ (finalTargetArrows C : SSet.{max u v}) := by
  let e := pointPresheavesIsoArrow.{u, v} C
  have hImg : ∀ x : (presheavesWith.{v, u} C (nerve (Opens PUnit.{u + 1}))) _⦋0⦌,
      IsSpaceSheaf (functorSimplicialSetVertexEquiv _ _ x) ↔
        stronglyFinal C (HomotopyCategory.mk ((arrowEndpoint C 1).app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) x))) := by
    intro x
    rw [isSpaceSheaf_punit_iff_isFinal_bot, stronglyFinal_iff_isFinal]
    have hTarget : (arrowEndpoint C 1).app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) x) =
        presheafEval (functorSimplicialSetVertexEquiv _ _ x) (⊥ : Opens PUnit.{u + 1}) := by
      let eHom : ((ihom ((SSet.uliftFunctor.{v, u}).obj (nerve (Opens PUnit.{u + 1})).op)).obj C) ⟶
          ((ihom (Δ[1] : SSet.{max u v})).obj C) := (pre (opensPUnitUliftOpIso.{u, v}).inv).app C
      let x' : ((ihom ((SSet.uliftFunctor.{v, u}).obj (nerve (Opens PUnit.{u + 1})).op)).obj C) _⦋0⦌ := x
      let F := functorSimplicialSetVertexEquiv _ _ x'
      have hApp : (arrowEndpoint C 1).app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) x) =
          SSet.yonedaEquiv ((SSet.yonedaEquiv.symm x' ≫ eHom) ≫ arrowEndpoint C 1) := by
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rfl
      rw [hApp]
      have hx : SSet.yonedaEquiv.symm x' = curry (fst _ (Δ[0] : SSet.{max u v}) ≫ F) := by
        apply uncurry_injective
        rw [uncurry_curry]
        have hF := functorSimplicialSetVertexEquiv_apply x'
        have hU : uncurry (SSet.yonedaEquiv.symm x') = fst _ (Δ[0] : SSet.{max u v}) ≫ F := by
          dsimp only [F]
          rw [hF]
          change uncurry (SSet.yonedaEquiv.symm x') =
            fst _ (Δ[0] : SSet.{max u v}) ≫
              CartesianMonoidalCategory.lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫
              uncurry (SSet.yonedaEquiv.symm x')
          rw [← Category.assoc]
          have hId : fst ((SSet.uliftFunctor.{v, u}).obj (nerve (Opens PUnit.{u + 1})).op)
              (Δ[0] : SSet.{max u v}) ≫
              CartesianMonoidalCategory.lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) =
              𝟙 _ := by
            apply CartesianMonoidalCategory.hom_ext
            · simp
            · exact stdSimplex.isTerminalObj₀.hom_ext _ _
          rw [hId, Category.id_comp]
        exact hU
      have hVert : SSet.yonedaEquiv.symm x' ≫ eHom =
          curry (fst (Δ[1] : SSet.{max u v}) (Δ[0] : SSet.{max u v}) ≫
            (opensPUnitUliftOpIso.{u, v}).inv ≫ F) := by
        apply uncurry_injective
        rw [uncurry_curry]
        dsimp only [eHom]
        rw [uncurry_natural_left, uncurry_pre, whisker_exchange_assoc, ← uncurry_eq, hx,
          uncurry_curry, ← Category.assoc, ← Category.assoc]
        congr 1
      rw [hVert, curry_arrowEndpoint]
      have hEnd : leftCylinderEndpoint 1 (Δ[0] : SSet.{max u v}) ≫
            fst (Δ[1] : SSet.{max u v}) (Δ[0] : SSet.{max u v}) =
          SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
        simp [leftCylinderEndpoint]
      rw [← Category.assoc, hEnd]
      have hBot : (opensPUnitUliftOpIso.{u, v}).inv.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
          (uliftNerveOpensOpIso.{u, v} PUnit.{u + 1}).hom.app (op ⦋0⦌)
            (liftedOpensVertex.{u, v} (⊥ : Opens PUnit.{u + 1})) := by
        dsimp only [opensPUnitUliftOpIso, Iso.trans_inv, Iso.symm_inv, opensPUnitOpNerveIso]
        change (uliftNerveOpensOpIso.{u, v} PUnit.{u + 1}).hom.app (op ⦋0⦌) _ = _
        congr 1
      change SSet.yonedaEquiv (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫
        (opensPUnitUliftOpIso.{u, v}).inv ≫ F) = presheafEval F (⊥ : Opens PUnit.{u + 1})
      rw [← Category.assoc, SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_const, hBot]
      rfl
    rw [hTarget]
    rfl
  have hSub1 : (spaceSheaves.{u, v} PUnit.{u + 1} C).image e.hom ≤ finalTargetArrows C := by
    rw [finalTargetArrows_eq_fullSubcategory]
    refine (Subcomplex.image_le_iff _ _ _).2 fun d x hx ↦ ?_
    rw [Subcomplex.preimage_obj, Set.mem_preimage, mem_fullSubcategory_obj]
    intro v
    have h0 : IsSpaceSheaf (functorSimplicialSetVertexEquiv _ _
        ((presheavesWith.{v, u} C (nerve (Opens PUnit.{u + 1}))).map v.op x)) :=
      (mem_fullSubcategory_obj _ _).1 hx v
    have hv := (hImg _).1 h0
    have hNat : e.hom.app (op ⦋0⦌) ((presheavesWith.{v, u} C (nerve (Opens PUnit.{u + 1}))).map v.op x) =
        ((ihom (Δ[1] : SSet.{max u v})).obj C).map v.op (e.hom.app d x) :=
      sset_naturality_apply e.hom v.op x
    rw [hNat] at hv
    exact hv
  have hSub2 : (finalTargetArrows C).image e.inv ≤ spaceSheaves.{u, v} PUnit.{u + 1} C := by
    refine (Subcomplex.image_le_iff _ _ _).2 fun d y hy ↦ ?_
    rw [Subcomplex.preimage_obj, Set.mem_preimage]
    change e.inv.app d y ∈ (fullSubcategory _ _).obj d
    rw [mem_fullSubcategory_obj]
    intro v
    rw [finalTargetArrows_eq_fullSubcategory, mem_fullSubcategory_obj] at hy
    have h0 : stronglyFinal C (HomotopyCategory.mk ((arrowEndpoint C 1).app (op ⦋0⦌)
        (((ihom (Δ[1] : SSet.{max u v})).obj C).map v.op y))) := hy v
    have hv0 : e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌)
        (((ihom (Δ[1] : SSet.{max u v})).obj C).map v.op y)) =
        (((ihom (Δ[1] : SSet.{max u v})).obj C).map v.op y) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (op ⦋0⦌)) _
    have hv := (hImg (e.inv.app (op ⦋0⦌)
      (((ihom (Δ[1] : SSet.{max u v})).obj C).map v.op y))).2 (by rw [hv0]; exact h0)
    have hNat : e.inv.app (op ⦋0⦌) (((ihom (Δ[1] : SSet.{max u v})).obj C).map v.op y) =
        (presheavesWith.{v, u} C (nerve (Opens PUnit.{u + 1}))).map v.op (e.inv.app d y) :=
      sset_naturality_apply e.inv v.op y
    rw [hNat] at hv
    exact hv
  refine
    { hom := Subcomplex.lift ((spaceSheaves.{u, v} PUnit.{u + 1} C).ι ≫ e.hom) (by
        rw [← Subcomplex.image_eq_range]
        exact hSub1)
      inv := Subcomplex.lift ((finalTargetArrows C).ι ≫ e.inv) (by
        rw [← Subcomplex.image_eq_range]
        exact hSub2)
      hom_inv_id := by
        apply (cancel_mono (spaceSheaves.{u, v} PUnit.{u + 1} C).ι).1
        rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι,
          Category.assoc, e.hom_inv_id, Category.comp_id, Category.id_comp]
      inv_hom_id := by
        apply (cancel_mono (finalTargetArrows C).ι).1
        rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι,
          Category.assoc, e.inv_hom_id, Category.comp_id, Category.id_comp] }

/-- The strict fiber of `Fun(Δ¹, C) ⟶ C` (target evaluation) over a chosen vertex `t : C _⦋0⦌`. -/
abbrev fixedTargetArrows (C : SSet.{u}) (t : C _⦋0⦌) : SSet.{u} :=
  pullback (arrowEndpoint C 1) (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)

/-- Inclusion of `fixedTargetArrows C t` into `Fun(Δ¹, C)`. -/
abbrev fixedTargetArrowsInclusion (C : SSet.{u}) (t : C _⦋0⦌) :
    fixedTargetArrows C t ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
  pullback.fst (arrowEndpoint C 1) (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)

/-- Source evaluation `fixedTargetArrows C t ⟶ C`. -/
@[expose] def fixedTargetArrowsSource (C : SSet.{u}) (t : C _⦋0⦌) :
    fixedTargetArrows C t ⟶ C :=
  fixedTargetArrowsInclusion C t ≫ arrowEndpoint C 0

/-- Inclusion of `fixedTargetArrows C t` into `finalTargetArrows C` when `t` is final in `C`. -/
def fixedTargetArrowsToFinalTarget {C : SSet.{u}} {t : C _⦋0⦌} (ht : IsFinal C t) :
    fixedTargetArrows C t ⟶ (finalTargetArrows C : SSet.{u}) :=
  (isPullback_finalTargetArrows C).lift (fixedTargetArrowsInclusion C t)
    (pullback.snd (arrowEndpoint C 1) (SSet.const t) ≫
      SSet.const ⟨t, (mem_fullSubcategory_obj_zero _ _).2 ((stronglyFinal_iff_isFinal _).2 ht)⟩)
    (by
      change pullback.fst (arrowEndpoint C 1) (SSet.const t) ≫ arrowEndpoint C 1 =
        (pullback.snd _ _ ≫ SSet.const _) ≫ (fullSubcategory C (stronglyFinal C)).ι
      rw [Category.assoc, SSet.const_comp]
      exact pullback.condition)

@[reassoc (attr := simp)]
theorem fixedTargetArrowsToFinalTarget_ι {C : SSet.{u}} {t : C _⦋0⦌} (ht : IsFinal C t) :
    fixedTargetArrowsToFinalTarget ht ≫ (finalTargetArrows C).ι = fixedTargetArrowsInclusion C t :=
  (isPullback_finalTargetArrows C).lift_fst _ _ _

/-- **HTT Remark 7.1.6.10 (equivalence with fixed-target fiber).** For any final object `t` of a
quasicategory `C`, the inclusion `fixedTargetArrows C t ⟶ finalTargetArrows C` is a categorical
equivalence. -/
theorem isCategoricalEquivalence_fixedTargetArrowsToFinalTarget {C : SSet.{u}} [C.Quasicategory]
    {t : C _⦋0⦌} (ht : IsFinal C t) :
    SimplicialMap.IsCategoricalEquivalence (fixedTargetArrowsToFinalTarget ht) := by
  let F : SSet.{u} := fullSubcategory C (stronglyFinal C)
  let pt : (Δ[0] : SSet.{u}) ⟶ F :=
    SSet.const ⟨t, (mem_fullSubcategory_obj_zero _ _).2 ((stronglyFinal_iff_isFinal _).2 ht)⟩
  have hPtCat : SimplicialMap.IsCategoricalEquivalence pt := by
    have hKan := (fullSubcategory_stronglyFinal_contractibleKan
      ⟨HomotopyCategory.mk t, (stronglyFinal_iff_isFinal _).2 ht⟩).2
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hKan
    have hF : categoricalEquivalences (terminal.from F) :=
      categoricalEquivalence_of_rlp_monomorphisms hKan
    apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
    apply categoricalEquivalences.of_postcomp pt (terminal.from F) hF
    rw [show pt ≫ terminal.from F = terminal.from Δ[0] from terminal.hom_ext _ _]
    let e := stdSimplex.isTerminalObj₀.{u}.uniqueUpToIso (terminalIsTerminal (C := SSet.{u}))
    rw [show terminal.from (Δ[0] : SSet.{u}) = e.hom from terminal.hom_ext _ _]
    exact categoricalEquivalences.of_isIso e.hom
  have hBif : IsBifibration (lift (arrowEndpoint C 1) (arrowEndpoint C 0)) :=
    isBifibration_arrowEndpoint C
  let pTarget := lift (finalTargetArrowsTarget C) (finalTargetArrowsSource C)
  have hPBBase : IsPullback (finalTargetArrows C).ι pTarget
      (lift (arrowEndpoint C 1) (arrowEndpoint C 0))
      ((fullSubcategory C (stronglyFinal C)).ι ⊗ₘ 𝟙 C) := by
    apply IsPullback.mk' (by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [pTarget, Category.assoc, tensorHom_fst, lift_fst_assoc, lift_fst]
        exact (isPullback_finalTargetArrows C).w.symm
      · simp only [pTarget, Category.assoc, tensorHom_snd, Category.comp_id, lift_snd,
          finalTargetArrowsSource])
    · intro U a b h₁ _
      exact (cancel_mono (finalTargetArrows C).ι).1 h₁
    · intro U a b h
      have h1 := congrArg (· ≫ fst C C) h
      simp only [Category.assoc, lift_fst, tensorHom_fst] at h1
      refine ⟨(isPullback_finalTargetArrows C).lift a (b ≫ fst F C) h1,
        (isPullback_finalTargetArrows C).lift_fst _ _ _, ?_⟩
      apply CartesianMonoidalCategory.hom_ext
      · simp only [pTarget, Category.assoc, lift_fst]
        exact (isPullback_finalTargetArrows C).lift_snd _ _ _
      · simp only [pTarget, Category.assoc, lift_snd, finalTargetArrowsSource]
        rw [(isPullback_finalTargetArrows C).lift_fst_assoc]
        have h2 := congrArg (· ≫ snd C C) h
        simpa only [Category.assoc, lift_snd, tensorHom_snd, Category.comp_id] using h2
  have hBifFinal : IsBifibration pTarget := hBif.of_isPullback hPBBase
  have : F.Quasicategory := fullSubcategory_quasicategory _
  have hPB : IsPullback (fixedTargetArrowsToFinalTarget ht)
      (lift (pullback.snd (arrowEndpoint C 1) (SSet.const t)) (fixedTargetArrowsSource C t))
      pTarget (pt ⊗ₘ 𝟙 C) := by
    apply IsPullback.mk' (by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [pTarget, Category.assoc, lift_fst, tensorHom_fst]
        exact (isPullback_finalTargetArrows C).lift_snd _ _ _
      · simp only [pTarget, Category.assoc, lift_snd, tensorHom_snd, Category.comp_id,
          finalTargetArrowsSource, fixedTargetArrowsSource, fixedTargetArrowsToFinalTarget_ι_assoc])
    · intro U a b h₁ _
      have : Mono (fixedTargetArrowsToFinalTarget ht) := by
        have : Mono (fixedTargetArrowsToFinalTarget ht ≫ (finalTargetArrows C).ι) := by
          rw [fixedTargetArrowsToFinalTarget_ι]
          have : Mono (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C) := by
            rw [NatTrans.mono_iff_mono_app]
            intro d
            rw [mono_iff_injective]
            intro x y _
            exact stdSimplex.objEquiv.injective (by
              ext i
              exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm))
          exact pullback.fst_of_mono
        exact mono_of_mono (fixedTargetArrowsToFinalTarget ht) (finalTargetArrows C).ι
      exact (cancel_mono (fixedTargetArrowsToFinalTarget ht)).1 h₁
    · intro U a b h
      have h1 := congrArg (· ≫ fst F C) h
      simp only [pTarget, Category.assoc, lift_fst, tensorHom_fst] at h1
      have hCond : (a ≫ (finalTargetArrows C).ι) ≫ arrowEndpoint C 1 =
          (b ≫ fst (Δ[0] : SSet.{u}) C) ≫ SSet.const t := by
        rw [Category.assoc, (isPullback_finalTargetArrows C).w, ← Category.assoc, h1,
          ← Category.assoc, Category.assoc (b ≫ fst _ _)]
        congr 1
      let k := pullback.lift (a ≫ (finalTargetArrows C).ι) (b ≫ fst _ C) hCond
      refine ⟨k, ?_, ?_⟩
      · apply (cancel_mono (finalTargetArrows C).ι).1
        rw [Category.assoc, fixedTargetArrowsToFinalTarget_ι]
        exact pullback.lift_fst _ _ _
      · apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, lift_fst]
          exact pullback.lift_snd _ _ _
        · simp only [Category.assoc, lift_snd, fixedTargetArrowsSource]
          rw [pullback.lift_fst_assoc]
          have h2 := congrArg (· ≫ snd F C) h
          dsimp only [pTarget] at h2
          rw [Category.assoc, lift_snd, Category.assoc, tensorHom_snd, Category.comp_id] at h2
          exact h2
  have hMain := hBifFinal.isCategoricalEquivalence_pullback_fst_of_isIso_snd hPtCat (𝟙 C)
  rw [← hPB.isoPullback_hom_fst]
  exact (SimplicialMap.IsCategoricalEquivalence.of_isIso hPB.isoPullback.hom).comp hMain

/-! ### Strict isomorphism `fixedTargetArrows spaces onePointSpace ≅ spaces` (HTT Remark 7.1.6.10) -/

private def onePointKanTerminal : IsTerminal onePointSpace.{u}.obj :=
  Functor.isTerminalConst _ ((Types.isTerminalEquivUnique PUnit.{u + 1}).symm inferInstance)

private def sHomOnePointTerminal (X : KanCat.{u}) : IsTerminal (X ⟶[SSet.{u}] onePointSpace.{u}) :=
  onePointKanTerminal.isTerminalObj (ihom X.obj)

private theorem thickeningPathLe {n : ℕ}
    {x y : SimplicialThickening (ULift.{u} (Fin (n + 1)))} (p : x ⟶ y) :
    x.as.down ≤ y.as.down := by
  have h : x.as ≤ y.as := SimplicialThickening.Path.le (show SimplicialThickening.Path x.as y.as from p)
  exact h

private theorem eId_eqToHom {a b : KanCat.{u}} (h : a = b) :
    eId SSet.{u} a ≫ eqToHom (congrArg₂ (fun x y : KanCat.{u} ↦ x ⟶[SSet.{u}] y) h h) =
      eId SSet.{u} b := by
  subst h
  rw [eqToHom_refl, Category.comp_id]

private theorem eComp_eqToHom {a b c a' b' c' : KanCat.{u}}
    (ha : a = a') (hb : b = b') (hc : c = c') :
    eComp SSet.{u} a b c ≫ eqToHom (congrArg₂ (fun x y : KanCat.{u} ↦ x ⟶[SSet.{u}] y) ha hc) =
      (eqToHom (congrArg₂ (fun x y : KanCat.{u} ↦ x ⟶[SSet.{u}] y) ha hb) ⊗ₘ
        eqToHom (congrArg₂ (fun x y : KanCat.{u} ↦ x ⟶[SSet.{u}] y) hb hc)) ≫
        eComp SSet.{u} a' b' c' := by
  subst ha hb hc
  rw [eqToHom_refl, eqToHom_refl, eqToHom_refl, Category.comp_id, id_tensorHom_id, Category.id_comp]

private def spacesConeObj {n : SimplexCategoryᵒᵖ} (G : spaces.{u}.obj n)
    (k : SimplexCategoryᵒᵖ) (p : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[n.unop.len]).obj k) :
    spaces.{u}.obj k :=
  let G' : EnrichedFunctor SSet.{u}
      (SimplicialThickening (ULift.{u} (Fin (n.unop.len + 1)))) KanCat.{u} := G
  let β : k.unop ⟶ ⦋1⦌ := stdSimplex.objEquiv p.1
  let α : k.unop ⟶ n.unop := stdSimplex.objEquiv p.2
  let Fα := SimplicialThickening.functor α.toOrderHom.uliftMap
  { obj := fun x ↦
      if β.toOrderHom x.as.down = 0 then G'.obj (Fα.obj x) else onePointSpace.{u}
    map := fun x y ↦
      if hy : β.toOrderHom y.as.down = 0 then
        if hx : β.toOrderHom x.as.down = 0 then
          (Fα.map x y ≫ G'.map (Fα.obj x) (Fα.obj y)) ≫
            eqToHom (congrArg₂ (fun a b : KanCat.{u} ↦ a ⟶[SSet.{u}] b)
              (ite_eq_left hx).symm (ite_eq_left hy).symm)
        else
          { app := fun m ↦ ↾fun c ↦
              False.elim (hx (le_antisymm
                (le_trans (β.toOrderHom.monotone (thickeningPathLe (c.obj 0)))
                  (le_of_eq hy)) (Fin.zero_le _)))
            naturality := fun _ _ _ ↦ by
              apply ConcreteCategory.hom_ext; intro c
              exact False.elim (hx (le_antisymm
                (le_trans (β.toOrderHom.monotone (thickeningPathLe (c.obj 0)))
                  (le_of_eq hy)) (Fin.zero_le _))) }
      else
        (sHomOnePointTerminal
          (if β.toOrderHom x.as.down = 0 then G'.obj (Fα.obj x)
            else onePointSpace.{u})).from _ ≫ eqToHom (by simp only [hy, ite_false])
    map_id := fun x ↦ by
      dsimp only
      by_cases hx : β.toOrderHom x.as.down = 0
      · simp only [dite_eq_left, hx]
        have h1 : eId SSet.{u} x ≫ Fα.map x x = eId SSet.{u} (Fα.obj x) := Fα.map_id x
        rw [← Category.assoc, ← Category.assoc, h1, G'.map_id]
        exact eId_eqToHom (ite_eq_left hx).symm
      · simp only [hx]
        apply ((sHomOnePointTerminal onePointSpace.{u}).ofIso
          (eqToIso (by simp only [hx, ite_false]))).hom_ext
    map_comp := fun x y z ↦ by
      dsimp only
      by_cases hz : β.toOrderHom z.as.down = 0
      · by_cases hy : β.toOrderHom y.as.down = 0
        · by_cases hx : β.toOrderHom x.as.down = 0
          · simp only [dite_eq_left, hz, hy, hx]
            have hF : eComp SSet.{u} x y z ≫ Fα.map x z =
                (Fα.map x y ⊗ₘ Fα.map y z) ≫ eComp SSet.{u} (Fα.obj x) (Fα.obj y) (Fα.obj z) :=
              Fα.map_comp x y z
            rw [← Category.assoc, ← Category.assoc, hF, Category.assoc, Category.assoc,
              ← Category.assoc (eComp _ _ _ _), G'.map_comp, Category.assoc,
              eComp_eqToHom (ite_eq_left hx).symm (ite_eq_left hy).symm (ite_eq_left hz).symm,
              ← Category.assoc, ← Category.assoc, ← tensorHom_comp_tensorHom,
              ← tensorHom_comp_tensorHom]
          · simp only [dite_eq_left, hz, hy, hx]
            apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro s
            exact False.elim (hx (le_antisymm
              (le_trans (β.toOrderHom.monotone (thickeningPathLe (s.1.obj 0)))
                (le_of_eq hy)) (Fin.zero_le _)))
        · simp only [dite_eq_left, hz, hy]
          apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro s
          exact False.elim (hy (le_antisymm
            (le_trans (β.toOrderHom.monotone (thickeningPathLe (s.2.obj 0)))
              (le_of_eq hz)) (Fin.zero_le _)))
      · simp only [hz]
        apply ((sHomOnePointTerminal
          (if β.toOrderHom x.as.down = 0 then G'.obj (Fα.obj x) else onePointSpace.{u})).ofIso
          (eqToIso (by simp only [hz, ite_false]))).hom_ext }

private theorem spacesConeObj_map_zero {n : SimplexCategoryᵒᵖ} (G : spaces.{u}.obj n)
    (k : SimplexCategoryᵒᵖ) (p : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[n.unop.len]).obj k)
    (x y : SimplicialThickening (ULift.{u} (Fin (k.unop.len + 1))))
    (hx : (stdSimplex.objEquiv p.1).toOrderHom x.as.down = 0)
    (hy : (stdSimplex.objEquiv p.1).toOrderHom y.as.down = 0) :
    (spacesConeObj G k p : EnrichedFunctor SSet.{u} _ KanCat.{u}).map x y =
      ((SimplicialThickening.functor (stdSimplex.objEquiv p.2).toOrderHom.uliftMap).map x y ≫
        (G : EnrichedFunctor SSet.{u} _ KanCat.{u}).map
          ((SimplicialThickening.functor (stdSimplex.objEquiv p.2).toOrderHom.uliftMap).obj x)
          ((SimplicialThickening.functor (stdSimplex.objEquiv p.2).toOrderHom.uliftMap).obj y)) ≫
        eqToHom (congrArg₂ (fun a b : KanCat.{u} ↦ a ⟶[SSet.{u}] b)
          (ite_eq_left hx).symm (ite_eq_left hy).symm) := by
  dsimp only [spacesConeObj]
  simp only [hy, hx, ↓reduceDIte]

private theorem enrichedFunctor_map_eq {C : Type u} {D : Type v}
    [EnrichedCategory SSet.{u} C] [EnrichedCategory SSet.{u} D]
    {F G : EnrichedFunctor SSet.{u} C D} (h : F = G) (x y : C) :
    F.map x y = G.map x y ≫ eqToHom (by rw [h]) := by
  subst h
  rw [eqToHom_refl, Category.comp_id]

private theorem thickeningFunctorMap_comp {I J K : Type u} [LinearOrder I] [LinearOrder J]
    [LinearOrder K] (f : I →o J) (g : J →o K) (x y : SimplicialThickening I) :
    (SimplicialThickening.functor (g.comp f)).map x y =
      (SimplicialThickening.functor f).map x y ≫
        (SimplicialThickening.functor g).map ((SimplicialThickening.functor f).obj x)
          ((SimplicialThickening.functor f).obj y) := by
  have h := enrichedFunctor_map_eq (SimplicialThickening.functor_comp f g) x y
  change (SimplicialThickening.functor (g.comp f)).map x y =
    ((SimplicialThickening.functor f).map x y ≫
      (SimplicialThickening.functor g).map ((SimplicialThickening.functor f).obj x)
        ((SimplicialThickening.functor f).obj y)) ≫ eqToHom rfl at h
  simpa only [eqToHom_refl, Category.comp_id] using h

private def spacesConeToOnePoint {n : SimplexCategoryᵒᵖ} (G : spaces.{u}.obj n) :
    (Δ[1] : SSet.{u + 1}) ⊗ Δ[n.unop.len] ⟶ spaces.{u} where
  app k := ↾spacesConeObj G k
  naturality k l f := by
    apply ConcreteCategory.hom_ext; intro p
    let G' : EnrichedFunctor SSet.{u}
        (SimplicialThickening (ULift.{u} (Fin (n.unop.len + 1)))) KanCat.{u} := G
    let β : k.unop ⟶ ⦋1⦌ := stdSimplex.objEquiv p.1
    let α : k.unop ⟶ n.unop := stdSimplex.objEquiv p.2
    let Ff := SimplicialThickening.functor f.unop.toOrderHom.uliftMap
    let Fα := SimplicialThickening.functor α.toOrderHom.uliftMap
    let Ffα := SimplicialThickening.functor (f.unop ≫ α).toOrderHom.uliftMap
    change (spacesConeObj G l (((Δ[1] : SSet.{u + 1}) ⊗ Δ[n.unop.len]).map f p) :
        EnrichedFunctor SSet.{u} _ KanCat.{u}) =
      Ff.comp SSet.{u} (spacesConeObj G k p)
    refine EnrichedFunctor.ext SSet.{u} (fun x ↦ rfl) fun x y ↦ ?_
    change _ ≫ eqToHom rfl = _
    rw [eqToHom_refl, Category.comp_id]
    by_cases hy : β.toOrderHom (f.unop.toOrderHom x.as.down) = 0 ∧
        β.toOrderHom (f.unop.toOrderHom y.as.down) = 0
    · have hMapC : Ffα.map x y = Ff.map x y ≫ Fα.map (Ff.obj x) (Ff.obj y) :=
        thickeningFunctorMap_comp f.unop.toOrderHom.uliftMap α.toOrderHom.uliftMap x y
      change (if h2 : β.toOrderHom (f.unop.toOrderHom y.as.down) = 0 then
          if h1 : β.toOrderHom (f.unop.toOrderHom x.as.down) = 0 then
            (Ffα.map x y ≫ G'.map (Ffα.obj x) (Ffα.obj y)) ≫
              eqToHom (congrArg₂ (fun a b : KanCat.{u} ↦ a ⟶[SSet.{u}] b)
                (ite_eq_left h1).symm (ite_eq_left h2).symm)
          else _ else _) =
        Ff.map x y ≫ (if h2 : β.toOrderHom (f.unop.toOrderHom y.as.down) = 0 then
          if h1 : β.toOrderHom (f.unop.toOrderHom x.as.down) = 0 then
            (Fα.map (Ff.obj x) (Ff.obj y) ≫ G'.map (Fα.obj (Ff.obj x)) (Fα.obj (Ff.obj y))) ≫
              eqToHom (congrArg₂ (fun a b : KanCat.{u} ↦ a ⟶[SSet.{u}] b)
                (ite_eq_left h1).symm (ite_eq_left h2).symm)
          else _ else _)
      simp only [hy.2, hy.1, ↓reduceDIte, hMapC]
      change ((Ff.map x y ≫ Fα.map (Ff.obj x) (Ff.obj y)) ≫
          G'.map (Fα.obj (Ff.obj x)) (Fα.obj (Ff.obj y))) ≫ eqToHom _ =
        Ff.map x y ≫ (Fα.map (Ff.obj x) (Ff.obj y) ≫
          G'.map (Fα.obj (Ff.obj x)) (Fα.obj (Ff.obj y))) ≫ eqToHom _
      simp only [Category.assoc]
    · by_cases hy' : β.toOrderHom (f.unop.toOrderHom y.as.down) = 0
      · have hx' : β.toOrderHom (f.unop.toOrderHom x.as.down) ≠ 0 := fun h ↦ hy ⟨h, hy'⟩
        apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro c
        exact False.elim (hx' (le_antisymm
          (le_trans (β.toOrderHom.monotone (f.unop.toOrderHom.monotone
            (thickeningPathLe (c.obj 0)))) (le_of_eq hy')) (Fin.zero_le _)))
      · apply ((sHomOnePointTerminal
          (if β.toOrderHom (f.unop.toOrderHom x.as.down) = 0 then G'.obj (Ffα.obj x)
          else onePointSpace.{u})).ofIso (eqToIso (by
            have hEqY : onePointSpace.{u} =
                (if β.toOrderHom (f.unop.toOrderHom y.as.down) = 0 then G'.obj (Ffα.obj y)
                  else onePointSpace.{u}) := (ite_eq_right hy').symm
            exact congrArg (fun z : KanCat.{u} ↦
              (if β.toOrderHom (f.unop.toOrderHom x.as.down) = 0 then G'.obj (Ffα.obj x)
                else onePointSpace.{u}) ⟶[SSet.{u}] z) hEqY))).hom_ext

private def spacesToArrow :
    spaces.{u} ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u} where
  app n := ↾fun G ↦ SSet.yonedaEquiv (curry (spacesConeToOnePoint G))
  naturality m n f := by
    rcases m with ⟨⟨m⟩⟩
    rcases n with ⟨⟨n⟩⟩
    rcases f with ⟨f⟩
    apply ConcreteCategory.hom_ext; intro G
    apply SSet.yonedaEquiv.symm.injective
    let cG : (Δ[m] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u} :=
      curry (spacesConeToOnePoint G)
    have hNat := SSet.yonedaEquiv_naturality f cG
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry (spacesConeToOnePoint (spaces.{u}.map f.op G)))) =
      SSet.yonedaEquiv.symm (((ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}).map f.op
        (SSet.yonedaEquiv cG))
    rw [hNat, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    apply uncurry_injective
    rw [uncurry_curry, uncurry_natural_left, uncurry_curry]
    apply SSet.hom_ext; intro k; apply ConcreteCategory.hom_ext; intro p
    let mf : (Δ[n] : SSet.{u + 1}) ⟶ Δ[m] := stdSimplex.map f
    change (spacesConeObj (spaces.{u}.map f.op G) k p : EnrichedFunctor SSet.{u} _ KanCat.{u}) =
      (spacesConeObj G k (((Δ[1] : SSet.{u + 1}) ◁ mf).app k p) :
        EnrichedFunctor SSet.{u} _ KanCat.{u})
    refine EnrichedFunctor.ext SSet.{u} (fun x ↦ rfl) fun x y ↦ ?_
    change _ ≫ eqToHom rfl = _
    rw [eqToHom_refl, Category.comp_id]
    let G' : EnrichedFunctor SSet.{u}
        (SimplicialThickening (ULift.{u} (Fin (m + 1)))) KanCat.{u} := G
    let β : k.unop ⟶ ⦋1⦌ := stdSimplex.objEquiv p.1
    let α : k.unop ⟶ ⦋n⦌ := stdSimplex.objEquiv p.2
    let Fα := SimplicialThickening.functor α.toOrderHom.uliftMap
    let Ff := SimplicialThickening.functor f.toOrderHom.uliftMap
    let Fαf := SimplicialThickening.functor (α ≫ f).toOrderHom.uliftMap
    by_cases hy : β.toOrderHom y.as.down = 0
    · by_cases hx : β.toOrderHom x.as.down = 0
      · have hMapC : Fαf.map x y = Fα.map x y ≫ Ff.map (Fα.obj x) (Fα.obj y) :=
          thickeningFunctorMap_comp α.toOrderHom.uliftMap f.toOrderHom.uliftMap x y
        change (if h2 : β.toOrderHom y.as.down = 0 then
            if h1 : β.toOrderHom x.as.down = 0 then
              (Fα.map x y ≫ (Ff.map (Fα.obj x) (Fα.obj y) ≫ G'.map (Fαf.obj x) (Fαf.obj y))) ≫
                eqToHom (congrArg₂ (fun a b : KanCat.{u} ↦ a ⟶[SSet.{u}] b)
                  (ite_eq_left h1).symm (ite_eq_left h2).symm)
            else _ else _) =
          (if h2 : β.toOrderHom y.as.down = 0 then
            if h1 : β.toOrderHom x.as.down = 0 then
              (Fαf.map x y ≫ G'.map (Fαf.obj x) (Fαf.obj y)) ≫
                eqToHom (congrArg₂ (fun a b : KanCat.{u} ↦ a ⟶[SSet.{u}] b)
                  (ite_eq_left h1).symm (ite_eq_left h2).symm)
            else _ else _)
        simp only [hy, hx, ↓reduceDIte, hMapC]
        change (Fα.map x y ≫ (Ff.map (Fα.obj x) (Fα.obj y) ≫
            G'.map (Ff.obj (Fα.obj x)) (Ff.obj (Fα.obj y)))) ≫ eqToHom _ =
          ((Fα.map x y ≫ Ff.map (Fα.obj x) (Fα.obj y)) ≫
            G'.map (Ff.obj (Fα.obj x)) (Ff.obj (Fα.obj y))) ≫ eqToHom _
        simp only [Category.assoc]
      · apply SSet.hom_ext; intro r; apply ConcreteCategory.hom_ext; intro c
        exact False.elim (hx (le_antisymm
          (le_trans (β.toOrderHom.monotone (thickeningPathLe (c.obj 0)))
            (le_of_eq hy)) (Fin.zero_le _)))
    · apply ((sHomOnePointTerminal
        (if β.toOrderHom x.as.down = 0 then G'.obj (Fαf.obj x)
        else onePointSpace.{u})).ofIso (eqToIso (by
          have hEqY : onePointSpace.{u} =
              (if β.toOrderHom y.as.down = 0 then G'.obj (Fαf.obj y)
                else onePointSpace.{u}) := (ite_eq_right hy).symm
          exact congrArg (fun z : KanCat.{u} ↦
            (if β.toOrderHom x.as.down = 0 then G'.obj (Fαf.obj x)
              else onePointSpace.{u}) ⟶[SSet.{u}] z) hEqY))).hom_ext

private theorem spacesToArrow_target :
    spacesToArrow.{u} ≫ arrowEndpoint spaces.{u} 1 =
      SSet.stdSimplex.isTerminalObj₀.from spaces.{u} ≫ SSet.const (spaces.ofKan onePointSpace.{u}) := by
  apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro G
  have h1 := curry_arrowEndpoint (1 : Fin 2) (spacesConeToOnePoint G)
  have h2 := congrArg SSet.yonedaEquiv h1
  rw [SSet.yonedaEquiv_comp] at h2
  change (arrowEndpoint spaces.{u} 1).app n (SSet.yonedaEquiv (curry (spacesConeToOnePoint G))) = _
  rw [h2]
  change (SSet.yonedaEquiv (leftCylinderEndpoint 1 Δ[n.unop.len] ≫ spacesConeToOnePoint G) :
      EnrichedFunctor SSet.{u} _ KanCat.{u}) =
    ((SSet.stdSimplex.isTerminalObj₀.from spaces.{u} ≫
      SSet.const (spaces.ofKan onePointSpace.{u})).app n G :
      EnrichedFunctor SSet.{u} _ KanCat.{u})
  refine EnrichedFunctor.ext SSet.{u} (fun x ↦ rfl) fun x y ↦ ?_
  change _ ≫ eqToHom rfl = _
  rw [eqToHom_refl, Category.comp_id]
  apply (sHomOnePointTerminal _).hom_ext

/-- **HTT Remark 7.1.6.10 (strict isomorphism with `spaces`).** The full subcategory of
`Fun(Δ¹, spaces)` spanned by morphisms with target `onePointSpace` is isomorphic to `spaces`. -/
def fixedTargetArrowsSpacesIso :
    fixedTargetArrows spaces.{u} (spaces.ofKan onePointSpace.{u}) ≅ spaces.{u} where
  hom := fixedTargetArrowsSource spaces.{u} (spaces.ofKan onePointSpace.{u})
  inv := pullback.lift spacesToArrow.{u} (SSet.stdSimplex.isTerminalObj₀.from spaces.{u})
    spacesToArrow_target.{u}
  hom_inv_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro s
      have hTarget : (fixedTargetArrowsInclusion spaces.{u} (spaces.ofKan onePointSpace.{u}) ≫
          arrowEndpoint spaces.{u} 1).app n s =
          (SSet.const (spaces.ofKan onePointSpace.{u}) :
            fixedTargetArrows spaces.{u} (spaces.ofKan onePointSpace.{u}) ⟶ spaces.{u}).app n s := by
        have := pullback.condition (f := arrowEndpoint spaces.{u} 1)
          (g := (SSet.const (spaces.ofKan onePointSpace.{u}) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}))
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (this.trans (SSet.comp_const _ _)) n) s
      let fMap : (Δ[n.unop.len] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u} :=
        SSet.yonedaEquiv.symm ((fixedTargetArrowsInclusion spaces.{u} (spaces.ofKan onePointSpace.{u})).app n s)
      let F : (Δ[1] : SSet.{u + 1}) ⊗ Δ[n.unop.len] ⟶ spaces.{u} := uncurry fMap
      let G : spaces.{u}.obj n :=
        (fixedTargetArrowsSource spaces.{u} (spaces.ofKan onePointSpace.{u})).app n s
      let G' : EnrichedFunctor SSet.{u}
          (SimplicialThickening (ULift.{u} (Fin (n.unop.len + 1)))) KanCat.{u} := G
      have hF0 : leftCylinderEndpoint 0 Δ[n.unop.len] ≫ F = SSet.yonedaEquiv.symm G := by
        dsimp only [F, G, fMap, fixedTargetArrowsSource]
        rw [← curry_arrowEndpoint (0 : Fin 2) (uncurry fMap), curry_uncurry]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        rfl
      have hF1 : leftCylinderEndpoint 1 Δ[n.unop.len] ≫ F = SSet.const (spaces.ofKan onePointSpace.{u}) := by
        dsimp only [F, fMap]
        rw [← curry_arrowEndpoint (1 : Fin 2) (uncurry fMap), curry_uncurry]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        exact hTarget
      change SSet.yonedaEquiv (curry (spacesConeToOnePoint G)) =
        (fixedTargetArrowsInclusion spaces.{u} (spaces.ofKan onePointSpace.{u})).app n s
      rw [← Equiv.apply_symm_apply SSet.yonedaEquiv
        ((fixedTargetArrowsInclusion spaces.{u} (spaces.ofKan onePointSpace.{u})).app n s)]
      change SSet.yonedaEquiv (curry (spacesConeToOnePoint G)) = SSet.yonedaEquiv fMap
      congr 1
      apply uncurry_injective
      rw [uncurry_curry]
      change spacesConeToOnePoint G = F
      apply SSet.hom_ext; intro k; apply ConcreteCategory.hom_ext; intro p
      let β : k.unop ⟶ ⦋1⦌ := stdSimplex.objEquiv p.1
      let α : k.unop ⟶ n.unop := stdSimplex.objEquiv p.2
      have hObj : ∀ x : SimplicialThickening (ULift.{u} (Fin (k.unop.len + 1))),
          ((spacesConeToOnePoint G).app k p).obj x = (F.app k p).obj x := by
        intro x
        let vx : (⦋0⦌ : SimplexCategory) ⟶ k.unop := SimplexCategory.const ⦋0⦌ k.unop x.as.down
        have hNat := sset_naturality_apply F vx.op p
        have hEvalObj : (F.app k p).obj x =
            (F.app (op ⦋0⦌) (((Δ[1] : SSet.{u + 1}) ⊗ Δ[n.unop.len]).map vx.op p)).obj ⟨ULift.up 0⟩ := by
          have := congrArg (fun E : EnrichedFunctor SSet.{u} _ _ ↦ E.obj ⟨ULift.up 0⟩) hNat
          exact this.symm
        rw [hEvalObj]
        by_cases hx : β.toOrderHom x.as.down = 0
        · have hp0 : (((Δ[1] : SSet.{u + 1}) ⊗ Δ[n.unop.len]).map vx.op p) =
              (leftCylinderEndpoint 0 Δ[n.unop.len]).app (op ⦋0⦌) (stdSimplex.objEquiv.symm (vx ≫ α)) := by
            apply Prod.ext
            · apply stdSimplex.objEquiv.injective; ext i; fin_cases i; exact congrArg Fin.val hx
            · apply stdSimplex.objEquiv.injective; ext i; fin_cases i; rfl
          rw [hp0]
          have h0 := ConcreteCategory.congr_hom (NatTrans.congr_app hF0 (op ⦋0⦌))
            (stdSimplex.objEquiv.symm (vx ≫ α))
          have h0' := congrArg (fun E : EnrichedFunctor SSet.{u} _ _ ↦ E.obj ⟨ULift.up 0⟩) h0
          change (if β.toOrderHom x.as.down = 0 then
              G'.obj ((SimplicialThickening.functor α.toOrderHom.uliftMap).obj x)
            else onePointSpace.{u}) = _
          rw [ite_eq_left hx]
          exact h0'.symm
        · have hx1 : β.toOrderHom x.as.down = 1 := by
            match h : β.toOrderHom x.as.down with
            | ⟨0, _⟩ => exact (hx h).elim
            | ⟨1, _⟩ => rfl
          have hp1 : (((Δ[1] : SSet.{u + 1}) ⊗ Δ[n.unop.len]).map vx.op p) =
              (leftCylinderEndpoint 1 Δ[n.unop.len]).app (op ⦋0⦌) (stdSimplex.objEquiv.symm (vx ≫ α)) := by
            apply Prod.ext
            · apply stdSimplex.objEquiv.injective; ext i; fin_cases i; exact congrArg Fin.val hx1
            · apply stdSimplex.objEquiv.injective; ext i; fin_cases i; rfl
          rw [hp1]
          have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hF1 (op ⦋0⦌))
            (stdSimplex.objEquiv.symm (vx ≫ α))
          have h1' := congrArg (fun E : EnrichedFunctor SSet.{u} _ _ ↦ E.obj ⟨ULift.up 0⟩) h1
          change (if β.toOrderHom x.as.down = 0 then
              G'.obj ((SimplicialThickening.functor α.toOrderHom.uliftMap).obj x)
            else onePointSpace.{u}) = _
          rw [ite_eq_right hx]
          exact h1'.symm
      let Fp : EnrichedFunctor SSet.{u}
          (SimplicialThickening (ULift.{u} (Fin (k.unop.len + 1)))) KanCat.{u} := F.app k p
      change (spacesConeObj G k p : EnrichedFunctor SSet.{u} _ KanCat.{u}) = Fp
      refine EnrichedFunctor.ext SSet.{u} hObj fun x y ↦ ?_
      by_cases hy : β.toOrderHom y.as.down = 0
      · by_cases hx : β.toOrderHom x.as.down = 0
        · let ι : (⦋y.as.down.val⦌ : SimplexCategory) ⟶ k.unop :=
            SimplexCategory.Hom.mk ⟨Fin.castLE (Nat.succ_le_of_lt y.as.down.isLt),
              fun _ _ h ↦ h⟩
          have hβι : ∀ z : Fin (y.as.down.val + 1), β.toOrderHom (ι.toOrderHom z) = 0 := fun z ↦
            le_antisymm (le_trans (β.toOrderHom.monotone (show z.val ≤ y.as.down.val from
              Nat.lt_succ_iff.1 z.isLt)) (le_of_eq hy)) (Fin.zero_le _)
          have hpι : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[n.unop.len]).map ι.op p =
              (leftCylinderEndpoint 0 Δ[n.unop.len]).app (op ⦋y.as.down.val⦌)
                (stdSimplex.objEquiv.symm (ι ≫ α)) := by
            apply Prod.ext
            · apply stdSimplex.objEquiv.injective; ext z; exact congrArg Fin.val (hβι z)
            · apply stdSimplex.objEquiv.injective; ext z; rfl
          have hNatF : F.app (op ⦋y.as.down.val⦌)
                (((Δ[1] : SSet.{u + 1}) ⊗ Δ[n.unop.len]).map ι.op p) =
              spaces.{u}.map ι.op (F.app k p) :=
            sset_naturality_apply F ι.op p
          rw [hpι] at hNatF
          have h0 : F.app (op ⦋y.as.down.val⦌)
                ((leftCylinderEndpoint 0 Δ[n.unop.len]).app (op ⦋y.as.down.val⦌)
                  (stdSimplex.objEquiv.symm (ι ≫ α))) =
              spaces.{u}.map (ι ≫ α).op G := by
            have h0raw := ConcreteCategory.congr_hom (NatTrans.congr_app hF0 (op ⦋y.as.down.val⦌))
              (stdSimplex.objEquiv.symm (ι ≫ α))
            exact h0raw.trans rfl
          have hEqE : (SimplicialThickening.functor ι.toOrderHom.uliftMap).comp SSet.{u} (F.app k p) =
              (SimplicialThickening.functor (ι ≫ α).toOrderHom.uliftMap).comp SSet.{u} G' :=
            hNatF.symm.trans h0
          by_cases hxy : x.as.down ≤ y.as.down
          · let x' : SimplicialThickening (ULift.{u} (Fin (y.as.down.val + 1))) :=
              ⟨ULift.up ⟨x.as.down.val, Nat.lt_succ_of_le hxy⟩⟩
            let y' : SimplicialThickening (ULift.{u} (Fin (y.as.down.val + 1))) :=
              ⟨ULift.up (Fin.last y.as.down.val)⟩
            have hMapEq := enrichedFunctor_map_eq hEqE x' y'
            have hSurj : Epi ((SimplicialThickening.functor ι.toOrderHom.uliftMap).map x' y') := by
              refine (NatTrans.epi_iff_epi_app _).2 fun d ↦ (epi_iff_surjective _).2 fun c ↦ ?_
              let liftPath : ComposableArrows (SimplicialThickening.Path x'.as y'.as) d.unop.len :=
                { obj := fun i ↦
                    SimplicialThickening.Path.mk
                      (Set.preimage (fun z : ULift.{u} (Fin (y.as.down.val + 1)) ↦
                        ULift.up (ι.toOrderHom z.down)) (c.obj i).I)
                      ((c.obj i).left) ((c.obj i).right)
                      (fun z hz ↦ (c.obj i).left_le _ hz)
                      (fun z hz ↦ (c.obj i).le_right _ hz)
                  map := fun f ↦ ⟨⟨⟨fun z hz ↦ (c.map f).1.1.1 hz⟩⟩⟩
                  map_id := fun _ ↦ Subsingleton.elim _ _
                  map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
              refine ⟨liftPath, ?_⟩
              refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ rfl)
              apply SimplicialThickening.Path.ext
              ext z
              constructor
              · rintro ⟨w, hw, rfl⟩; exact hw
              · intro hz
                have hzy : z.down ≤ y.as.down := (c.obj i).le_right z hz
                refine ⟨ULift.up ⟨z.down.val, Nat.lt_succ_of_le hzy⟩, ?_, ?_⟩
                · exact hz
                · apply ULift.ext; apply Fin.ext; rfl
            apply (cancel_epi ((SimplicialThickening.functor ι.toOrderHom.uliftMap).map x' y')).1
            have hCompι : (SimplicialThickening.functor (ι ≫ α).toOrderHom.uliftMap).map x' y' =
                (SimplicialThickening.functor ι.toOrderHom.uliftMap).map x' y' ≫
                  (SimplicialThickening.functor α.toOrderHom.uliftMap).map x y :=
              thickeningFunctorMap_comp ι.toOrderHom.uliftMap α.toOrderHom.uliftMap x' y'
            dsimp only [EnrichedFunctor.comp] at hMapEq
            rw [spacesConeObj_map_zero G k p x y hx hy]
            have hStep1 : (SimplicialThickening.functor ι.toOrderHom.uliftMap).map x' y' ≫
                  (((SimplicialThickening.functor α.toOrderHom.uliftMap).map x y ≫
                      G'.map ((SimplicialThickening.functor α.toOrderHom.uliftMap).obj x)
                        ((SimplicialThickening.functor α.toOrderHom.uliftMap).obj y)) ≫
                    eqToHom (congrArg₂ (fun a b : KanCat.{u} ↦ a ⟶[SSet.{u}] b)
                      (ite_eq_left hx).symm (ite_eq_left hy).symm)) ≫
                  eqToHom (congrArg₂ (fun a b : KanCat.{u} ↦ a ⟶[SSet.{u}] b)
                    (hObj x) (hObj y)) =
                ((SimplicialThickening.functor (ι ≫ α).toOrderHom.uliftMap).map x' y' ≫
                  G'.map ((SimplicialThickening.functor (ι ≫ α).toOrderHom.uliftMap).obj x')
                    ((SimplicialThickening.functor (ι ≫ α).toOrderHom.uliftMap).obj y')) ≫
                  (eqToHom (congrArg₂ (fun a b : KanCat.{u} ↦ a ⟶[SSet.{u}] b)
                      (ite_eq_left hx).symm (ite_eq_left hy).symm) ≫
                    eqToHom (congrArg₂ (fun a b : KanCat.{u} ↦ a ⟶[SSet.{u}] b)
                      (hObj x) (hObj y))) := by
              rw [hCompι]
              let mι : (x' ⟶[SSet.{u}] y') ⟶ (x ⟶[SSet.{u}] y) :=
                (SimplicialThickening.functor ι.toOrderHom.uliftMap).map x' y'
              change mι ≫ (((SimplicialThickening.functor α.toOrderHom.uliftMap).map x y ≫
                      G'.map ((SimplicialThickening.functor α.toOrderHom.uliftMap).obj x)
                        ((SimplicialThickening.functor α.toOrderHom.uliftMap).obj y)) ≫
                    eqToHom _) ≫ eqToHom _ =
                ((mι ≫ (SimplicialThickening.functor α.toOrderHom.uliftMap).map x y) ≫
                  G'.map ((SimplicialThickening.functor α.toOrderHom.uliftMap).obj x)
                    ((SimplicialThickening.functor α.toOrderHom.uliftMap).obj y)) ≫
                  (eqToHom _ ≫ eqToHom _)
              simp only [Category.assoc]
              rfl
            refine hStep1.trans ?_
            rw [eqToHom_trans]
            exact hMapEq.symm
          · apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro c
            exact False.elim (hxy (thickeningPathLe (c.obj 0)))
        · apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro c
          exact False.elim (hx (le_antisymm
            (le_trans (β.toOrderHom.monotone (thickeningPathLe (c.obj 0)))
              (le_of_eq hy)) (Fin.zero_le _)))
      · have hObjY : (F.app k p).obj y = onePointSpace.{u} := by
          rw [← hObj y]
          change (if β.toOrderHom y.as.down = 0 then
              G'.obj ((SimplicialThickening.functor α.toOrderHom.uliftMap).obj y)
            else onePointSpace.{u}) = onePointSpace.{u}
          rw [ite_eq_right hy]
        apply ((sHomOnePointTerminal _).ofIso (eqToIso (by rw [hObjY]))).hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := by
    dsimp only [fixedTargetArrowsSource]
    rw [← Category.assoc, pullback.lift_fst]
    apply SSet.hom_ext; intro n; rcases n with ⟨⟨n⟩⟩; apply ConcreteCategory.hom_ext; intro G
    have hApp := congrArg SSet.yonedaEquiv
      (curry_arrowEndpoint (0 : Fin 2) (spacesConeToOnePoint G))
    rw [SSet.yonedaEquiv_comp] at hApp
    change (arrowEndpoint spaces.{u} 0).app (op ⦋n⦌)
      (SSet.yonedaEquiv (curry (spacesConeToOnePoint G))) = G
    rw [hApp]
    have hEval : SSet.yonedaEquiv (leftCylinderEndpoint 0 Δ[n] ≫ spacesConeToOnePoint G) =
        spacesConeObj G (op ⦋n⦌)
          ((leftCylinderEndpoint 0 Δ[n]).app (op ⦋n⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))) := by
      rw [SSet.yonedaEquiv_comp]
      rfl
    rw [hEval]
    let G' : EnrichedFunctor SSet.{u}
        (SimplicialThickening (ULift.{u} (Fin (n + 1)))) KanCat.{u} := G
    change (spacesConeObj G (op ⦋n⦌)
        ((leftCylinderEndpoint 0 Δ[n]).app (op ⦋n⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))) :
        EnrichedFunctor SSet.{u} _ KanCat.{u}) = G'
    refine EnrichedFunctor.ext SSet.{u} (fun x ↦ rfl) fun x y ↦ ?_
    let idN : (⦋n⦌ : SimplexCategory) ⟶ ⦋n⦌ := 𝟙 ⦋n⦌
    change (((SimplicialThickening.functor idN.toOrderHom.uliftMap).map x y ≫
        G'.map x y) ≫ eqToHom rfl) ≫ eqToHom rfl = G'.map x y
    rw [eqToHom_refl, Category.comp_id, Category.comp_id]
    have hidMap : (SimplicialThickening.functor idN.toOrderHom.uliftMap).map x y = 𝟙 _ := by
      have h := enrichedFunctor_map_eq (SimplicialThickening.functor_id (ULift.{u} (Fin (n + 1)))) x y
      change (SimplicialThickening.functor idN.toOrderHom.uliftMap).map x y = 𝟙 _ ≫ eqToHom rfl at h
      simpa only [eqToHom_refl, Category.comp_id] using h
    rw [hidMap]
    change 𝟙 (x ⟶[SSet.{u}] y) ≫ G'.map x y = G'.map x y
    exact Category.id_comp _

/-- Evaluation at `⊤ : Opens PUnit` on point sheaves `spaceSheaves PUnit C ⟶ C`. -/
def pointSheavesEvalTop (C : SSet.{max u v}) [C.Quasicategory] :
    (spaceSheaves.{u, v} PUnit.{u + 1} C : SSet.{max u v}) ⟶ C :=
  (pointSheavesIsoFinalTargetArrows.{u, v} C).hom ≫ finalTargetArrowsSource C

/-- The canonical embedding `spaces ⟶ spaceSheaves PUnit spaces` via `fixedTargetArrowsSpacesIso`. -/
def pointSheavesSpacesEmbed :
    spaces.{u} ⟶ (spaceSheaves.{u, u + 1} PUnit.{u + 1} spaces.{u} : SSet.{u + 1}) :=
  fixedTargetArrowsSpacesIso.{u}.inv ≫
    fixedTargetArrowsToFinalTarget isFinal_onePointSpace.{u} ≫
    (pointSheavesIsoFinalTargetArrows.{u, u + 1} spaces.{u}).inv

/-- Evaluating the embedded point sheaf at `⊤` is the literal identity on `spaces`. -/
@[reassoc (attr := simp)]
theorem pointSheavesSpacesEmbed_comp_evalTop :
    pointSheavesSpacesEmbed.{u} ≫ pointSheavesEvalTop.{u, u + 1} spaces.{u} = 𝟙 spaces.{u} := by
  dsimp only [pointSheavesSpacesEmbed, pointSheavesEvalTop]
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
  change fixedTargetArrowsSpacesIso.{u}.inv ≫
    (fixedTargetArrowsToFinalTarget isFinal_onePointSpace.{u} ≫ (finalTargetArrows spaces.{u}).ι) ≫
    arrowEndpoint spaces.{u} 0 = 𝟙 spaces.{u}
  rw [fixedTargetArrowsToFinalTarget_ι]
  exact fixedTargetArrowsSpacesIso.{u}.inv_hom_id

/-- **HTT Remark 7.1.6.10.** Both `pointSheavesSpacesEmbed` and `pointSheavesEvalTop` are
categorical equivalences between `spaceSheaves PUnit spaces` and `spaces`. -/
theorem isCategoricalEquivalence_pointSheavesSpacesEmbed :
    SimplicialMap.IsCategoricalEquivalence pointSheavesSpacesEmbed.{u} :=
  ((SimplicialMap.IsCategoricalEquivalence.of_isIso fixedTargetArrowsSpacesIso.{u}.inv).comp
    (isCategoricalEquivalence_fixedTargetArrowsToFinalTarget isFinal_onePointSpace.{u})).comp
    (SimplicialMap.IsCategoricalEquivalence.of_isIso
      (pointSheavesIsoFinalTargetArrows.{u, u + 1} spaces.{u}).inv)

theorem isCategoricalEquivalence_pointSheavesEvalTop :
    SimplicialMap.IsCategoricalEquivalence (pointSheavesEvalTop.{u, u + 1} spaces.{u}) := by
  apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
  apply categoricalEquivalences.of_precomp pointSheavesSpacesEmbed.{u}
    (pointSheavesEvalTop.{u, u + 1} spaces.{u})
    isCategoricalEquivalence_pointSheavesSpacesEmbed.{u}.categoricalEquivalences
  rw [pointSheavesSpacesEmbed_comp_evalTop]
  exact categoricalEquivalences.id_mem _

/-! ### Section 3: Trivial shape criterion (HTT Definition 7.1.6.11 & Remark 7.1.6.12) -/

local notation "H" => SimplicialGeometricHomotopyCategory
local notation "Q" => toSimplicialGeometricHomotopyCategory

private theorem isIso_of_postHom_enriched {E : Type u} [EnrichedCategory H E]
    {a b : ForgetEnrichment H E} (e : a ⟶ b)
    [IsIso (eHomWhiskerLeft H a e)] [IsIso (eHomWhiskerLeft H b e)] : IsIso e := by
  open LeanFormalizations.Quasicategories.EnrichedEquivalence in
  let k : b ⟶ a := (eHomEquiv H).symm (eHomEquiv H (𝟙 b) ≫ inv (eHomWhiskerLeft H b e))
  have hk : k ≫ e = 𝟙 b := by
    apply (eHomEquiv H).injective
    rw [← LeanFormalizations.Quasicategories.EnrichedEquivalence.postcomp,
      show eHomEquiv H k = eHomEquiv H (𝟙 b) ≫ inv (eHomWhiskerLeft H b e) from
        Equiv.apply_symm_apply _ _,
      Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  refine ⟨k, ?_, hk⟩
  apply (eHomEquiv H).injective
  apply (cancel_mono (eHomWhiskerLeft H a e)).1
  rw [LeanFormalizations.Quasicategories.EnrichedEquivalence.postcomp,
    LeanFormalizations.Quasicategories.EnrichedEquivalence.postcomp,
    Category.assoc, hk, Category.comp_id, Category.id_comp]

private theorem isIso_left_of_comp_isIso {C : Type u} [Category.{v} C] {X Y Z : C}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hg : IsIso g) (hfg : IsIso (f ≫ g)) : IsIso f := by
  rcases hg with ⟨g', hg1, _⟩
  rcases hfg with ⟨h', hh1, hh2⟩
  refine ⟨g ≫ h', by rw [← Category.assoc, hh1], ?_⟩
  calc (g ≫ h') ≫ f
      = g ≫ h' ≫ (f ≫ g) ≫ g' := by rw [Category.assoc, Category.assoc, hg1, Category.comp_id]
    _ = g ≫ (h' ≫ (f ≫ g)) ≫ g' := by simp only [Category.assoc]
    _ = g ≫ g' := by rw [hh2, Category.id_comp]
    _ = 𝟙 Y := hg1

private theorem isIso_comp_of_isIso {C : Type u} [Category.{v} C] {X Y Z : C}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsIso f) (hg : IsIso g) : IsIso (f ≫ g) := by
  rcases hf with ⟨f', hf1, hf2⟩
  rcases hg with ⟨g', hg1, hg2⟩
  exact ⟨g' ≫ f', by rw [Category.assoc, ← Category.assoc g, hg1, Category.id_comp, hf1],
    by rw [Category.assoc, ← Category.assoc f', hf2, Category.id_comp, hg2]⟩

private theorem isIso_eqToHom_of_eq {C : Type u} [Category.{v} C] {X Y : C} (h : X = Y) :
    IsIso (eqToHom h) := by
  subst h
  exact ⟨𝟙 X, Category.id_comp _, Category.id_comp _⟩

private theorem eHomWhiskerLeft_eqToHom {E : Type u} [EnrichedCategory H E]
    {a b c d : E} (h : c = d) (p : 𝟙_ H ⟶ (b ⟶[H] c)) :
    eHomWhiskerLeft H (ForgetEnrichment.of H a)
        (ForgetEnrichment.homOf H (p ≫ eqToHom (congrArg (fun z ↦ b ⟶[H] z) h))) =
      eHomWhiskerLeft H (ForgetEnrichment.of H a) (ForgetEnrichment.homOf H p) ≫
        eqToHom (congrArg (fun z ↦ a ⟶[H] z) h) := by
  subst h
  change eHomWhiskerLeft H (ForgetEnrichment.of H a) (ForgetEnrichment.homOf H (p ≫ eqToHom rfl)) =
    eHomWhiskerLeft H (ForgetEnrichment.of H a) (ForgetEnrichment.homOf H p) ≫ eqToHom rfl
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.comp_id]

/-- **HTT Remark 7.1.6.12.** For any quasicategory adjunction `f ⊣ g` witnessed by a unit
transformation `η`, the left adjoint `f` is fully faithful if and only if every component of `η`
is an equivalence (i.e. `η` exhibits `g ∘ f` as equivalent to the identity). -/
theorem isFullyFaithful_leftAdjoint_iff_isIso_unit {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D} {g : D ⟶ C}
    (η : AdjunctionUnitTransformation f g) (hη : η.IsUnit) :
    SimplicialMap.IsFullyFaithful f ↔
      ∀ x : C _⦋0⦌, IsIso (SSet.HomotopyCategory.homMk (η.component x)) := by
  let adjH := η.homotopyEnrichedAdjunction hη
  rw [SimplicialMap.isFullyFaithful_iff Q f]
  have hMap (x y : C _⦋0⦌) :
      IsIso ((Q).map (RightMappingComparison.realizedHomMap
          coherentRealization coherentRealizationObjectsIso f rfl rfl (x := x) (y := y))) ↔
        IsIso ((SimplicialMap.homotopyEnrichedFunctor f).map
          (SimplicialMap.homotopyEnrichmentVertex C x)
          (SimplicialMap.homotopyEnrichmentVertex C y)) := by
    have hNorm : (Q).map (RightMappingComparison.realizedHomMap
          coherentRealization coherentRealizationObjectsIso f rfl rfl (x := x) (y := y)) =
        (SimplicialMap.homotopyEnrichedFunctor f).map
            (SimplicialMap.homotopyEnrichmentVertex C x)
            (SimplicialMap.homotopyEnrichmentVertex C y) ≫
          eqToHom (congrArg₂ (fun a b ↦ a ⟶[H] b)
            (HigherToposTheory.hFunctor_vertex f x) (HigherToposTheory.hFunctor_vertex f y)) :=
      HigherToposTheory.homotopyHomMap_normalize f rfl rfl
    rw [hNorm]
    exact ⟨fun h ↦ isIso_left_of_comp_isIso inferInstance h,
      fun h ↦ isIso_comp_of_isIso h inferInstance⟩
  have hPost (x y : C _⦋0⦌) :
      IsIso ((SimplicialMap.homotopyEnrichedFunctor f).map
          (SimplicialMap.homotopyEnrichmentVertex C x)
          (SimplicialMap.homotopyEnrichmentVertex C y)) ↔
        IsIso (eHomWhiskerLeft H (ForgetEnrichment.of H (SimplicialMap.homotopyEnrichmentVertex C x))
          (eEdge (η.component y))) := by
    have hNat := adjH.naturality (SimplicialMap.homotopyEnrichmentVertex C x)
      (SimplicialMap.homotopyEnrichmentVertex C y)
    have hUnit : IsIso ((SimplicialMap.homotopyEnrichedFunctor g).map
          ((SimplicialMap.homotopyEnrichedFunctor f).obj
            (SimplicialMap.homotopyEnrichmentVertex C x))
          ((SimplicialMap.homotopyEnrichedFunctor f).obj
            (SimplicialMap.homotopyEnrichmentVertex C y)) ≫
        homotopyHomPrecompose (adjH.unit (SimplicialMap.homotopyEnrichmentVertex C x))
          ((SimplicialMap.homotopyEnrichedFunctor g).obj
            ((SimplicialMap.homotopyEnrichedFunctor f).obj
              (SimplicialMap.homotopyEnrichmentVertex C y)))) :=
      adjH.isIso_homMap (SimplicialMap.homotopyEnrichmentVertex C x)
        ((SimplicialMap.homotopyEnrichedFunctor f).obj
          (SimplicialMap.homotopyEnrichmentVertex C y))
    have hEqEdge : homotopyHomPostcompose (SimplicialMap.homotopyEnrichmentVertex C x)
          (adjH.unit (SimplicialMap.homotopyEnrichmentVertex C y)) =
        eHomWhiskerLeft H (ForgetEnrichment.of H (SimplicialMap.homotopyEnrichmentVertex C x))
          (eEdge (η.component y)) ≫
          eqToHom (congrArg
            (fun z ↦ SimplicialMap.homotopyEnrichmentVertex C x ⟶[H] z)
            (HigherToposTheory.unitTargetVertex (f := f) (g := g) y).symm) := by
      dsimp only [adjH, AdjunctionUnitTransformation.homotopyEnrichedAdjunction]
      rw [HigherToposTheory.enrichedComponent_vertex η y]
      dsimp only [homotopyHomPostcompose, HigherToposTheory.unitAtLabel]
      exact eHomWhiskerLeft_eqToHom
        (HigherToposTheory.unitTargetVertex (f := f) (g := g) y).symm
        (homotopyEnrichmentEdge (η.component y))
    have hEq : eHomWhiskerLeft H (ForgetEnrichment.of H (SimplicialMap.homotopyEnrichmentVertex C x))
          (eEdge (η.component y)) ≫
          eqToHom (congrArg
            (fun z ↦ SimplicialMap.homotopyEnrichmentVertex C x ⟶[H] z)
            (HigherToposTheory.unitTargetVertex (f := f) (g := g) y).symm) =
        (SimplicialMap.homotopyEnrichedFunctor f).map
            (SimplicialMap.homotopyEnrichmentVertex C x)
            (SimplicialMap.homotopyEnrichmentVertex C y) ≫
          ((SimplicialMap.homotopyEnrichedFunctor g).map
              ((SimplicialMap.homotopyEnrichedFunctor f).obj
                (SimplicialMap.homotopyEnrichmentVertex C x))
              ((SimplicialMap.homotopyEnrichedFunctor f).obj
                (SimplicialMap.homotopyEnrichmentVertex C y)) ≫
            homotopyHomPrecompose (adjH.unit (SimplicialMap.homotopyEnrichmentVertex C x))
              ((SimplicialMap.homotopyEnrichedFunctor g).obj
                ((SimplicialMap.homotopyEnrichedFunctor f).obj
                  (SimplicialMap.homotopyEnrichmentVertex C y)))) :=
      hEqEdge.symm.trans (by simpa only [Category.assoc] using hNat)
    constructor
    · intro hf
      have hBoth : IsIso (eHomWhiskerLeft H
          (ForgetEnrichment.of H (SimplicialMap.homotopyEnrichmentVertex C x))
          (eEdge (η.component y)) ≫
          eqToHom (congrArg
            (fun z ↦ SimplicialMap.homotopyEnrichmentVertex C x ⟶[H] z)
            (HigherToposTheory.unitTargetVertex (f := f) (g := g) y).symm)) := by
        rw [hEq]
        exact isIso_comp_of_isIso hf hUnit
      exact isIso_left_of_comp_isIso (isIso_eqToHom_of_eq _) hBoth
    · intro hW
      have hBoth : IsIso ((SimplicialMap.homotopyEnrichedFunctor f).map
            (SimplicialMap.homotopyEnrichmentVertex C x)
            (SimplicialMap.homotopyEnrichmentVertex C y) ≫
          ((SimplicialMap.homotopyEnrichedFunctor g).map
              ((SimplicialMap.homotopyEnrichedFunctor f).obj
                (SimplicialMap.homotopyEnrichmentVertex C x))
              ((SimplicialMap.homotopyEnrichedFunctor f).obj
                (SimplicialMap.homotopyEnrichmentVertex C y)) ≫
            homotopyHomPrecompose (adjH.unit (SimplicialMap.homotopyEnrichmentVertex C x))
              ((SimplicialMap.homotopyEnrichedFunctor g).obj
                ((SimplicialMap.homotopyEnrichedFunctor f).obj
                  (SimplicialMap.homotopyEnrichmentVertex C y))))) := by
        rw [← hEq]
        exact isIso_comp_of_isIso hW (isIso_eqToHom_of_eq _)
      exact isIso_left_of_comp_isIso hUnit hBoth
  constructor
  · intro hff y
    have h1 : ∀ x : C _⦋0⦌,
        IsIso (eHomWhiskerLeft H (ForgetEnrichment.of H (SimplicialMap.homotopyEnrichmentVertex C x))
          (eEdge (η.component y))) := by
      intro x
      exact (hPost x y).1 ((hMap x y).1 (hff x y))
    have : IsIso (eHomWhiskerLeft H
        (ForgetEnrichment.of H (SimplicialMap.homotopyEnrichmentVertex C y))
        (eEdge (η.component y))) := h1 y
    have : IsIso (eHomWhiskerLeft H
        (ForgetEnrichment.of H (SimplicialMap.homotopyEnrichmentVertex C ((f ≫ g).app (op ⦋0⦌) y)))
        (eEdge (η.component y))) := h1 ((f ≫ g).app (op ⦋0⦌) y)
    exact (isIso_eEdge_iff (η.component y)).1 (isIso_of_postHom_enriched (eEdge (η.component y)))
  · intro hIso x y
    have : IsIso (eEdge (η.component y)) := (isIso_eEdge_iff (η.component y)).2 (hIso y)
    have : IsIso (eHomWhiskerLeft H
        (ForgetEnrichment.of H (SimplicialMap.homotopyEnrichmentVertex C x))
        (eEdge (η.component y))) := by
      change IsIso (((eHomFunctor H _).obj _).map (eEdge (η.component y)))
      infer_instance
    exact (hMap x y).2 ((hPost x y).2 this)

/-- **HTT Definition 7.1.6.11 & Remark 7.1.6.12.** An ∞-category `X` (in particular, an ∞-topos)
has trivial shape when there is a geometric morphism `q^* ⊣ q_* : spaces ⇄ X` — that is, a
quasicategory adjunction with left exact left adjoint `q^*` — whose pullback `q^*` is fully
faithful (equivalently, whose unit `id ⟶ q_* ∘ q^*` is an equivalence). -/
@[expose] def HasTrivialShape (X : SSet.{u + 1}) : Prop :=
  ∃ (qUpper : spaces.{u} ⟶ X) (qLower : X ⟶ spaces.{u}),
    IsQuasicategoryLeftAdjoint qUpper qLower ∧
      IsLeftExact qUpper ∧
      SimplicialMap.IsFullyFaithful qUpper

theorem hasTrivialShape_iff_exists_unit_isIso {X : SSet.{u + 1}} [X.Quasicategory] :
    HasTrivialShape X ↔
      ∃ (qUpper : spaces.{u} ⟶ X) (qLower : X ⟶ spaces.{u}),
        IsLeftExact qUpper ∧
          ∃ (η : AdjunctionUnitTransformation qUpper qLower),
            η.IsUnit ∧ ∀ K : spaces.{u} _⦋0⦌, IsIso (SSet.HomotopyCategory.homMk (η.component K)) := by
  constructor
  · rintro ⟨qUpper, qLower, hAdj, hLE, hff⟩
    obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation qUpper qLower).1 hAdj
    exact ⟨qUpper, qLower, hLE, η, hη, (isFullyFaithful_leftAdjoint_iff_isIso_unit η hη).1 hff⟩
  · rintro ⟨qUpper, qLower, hLE, η, hη, hIso⟩
    exact ⟨qUpper, qLower,
      (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation qUpper qLower).2 ⟨η, hη⟩,
      hLE,
      (isFullyFaithful_leftAdjoint_iff_isIso_unit η hη).2 hIso⟩

/-! ### Section 4: Irreducible spaces have trivial shape (HTT Lemma 7.3.6.11) -/

private theorem isIso_eHomWhiskerRight_of_isIso {E : Type u} [EnrichedCategory H E]
    {a b : ForgetEnrichment H E} (e : a ⟶ b) (he : IsIso e) (c : ForgetEnrichment H E) :
    IsIso (eHomWhiskerRight H e c) := by
  let : IsIso e := he
  exact ⟨eHomWhiskerRight H (inv e) c,
    by rw [← eHomWhiskerRight_comp, IsIso.inv_hom_id, eHomWhiskerRight_id],
    by rw [← eHomWhiskerRight_comp, IsIso.hom_inv_id, eHomWhiskerRight_id]⟩

private theorem isIso_homMk_of_const_yoneda {C : SSet.{u}} [C.Quasicategory]
    {a b : C _⦋0⦌} (e : SSet.Edge a b) (c : C _⦋0⦌)
    (he : SSet.yonedaEquiv.symm e.edge = SSet.const c) :
    IsIso (SSet.HomotopyCategory.homMk e) := by
  have hEq : e.edge = (SSet.const c : (Δ[1] : SSet.{u}) ⟶ C).app
      (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
    have h1 := congrArg SSet.yonedaEquiv he
    rw [Equiv.apply_symm_apply] at h1
    exact h1
  have hSimp : e.edge = (SSet.Edge.id c).edge := by
    rw [hEq, SSet.const_app]
    have h1 : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ by fin_cases i <;> rfl))
    change C.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op c =
      C.map (SimplexCategory.σ (0 : Fin 1)).op c
    rw [h1]
  have hSrc : a = c := by
    rw [← e.src_eq, hSimp]; exact (SSet.Edge.id c).src_eq
  have hTgt : b = c := by
    rw [← e.tgt_eq, hSimp]; exact (SSet.Edge.id c).tgt_eq
  exact isIso_homMk_of_edge_eq_id e hSrc hTgt hSimp

/-- The canonical embedding `spaces ⟶ spaceSheaves PUnit spaces` is left adjoint to evaluation
at `⊤`. -/
theorem isQuasicategoryLeftAdjoint_pointSheavesSpacesEmbed_evalTop :
    IsQuasicategoryLeftAdjoint pointSheavesSpacesEmbed.{u}
      (pointSheavesEvalTop.{u, u + 1} spaces.{u}) := by
  let f := pointSheavesSpacesEmbed.{u}
  let g := pointSheavesEvalTop.{u, u + 1} spaces.{u}
  have hfg : f ≫ g = 𝟙 spaces.{u} := pointSheavesSpacesEmbed_comp_evalTop.{u}
  have hgFF : SimplicialMap.IsFullyFaithful g :=
    ((EnrichedEquivalence.isEquivalence_iff _).1
      isCategoricalEquivalence_pointSheavesEvalTop.{u}).1
  let η : AdjunctionUnitTransformation f g :=
    simplicialHomotopyOfCylinder (fst spaces.{u} (Δ[1] : SSet.{u + 1}))
      (by simp) (by rw [hfg]; simp)
  apply (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f g).2
  refine ⟨η, (HigherToposTheory.unit_iff_isIso_preHom hgFF η).2 fun x y ↦ ?_⟩
  have hConst : SSet.yonedaEquiv.symm (η.component x).edge = SSet.const x := by
    rw [η.component_yoneda]
    change IntervalCorrespondence.intervalEdge x ≫ fst spaces.{u} (Δ[1] : SSet.{u + 1}) =
      SSet.const x
    exact CartesianMonoidalCategory.lift_fst _ _
  have hIsoEdge : IsIso (SSet.HomotopyCategory.homMk (η.component x)) :=
    isIso_homMk_of_const_yoneda (η.component x) x hConst
  exact isIso_eHomWhiskerRight_of_isIso (eEdge (η.component x))
    ((isIso_eEdge_iff (η.component x)).2 hIsoEdge) _

private theorem isFullyFaithful_of_strictCoreflection {A B : SSet.{u}}
    [A.Quasicategory] [B.Quasicategory]
    {F : A ⟶ B} {G : B ⟶ A} (hFG : F ≫ G = 𝟙 A)
    (ε : SSet.Homotopy (G ≫ F) (𝟙 B))
    (hLeft : (F ▷ (Δ[1] : SSet.{u})) ≫ ε.h = fst A (Δ[1] : SSet.{u}) ≫ F) :
    SimplicialMap.IsFullyFaithful F := by
  rw [SimplicialMap.isFullyFaithful_iff Q F]
  intro x y
  let fx : B _⦋0⦌ := F.app (op ⦋0⦌) x
  let fy : B _⦋0⦌ := F.app (op ⦋0⦌) y
  have h₀ : lift (𝟙 B) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫ ε.h = G ≫ F := by
    have hEnd : lift (𝟙 B) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) = SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hEnd, ε.h₀]
  have h₁ : lift (𝟙 B) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫ ε.h = 𝟙 B := by
    have hEnd : lift (𝟙 B) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) = SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hEnd, ε.h₁]
  let ex : SSet.Edge ((G ≫ F).app (op ⦋0⦌) fx) fx :=
    Edge.ofSimplicialObjectHomotopy ε.toSimplicialObjectHomotopy fx
  let ey : SSet.Edge ((G ≫ F).app (op ⦋0⦌) fy) fy :=
    Edge.ofSimplicialObjectHomotopy ε.toSimplicialObjectHomotopy fy
  have hex : lift (SSet.const fx) (𝟙 (Δ[1] : SSet.{u})) ≫ ε.h = SSet.yonedaEquiv.symm ex.edge :=
    (simplicialHomotopy_component_yoneda ε fx).symm
  have hey : lift (SSet.const fy) (𝟙 (Δ[1] : SSet.{u})) ≫ ε.h = SSet.yonedaEquiv.symm ey.edge :=
    (simplicialHomotopy_component_yoneda ε fy).symm
  have hEdgeConst (z : A _⦋0⦌) :
      lift (SSet.const (F.app (op ⦋0⦌) z)) (𝟙 (Δ[1] : SSet.{u})) ≫ ε.h =
        SSet.const (F.app (op ⦋0⦌) z) := by
    have hLift : lift (SSet.const (F.app (op ⦋0⦌) z)) (𝟙 (Δ[1] : SSet.{u})) =
        lift (SSet.const z) (𝟙 (Δ[1] : SSet.{u})) ≫ (F ▷ (Δ[1] : SSet.{u})) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]
    rw [hLift, Category.assoc, hLeft, ← Category.assoc, CartesianMonoidalCategory.lift_fst,
      SSet.const_comp]
  have hIsoEx : IsIso (SSet.HomotopyCategory.homMk ex) :=
    isIso_homMk_of_const_yoneda ex fx (hex.symm.trans (hEdgeConst x))
  have hIsoEy : IsIso (SSet.HomotopyCategory.homMk ey) :=
    isIso_homMk_of_const_yoneda ey fy (hey.symm.trans (hEdgeConst y))
  have hIsoEEx : IsIso (eEdge ex) := (isIso_eEdge_iff ex).2 hIsoEx
  have : IsIso (eEdge ey) := (isIso_eEdge_iff ey).2 hIsoEy
  have hNat := HigherToposTheory.homotopyEnrichment_cylinder_naturality
    ε.h (G ≫ F) (𝟙 B) fx fy h₀ h₁ ex ey hex hey
  have hIdB : (Q).map (RightMappingComparison.realizedHomMap
      coherentRealization coherentRealizationObjectsIso (𝟙 B) (x := fx) (y := fy) rfl rfl) =
      𝟙 _ := by
    rw [RightMappingComparison.realizedHomMap_id coherentRealization coherentRealizationObjectsIso rfl]
    exact (Q).map_id _
  have hIsoWLeft : IsIso (eHomWhiskerLeft H
      (ForgetEnrichment.of H (SimplicialMap.homotopyEnrichmentVertex B ((G ≫ F).app (op ⦋0⦌) fx)))
      (eEdge ey)) := by
    change IsIso (((eHomFunctor H _).obj _).map (eEdge ey))
    infer_instance
  have hIsoWRight : IsIso (eHomWhiskerRight H
      (eEdge ex)
      (ForgetEnrichment.of H (SimplicialMap.homotopyEnrichmentVertex B fy))) :=
    isIso_eHomWhiskerRight_of_isIso (eEdge ex) hIsoEEx _
  have hIsoGF : IsIso ((Q).map (RightMappingComparison.realizedHomMap
      coherentRealization coherentRealizationObjectsIso (G ≫ F) (x := fx) (y := fy) rfl rfl)) := by
    have hRHS : IsIso ((Q).map (RightMappingComparison.realizedHomMap
        coherentRealization coherentRealizationObjectsIso (𝟙 B) (x := fx) (y := fy) rfl rfl) ≫
      eHomWhiskerRight H (eEdge ex)
        (ForgetEnrichment.of H (SimplicialMap.homotopyEnrichmentVertex B fy))) := by
      rw [hIdB]
      change IsIso (𝟙 _ ≫ eHomWhiskerRight H (eEdge ex)
        (ForgetEnrichment.of H (SimplicialMap.homotopyEnrichmentVertex B fy)))
      rw [Category.id_comp]
      exact hIsoWRight
    have hEqNat : (Q).map (RightMappingComparison.realizedHomMap
        coherentRealization coherentRealizationObjectsIso (G ≫ F) (x := fx) (y := fy) rfl rfl) ≫
      eHomWhiskerLeft H
        (ForgetEnrichment.of H (SimplicialMap.homotopyEnrichmentVertex B ((G ≫ F).app (op ⦋0⦌) fx)))
        (eEdge ey) =
      (Q).map (RightMappingComparison.realizedHomMap
        coherentRealization coherentRealizationObjectsIso (𝟙 B) (x := fx) (y := fy) rfl rfl) ≫
      eHomWhiskerRight H (eEdge ex)
        (ForgetEnrichment.of H (SimplicialMap.homotopyEnrichmentVertex B fy)) := hNat
    rw [← hEqNat] at hRHS
    exact isIso_left_of_comp_isIso hIsoWLeft hRHS
  let mF := (Q).map (RightMappingComparison.realizedHomMap
    coherentRealization coherentRealizationObjectsIso F (x := x) (y := y) rfl rfl)
  have hGx : G.app (op ⦋0⦌) fx = x := by
    change (F ≫ G).app (op ⦋0⦌) x = x
    rw [hFG]; rfl
  have hGy : G.app (op ⦋0⦌) fy = y := by
    change (F ≫ G).app (op ⦋0⦌) y = y
    rw [hFG]; rfl
  let mG := (Q).map (RightMappingComparison.realizedHomMap
    coherentRealization coherentRealizationObjectsIso G (x := fx) (y := fy) hGx hGy)
  have hFCompG : mF ≫ mG = 𝟙 _ := by
    dsimp only [mF, mG]
    rw [← (Q).map_comp,
      RightMappingComparison.realizedHomMap_comp (R := coherentRealization)
        (v := coherentRealizationObjectsIso) hFG rfl rfl hGx hGy rfl rfl,
      RightMappingComparison.realizedHomMap_id coherentRealization coherentRealizationObjectsIso rfl]
    exact (Q).map_id _
  have hGCompF : mG ≫ mF = (Q).map (RightMappingComparison.realizedHomMap
      coherentRealization coherentRealizationObjectsIso (G ≫ F)
      (x := fx) (y := fy) (congrArg (F.app (op ⦋0⦌)) hGx) (congrArg (F.app (op ⦋0⦌)) hGy)) := by
    dsimp only [mG, mF]
    rw [← (Q).map_comp,
      RightMappingComparison.realizedHomMap_comp (R := coherentRealization)
        (v := coherentRealizationObjectsIso) rfl hGx hGy rfl rfl
        (congrArg (F.app (op ⦋0⦌)) hGx) (congrArg (F.app (op ⦋0⦌)) hGy)]
  have hIsoGCompF : IsIso (mG ≫ mF) := by
    rw [hGCompF]
    have hEqX : (G ≫ F).app (op ⦋0⦌) fx = fx := congrArg (F.app (op ⦋0⦌)) hGx
    have hEqY : (G ≫ F).app (op ⦋0⦌) fy = fy := congrArg (F.app (op ⦋0⦌)) hGy
    have hTrans : (Q).map (RightMappingComparison.realizedHomMap
        coherentRealization coherentRealizationObjectsIso (G ≫ F)
        (x := fx) (y := fy) hEqX hEqY) =
      (Q).map (RightMappingComparison.realizedHomMap
        coherentRealization coherentRealizationObjectsIso (G ≫ F) (x := fx) (y := fy) rfl rfl) ≫
      eqToHom (congrArg₂ (fun a b ↦
        SimplicialMap.homotopyEnrichmentVertex B a ⟶[H] SimplicialMap.homotopyEnrichmentVertex B b)
        hEqX hEqY) := by
      have h1 : ∀ {u v : B _⦋0⦌} (hu : (G ≫ F).app (op ⦋0⦌) fx = u)
          (hv : (G ≫ F).app (op ⦋0⦌) fy = v),
          (Q).map (RightMappingComparison.realizedHomMap
            coherentRealization coherentRealizationObjectsIso (G ≫ F) (x := fx) (y := fy) hu hv) =
          (Q).map (RightMappingComparison.realizedHomMap
            coherentRealization coherentRealizationObjectsIso (G ≫ F) (x := fx) (y := fy) rfl rfl) ≫
          eqToHom (congrArg₂ (fun a b ↦
            SimplicialMap.homotopyEnrichmentVertex B a ⟶[H]
              SimplicialMap.homotopyEnrichmentVertex B b) hu hv) := by
        intro u v hu hv
        subst hu; subst hv
        rw [eqToHom_refl, Category.comp_id]
      exact h1 hEqX hEqY
    rw [hTrans]
    exact isIso_comp_of_isIso hIsoGF (isIso_eqToHom_of_eq _)
  rcases hIsoGCompF with ⟨k, hk1, _⟩
  refine ⟨mG, hFCompG, ?_⟩
  have hIdem : (mG ≫ mF) ≫ (mG ≫ mF) = mG ≫ mF := by
    rw [Category.assoc, ← Category.assoc mF mG, hFCompG, Category.id_comp]
  calc mG ≫ mF = (mG ≫ mF) ≫ ((mG ≫ mF) ≫ k) := by rw [hk1, Category.comp_id]
    _ = ((mG ≫ mF) ≫ (mG ≫ mF)) ≫ k := by simp only [Category.assoc]
    _ = (mG ≫ mF) ≫ k := by rw [hIdem]
    _ = 𝟙 _ := hk1

private def opProdIsoLocal (A B : SSet.{u}) : (A ⊗ B).op ≅ A.op ⊗ B.op where
  hom := lift (opFunctor.map (fst A B)) (opFunctor.map (snd A B))
  inv :=
    { app := fun _ ↦ TypeCat.ofHom id
      naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
  inv_hom_id := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl

private theorem isFullyFaithful_op_of_isFullyFaithful {A B : SSet.{u}}
    [A.Quasicategory] [B.Quasicategory] {F : A ⟶ B} (hF : SimplicialMap.IsFullyFaithful F) :
    SimplicialMap.IsFullyFaithful (opFunctor.map F) := by
  let : A.op.Quasicategory := quasicategory_op
  let : B.op.Quasicategory := quasicategory_op
  rw [SimplicialMap.isFullyFaithful_iff Q (opFunctor.map F)]
  rw [SimplicialMap.isFullyFaithful_iff Q F] at hF
  intro x y
  obtain ⟨x', rfl⟩ := SSet.opObjEquiv.symm.surjective x
  obtain ⟨y', rfl⟩ := SSet.opObjEquiv.symm.surjective y
  have hNat := HigherToposTheory.geometricHomOppositeIso_naturality F y' x'
  have hIsoF : IsIso (HigherToposTheory.homotopyHomMap F (x := y') (y := x') rfl rfl) := hF y' x'
  have hIsoRHS : IsIso ((HigherToposTheory.geometricHomOppositeIso y' x').hom ≫
      HigherToposTheory.homotopyHomMap F (x := y') (y := x') rfl rfl) :=
    isIso_comp_of_isIso inferInstance hIsoF
  rw [← hNat] at hIsoRHS
  exact isIso_left_of_comp_isIso
    (inferInstance : IsIso (HigherToposTheory.geometricHomOppositeIso
      (F.app (op ⦋0⦌) y') (F.app (op ⦋0⦌) x')).hom) hIsoRHS

private theorem op_deltaOneZero_comp_opIso_local :
    opFunctor.map deltaOneZero.{u} ≫ (stdSimplex.opIso.{u} ⦋1⦌).hom =
      (stdSimplex.opIso.{u} ⦋0⦌).hom ≫ deltaOneOne.{u} := by
  have h0 : deltaOneZero.{u} = stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) := by
    apply SSet.yonedaEquiv.injective; ext i; fin_cases i; rfl
  have h1 : deltaOneOne.{u} = stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) := by
    apply SSet.yonedaEquiv.injective; ext i; fin_cases i; rfl
  rw [h0, h1]
  have hnat := stdSimplex_opIso_inv_naturality.{u} (SimplexCategory.δ (0 : Fin 2))
  have hrev : SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 2)) =
      SimplexCategory.δ (1 : Fin 2) := by decide
  rw [hrev] at hnat
  rw [← Iso.eq_comp_inv, Category.assoc, hnat, Iso.hom_inv_id_assoc]

private theorem op_deltaOneOne_comp_opIso_local :
    opFunctor.map deltaOneOne.{u} ≫ (stdSimplex.opIso.{u} ⦋1⦌).hom =
      (stdSimplex.opIso.{u} ⦋0⦌).hom ≫ deltaOneZero.{u} := by
  have h0 : deltaOneZero.{u} = stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) := by
    apply SSet.yonedaEquiv.injective; ext i; fin_cases i; rfl
  have h1 : deltaOneOne.{u} = stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) := by
    apply SSet.yonedaEquiv.injective; ext i; fin_cases i; rfl
  rw [h0, h1]
  have hnat := stdSimplex_opIso_inv_naturality.{u} (SimplexCategory.δ (1 : Fin 2))
  have hrev : SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2)) =
      SimplexCategory.δ (0 : Fin 2) := by decide
  rw [hrev] at hnat
  rw [← Iso.eq_comp_inv, Category.assoc, hnat, Iso.hom_inv_id_assoc]

private theorem isQuasicategoryLeftAdjoint_of_strictCoreflection {A B : SSet.{u}}
    [A.Quasicategory] [B.Quasicategory]
    {F : A ⟶ B} {G : B ⟶ A} (hFG : F ≫ G = 𝟙 A)
    (ε : SSet.Homotopy (G ≫ F) (𝟙 B))
    (hLeft : (F ▷ (Δ[1] : SSet.{u})) ≫ ε.h = fst A (Δ[1] : SSet.{u}) ≫ F)
    (hRight : ε.h ≫ G = fst B (Δ[1] : SSet.{u}) ≫ G) :
    IsQuasicategoryLeftAdjoint F G := by
  let : A.op.Quasicategory := quasicategory_op
  let : B.op.Quasicategory := quasicategory_op
  let Fop : A.op ⟶ B.op := opFunctor.map F
  let Gop : B.op ⟶ A.op := opFunctor.map G
  let L : B.op ⟶ B.op := Gop ≫ Fop
  have hFopFF : SimplicialMap.IsFullyFaithful Fop :=
    isFullyFaithful_op_of_isFullyFaithful (isFullyFaithful_of_strictCoreflection hFG ε hLeft)
  let rev : B.op ⊗ (Δ[1] : SSet.{u}) ⟶ (B ⊗ (Δ[1] : SSet.{u})).op :=
    (B.op ◁ (stdSimplex.opIso.{u} ⦋1⦌).inv) ≫ (opProdIsoLocal B (Δ[1] : SSet.{u})).inv
  let hCyl : B.op ⊗ (Δ[1] : SSet.{u}) ⟶ B.op := rev ≫ opFunctor.map ε.h
  have hRevFst : rev ≫ opFunctor.map (fst B (Δ[1] : SSet.{u})) = fst B.op (Δ[1] : SSet.{u}) := by
    dsimp only [rev]
    rw [Category.assoc]
    have h1 : (opProdIsoLocal B (Δ[1] : SSet.{u})).inv ≫ opFunctor.map (fst B Δ[1]) =
        fst B.op Δ[1].op := by
      rw [← CartesianMonoidalCategory.lift_fst (opFunctor.map (fst B Δ[1]))
        (opFunctor.map (snd B Δ[1]))]
      exact Iso.inv_hom_id_assoc (opProdIsoLocal B Δ[1]) (fst B.op Δ[1].op)
    rw [h1, CartesianMonoidalCategory.whiskerLeft_fst]
  have hRevI0 : SSet.ι₀ ≫ rev = opFunctor.map SSet.ι₁ := by
    dsimp only [rev]
    rw [← Category.assoc, Iso.comp_inv_eq]
    apply CartesianMonoidalCategory.hom_ext
    · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
    · have hSnd : (opProdIsoLocal B Δ[1]).hom ≫ snd B.op Δ[1].op = opFunctor.map (snd B Δ[1]) :=
        CartesianMonoidalCategory.lift_snd _ _
      rw [Category.assoc, Category.assoc, hSnd, ← opFunctor.map_comp,
        CartesianMonoidalCategory.whiskerLeft_snd]
      have h0 : SSet.ι₀ ≫ snd B.op Δ[1] = stdSimplex.isTerminalObj₀.from B.op ≫ deltaOneZero.{u} := by
        change SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) = _
        rw [SSet.comp_const]
      have h1 : SSet.ι₁ ≫ snd B Δ[1] = stdSimplex.isTerminalObj₀.from B ≫ deltaOneOne.{u} := by
        change SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) = _
        rw [SSet.comp_const]
      rw [← Category.assoc, h0, h1, opFunctor.map_comp, Category.assoc,
        show deltaOneZero.{u} ≫ (stdSimplex.opIso.{u} ⦋1⦌).inv =
            (stdSimplex.opIso.{u} ⦋0⦌).inv ≫ opFunctor.map deltaOneOne.{u} by
          rw [Iso.comp_inv_eq, Category.assoc, op_deltaOneOne_comp_opIso_local, Iso.inv_hom_id_assoc],
        ← Category.assoc]
      congr 1
  have hRevI1 : SSet.ι₁ ≫ rev = opFunctor.map SSet.ι₀ := by
    dsimp only [rev]
    rw [← Category.assoc, Iso.comp_inv_eq]
    apply CartesianMonoidalCategory.hom_ext
    · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
    · have hSnd : (opProdIsoLocal B Δ[1]).hom ≫ snd B.op Δ[1].op = opFunctor.map (snd B Δ[1]) :=
        CartesianMonoidalCategory.lift_snd _ _
      rw [Category.assoc, Category.assoc, hSnd, ← opFunctor.map_comp,
        CartesianMonoidalCategory.whiskerLeft_snd]
      have h0 : SSet.ι₀ ≫ snd B Δ[1] = stdSimplex.isTerminalObj₀.from B ≫ deltaOneZero.{u} := by
        change SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) = _
        rw [SSet.comp_const]
      have h1 : SSet.ι₁ ≫ snd B.op Δ[1] = stdSimplex.isTerminalObj₀.from B.op ≫ deltaOneOne.{u} := by
        change SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) = _
        rw [SSet.comp_const]
      rw [← Category.assoc, h1, h0, opFunctor.map_comp, Category.assoc,
        show deltaOneOne.{u} ≫ (stdSimplex.opIso.{u} ⦋1⦌).inv =
            (stdSimplex.opIso.{u} ⦋0⦌).inv ≫ opFunctor.map deltaOneZero.{u} by
          rw [Iso.comp_inv_eq, Category.assoc, op_deltaOneZero_comp_opIso_local, Iso.inv_hom_id_assoc],
        ← Category.assoc]
      congr 1
  have hh0 : SSet.ι₀ ≫ hCyl = 𝟙 B.op := by
    dsimp only [hCyl]
    rw [← Category.assoc, hRevI0, ← opFunctor.map_comp, ε.h₁, opFunctor.map_id]
  have hh1 : SSet.ι₁ ≫ hCyl = L := by
    dsimp only [hCyl, L, Gop, Fop]
    rw [← Category.assoc, hRevI1, ← opFunctor.map_comp, ε.h₀, opFunctor.map_comp]
  let η : AdjunctionUnitTransformation Gop Fop := simplicialHomotopyOfCylinder hCyl hh0 hh1
  let ηLoc : LocalizationUnit L := simplicialHomotopyOfCylinder hCyl hh0 hh1
  have hCylL : hCyl ≫ L = fst B.op (Δ[1] : SSet.{u}) ≫ L := by
    calc hCyl ≫ L
        = rev ≫ (opFunctor.map ε.h ≫ Gop) ≫ Fop := by
          dsimp only [hCyl, L]; simp only [Category.assoc]
      _ = rev ≫ opFunctor.map (fst B (Δ[1] : SSet.{u}) ≫ G) ≫ Fop := by
          dsimp only [Gop]; rw [← opFunctor.map_comp, hRight]
      _ = (rev ≫ opFunctor.map (fst B (Δ[1] : SSet.{u}))) ≫ L := by
          rw [opFunctor.map_comp]; dsimp only [L, Gop]; simp only [Category.assoc]
      _ = fst B.op (Δ[1] : SSet.{u}) ≫ L := by rw [hRevFst]
  have hFopCyl : (Fop ▷ (Δ[1] : SSet.{u})) ≫ hCyl = fst A.op (Δ[1] : SSet.{u}) ≫ Fop := by
    have hNat : (Fop ▷ (Δ[1] : SSet.{u})) ≫ rev =
        ((A.op ◁ (stdSimplex.opIso.{u} ⦋1⦌).inv) ≫ (opProdIsoLocal A Δ[1]).inv) ≫
          opFunctor.map (F ▷ (Δ[1] : SSet.{u})) := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
    dsimp only [hCyl]
    rw [← Category.assoc, hNat, Category.assoc, ← opFunctor.map_comp, hLeft, opFunctor.map_comp,
      ← Category.assoc]
    have hRevFstA : ((A.op ◁ (stdSimplex.opIso.{u} ⦋1⦌).inv) ≫
        (opProdIsoLocal A Δ[1]).inv) ≫ opFunctor.map (fst A Δ[1]) = fst A.op Δ[1] := by
      rw [Category.assoc]
      have h1 : (opProdIsoLocal A Δ[1]).inv ≫ opFunctor.map (fst A Δ[1]) = fst A.op Δ[1].op := by
        rw [← CartesianMonoidalCategory.lift_fst (opFunctor.map (fst A Δ[1]))
          (opFunctor.map (snd A Δ[1]))]
        exact Iso.inv_hom_id_assoc (opProdIsoLocal A Δ[1]) (fst A.op Δ[1].op)
      rw [h1, CartesianMonoidalCategory.whiskerLeft_fst]
    rw [hRevFstA]
  have hWhisk : ηLoc.HasInvertibleWhiskerings := by
    intro x
    constructor
    · apply isIso_homMk_of_const_yoneda ((ηLoc.app x).map L) (L.app (op ⦋0⦌) x)
      have hEdge : SSet.yonedaEquiv.symm ((ηLoc.app x).map L).edge =
          SSet.yonedaEquiv.symm (ηLoc.app x).edge ≫ L := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        rfl
      have hYonApp : SSet.yonedaEquiv.symm (ηLoc.app x).edge =
          IntervalCorrespondence.intervalEdge x ≫ hCyl :=
        simplicialHomotopy_component_yoneda ηLoc x
      rw [hEdge, hYonApp, Category.assoc, hCylL, ← Category.assoc,
        CartesianMonoidalCategory.lift_fst, SSet.const_comp]
    · apply isIso_homMk_of_const_yoneda (ηLoc.app (L.app (op ⦋0⦌) x)) (L.app (op ⦋0⦌) x)
      have hYonApp : SSet.yonedaEquiv.symm (ηLoc.app (L.app (op ⦋0⦌) x)).edge =
          IntervalCorrespondence.intervalEdge (L.app (op ⦋0⦌) x) ≫ hCyl :=
        simplicialHomotopy_component_yoneda ηLoc (L.app (op ⦋0⦌) x)
      rw [hYonApp]
      have hLift : IntervalCorrespondence.intervalEdge (L.app (op ⦋0⦌) x) =
          IntervalCorrespondence.intervalEdge (Gop.app (op ⦋0⦌) x) ≫ (Fop ▷ (Δ[1] : SSet.{u})) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]; rfl
        · simp [IntervalCorrespondence.intervalEdge]
      rw [hLift, Category.assoc, hFopCyl, ← Category.assoc, CartesianMonoidalCategory.lift_fst,
        SSet.const_comp]
      rfl
  have hEtaUnit : η.IsUnit := by
    apply (HigherToposTheory.unit_iff_isIso_preHom hFopFF η).2
    intro x a
    have hLoc := ηLoc.isLocalizationMorphism_app hWhisk x
    have hMem : essentialImageProperty L (SSet.HomotopyCategory.mk (Fop.app (op ⦋0⦌) a)) := by
      refine ⟨SSet.HomotopyCategory.mk (Fop.app (op ⦋0⦌) a), ⟨eqToIso ?_⟩⟩
      have hFix : L.app (op ⦋0⦌) (Fop.app (op ⦋0⦌) a) = Fop.app (op ⦋0⦌) a := by
        have hEq : Fop ≫ L = Fop := by
          dsimp only [L, Fop, Gop]
          rw [← Category.assoc, ← opFunctor.map_comp, hFG, opFunctor.map_id, Category.id_comp]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hEq (op ⦋0⦌)) a
      exact congrArg SSet.HomotopyCategory.mk hFix
    exact HigherToposTheory.isIso_preHom_of_localizationMorphism _ _ hLoc _ hMem
  have hAdjOp : IsQuasicategoryLeftAdjoint Gop Fop :=
    (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation Gop Fop).2 ⟨η, hEtaUnit⟩
  have hAdjOpOp : IsQuasicategoryLeftAdjoint (opFunctor.map Fop) (opFunctor.map Gop) :=
    hAdjOp.op
  let : A.op.op.Quasicategory := quasicategory_op
  let : B.op.op.Quasicategory := quasicategory_op
  exact hAdjOpOp.of_endpointIso
    (SSet.opFunctorCompOpFunctorIso.app A).symm
    (SSet.opFunctorCompOpFunctorIso.app B).symm
    (SSet.opFunctorCompOpFunctorIso.inv.naturality F).symm
    (SSet.opFunctorCompOpFunctorIso.inv.naturality G).symm

private def joinAssoc (X Y Z : SSet.{u}) :
    simplicialJoin (simplicialJoin X Y) Z ≅ simplicialJoin X (simplicialJoin Y Z) :=
  simplicialJoinAssociator X Y Z

private theorem joinAssoc_naturality {X X' Y Y' Z Z' : SSet.{u}}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    simplicialJoinBifunctor.map (simplicialJoinBifunctor.map (f ×ₘ g) ×ₘ h) ≫
        (joinAssoc X' Y' Z').hom =
      (joinAssoc X Y Z).hom ≫
        simplicialJoinBifunctor.map (f ×ₘ simplicialJoinBifunctor.map (g ×ₘ h)) :=
  simplicialJoinAssociator_naturality f g h

private theorem joinInl_comp_joinAssoc (X Y Z : SSet.{u}) :
    simplicialJoinInl (simplicialJoin X Y) Z ≫ (joinAssoc X Y Z).hom =
      simplicialJoinBifunctor.map (𝟙 X ×ₘ simplicialJoinInl Y Z) :=
  simplicialJoinInl_comp_associator X Y Z

private theorem joinMapInr_comp_joinAssoc (X Y Z : SSet.{u}) :
    simplicialJoinBifunctor.map (simplicialJoinInr X Y ×ₘ 𝟙 Z) ≫ (joinAssoc X Y Z).hom =
      simplicialJoinInr X (simplicialJoin Y Z) :=
  simplicialJoinMapInr_comp_associator X Y Z

/-- Restricting an overcategory along the inclusion `K ⟶ K ⋆ Δ⁰` is a trivial Kan fibration
whenever the right-cone vertex is final in the target. -/
private theorem trivialKanFibrations_simplicialOvercategoryRestrict_rightCone
    {K C : SSet.{u}} (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C)
    (ht : IsFinal C (SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ p))) :
    trivialKanFibrations
      (simplicialOvercategoryRestrict (simplicialJoinInl K (Δ[0] : SSet.{u})) (p := p) rfl) := by
  let t : C _⦋0⦌ := SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ p)
  have hpt : simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ p = SSet.const t := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
  have hProj : trivialKanFibrations (simplicialOvercategoryProjection
      (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)) :=
    (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection t).1 ht
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hProj ⊢
  intro A B j hj
  let : Mono j := hj
  let jK : simplicialJoin A K ⟶ simplicialJoin B K :=
    simplicialJoinBifunctor.map (j ×ₘ 𝟙 K)
  let : Mono jK := simplicialJoin_map_mono j (𝟙 K)
  let r := simplicialOvercategoryRestrict (simplicialJoinInl K (Δ[0] : SSet.{u})) (p := p) rfl
  refine ⟨fun {a b} sq ↦ ?_⟩
  let aa := simplicialOvercategoryHomEquiv p A a
  let bb := simplicialOvercategoryHomEquiv (simplicialJoinInl K Δ[0] ≫ p) B b
  have hInrAssoc (X : SSet.{u}) :
      simplicialJoinInr (simplicialJoin X K) (Δ[0] : SSet.{u}) ≫
        (joinAssoc X K (Δ[0] : SSet.{u})).hom =
      simplicialJoinInr K (Δ[0] : SSet.{u}) ≫
        simplicialJoinInr X (simplicialJoin K (Δ[0] : SSet.{u})) := by
    have hNat : simplicialJoinInr K (Δ[0] : SSet.{u}) ≫
        simplicialJoinBifunctor.map (simplicialJoinInr X K ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
        simplicialJoinInr (simplicialJoin X K) (Δ[0] : SSet.{u}) := by
      simpa only [Category.id_comp] using
        simplicialJoinInr_naturality (simplicialJoinInr X K) (𝟙 (Δ[0] : SSet.{u}))
    rw [← hNat, Category.assoc, joinMapInr_comp_joinAssoc]
  let a' : simplicialJoin A K ⟶ simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C) :=
    (simplicialOvercategoryHomEquiv (SSet.const t) (simplicialJoin A K)).symm
      ⟨(joinAssoc A K Δ[0]).hom ≫ aa.val, by
        rw [← Category.assoc, hInrAssoc A, Category.assoc, aa.property, hpt]⟩
  have ha' : (simplicialOvercategoryHomEquiv (SSet.const t) (simplicialJoin A K) a').val =
      (joinAssoc A K Δ[0]).hom ≫ aa.val :=
    congrArg Subtype.val ((simplicialOvercategoryHomEquiv _ _).apply_symm_apply _)
  have hSq' : CommSq a' jK (simplicialOvercategoryProjection (SSet.const t)) bb.val := ⟨by
    rw [simplicialOvercategoryProjection_homEquiv, ha', ← Category.assoc, joinInl_comp_joinAssoc]
    have hComm := congrArg (fun k ↦ (simplicialOvercategoryHomEquiv _ A k).val) sq.w
    rw [simplicialOvercategoryHomEquiv_restrict, simplicialOvercategoryHomEquiv_naturality] at hComm
    exact hComm⟩
  let : hSq'.HasLift := (hProj jK inferInstance).sq_hasLift hSq'
  let l' : simplicialJoin B K ⟶ simplicialOvercategory (SSet.const t) := hSq'.lift
  let ll := simplicialOvercategoryHomEquiv (SSet.const t) (simplicialJoin B K) l'
  have hl'Left : jK ≫ l' = a' := hSq'.fac_left
  have hl'Right : l' ≫ simplicialOvercategoryProjection (SSet.const t) = bb.val := hSq'.fac_right
  have hJoinExt : simplicialJoinInr B (simplicialJoin K Δ[0]) ≫
      (joinAssoc B K Δ[0]).inv ≫ ll.val = p := by
    have hInrB : simplicialJoinInr B (simplicialJoin K Δ[0]) ≫
        (joinAssoc B K Δ[0]).inv =
        simplicialJoinBifunctor.map (simplicialJoinInr B K ×ₘ 𝟙 Δ[0]) := by
      rw [Iso.comp_inv_eq, joinMapInr_comp_joinAssoc]
    rw [← Category.assoc, hInrB]
    have hEq : simplicialJoinInr B K ≫ l' = simplicialJoinInr A K ≫ a' := by
      have hNat : simplicialJoinInr A K ≫ jK = simplicialJoinInr B K := by
        simpa only [jK, Category.id_comp] using simplicialJoinInr_naturality j (𝟙 K)
      rw [← hNat, Category.assoc, hl'Left]
    have hVal := congrArg (fun k ↦ (simplicialOvercategoryHomEquiv (SSet.const t) K k).val) hEq
    rw [simplicialOvercategoryHomEquiv_naturality, simplicialOvercategoryHomEquiv_naturality] at hVal
    refine hVal.trans ?_
    rw [ha', ← Category.assoc, joinMapInr_comp_joinAssoc, aa.property]
  let l : B ⟶ simplicialOvercategory p :=
    (simplicialOvercategoryHomEquiv p B).symm ⟨(joinAssoc B K Δ[0]).inv ≫ ll.val, hJoinExt⟩
  have hlVal : (simplicialOvercategoryHomEquiv p B l).val = (joinAssoc B K Δ[0]).inv ≫ ll.val :=
    congrArg Subtype.val ((simplicialOvercategoryHomEquiv p B).apply_symm_apply _)
  refine CommSq.HasLift.mk' ⟨l, ?_, ?_⟩
  · apply (simplicialOvercategoryHomEquiv p A).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_naturality, hlVal]
    have hNat := joinAssoc_naturality j (𝟙 K) (𝟙 (Δ[0] : SSet.{u}))
    have hNatInv : simplicialJoinBifunctor.map (j ×ₘ 𝟙 (simplicialJoin K Δ[0])) ≫
        (joinAssoc B K Δ[0]).inv =
        (joinAssoc A K Δ[0]).inv ≫ simplicialJoinBifunctor.map (jK ×ₘ 𝟙 Δ[0]) := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      have h2 : simplicialJoinBifunctor.map (j ×ₘ simplicialJoinBifunctor.map (𝟙 K ×ₘ 𝟙 Δ[0])) =
          simplicialJoinBifunctor.map (j ×ₘ 𝟙 (simplicialJoin K Δ[0])) := by
        rw [← prod_id, CategoryTheory.Functor.map_id]
      rw [← h2, ← hNat]
    rw [← Category.assoc, hNatInv, Category.assoc]
    have hLVal := congrArg (fun k ↦ (simplicialOvercategoryHomEquiv (SSet.const t) _ k).val) hl'Left
    rw [simplicialOvercategoryHomEquiv_naturality] at hLVal
    rw [hLVal, ha', Iso.inv_hom_id_assoc]
  · apply (simplicialOvercategoryHomEquiv (simplicialJoinInl K Δ[0] ≫ p) B).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_restrict, hlVal, ← Category.assoc]
    have hInlInv : simplicialJoinBifunctor.map (𝟙 B ×ₘ simplicialJoinInl K Δ[0]) ≫
        (joinAssoc B K Δ[0]).inv = simplicialJoinInl (simplicialJoin B K) Δ[0] := by
      rw [Iso.comp_inv_eq, joinInl_comp_joinAssoc]
    rw [hInlInv, ← simplicialOvercategoryProjection_homEquiv]
    exact hl'Right

/-- Dropping a final right-cone vertex from the indexing diagram does not affect whether a left
cone is a limit diagram. -/
private theorem isLimitDiagram_rightCone_iff_of_isFinal {K C : SSet.{u}}
    (q : simplicialJoin (Δ[0] : SSet.{u}) (simplicialJoin K (Δ[0] : SSet.{u})) ⟶ C)
    (ht : IsFinal C (SSet.yonedaEquiv
      (simplicialJoinInr K (Δ[0] : SSet.{u}) ≫
        simplicialJoinInr (Δ[0] : SSet.{u}) (simplicialJoin K (Δ[0] : SSet.{u})) ≫ q))) :
    IsLimitDiagram q ↔
      IsLimitDiagram (simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ simplicialJoinInl K (Δ[0] : SSet.{u})) ≫ q) := by
  let p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C :=
    simplicialJoinInr (Δ[0] : SSet.{u}) (simplicialJoin K (Δ[0] : SSet.{u})) ≫ q
  let r := simplicialOvercategoryRestrict (simplicialJoinInl K (Δ[0] : SSet.{u})) (p := p) rfl
  have hr : trivialKanFibrations r :=
    trivialKanFibrations_simplicialOvercategoryRestrict_rightCone p ht
  let v : (simplicialOvercategory p) _⦋0⦌ := (simplicialOvercategoryVertexEquiv p).symm ⟨q, rfl⟩
  let v' : (simplicialOvercategory (simplicialJoinInl K Δ[0] ≫ p)) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv (simplicialJoinInl K Δ[0] ≫ p)).symm
      ⟨simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ simplicialJoinInl K Δ[0]) ≫ q, by
        rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc]⟩
  have hApp : r.app (op ⦋0⦌) v = v' := by
    apply (simplicialOvercategoryVertexEquiv _).injective
    apply Subtype.ext
    dsimp only [v']
    rw [Equiv.apply_symm_apply, simplicialOvercategoryVertexEquiv_apply_val]
    have hYon : SSet.yonedaEquiv.symm (r.app (op ⦋0⦌) v) = SSet.yonedaEquiv.symm v ≫ r := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [hYon, simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
      Equiv.apply_symm_apply]
  have hFin := Chapter5.ArrowLimits.isFinal_iff_of_trivialKanFibrations r hr v
  rw [hApp] at hFin
  have hL : IsInfinityLimit p v ↔ IsLimitDiagram q := by
    rw [isInfinityLimit_iff_isLimitDiagram]
    dsimp only [v]
    rw [Equiv.apply_symm_apply]
  have hR : IsInfinityLimit (simplicialJoinInl K Δ[0] ≫ p) v' ↔
      IsLimitDiagram (simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ simplicialJoinInl K Δ[0]) ≫ q) := by
    rw [isInfinityLimit_iff_isLimitDiagram]
    dsimp only [v']
    rw [Equiv.apply_symm_apply]
  exact hL.symm.trans (hFin.trans hR)

/-- Transporting `IsLimitDiagram` along an isomorphism of indexing simplicial sets. -/
private theorem isLimitDiagram_of_iso {K K' C : SSet.{u}} (e : K ≅ K')
    (q : simplicialJoin (Δ[0] : SSet.{u}) K' ⟶ C) :
    IsLimitDiagram (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ e.hom) ≫ q) ↔
      IsLimitDiagram q := by
  let p' : K' ⟶ C := simplicialJoinInr (Δ[0] : SSet.{u}) K' ≫ q
  let r := simplicialOvercategoryRestrict e.hom (p := p') rfl
  let rInv := simplicialOvercategoryRestrict e.inv (p := e.hom ≫ p') (by
    rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp])
  have hrIso : IsIso r := by
    refine ⟨rInv, ?_, ?_⟩
    · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
      apply (SSet.yonedaEquiv (X := simplicialOvercategory p')).symm.injective
      apply (simplicialOvercategoryHomEquiv p' Δ[d.unop.len]).injective
      apply Subtype.ext
      have hYon : SSet.yonedaEquiv.symm ((r ≫ rInv).app d x) =
          SSet.yonedaEquiv.symm x ≫ r ≫ rInv := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rw [hYon, ← Category.assoc, simplicialOvercategoryHomEquiv_restrict,
        simplicialOvercategoryHomEquiv_restrict, ← Category.assoc,
        ← CategoryTheory.Functor.map_comp, prod_comp, Category.comp_id, Iso.inv_hom_id,
        ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
      rfl
    · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
      apply (SSet.yonedaEquiv (X := simplicialOvercategory (e.hom ≫ p'))).symm.injective
      apply (simplicialOvercategoryHomEquiv (e.hom ≫ p') Δ[d.unop.len]).injective
      apply Subtype.ext
      have hYon : SSet.yonedaEquiv.symm ((rInv ≫ r).app d x) =
          SSet.yonedaEquiv.symm x ≫ rInv ≫ r := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rw [hYon, ← Category.assoc (SSet.yonedaEquiv.symm x)]
      have h1 := simplicialOvercategoryHomEquiv_restrict (p := p') (r := e.hom ≫ p')
        e.hom rfl (SSet.yonedaEquiv.symm x ≫ rInv)
      have h2 := simplicialOvercategoryHomEquiv_restrict (p := e.hom ≫ p') (r := p')
        e.inv (by rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]) (SSet.yonedaEquiv.symm x)
      rw [h1, h2, ← Category.assoc, ← CategoryTheory.Functor.map_comp, prod_comp, Category.comp_id]
      have hId : simplicialJoinBifunctor.map (𝟙 Δ[d.unop.len] ×ₘ (e.hom ≫ e.inv)) = 𝟙 _ := by
        rw [Iso.hom_inv_id, ← prod_id, CategoryTheory.Functor.map_id]
      rw [hId, Category.id_comp]
      rfl
  let v : (simplicialOvercategory p') _⦋0⦌ := (simplicialOvercategoryVertexEquiv p').symm ⟨q, rfl⟩
  let v' : (simplicialOvercategory (e.hom ≫ p')) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv (e.hom ≫ p')).symm
      ⟨simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ e.hom) ≫ q, by
        rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc]⟩
  have hApp : r.app (op ⦋0⦌) v = v' := by
    apply (simplicialOvercategoryVertexEquiv _).injective
    apply Subtype.ext
    dsimp only [v']
    rw [Equiv.apply_symm_apply, simplicialOvercategoryVertexEquiv_apply_val]
    have hYon : SSet.yonedaEquiv.symm (r.app (op ⦋0⦌) v) = SSet.yonedaEquiv.symm v ≫ r := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [hYon, simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
      Equiv.apply_symm_apply]
  have hTriv : trivialKanFibrations r := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    intro _ _ _ _
    infer_instance
  have hFin := Chapter5.ArrowLimits.isFinal_iff_of_trivialKanFibrations r hTriv v
  rw [hApp] at hFin
  have hL : IsInfinityLimit p' v ↔ IsLimitDiagram q := by
    rw [isInfinityLimit_iff_isLimitDiagram]
    dsimp only [v]
    rw [Equiv.apply_symm_apply]
  have hR : IsInfinityLimit (e.hom ≫ p') v' ↔
      IsLimitDiagram (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ e.hom) ≫ q) := by
    rw [isInfinityLimit_iff_isLimitDiagram]
    dsimp only [v']
    rw [Equiv.apply_symm_apply]
  exact hR.symm.trans (hFin.symm.trans hL)

/-- Constant cones over weakly contractible diagrams are limit diagrams in any quasicategory. -/
private theorem isLimitDiagram_const_of_isWeaklyContractible {K C : SSet.{u}} [C.Quasicategory]
    (hK : IsWeaklyContractible K) (c : C _⦋0⦌) :
    IsLimitDiagram (SSet.const c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) := by
  let p : K ⟶ C := SSet.const c
  let pBar : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C := SSet.const c
  have hExt : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ pBar = p := SSet.comp_const _ _
  have hCone := (isLimitCone_iff_forall_isIso_edge_of_isWeaklyContractible hK p
    (isIso_homMk_const_edge c) pBar hExt).2 (isIso_homMk_const_edge c)
  let v : (simplicialOvercategory p) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv p).symm ⟨pBar, hExt⟩
  have hIsoV : (simplicialOvercategoryIsoShared p).hom.app (op ⦋0⦌) v =
      (LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv p ⦋0⦌).symm
        ⟨pBar, hExt⟩ := by
    apply (LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv p ⦋0⦌).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    let adj := LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction K
    let eAdj := adj.homEquiv (Δ[0] : SSet.{u}) (Under.mk p)
    let g : (Δ[0] : SSet.{u}) ⟶ LeanFormalizations.Quasicategories.leftJoinExtensions p :=
      SSet.yonedaEquiv.symm v ≫ (simplicialOvercategoryIsoShared p).hom
    let a := eAdj.symm g
    have hApp := LeanFormalizations.Quasicategories.simplicialJoinUnderRight_homEquiv_app_right
      a (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))
    have hEA : eAdj a = g := eAdj.apply_symm_apply g
    have hGApp : g.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) =
        (simplicialOvercategoryIsoShared p).hom.app (op ⦋0⦌) v := by
      have h1 : SSet.yonedaEquiv g = (simplicialOvercategoryIsoShared p).hom.app (op ⦋0⦌) v := by
        dsimp only [g]
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact h1
    change ((simplicialOvercategoryIsoShared p).hom.app (op ⦋0⦌) v).right = pBar
    have hStep1 : ((simplicialOvercategoryIsoShared p).hom.app (op ⦋0⦌) v).right =
        ((((LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction K).homEquiv
          (Δ[0] : SSet.{u}) (Under.mk p)) a).app (op ⦋0⦌)
          (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))).right :=
      (congrArg Under.Hom.right hGApp.symm).trans
        (congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ LeanFormalizations.Quasicategories.leftJoinExtensions p ↦
          (f.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))).right) hEA.symm)
    rw [hStep1, hApp, Equiv.symm_apply_apply, ← prod_id, CategoryTheory.Functor.map_id]
    have hIdA : (𝟙 (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.obj (Δ[0], K)) :
        ((LeanFormalizations.Quasicategories.simplicialJoinUnderRight K).obj Δ[0]).right ⟶ _) ≫
        a.right = a.right := Category.id_comp a.right
    exact hIdA.trans
      ((simplicialOvercategoryIsoShared_homEquiv p (SSet.yonedaEquiv.symm v)).trans
        (by rw [← simplicialOvercategoryVertexEquiv_apply_val, Equiv.apply_symm_apply]))
  have hLim : IsInfinityLimit p v :=
    (isInfinityLimit_iff_isLimitCone p v).2 (hIsoV.symm ▸ hCone)
  have hDiag : IsLimitDiagram (simplicialOvercategoryVertexEquiv p v).val :=
    (isInfinityLimit_iff_isLimitDiagram p v).1 hLim
  rwa [Equiv.apply_symm_apply] at hDiag

section
open Classical

/-- Order-preserving inverse image map `π⁻¹ : Opens PUnit →o Opens X` sending `⊥ ↦ ⊥` and
nonempty opens to `⊤`. -/
@[expose] def piInv (X : Type u) [TopologicalSpace X] : Opens PUnit.{u + 1} →o Opens X where
  toFun U := if U = ⊥ then ⊥ else ⊤
  monotone' U V hUV := by
    change (if U = ⊥ then (⊥ : Opens X) else ⊤) ≤ if V = ⊥ then ⊥ else ⊤
    by_cases hU : U = ⊥
    · rw [ite_eq_left hU]; exact bot_le
    · have hV : V ≠ ⊥ := fun h ↦ hU (le_bot_iff.1 (h ▸ hUV))
      rw [ite_eq_right hU, ite_eq_right hV]

/-- Order-preserving map `Opens X →o Opens PUnit` sending `⊥ ↦ ⊥` and nonempty opens to `⊤`. -/
@[expose] def irreducibleMap (X : Type u) [TopologicalSpace X] : Opens X →o Opens PUnit.{u + 1} where
  toFun U := if U = ⊥ then ⊥ else ⊤
  monotone' U V hUV := by
    change (if U = ⊥ then (⊥ : Opens PUnit.{u + 1}) else ⊤) ≤ if V = ⊥ then ⊥ else ⊤
    by_cases hU : U = ⊥
    · rw [ite_eq_left hU]; exact bot_le
    · have hV : V ≠ ⊥ := fun h ↦ hU (le_bot_iff.1 (h ▸ hUV))
      rw [ite_eq_right hU, ite_eq_right hV]

private theorem piInv_bot (X : Type u) [TopologicalSpace X] :
    piInv X (⊥ : Opens PUnit.{u + 1}) = ⊥ := by
  change (if (⊥ : Opens PUnit.{u + 1}) = ⊥ then (⊥ : Opens X) else ⊤) = ⊥
  rw [ite_eq_left rfl]

private theorem irreducibleMap_bot (X : Type u) [TopologicalSpace X] :
    irreducibleMap X (⊥ : Opens X) = ⊥ := by
  change (if (⊥ : Opens X) = ⊥ then (⊥ : Opens PUnit.{u + 1}) else ⊤) = ⊥
  rw [ite_eq_left rfl]

private theorem irreducibleMap_of_ne_bot {X : Type u} [TopologicalSpace X] {U : Opens X}
    (hU : U ≠ ⊥) : irreducibleMap X U = ⊤ := by
  change (if U = ⊥ then (⊥ : Opens PUnit.{u + 1}) else ⊤) = ⊤
  rw [ite_eq_right hU]

end

private theorem irreducibleMap_piInv (X : Type u) [TopologicalSpace X] [Nonempty X]
    (U : Opens PUnit.{u + 1}) : irreducibleMap X (piInv X U) = U := by
  classical
  by_cases hU : U = ⊥
  · subst hU; rw [piInv_bot, irreducibleMap_bot]
  · have hUTop : U = ⊤ := by
      ext p; simp only [Opens.coe_top, Set.mem_univ, iff_true]
      obtain ⟨q, hq⟩ : (U : Set PUnit.{u + 1}).Nonempty := by
        by_contra hne; rw [Set.not_nonempty_iff_eq_empty] at hne; exact hU (Opens.ext hne)
      cases p; cases q; exact hq
    have hTopNe : (⊤ : Opens X) ≠ ⊥ := by
      intro h
      obtain ⟨x⟩ := ‹Nonempty X›
      have : x ∈ (⊥ : Opens X) := h ▸ trivial
      exact this
    subst hUTop
    have hPUnitNe : (⊤ : Opens PUnit.{u + 1}) ≠ ⊥ := by
      intro h
      have : PUnit.unit ∈ (⊥ : Opens PUnit.{u + 1}) := h ▸ trivial
      exact this
    have hPiTop : piInv X (⊤ : Opens PUnit.{u + 1}) = ⊤ := by
      change (if (⊤ : Opens PUnit.{u + 1}) = ⊥ then (⊥ : Opens X) else ⊤) = ⊤
      rw [ite_eq_right hPUnitNe]
    rw [hPiTop, irreducibleMap_of_ne_bot hTopNe]

private theorem le_piInv_irreducibleMap (X : Type u) [TopologicalSpace X] (U : Opens X) :
    U ≤ piInv X (irreducibleMap X U) := by
  classical
  by_cases hU : U = ⊥
  · subst hU; exact bot_le
  · have hPUnitNe : (⊤ : Opens PUnit.{u + 1}) ≠ ⊥ := by
      intro h
      have : PUnit.unit ∈ (⊥ : Opens PUnit.{u + 1}) := h ▸ trivial
      exact this
    rw [irreducibleMap_of_ne_bot hU]
    change U ≤ if (⊤ : Opens PUnit.{u + 1}) = ⊥ then (⊥ : Opens X) else ⊤
    rw [ite_eq_right hPUnitNe]
    exact le_top

private theorem piInv_irreducibleMap_piInv (X : Type u) [TopologicalSpace X] [Nonempty X]
    (U : Opens PUnit.{u + 1}) : piInv X (irreducibleMap X (piInv X U)) = piInv X U := by
  rw [irreducibleMap_piInv]

private theorem irreducibleMap_piInv_irreducibleMap (X : Type u) [TopologicalSpace X] [Nonempty X]
    (U : Opens X) : irreducibleMap X (piInv X (irreducibleMap X U)) = irreducibleMap X U :=
  irreducibleMap_piInv X (irreducibleMap X U)

private def piInvOp (X : Type u) [TopologicalSpace X] :
    LiftedOpensOp.{u, v} PUnit.{u + 1} ⥤ LiftedOpensOp.{u, v} X where
  obj a := LiftedOpensOp.of.{u, v} (piInv X a.down.unop)
  map {a b} f := homOfLE (show LiftedOpensOp.of.{u, v} (piInv X a.down.unop) ≤
      LiftedOpensOp.of.{u, v} (piInv X b.down.unop) from
    (piInv X).monotone (leOfHom (X := LiftedOpensOp.{u, v} PUnit.{u + 1}) f))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Induced functor `LiftedOpensOp X ⥤ LiftedOpensOp PUnit` from `irreducibleMap`. -/
@[expose] def irreducibleMapOp (X : Type u) [TopologicalSpace X] :
    LiftedOpensOp.{u, v} X ⥤ LiftedOpensOp.{u, v} PUnit.{u + 1} where
  obj a := LiftedOpensOp.of.{u, v} (irreducibleMap X a.down.unop)
  map {a b} f := homOfLE (show LiftedOpensOp.of.{u, v} (irreducibleMap X a.down.unop) ≤
      LiftedOpensOp.of.{u, v} (irreducibleMap X b.down.unop) from
    (irreducibleMap X).monotone (leOfHom (X := LiftedOpensOp.{u, v} X) f))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private def piInvSSet (X : Type u) [TopologicalSpace X] :
    (SSet.uliftFunctor.{v, u}).obj (nerve (Opens PUnit.{u + 1})).op ⟶
      (SSet.uliftFunctor.{v, u}).obj (nerve (Opens X)).op :=
  (uliftNerveOpensOpIso.{u, v} PUnit.{u + 1}).inv ≫
    nerveMap (piInvOp.{u, v} X) ≫
    (uliftNerveOpensOpIso.{u, v} X).hom

/-- Simplicial map on lifted opposite nerves of open sets induced by `irreducibleMap`. -/
def irreducibleMapSSet (X : Type u) [TopologicalSpace X] :
    (SSet.uliftFunctor.{v, u}).obj (nerve (Opens X)).op ⟶
      (SSet.uliftFunctor.{v, u}).obj (nerve (Opens PUnit.{u + 1})).op :=
  (uliftNerveOpensOpIso.{u, v} X).inv ≫
    nerveMap (irreducibleMapOp.{u, v} X) ≫
    (uliftNerveOpensOpIso.{u, v} PUnit.{u + 1}).hom

private theorem piInvSSet_comp_irreducibleMapSSet (X : Type u) [TopologicalSpace X] [Nonempty X] :
    piInvSSet.{u, v} X ≫ irreducibleMapSSet.{u, v} X = 𝟙 _ := by
  dsimp only [piInvSSet, irreducibleMapSSet]
  rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
  have hComp : piInvOp.{u, v} X ⋙ irreducibleMapOp.{u, v} X =
      𝟭 (LiftedOpensOp.{u, v} PUnit.{u + 1}) :=
    CategoryTheory.Functor.ext
      (fun a ↦ by
        cases a with | up ao =>
        cases ao with | op U =>
        exact congrArg ULift.up (congrArg op (irreducibleMap_piInv X U)))
      (fun _ _ _ ↦ Subsingleton.elim _ _)
  have hNerve : nerveMap (piInvOp.{u, v} X) ≫ nerveMap (irreducibleMapOp.{u, v} X) = 𝟙 _ := by
    change nerveMap (piInvOp.{u, v} X ⋙ irreducibleMapOp.{u, v} X) = 𝟙 _
    rw [hComp]; rfl
  rw [← Category.assoc (nerveMap _), hNerve, Category.id_comp, Iso.inv_hom_id]

/-- Pushforward on presheaves along the unique map `π : X ⟶ *`. -/
def piStarLowerPresheaves (X : Type u) [TopologicalSpace X] (C : SSet.{max u v}) :
    presheavesWith.{v, u} C (nerve (Opens X)) ⟶
      presheavesWith.{v, u} C (nerve (Opens PUnit.{u + 1})) :=
  (MonoidalClosed.pre (piInvSSet.{u, v} X)).app C

/-- Pullback on presheaves along `irreducibleMap : Opens X →o Opens PUnit`. -/
def piStarUpperPresheaves (X : Type u) [TopologicalSpace X] (C : SSet.{max u v}) :
    presheavesWith.{v, u} C (nerve (Opens PUnit.{u + 1})) ⟶
      presheavesWith.{v, u} C (nerve (Opens X)) :=
  (MonoidalClosed.pre (irreducibleMapSSet.{u, v} X)).app C

private theorem vertexEquiv_pre_app {A B C : SSet.{u}} (φ : A ⟶ B)
    (F : ((ihom B).obj C) _⦋0⦌) :
    functorSimplicialSetVertexEquiv A C (((MonoidalClosed.pre φ).app C).app (op ⦋0⦌) F) =
      φ ≫ functorSimplicialSetVertexEquiv B C F := by
  have hYon : SSet.yonedaEquiv.symm (((MonoidalClosed.pre φ).app C).app (op ⦋0⦌) F) =
      SSet.yonedaEquiv.symm F ≫ (MonoidalClosed.pre φ).app C := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  let e := SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit
  change ((Iso.refl A ⊗ᵢ e) ≪≫ ρ_ A).inv ≫
      uncurry (SSet.yonedaEquiv.symm (((MonoidalClosed.pre φ).app C).app (op ⦋0⦌) F)) =
    φ ≫ ((Iso.refl B ⊗ᵢ e) ≪≫ ρ_ B).inv ≫ uncurry (SSet.yonedaEquiv.symm F)
  rw [hYon]
  have hPre : uncurry (SSet.yonedaEquiv.symm F ≫ (MonoidalClosed.pre φ).app C) =
      (φ ▷ Δ[0]) ≫ uncurry (SSet.yonedaEquiv.symm F) := by
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre]
    have hEq : (A ◁ SSet.yonedaEquiv.symm F) ≫ (φ ▷ (ihom B).obj C) =
        (φ ▷ Δ[0]) ≫ (B ◁ SSet.yonedaEquiv.symm F) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [← Category.assoc, hEq, Category.assoc]
    rfl
  rw [hPre, ← Category.assoc, ← Category.assoc]
  congr 1

/-- Action of `piStarUpperPresheaves` on 0-simplices via `functorSimplicialSetVertexEquiv`. -/
theorem vertexEquiv_piStarUpperPresheaves (X : Type u) [TopologicalSpace X]
    (C : SSet.{max u v})
    (F : (presheavesWith.{v, u} C (nerve (Opens PUnit.{u + 1}))) _⦋0⦌) :
    functorSimplicialSetVertexEquiv _ C ((piStarUpperPresheaves.{u, v} X C).app (op ⦋0⦌) F) =
      irreducibleMapSSet.{u, v} X ≫ functorSimplicialSetVertexEquiv _ C F :=
  vertexEquiv_pre_app (irreducibleMapSSet.{u, v} X) F

/-- Unfolding `irreducibleMapSSet` in terms of `uliftNerveOpensOpIso` and `irreducibleMapOp`. -/
theorem irreducibleMapSSet_eq (X : Type u) [TopologicalSpace X] :
    irreducibleMapSSet.{u, v} X =
      (uliftNerveOpensOpIso.{u, v} X).inv ≫
        nerveMap (irreducibleMapOp.{u, v} X) ≫
        (uliftNerveOpensOpIso.{u, v} PUnit.{u + 1}).hom := by
  unfold irreducibleMapSSet
  rfl

private theorem isSpaceSheaf_piStarLowerPresheaves {X : Type u} [TopologicalSpace X]
    {C : SSet.{max u v}} [C.Quasicategory]
    (F : (SSet.uliftFunctor.{v, u}).obj (nerve (Opens X)).op ⟶ C) (hF : IsSpaceSheaf F) :
    IsSpaceSheaf (piInvSSet.{u, v} X ≫ F) := by
  rw [isSpaceSheaf_punit_iff_isFinal_bot]
  have hEmpty := hF (⊥ : Opens X) (OpenSieve.empty X) (OpenSieve.empty_isCovering X)
  have hIsEmpty : IsEmpty ((nerve (OpenSieve.empty X).LiftedOpPoset.{u, v}) _⦋0⦌) :=
    ⟨fun c ↦ c.obj 0 |>.property⟩
  have hFin := (isLimitDiagram_of_empty hIsEmpty (sieveCone (OpenSieve.empty X) F)).1 hEmpty
  have hEq1 : SSet.yonedaEquiv
      (simplicialJoinInl (Δ[0] : SSet.{max u v}) _ ≫ sieveCone (OpenSieve.empty X) F) =
      presheafEval F (⊥ : Opens X) := by
    dsimp only [sieveCone, presheafEval]
    rw [← Category.assoc, ← Category.assoc, sieveLeftCone_inl, SSet.const_comp, SSet.const_comp,
      SSet.yonedaEquiv_const]
  rw [hEq1] at hFin
  have hEq2 : presheafEval (piInvSSet.{u, v} X ≫ F) (⊥ : Opens PUnit.{u + 1}) =
      presheafEval F (⊥ : Opens X) := by
    dsimp only [presheafEval, piInvSSet]
    have hInv := ConcreteCategory.congr_hom
      (NatTrans.congr_app (uliftNerveOpensOpIso.{u, v} PUnit.{u + 1}).hom_inv_id (op ⦋0⦌))
      (liftedOpensVertex.{u, v} (⊥ : Opens PUnit.{u + 1}))
    change F.app (op ⦋0⦌) ((uliftNerveOpensOpIso.{u, v} X).hom.app (op ⦋0⦌)
      ((nerveMap (piInvOp.{u, v} X)).app (op ⦋0⦌)
        (((uliftNerveOpensOpIso.{u, v} PUnit.{u + 1}).hom ≫
          (uliftNerveOpensOpIso.{u, v} PUnit.{u + 1}).inv).app (op ⦋0⦌)
            (liftedOpensVertex.{u, v} (⊥ : Opens PUnit.{u + 1}))))) = _
    rw [hInv]
    congr 2
    exact ComposableArrows.ext₀ (congrArg ULift.up (congrArg op (piInv_bot X)))
  rwa [hEq2]

private theorem isSpaceSheaf_piStarUpperPresheaves {X : Type u} [TopologicalSpace X]
    [IrreducibleSpace X] {C : SSet.{max u v}} [C.Quasicategory]
    (F : (SSet.uliftFunctor.{v, u}).obj (nerve (Opens PUnit.{u + 1})).op ⟶ C)
    (hF : IsSpaceSheaf F) :
    IsSpaceSheaf (irreducibleMapSSet.{u, v} X ≫ F) := by
  have hBotFin : IsFinal C (presheafEval F (⊥ : Opens PUnit.{u + 1})) :=
    (isSpaceSheaf_punit_iff_isFinal_bot F).1 hF
  intro U S hCov
  have hConeEq : sieveCone S (irreducibleMapSSet.{u, v} X ≫ F) =
      sieveLeftCone.{u, v} S ≫ nerveMap (irreducibleMapOp.{u, v} X) ≫
        (uliftNerveOpensOpIso.{u, v} PUnit.{u + 1}).hom ≫ F := by
    dsimp only [sieveCone, irreducibleMapSSet]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [hConeEq]
  let G : nerve (LiftedOpensOp.{u, v} PUnit.{u + 1}) ⟶ C :=
    (uliftNerveOpensOpIso.{u, v} PUnit.{u + 1}).hom ≫ F
  by_cases hU : U = ⊥
  · subst hU
    by_cases hMem : (⊥ : Opens X) ∈ S.carrier
    · have hBot : ∀ p : S.LiftedOpPoset.{u, v},
          (⟨ULift.up (op (⊥ : Opens X)), hMem⟩ : S.LiftedOpPoset.{u, v}) ≤ p := by
        intro p
        change p.val.down.unop ≤ ⊥
        exact S.le_top _ p.property
      let fInc : S.LiftedOpPoset.{u, v} ⥤ LiftedOpensOp.{u, v} X := (Subtype.mono_coe _).functor
      let qF : Join (ULift.{max u v} (Fin (0 + 1))) S.LiftedOpPoset.{u, v} ⥤
          S.LiftedOpPoset.{u, v} :=
        { obj := fun x ↦ match x with
            | Join.left _ => ⟨ULift.up (op ⊥), hMem⟩
            | Join.right V => V
          map := fun {a b} f ↦ match a, b, f with
            | Join.left _, Join.left _, _ => 𝟙 _
            | Join.left _, Join.right V, _ => homOfLE (hBot V)
            | Join.right V, Join.right W, g => homOfLE (leOfHom (g.down : V ⟶ W))
          map_id := fun a ↦ by cases a <;> exact Subsingleton.elim _ _
          map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
      let q : simplicialJoin (Δ[0] : SSet.{max u v}) (nerve S.LiftedOpPoset.{u, v}) ⟶
          nerve S.LiftedOpPoset.{u, v} :=
        simplicialJoinBifunctor.map ((stdSimplex.isoNerve 0).hom ×ₘ 𝟙 _) ≫
          (nerveJoinIso (ULift.{max u v} (Fin (0 + 1))) S.LiftedOpPoset.{u, v}).inv ≫
          nerveMap qF
      let vBot : (nerve S.LiftedOpPoset.{u, v}) _⦋0⦌ :=
        ComposableArrows.mk₀ (⟨ULift.up (op ⊥), hMem⟩ : S.LiftedOpPoset.{u, v})
      have hqInl : simplicialJoinInl _ _ ≫ q = SSet.const vBot := by
        dsimp only [q]
        have hInl := reassoc_of% (nerveJoinIso_inl (ULift.{max u v} (Fin (0 + 1))) S.LiftedOpPoset.{u, v})
        rw [← Category.assoc, ← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
          Category.assoc]
        erw [hInl]
        apply (SSet.yonedaEquiv (X := nerve S.LiftedOpPoset.{u, v})).injective
        rw [SSet.yonedaEquiv_const]
        exact ComposableArrows.ext₀ rfl
      have hqInr : simplicialJoinInr _ _ ≫ q = 𝟙 _ := by
        dsimp only [q]
        have hInr := reassoc_of% (nerveJoinIso_inr (ULift.{max u v} (Fin (0 + 1))) S.LiftedOpPoset.{u, v})
        rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
        erw [hInr]
        change nerveMap (Join.inclRight _ _ ⋙ qF) = 𝟙 _
        have : Join.inclRight _ _ ⋙ qF = 𝟭 S.LiftedOpPoset.{u, v} :=
          CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
        rw [this]; rfl
      have hFac : sieveLeftCone.{u, v} S ≫ nerveMap (irreducibleMapOp.{u, v} X) ≫ G =
          q ≫ (nerveMap fInc ≫ nerveMap (irreducibleMapOp.{u, v} X) ≫ G) := by
        dsimp only [sieveLeftCone, q]
        have hComp : qF ⋙ fInc = sieveJoinFunctor S :=
          CategoryTheory.Functor.ext (fun a ↦ by cases a <;> rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
        have hNerve : nerveMap qF ≫ nerveMap fInc = nerveMap (sieveJoinFunctor S) := by
          change nerveMap (qF ⋙ fInc) = nerveMap (sieveJoinFunctor S)
          exact congrArg nerveMap hComp
        simp only [Category.assoc]
        rw [← Category.assoc (nerveMap qF) (nerveMap fInc), hNerve]
      rw [hFac]
      exact isLimitDiagram_initialPosetCone hBot q hqInl hqInr _
    · have hIsEmpty : IsEmpty ((nerve S.LiftedOpPoset.{u, v}) _⦋0⦌) := by
        refine ⟨fun c ↦ ?_⟩
        have hLe : (c.obj 0).val.down.unop ≤ ⊥ := S.le_top _ (c.obj 0).property
        have hEq : (c.obj 0).val.down.unop = ⊥ := le_bot_iff.1 hLe
        have hIn : (⊥ : Opens X) ∈ S.carrier :=
          Eq.subst (motive := fun V ↦ V ∈ S.carrier) hEq (c.obj 0).property
        exact hMem hIn
      apply (isLimitDiagram_of_empty hIsEmpty _).2
      have hEval : SSet.yonedaEquiv
          (simplicialJoinInl (Δ[0] : SSet.{max u v}) (nerve S.LiftedOpPoset.{u, v}) ≫
            sieveLeftCone.{u, v} S ≫ nerveMap (irreducibleMapOp.{u, v} X) ≫ G) =
          presheafEval F (⊥ : Opens PUnit.{u + 1}) := by
        rw [← Category.assoc, ← Category.assoc, sieveLeftCone_inl, SSet.const_comp,
          SSet.const_comp, SSet.yonedaEquiv_const]
        dsimp only [G, presheafEval]
        change F.app (op ⦋0⦌) ((uliftNerveOpensOpIso.{u, v} PUnit.{u + 1}).hom.app (op ⦋0⦌)
          ((nerveMap (irreducibleMapOp.{u, v} X)).app (op ⦋0⦌) (liftedOpensVertex.{u, v} (⊥ : Opens X)))) = _
        congr 2
        exact ComposableArrows.ext₀ (congrArg ULift.up (congrArg op (irreducibleMap_bot X)))
      rwa [hEval]
  · -- Nonempty open set `U ≠ ⊥`: restrict to the nonempty open subsets `S₀ ⊆ S`.
    let S₀ : Type (max u v) := {V : S.LiftedOpPoset.{u, v} // V.val.down.unop ≠ ⊥}
    have hNonemptyS₀ : Nonempty S₀ := by
      obtain ⟨x, hx⟩ : (U : Set X).Nonempty := by
        by_contra hne; rw [Set.not_nonempty_iff_eq_empty] at hne; exact hU (Opens.ext hne)
      obtain ⟨V, hVS, hxV⟩ := hCov x hx
      have hVne : V ≠ ⊥ := fun h ↦ by
        have : x ∈ (⊥ : Opens X) := h ▸ hxV
        exact this
      exact ⟨⟨⟨ULift.up (op V), hVS⟩, hVne⟩⟩
    have hFiltered : CategoryTheory.IsFiltered S₀ :=
      { toIsFilteredOrEmpty :=
          { cocone_objs := fun V W ↦ by
              have hVne : (V.val.val.down.unop : Set X).Nonempty := by
                by_contra hne
                rw [Set.not_nonempty_iff_eq_empty] at hne
                exact V.property (Opens.ext hne)
              have hWne : (W.val.val.down.unop : Set X).Nonempty := by
                by_contra hne
                rw [Set.not_nonempty_iff_eq_empty] at hne
                exact W.property (Opens.ext hne)
              have hInter : ((V.val.val.down.unop ⊓ W.val.val.down.unop : Opens X) : Set X).Nonempty := by
                obtain ⟨x, _, hx⟩ := PreirreducibleSpace.isPreirreducible_univ
                  (V.val.val.down.unop : Set X) (W.val.val.down.unop : Set X)
                  V.val.val.down.unop.isOpen W.val.val.down.unop.isOpen
                  (by simpa only [Set.univ_inter] using hVne)
                  (by simpa only [Set.univ_inter] using hWne)
                exact ⟨x, hx⟩
              have hInterNe : (V.val.val.down.unop ⊓ W.val.val.down.unop : Opens X) ≠ ⊥ := by
                intro h
                obtain ⟨x, hx⟩ := hInter
                have : x ∈ (⊥ : Opens X) := h ▸ hx
                exact this
              have hInterMem : (V.val.val.down.unop ⊓ W.val.val.down.unop : Opens X) ∈ S.carrier :=
                S.downward V.val.property inf_le_left
              let Z : S₀ := ⟨⟨ULift.up (op (V.val.val.down.unop ⊓ W.val.val.down.unop)),
                hInterMem⟩, hInterNe⟩
              exact ⟨Z,
                homOfLE (show (V.val.val.down.unop ⊓ W.val.val.down.unop : Opens X) ≤
                  V.val.val.down.unop from inf_le_left),
                homOfLE (show (V.val.val.down.unop ⊓ W.val.val.down.unop : Opens X) ≤
                  W.val.val.down.unop from inf_le_right),
                trivial⟩
            cocone_maps := fun {V W} f g ↦ ⟨W, 𝟙 W, by
              have : f = g := Subsingleton.elim f g
              rw [this]⟩ }
        nonempty := hNonemptyS₀ }
    have hWeakS₀ : IsWeaklyContractible (nerve S₀) :=
      @isWeaklyContractible_nerve_of_isFiltered S₀ _ hFiltered
    let incS₀ : S₀ ⥤ S.LiftedOpPoset.{u, v} := (Subtype.mono_coe _).functor
    have hConstS₀ : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{max u v}) ×ₘ nerveMap incS₀) ≫
        sieveLeftCone.{u, v} S ≫ nerveMap (irreducibleMapOp.{u, v} X) ≫ G =
        SSet.const (presheafEval F (⊤ : Opens PUnit.{u + 1})) := by
      let fJoin : Join (ULift.{max u v} (Fin (0 + 1))) S₀ ⥤ LiftedOpensOp.{u, v} PUnit.{u + 1} :=
        (Join.mapPair (𝟭 (ULift.{max u v} (Fin (0 + 1)))) incS₀ ⋙ sieveJoinFunctor S) ⋙
          irreducibleMapOp.{u, v} X
      have hObjConst : ∀ a, fJoin.obj a = ULift.up (op (⊤ : Opens PUnit.{u + 1})) := by
        intro a
        cases a with
        | left _ =>
            exact congrArg ULift.up (congrArg op (irreducibleMap_of_ne_bot hU))
        | right V =>
            exact congrArg ULift.up (congrArg op (irreducibleMap_of_ne_bot V.property))
      have hNerveConst : nerveMap fJoin =
          SSet.const (liftedOpensVertex.{u, v} (⊤ : Opens PUnit.{u + 1})) := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
        refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
        exact hObjConst (x.obj i)
      have hLeftEq : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{max u v}) ×ₘ nerveMap incS₀) ≫
          sieveLeftCone.{u, v} S ≫ nerveMap (irreducibleMapOp.{u, v} X) =
          SSet.const (liftedOpensVertex.{u, v} (⊤ : Opens PUnit.{u + 1})) := by
        dsimp only [sieveLeftCone]
        have hNat : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{max u v}) ×ₘ nerveMap incS₀) ≫
            simplicialJoinBifunctor.map ((stdSimplex.isoNerve 0).hom ×ₘ 𝟙 _) =
            simplicialJoinBifunctor.map ((stdSimplex.isoNerve 0).hom ×ₘ 𝟙 _) ≫
              simplicialJoinBifunctor.map (𝟙 _ ×ₘ nerveMap incS₀) := by
          rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
            prod_comp, prod_comp, Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id]
        have hJoinNat : simplicialJoinBifunctor.map (𝟙 _ ×ₘ nerveMap incS₀) ≫
            (nerveJoinIso (ULift.{max u v} (Fin (0 + 1))) S.LiftedOpPoset.{u, v}).inv =
            (nerveJoinIso (ULift.{max u v} (Fin (0 + 1))) S₀).inv ≫
              nerveMap (Join.mapPair (𝟭 (ULift.{max u v} (Fin (0 + 1)))) incS₀) := by
          rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
          exact (nerveJoinIso_naturality (𝟭 (ULift.{max u v} (Fin (0 + 1)))) incS₀).symm
        calc simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{max u v}) ×ₘ nerveMap incS₀) ≫
              (simplicialJoinBifunctor.map ((stdSimplex.isoNerve 0).hom ×ₘ 𝟙 _) ≫
                (nerveJoinIso (ULift.{max u v} (Fin (0 + 1))) S.LiftedOpPoset.{u, v}).inv ≫
                nerveMap (sieveJoinFunctor S)) ≫ nerveMap (irreducibleMapOp.{u, v} X)
            = simplicialJoinBifunctor.map ((stdSimplex.isoNerve 0).hom ×ₘ 𝟙 _) ≫
                (nerveJoinIso (ULift.{max u v} (Fin (0 + 1))) S₀).inv ≫
                nerveMap fJoin := by
              rw [← Category.assoc, ← Category.assoc, hNat, Category.assoc, Category.assoc,
                ← Category.assoc (simplicialJoinBifunctor.map (𝟙 _ ×ₘ nerveMap incS₀)),
                ← Category.assoc (simplicialJoinBifunctor.map (𝟙 _ ×ₘ nerveMap incS₀)),
                hJoinNat, Category.assoc, Category.assoc]
              rfl
          _ = SSet.const (liftedOpensVertex.{u, v} (⊤ : Opens PUnit.{u + 1})) := by
              rw [hNerveConst, SSet.comp_const, SSet.comp_const]
      rw [← Category.assoc (simplicialJoinBifunctor.map _), ← Category.assoc _ _ G,
        Category.assoc (simplicialJoinBifunctor.map _), hLeftEq, SSet.const_comp]
      rfl
    have hLimS₀ : IsLimitDiagram
        (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{max u v}) ×ₘ nerveMap incS₀) ≫
          sieveLeftCone.{u, v} S ≫ nerveMap (irreducibleMapOp.{u, v} X) ≫ G) := by
      rw [hConstS₀]
      exact isLimitDiagram_const_of_isWeaklyContractible hWeakS₀ _
    by_cases hMem : (⊥ : Opens X) ∈ S.carrier
    · -- `⊥ ∈ S.carrier`: `S.LiftedOpPoset` has greatest element `⊤_S = op ⊥`, so split it off
      -- as a right cone using `posetNerveRightConeIso` and drop the final vertex `F(⊥)`.
      let : OrderTop S.LiftedOpPoset.{u, v} :=
        { top := ⟨ULift.up (op (⊥ : Opens X)), hMem⟩
          le_top := fun V ↦ show (⊥ : Opens X) ≤ V.val.down.unop from bot_le }
      let sNe : Set (S.LiftedOpPoset.{u, v}) := {p | p ≠ ⊤}
      let P₀ := sNe
      let eP₀S₀ : P₀ ≃o S₀ :=
        { toFun := fun V ↦ ⟨V.val, fun h ↦ V.property (Subtype.ext (by
            rcases V with ⟨⟨⟨⟨W⟩⟩, hWS⟩, hVne⟩
            change W = ⊥ at h
            subst h; rfl))⟩
          invFun := fun V ↦ ⟨V.val, fun h ↦ V.property (by
            have := congrArg (fun z : S.LiftedOpPoset.{u, v} ↦ z.val.down.unop) h
            exact this)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := Iff.rfl }
      let eNerveP₀S₀ : nerve P₀ ≅ nerve S₀ :=
        { hom := nerveMap eP₀S₀.monotone.functor
          inv := nerveMap eP₀S₀.symm.monotone.functor
          hom_inv_id := by
            change nerveMap (eP₀S₀.monotone.functor ⋙ eP₀S₀.symm.monotone.functor) = 𝟙 _
            have : eP₀S₀.monotone.functor ⋙ eP₀S₀.symm.monotone.functor = 𝟭 P₀ :=
              CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
            rw [this]; rfl
          inv_hom_id := by
            change nerveMap (eP₀S₀.symm.monotone.functor ⋙ eP₀S₀.monotone.functor) = 𝟙 _
            have : eP₀S₀.symm.monotone.functor ⋙ eP₀S₀.monotone.functor = 𝟭 S₀ :=
              CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
            rw [this]; rfl }
      let eRight : simplicialJoin (nerve P₀) (Δ[0] : SSet.{max u v}) ≅
          nerve S.LiftedOpPoset.{u, v} :=
        posetNerveRightConeIso S.LiftedOpPoset.{u, v}
      let qFull := sieveLeftCone.{u, v} S ≫ nerveMap (irreducibleMapOp.{u, v} X) ≫ G
      let qRight := simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{max u v}) ×ₘ eRight.hom) ≫ qFull
      apply (isLimitDiagram_of_iso eRight qFull).1
      have hTopFin : IsFinal C (SSet.yonedaEquiv
          (simplicialJoinInr (nerve P₀) (Δ[0] : SSet.{max u v}) ≫
            simplicialJoinInr (Δ[0] : SSet.{max u v})
              (simplicialJoin (nerve P₀) (Δ[0] : SSet.{max u v})) ≫ qRight)) := by
        have hEvalTop : SSet.yonedaEquiv
            (simplicialJoinInr (nerve P₀) (Δ[0] : SSet.{max u v}) ≫
              simplicialJoinInr (Δ[0] : SSet.{max u v})
                (simplicialJoin (nerve P₀) (Δ[0] : SSet.{max u v})) ≫ qRight) =
            presheafEval F (⊥ : Opens PUnit.{u + 1}) := by
          dsimp only [qRight, qFull]
          have hInr1 : simplicialJoinInr (Δ[0] : SSet.{max u v})
                (simplicialJoin (nerve P₀) (Δ[0] : SSet.{max u v})) ≫
              simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{max u v}) ×ₘ eRight.hom) =
              eRight.hom ≫ simplicialJoinInr (Δ[0] : SSet.{max u v}) (nerve S.LiftedOpPoset.{u, v}) :=
            simplicialJoinInr_naturality (𝟙 (Δ[0] : SSet.{max u v})) eRight.hom
          let vTop : (nerve S.LiftedOpPoset.{u, v}) _⦋0⦌ :=
            ComposableArrows.mk₀ (⊤ : S.LiftedOpPoset.{u, v})
          have hInr2 : simplicialJoinInr (nerve P₀) (Δ[0] : SSet.{max u v}) ≫ eRight.hom =
              SSet.const vTop :=
            posetNerveRightConeIso_inr S.LiftedOpPoset.{u, v}
          rw [← Category.assoc (simplicialJoinInr (Δ[0] : SSet.{max u v}) _), hInr1,
            Category.assoc eRight.hom, ← Category.assoc (simplicialJoinInr (nerve P₀) Δ[0]),
            hInr2, ← Category.assoc (simplicialJoinInr (Δ[0] : SSet.{max u v}) _),
            sieveLeftCone_inr, SSet.const_comp, SSet.yonedaEquiv_const]
          dsimp only [G, presheafEval]
          change F.app (op ⦋0⦌) ((uliftNerveOpensOpIso.{u, v} PUnit.{u + 1}).hom.app (op ⦋0⦌)
            ((nerveMap (irreducibleMapOp.{u, v} X)).app (op ⦋0⦌)
              ((nerveMap (Subtype.mono_coe _).functor).app (op ⦋0⦌) vTop))) =
            F.app (op ⦋0⦌) ((uliftNerveOpensOpIso.{u, v} PUnit.{u + 1}).hom.app (op ⦋0⦌)
              (liftedOpensVertex.{u, v} (⊥ : Opens PUnit.{u + 1})))
          congr 2
          exact ComposableArrows.ext₀ (congrArg ULift.up (congrArg op (irreducibleMap_bot X)))
        rwa [hEvalTop]
      apply (isLimitDiagram_rightCone_iff_of_isFinal qRight hTopFin).2
      have hInlEq : simplicialJoinInl (nerve P₀) (Δ[0] : SSet.{max u v}) ≫ eRight.hom =
          eNerveP₀S₀.hom ≫ nerveMap incS₀ := by
        have hInlPoset : simplicialJoinInl (nerve P₀) (Δ[0] : SSet.{max u v}) ≫ eRight.hom =
            nerveSubsetInclusion sNe :=
          posetNerveRightConeIso_inl S.LiftedOpPoset.{u, v}
        rw [hInlPoset]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
        refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
        rw [nerveSubsetInclusion_app_obj]
        rfl
      have hRed : simplicialJoinBifunctor.map
            (𝟙 (Δ[0] : SSet.{max u v}) ×ₘ simplicialJoinInl (nerve P₀) (Δ[0] : SSet.{max u v})) ≫
            qRight =
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{max u v}) ×ₘ eNerveP₀S₀.hom) ≫
            (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{max u v}) ×ₘ nerveMap incS₀) ≫ qFull) := by
        dsimp only [qRight]
        rw [← Category.assoc, ← Category.assoc (simplicialJoinBifunctor.map (𝟙 _ ×ₘ eNerveP₀S₀.hom))]
        congr 1
        rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
          prod_comp, prod_comp, Category.id_comp, hInlEq]
      rw [hRed]
      exact (isLimitDiagram_of_iso eNerveP₀S₀ _).2 hLimS₀
    · -- `⊥ ∉ S.carrier`: `S₀ ≃o S.LiftedOpPoset` directly.
      let eS₀ : S₀ ≃o S.LiftedOpPoset.{u, v} :=
        { toFun := Subtype.val
          invFun := fun V ↦ ⟨V, fun h ↦ hMem (h ▸ V.property)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := Iff.rfl }
      let eNerve : nerve S₀ ≅ nerve S.LiftedOpPoset.{u, v} :=
        { hom := nerveMap incS₀
          inv := nerveMap eS₀.symm.monotone.functor
          hom_inv_id := by
            change nerveMap (incS₀ ⋙ eS₀.symm.monotone.functor) = 𝟙 _
            have : incS₀ ⋙ eS₀.symm.monotone.functor = 𝟭 S₀ :=
              CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
            rw [this]; rfl
          inv_hom_id := by
            change nerveMap (eS₀.symm.monotone.functor ⋙ incS₀) = 𝟙 _
            have : eS₀.symm.monotone.functor ⋙ incS₀ = 𝟭 S.LiftedOpPoset.{u, v} :=
              CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
            rw [this]; rfl }
      exact (isLimitDiagram_of_iso eNerve _).1 hLimS₀

private theorem pre_comp_app {A B D C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ D) :
    (MonoidalClosed.pre g).app C ≫ (MonoidalClosed.pre f).app C =
      (MonoidalClosed.pre (f ≫ g)).app C := by
  apply uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre, MonoidalClosed.uncurry_pre]
  have h1 : (A ◁ (MonoidalClosed.pre g).app C) ≫ (f ▷ (ihom B).obj C) =
      (f ▷ (ihom D).obj C) ≫ (B ◁ (MonoidalClosed.pre g).app C) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [← Category.assoc, h1, Category.assoc]
  have hEv : (B ◁ (MonoidalClosed.pre g).app C) ≫ (ihom.ev B).app C =
      (g ▷ (ihom D).obj C) ≫ (ihom.ev D).app C := by
    simpa only [MonoidalClosed.uncurry_eq] using MonoidalClosed.uncurry_pre g C
  rw [hEv, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight]

/-- Pushforward `π_* : Shv(X; C) ⟶ Shv(*; C)` along `π : X ⟶ *`. -/
def piStarLower (X : Type u) [TopologicalSpace X] (C : SSet.{max u v}) [C.Quasicategory] :
    (spaceSheaves.{u, v} X C : SSet.{max u v}) ⟶
      (spaceSheaves.{u, v} PUnit.{u + 1} C : SSet.{max u v}) :=
  Subcomplex.lift ((spaceSheaves.{u, v} X C).ι ≫ piStarLowerPresheaves.{u, v} X C) (by
    rintro d _ ⟨x, rfl⟩
    change (piStarLowerPresheaves.{u, v} X C).app d x.val ∈ (fullSubcategory _ _).obj d
    rw [mem_fullSubcategory_obj]
    intro v
    have hx0 : IsSpaceSheaf (functorSimplicialSetVertexEquiv _ _
        ((presheavesWith.{v, u} C (nerve (Opens X))).map v.op x.val)) :=
      (mem_fullSubcategory_obj _ _).1 x.property v
    have hNat : (presheavesWith.{v, u} C (nerve (Opens PUnit.{u + 1}))).map v.op
          ((piStarLowerPresheaves.{u, v} X C).app d x.val) =
        (piStarLowerPresheaves.{u, v} X C).app (op ⦋0⦌)
          ((presheavesWith.{v, u} C (nerve (Opens X))).map v.op x.val) :=
      (sset_naturality_apply (piStarLowerPresheaves.{u, v} X C) v.op x.val).symm
    change IsSpaceSheaf (functorSimplicialSetVertexEquiv _ _
      ((presheavesWith.{v, u} C (nerve (Opens PUnit.{u + 1}))).map v.op
        ((piStarLowerPresheaves.{u, v} X C).app d x.val)))
    rw [hNat]
    have hPre : functorSimplicialSetVertexEquiv _ C
        ((piStarLowerPresheaves.{u, v} X C).app (op ⦋0⦌)
          ((presheavesWith.{v, u} C (nerve (Opens X))).map v.op x.val)) =
        piInvSSet.{u, v} X ≫ functorSimplicialSetVertexEquiv _ C
          ((presheavesWith.{v, u} C (nerve (Opens X))).map v.op x.val) :=
      vertexEquiv_pre_app (piInvSSet.{u, v} X) _
    rw [hPre]
    exact isSpaceSheaf_piStarLowerPresheaves _ hx0)

/-- Pullback `π^* : Shv(*; C) ⟶ Shv(X; C)` for an irreducible space `X`. -/
def piStarUpper (X : Type u) [TopologicalSpace X] [IrreducibleSpace X]
    (C : SSet.{max u v}) [C.Quasicategory] :
    (spaceSheaves.{u, v} PUnit.{u + 1} C : SSet.{max u v}) ⟶
      (spaceSheaves.{u, v} X C : SSet.{max u v}) :=
  Subcomplex.lift ((spaceSheaves.{u, v} PUnit.{u + 1} C).ι ≫ piStarUpperPresheaves.{u, v} X C) (by
    rintro d _ ⟨x, rfl⟩
    change (piStarUpperPresheaves.{u, v} X C).app d x.val ∈ (fullSubcategory _ _).obj d
    rw [mem_fullSubcategory_obj]
    intro v
    have hx0 : IsSpaceSheaf (functorSimplicialSetVertexEquiv _ _
        ((presheavesWith.{v, u} C (nerve (Opens PUnit.{u + 1}))).map v.op x.val)) :=
      (mem_fullSubcategory_obj _ _).1 x.property v
    have hNat : (presheavesWith.{v, u} C (nerve (Opens X))).map v.op
          ((piStarUpperPresheaves.{u, v} X C).app d x.val) =
        (piStarUpperPresheaves.{u, v} X C).app (op ⦋0⦌)
          ((presheavesWith.{v, u} C (nerve (Opens PUnit.{u + 1}))).map v.op x.val) :=
      (sset_naturality_apply (piStarUpperPresheaves.{u, v} X C) v.op x.val).symm
    change IsSpaceSheaf (functorSimplicialSetVertexEquiv _ _
      ((presheavesWith.{v, u} C (nerve (Opens X))).map v.op
        ((piStarUpperPresheaves.{u, v} X C).app d x.val)))
    rw [hNat]
    have hPre : functorSimplicialSetVertexEquiv _ C
        ((piStarUpperPresheaves.{u, v} X C).app (op ⦋0⦌)
          ((presheavesWith.{v, u} C (nerve (Opens PUnit.{u + 1}))).map v.op x.val)) =
        irreducibleMapSSet.{u, v} X ≫ functorSimplicialSetVertexEquiv _ C
          ((presheavesWith.{v, u} C (nerve (Opens PUnit.{u + 1}))).map v.op x.val) :=
      vertexEquiv_pre_app (irreducibleMapSSet.{u, v} X) _
    rw [hPre]
    exact isSpaceSheaf_piStarUpperPresheaves _ hx0)

private theorem piStarLower_ι (X : Type u) [TopologicalSpace X] (C : SSet.{max u v})
    [C.Quasicategory] :
    piStarLower.{u, v} X C ≫ (spaceSheaves.{u, v} PUnit.{u + 1} C).ι =
      (spaceSheaves.{u, v} X C).ι ≫ piStarLowerPresheaves.{u, v} X C :=
  Subcomplex.lift_ι _ _

private theorem piStarUpper_ι (X : Type u) [TopologicalSpace X] [IrreducibleSpace X]
    (C : SSet.{max u v}) [C.Quasicategory] :
    piStarUpper.{u, v} X C ≫ (spaceSheaves.{u, v} X C).ι =
      (spaceSheaves.{u, v} PUnit.{u + 1} C).ι ≫ piStarUpperPresheaves.{u, v} X C :=
  Subcomplex.lift_ι _ _

/-- For an irreducible space `X`, `π_* ∘ π^* = id` strictly on `Shv(*; C)`. -/
@[reassoc (attr := simp)]
theorem piStarUpper_comp_piStarLower (X : Type u) [TopologicalSpace X] [IrreducibleSpace X]
    (C : SSet.{max u v}) [C.Quasicategory] :
    piStarUpper.{u, v} X C ≫ piStarLower.{u, v} X C =
      𝟙 (spaceSheaves.{u, v} PUnit.{u + 1} C : SSet.{max u v}) := by
  apply (cancel_mono (spaceSheaves.{u, v} PUnit.{u + 1} C).ι).1
  rw [Category.id_comp, Category.assoc, piStarLower_ι, ← Category.assoc, piStarUpper_ι,
    Category.assoc]
  have hPre : piStarUpperPresheaves.{u, v} X C ≫ piStarLowerPresheaves.{u, v} X C =
      𝟙 (presheavesWith.{v, u} C (nerve (Opens PUnit.{u + 1}))) :=
    (pre_comp_app (piInvSSet.{u, v} X) (irreducibleMapSSet.{u, v} X)).trans
      (by rw [piInvSSet_comp_irreducibleMapSSet, MonoidalClosed.pre_id]; rfl)
  rw [hPre, Category.comp_id]

/-- Strict functorial homotopy `H : LiftedOpensOp X × ULift (Fin 2) ⥤ LiftedOpensOp X` from
`piInvOp ∘ irreducibleMapOp` to `𝟭`. -/
private def irreducibleOpHomotopyFunctor (X : Type u) [TopologicalSpace X] :
    LiftedOpensOp.{u, v} X × ULift.{max u v} (Fin 2) ⥤ LiftedOpensOp.{u, v} X where
  obj p :=
    if p.2.down = 0 then LiftedOpensOp.of (piInv X (irreducibleMap X (ULift.down p.1).unop)) else p.1
  map {p q} f := by
    refine homOfLE ?_
    by_cases hp : p.2.down = 0 <;> by_cases hq : q.2.down = 0
    · rw [ite_eq_left hp, ite_eq_left hq]
      change piInv X (irreducibleMap X (ULift.down q.1).unop) ≤
        piInv X (irreducibleMap X (ULift.down p.1).unop)
      exact (piInv X).monotone ((irreducibleMap X).monotone
        (leOfHom (X := LiftedOpensOp.{u, v} X) f.1))
    · rw [ite_eq_left hp, ite_eq_right hq]
      change (ULift.down q.1).unop ≤ piInv X (irreducibleMap X (ULift.down p.1).unop)
      exact le_trans (leOfHom (X := LiftedOpensOp.{u, v} X) f.1)
        (le_piInv_irreducibleMap X (ULift.down p.1).unop)
    · have hle : p.2.down ≤ q.2.down := leOfHom (X := ULift.{max u v} (Fin 2)) f.2
      exact False.elim (hp (le_antisymm (hle.trans (le_of_eq hq)) (Fin.zero_le _)))
    · rw [ite_eq_right hp, ite_eq_right hq]
      exact leOfHom (X := LiftedOpensOp.{u, v} X) f.1
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Product comparison `nerve C ⊗ nerve D ⟶ nerve (C × D)` for partial orders. -/
private def nerveProdToPair {C D : Type u} [PartialOrder C] [PartialOrder D] :
    nerve C ⊗ nerve D ⟶ nerve (C × D) where
  app d := ↾fun p ↦
    { obj := fun i ↦ (((fst (nerve C) (nerve D)).app d p).obj i,
        ((snd (nerve C) (nerve D)).app d p).obj i)
      map := fun {i j} f ↦ (((fst (nerve C) (nerve D)).app d p).map f,
        ((snd (nerve C) (nerve D)).app d p).map f)
      map_id := fun _ ↦ Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      map_comp := fun _ _ ↦ Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _) }
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext; intro p
    refine ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦
      Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))

/-- Core strict-coreflection package for `π^* ⊣ π_*` on an irreducible space `X`. -/
private theorem piStar_adjunction_and_fullyFaithful (X : Type u) [TopologicalSpace X]
    [IrreducibleSpace X] (C : SSet.{max u v}) [C.Quasicategory] :
    IsQuasicategoryLeftAdjoint (piStarUpper.{u, v} X C) (piStarLower.{u, v} X C) ∧
      SimplicialMap.IsFullyFaithful (piStarUpper.{u, v} X C) := by
  let A : SSet.{max u v} := (SSet.uliftFunctor.{v, u}).obj (nerve (Opens X)).op
  let B : SSet.{max u v} := (SSet.uliftFunctor.{v, u}).obj (nerve (Opens PUnit.{u + 1})).op
  let P : SSet.{max u v} := (ihom A).obj C
  let Q₀ : SSet.{max u v} := (ihom B).obj C
  let φ : B ⟶ A := piInvSSet.{u, v} X
  let ψ : A ⟶ B := irreducibleMapSSet.{u, v} X
  -- Simplicial homotopy `homCyl : A ⊗ Δ¹ ⟶ A` from `ψ ≫ φ` to `𝟙 A`.
  let eProd : nerve (LiftedOpensOp.{u, v} X) ⊗ (Δ[1] : SSet.{max u v}) ⟶
      nerve (LiftedOpensOp.{u, v} X × ULift.{max u v} (Fin 2)) :=
    (nerve (LiftedOpensOp.{u, v} X) ◁ (stdSimplex.isoNerve 1).hom) ≫ nerveProdToPair
  let homCyl : A ⊗ (Δ[1] : SSet.{max u v}) ⟶ A :=
    ((uliftNerveOpensOpIso.{u, v} X).inv ▷ (Δ[1] : SSet.{max u v})) ≫
      eProd ≫ nerveMap (irreducibleOpHomotopyFunctor.{u, v} X) ≫
      (uliftNerveOpensOpIso.{u, v} X).hom
  have hH0 : SSet.ι₀ ≫ homCyl = ψ ≫ φ := by
    have hLift0 : SSet.ι₀ ≫ ((uliftNerveOpensOpIso.{u, v} X).inv ▷ (Δ[1] : SSet.{max u v})) =
        (uliftNerveOpensOpIso.{u, v} X).inv ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    have hMid0 : SSet.ι₀ ≫ eProd ≫ nerveMap (irreducibleOpHomotopyFunctor.{u, v} X) =
        nerveMap (irreducibleMapOp.{u, v} X) ≫ nerveMap (piInvOp.{u, v} X) := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
      refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
      dsimp only [eProd, nerveProdToPair]
      change (if (0 : Fin 2) = 0 then
          ULift.up (op (piInv X (irreducibleMap X (x.obj i).down.unop))) else x.obj i) =
        ULift.up (op (piInv X (irreducibleMap X (x.obj i).down.unop)))
      simp
    calc SSet.ι₀ ≫ homCyl
        = (SSet.ι₀ ≫ ((uliftNerveOpensOpIso.{u, v} X).inv ▷ (Δ[1] : SSet.{max u v}))) ≫
            (eProd ≫ nerveMap (irreducibleOpHomotopyFunctor.{u, v} X)) ≫
            (uliftNerveOpensOpIso.{u, v} X).hom := by simp only [homCyl, Category.assoc]
      _ = (uliftNerveOpensOpIso.{u, v} X).inv ≫
            (SSet.ι₀ ≫ eProd ≫ nerveMap (irreducibleOpHomotopyFunctor.{u, v} X)) ≫
            (uliftNerveOpensOpIso.{u, v} X).hom := by rw [hLift0]; simp only [Category.assoc]
      _ = (uliftNerveOpensOpIso.{u, v} X).inv ≫
            (nerveMap (irreducibleMapOp.{u, v} X) ≫ nerveMap (piInvOp.{u, v} X)) ≫
            (uliftNerveOpensOpIso.{u, v} X).hom := by rw [hMid0]
      _ = ψ ≫ φ := by
          dsimp only [ψ, φ, irreducibleMapSSet, piInvSSet]
          simp only [Category.assoc, Iso.hom_inv_id_assoc]
  have hH1 : SSet.ι₁ ≫ homCyl = 𝟙 A := by
    have hLift1 : SSet.ι₁ ≫ ((uliftNerveOpensOpIso.{u, v} X).inv ▷ (Δ[1] : SSet.{max u v})) =
        (uliftNerveOpensOpIso.{u, v} X).inv ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    have hMid1 : SSet.ι₁ ≫ eProd ≫ nerveMap (irreducibleOpHomotopyFunctor.{u, v} X) = 𝟙 _ := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
      refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
      dsimp only [eProd, nerveProdToPair]
      change (if (1 : Fin 2) = 0 then
          LiftedOpensOp.of (piInv X (irreducibleMap X (ULift.down (x.obj i)).unop)) else x.obj i) =
        x.obj i
      simp
    calc SSet.ι₁ ≫ homCyl
        = (SSet.ι₁ ≫ ((uliftNerveOpensOpIso.{u, v} X).inv ▷ (Δ[1] : SSet.{max u v}))) ≫
            (eProd ≫ nerveMap (irreducibleOpHomotopyFunctor.{u, v} X)) ≫
            (uliftNerveOpensOpIso.{u, v} X).hom := by simp only [homCyl, Category.assoc]
      _ = (uliftNerveOpensOpIso.{u, v} X).inv ≫
            (SSet.ι₁ ≫ eProd ≫ nerveMap (irreducibleOpHomotopyFunctor.{u, v} X)) ≫
            (uliftNerveOpensOpIso.{u, v} X).hom := by rw [hLift1]; simp only [Category.assoc]
      _ = (uliftNerveOpensOpIso.{u, v} X).inv ≫ (uliftNerveOpensOpIso.{u, v} X).hom := by
          rw [hMid1, Category.id_comp]
      _ = 𝟙 A := Iso.inv_hom_id _
  have hHRight : homCyl ≫ ψ = fst A (Δ[1] : SSet.{max u v}) ≫ ψ := by
    have hMidR : eProd ≫ nerveMap (irreducibleOpHomotopyFunctor.{u, v} X) ≫
        nerveMap (irreducibleMapOp.{u, v} X) =
        fst (nerve (LiftedOpensOp.{u, v} X)) (Δ[1] : SSet.{max u v}) ≫
          nerveMap (irreducibleMapOp.{u, v} X) := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
      refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
      dsimp only [eProd, nerveProdToPair]
      let s1 : ComposableArrows (LiftedOpensOp.{u, v} X) d.unop.len :=
        (fst (nerve (LiftedOpensOp.{u, v} X)) (Δ[1] : SSet.{max u v})).app d x
      let s2 : ComposableArrows (ULift.{max u v} (Fin 2)) d.unop.len :=
        (stdSimplex.isoNerve 1).hom.app d
          ((snd (nerve (LiftedOpensOp.{u, v} X)) (Δ[1] : SSet.{max u v})).app d x)
      let a1 : LiftedOpensOp.{u, v} X := s1.obj i
      let b1 : LiftedOpensOp.{u, v} X :=
        if (s2.obj i).down = 0 then
          LiftedOpensOp.of.{u, v} (piInv X (irreducibleMap X (ULift.down a1).unop))
        else a1
      change LiftedOpensOp.of.{u, v} (irreducibleMap X (ULift.down b1).unop) =
        LiftedOpensOp.of.{u, v} (irreducibleMap X (ULift.down a1).unop)
      by_cases hi : (s2.obj i).down = 0
      · have hb1 : b1 = LiftedOpensOp.of.{u, v} (piInv X (irreducibleMap X (ULift.down a1).unop)) :=
          ite_eq_left hi
        rw [hb1]
        exact congrArg LiftedOpensOp.of.{u, v} (irreducibleMap_piInv_irreducibleMap X _)
      · have hb1 : b1 = a1 := ite_eq_right hi
        rw [hb1]
    calc homCyl ≫ ψ
        = ((uliftNerveOpensOpIso.{u, v} X).inv ▷ (Δ[1] : SSet.{max u v})) ≫
            (eProd ≫ nerveMap (irreducibleOpHomotopyFunctor.{u, v} X) ≫
              nerveMap (irreducibleMapOp.{u, v} X)) ≫
            (uliftNerveOpensOpIso.{u, v} PUnit.{u + 1}).hom := by
          dsimp only [homCyl, ψ, irreducibleMapSSet]
          simp only [Category.assoc, Iso.hom_inv_id_assoc]
      _ = ((uliftNerveOpensOpIso.{u, v} X).inv ▷ (Δ[1] : SSet.{max u v})) ≫
            (fst _ (Δ[1] : SSet.{max u v}) ≫ nerveMap (irreducibleMapOp.{u, v} X)) ≫
            (uliftNerveOpensOpIso.{u, v} PUnit.{u + 1}).hom := by rw [hMidR]
      _ = fst A (Δ[1] : SSet.{max u v}) ≫ ψ := by
          dsimp only [ψ, irreducibleMapSSet]
          simp only [Category.assoc, ← CartesianMonoidalCategory.whiskerRight_fst_assoc]
  have hHLeft : (φ ▷ (Δ[1] : SSet.{max u v})) ≫ homCyl = fst B (Δ[1] : SSet.{max u v}) ≫ φ := by
    have hMidL : (nerveMap (piInvOp.{u, v} X) ▷ (Δ[1] : SSet.{max u v})) ≫
        eProd ≫ nerveMap (irreducibleOpHomotopyFunctor.{u, v} X) =
        fst (nerve (LiftedOpensOp.{u, v} PUnit.{u + 1})) (Δ[1] : SSet.{max u v}) ≫
          nerveMap (piInvOp.{u, v} X) := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
      refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
      dsimp only [eProd, nerveProdToPair]
      let s1 := (fst (nerve (LiftedOpensOp.{u, v} PUnit.{u + 1})) (Δ[1] : SSet.{max u v})).app d x
      let s2 := (snd (nerve (LiftedOpensOp.{u, v} PUnit.{u + 1})) (Δ[1] : SSet.{max u v})).app d x
      by_cases hi : ((stdSimplex.isoNerve 1).hom.app d s2 |>.obj i).down = 0
      · change (if ((stdSimplex.isoNerve 1).hom.app d s2 |>.obj i).down = 0
            then ULift.up (op (piInv X (irreducibleMap X (piInv X (s1.obj i).down.unop))))
            else ULift.up (op (piInv X (s1.obj i).down.unop))) = _
        rw [ite_eq_left hi]
        exact congrArg ULift.up (congrArg op (piInv_irreducibleMap_piInv X _))
      · change (if ((stdSimplex.isoNerve 1).hom.app d s2 |>.obj i).down = 0
            then ULift.up (op (piInv X (irreducibleMap X (piInv X (s1.obj i).down.unop))))
            else ULift.up (op (piInv X (s1.obj i).down.unop))) = _
        rw [ite_eq_right hi]
        rfl
    have hW : φ ▷ (Δ[1] : SSet.{max u v}) ≫
          ((uliftNerveOpensOpIso.{u, v} X).inv ▷ (Δ[1] : SSet.{max u v})) =
        ((uliftNerveOpensOpIso.{u, v} PUnit.{u + 1}).inv ▷ (Δ[1] : SSet.{max u v})) ≫
          (nerveMap (piInvOp.{u, v} X) ▷ (Δ[1] : SSet.{max u v})) := by
      dsimp only [φ, piInvSSet]
      rw [← MonoidalCategory.comp_whiskerRight, Category.assoc, Category.assoc, Iso.hom_inv_id,
        Category.comp_id, MonoidalCategory.comp_whiskerRight]
    calc (φ ▷ (Δ[1] : SSet.{max u v})) ≫ homCyl
        = ((uliftNerveOpensOpIso.{u, v} PUnit.{u + 1}).inv ▷ (Δ[1] : SSet.{max u v})) ≫
            ((nerveMap (piInvOp.{u, v} X) ▷ (Δ[1] : SSet.{max u v})) ≫
              eProd ≫ nerveMap (irreducibleOpHomotopyFunctor.{u, v} X)) ≫
            (uliftNerveOpensOpIso.{u, v} X).hom := by
          dsimp only [homCyl]
          rw [← Category.assoc, hW]; simp only [Category.assoc]
      _ = ((uliftNerveOpensOpIso.{u, v} PUnit.{u + 1}).inv ▷ (Δ[1] : SSet.{max u v})) ≫
            (fst _ (Δ[1] : SSet.{max u v}) ≫ nerveMap (piInvOp.{u, v} X)) ≫
            (uliftNerveOpensOpIso.{u, v} X).hom := by rw [hMidL]
      _ = fst B (Δ[1] : SSet.{max u v}) ≫ φ := by
          dsimp only [φ, piInvSSet]
          simp only [Category.assoc, ← CartesianMonoidalCategory.whiskerRight_fst_assoc]
  -- Induced cylinder homotopy `εPre : P ⊗ Δ¹ ⟶ P` on presheaves.
  let evA : A ⊗ P ⟶ C := (ihom.ev A).app C
  let m : A ⊗ (P ⊗ (Δ[1] : SSet.{max u v})) ⟶ A ⊗ P :=
    lift (lift (fst A _) (snd A _ ≫ snd P (Δ[1] : SSet.{max u v})) ≫ homCyl)
      (snd A _ ≫ fst P (Δ[1] : SSet.{max u v}))
  let εPre : P ⊗ (Δ[1] : SSet.{max u v}) ⟶ P := curry (m ≫ evA)
  have hεPre0 : SSet.ι₀ ≫ εPre = (MonoidalClosed.pre φ).app C ≫ (MonoidalClosed.pre ψ).app C := by
    apply uncurry_injective
    dsimp only [εPre]
    rw [MonoidalClosed.uncurry_natural_left, uncurry_curry]
    have hm0 : (A ◁ SSet.ι₀) ≫ m = (ψ ≫ φ) ▷ P := by
      dsimp only [m]
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.whiskerRight_fst]
        have hLift : (A ◁ SSet.ι₀) ≫ lift (fst A _) (snd A _ ≫ snd P (Δ[1] : SSet.{max u v})) =
            fst A P ≫ SSet.ι₀ := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
        rw [← Category.assoc, hLift, Category.assoc, hH0]
      · simp
    rw [← Category.assoc, hm0, pre_comp_app, MonoidalClosed.uncurry_pre]
  have hεPre1 : SSet.ι₁ ≫ εPre = 𝟙 P := by
    apply uncurry_injective
    dsimp only [εPre]
    rw [MonoidalClosed.uncurry_natural_left, uncurry_curry]
    have hm1 : (A ◁ SSet.ι₁) ≫ m = 𝟙 (A ⊗ P) := by
      dsimp only [m]
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]
        have hLift : (A ◁ SSet.ι₁) ≫ lift (fst A _) (snd A _ ≫ snd P (Δ[1] : SSet.{max u v})) =
            fst A P ≫ SSet.ι₁ := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
        rw [← Category.assoc, hLift, Category.assoc, hH1, Category.comp_id]
      · simp
    rw [← Category.assoc, hm1, Category.id_comp]
    rfl
  have hεPreLeft : ((MonoidalClosed.pre ψ).app C ▷ (Δ[1] : SSet.{max u v})) ≫ εPre =
      fst Q₀ (Δ[1] : SSet.{max u v}) ≫ (MonoidalClosed.pre ψ).app C := by
    apply uncurry_injective
    dsimp only [εPre]
    rw [MonoidalClosed.uncurry_natural_left, uncurry_curry,
      MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre]
    have hEv : (A ◁ (MonoidalClosed.pre ψ).app C) ≫ evA = (ψ ▷ Q₀) ≫ (ihom.ev B).app C := by
      simpa only [MonoidalClosed.uncurry_eq] using MonoidalClosed.uncurry_pre ψ C
    have hStep : (A ◁ ((MonoidalClosed.pre ψ).app C ▷ (Δ[1] : SSet.{max u v}))) ≫ m =
        lift (lift (fst A _) (snd A _ ≫ snd Q₀ (Δ[1] : SSet.{max u v})) ≫ homCyl)
          (snd A _ ≫ fst Q₀ (Δ[1] : SSet.{max u v})) ≫ (A ◁ (MonoidalClosed.pre ψ).app C) := by
      dsimp only [m]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
          CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst,
          ← Category.assoc]
        congr 1
      · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
          CartesianMonoidalCategory.lift_snd_assoc, CartesianMonoidalCategory.lift_snd,
          ← Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc,
          CartesianMonoidalCategory.whiskerRight_fst]
        exact (Category.assoc _ _ _).symm
    rw [← Category.assoc, hStep, Category.assoc, hEv, ← Category.assoc]
    have hRhs : (A ◁ fst Q₀ (Δ[1] : SSet.{max u v})) ≫ (ψ ▷ Q₀) ≫ (ihom.ev B).app C =
        ((A ◁ fst Q₀ (Δ[1] : SSet.{max u v})) ≫ (ψ ▷ Q₀)) ≫ (ihom.ev B).app C :=
      (Category.assoc _ _ _).symm
    rw [hRhs]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
        CartesianMonoidalCategory.whiskerLeft_fst_assoc]
      rw [← Category.assoc, CartesianMonoidalCategory.lift_fst, Category.assoc, hHRight,
        ← Category.assoc, CartesianMonoidalCategory.lift_fst]
    · simp
  have hεPreRight : εPre ≫ (MonoidalClosed.pre φ).app C =
      fst P (Δ[1] : SSet.{max u v}) ≫ (MonoidalClosed.pre φ).app C := by
    apply uncurry_injective
    dsimp only [εPre]
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
      MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre]
    have hPreCur : (φ ▷ (P ⊗ (Δ[1] : SSet.{max u v}))) ≫ (A ◁ curry (m ≫ evA)) ≫ evA =
        (φ ▷ (P ⊗ (Δ[1] : SSet.{max u v}))) ≫ m ≫ evA :=
      congrArg (φ ▷ (P ⊗ (Δ[1] : SSet.{max u v})) ≫ ·)
        (show (A ◁ curry (m ≫ evA)) ≫ evA = m ≫ evA from uncurry_curry (m ≫ evA))
    have hSwap : (B ◁ curry (m ≫ evA)) ≫ (φ ▷ P) =
        (φ ▷ (P ⊗ (Δ[1] : SSet.{max u v}))) ≫ (A ◁ curry (m ≫ evA)) :=
      (MonoidalCategory.whisker_exchange φ (curry (m ≫ evA))).symm
    rw [← Category.assoc, hSwap, Category.assoc, hPreCur, ← Category.assoc, ← Category.assoc]
    congr 1
    dsimp only [m]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst]
      have hLift : (φ ▷ (P ⊗ (Δ[1] : SSet.{max u v}))) ≫
          lift (fst A _) (snd A _ ≫ snd P (Δ[1] : SSet.{max u v})) =
          lift (fst B _) (snd B _ ≫ snd P (Δ[1] : SSet.{max u v})) ≫
            (φ ▷ (Δ[1] : SSet.{max u v})) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [← Category.assoc, hLift, Category.assoc, hHLeft, ← Category.assoc,
        CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.whiskerRight_fst,
        CartesianMonoidalCategory.whiskerLeft_fst_assoc]
    · change (φ ▷ (P ⊗ (Δ[1] : SSet.{max u v}))) ≫
          lift (lift (fst A _) (snd A _ ≫ snd P (Δ[1] : SSet.{max u v})) ≫ homCyl)
            (snd A _ ≫ fst P (Δ[1] : SSet.{max u v})) ≫ snd A P =
        (B ◁ fst P (Δ[1] : SSet.{max u v})) ≫ (φ ▷ P) ≫ snd A P
      rw [CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.whiskerRight_snd,
        CartesianMonoidalCategory.whiskerLeft_snd, ← Category.assoc,
        CartesianMonoidalCategory.whiskerRight_snd]
  -- Restrict `εPre` to `spaceSheaves X C`.
  let SShv : SSet.{max u v} := (spaceSheaves.{u, v} X C : SSet.{max u v})
  let εPre' : presheavesWith.{v, u} C (nerve (Opens X)) ⊗ (Δ[1] : SSet.{max u v}) ⟶
      presheavesWith.{v, u} C (nerve (Opens X)) := εPre
  have hεPre0' : SSet.ι₀ ≫ εPre' =
      piStarLowerPresheaves.{u, v} X C ≫ piStarUpperPresheaves.{u, v} X C := hεPre0
  have hεPre1' : SSet.ι₁ ≫ εPre' = 𝟙 (presheavesWith.{v, u} C (nerve (Opens X))) := hεPre1
  let εCyl : SShv ⊗ (Δ[1] : SSet.{max u v}) ⟶ SShv :=
    Subcomplex.lift (((spaceSheaves.{u, v} X C).ι ▷ (Δ[1] : SSet.{max u v})) ≫ εPre') (by
      rintro d _ ⟨x, rfl⟩
      change (((spaceSheaves.{u, v} X C).ι ▷ (Δ[1] : SSet.{max u v})) ≫ εPre').app d x ∈
        (fullSubcategory (presheavesWith.{v, u} C (nerve (Opens X))) _).obj d
      rw [mem_fullSubcategory_obj]
      intro v
      let f0 : SShv _⦋0⦌ := (fst SShv (Δ[1] : SSet.{max u v})).app (op ⦋0⦌)
        ((SShv ⊗ (Δ[1] : SSet.{max u v})).map v.op x)
      let i0 : (Δ[1] : SSet.{max u v}) _⦋0⦌ := (snd SShv (Δ[1] : SSet.{max u v})).app (op ⦋0⦌)
        ((SShv ⊗ (Δ[1] : SSet.{max u v})).map v.op x)
      have hNat : (presheavesWith.{v, u} C (nerve (Opens X))).map v.op
            ((((spaceSheaves.{u, v} X C).ι ▷ (Δ[1] : SSet.{max u v})) ≫ εPre').app d x) =
          (((spaceSheaves.{u, v} X C).ι ▷ (Δ[1] : SSet.{max u v})) ≫ εPre').app
            (op ⦋0⦌) (f0, i0) :=
        (sset_naturality_apply
          (((spaceSheaves.{u, v} X C).ι ▷ (Δ[1] : SSet.{max u v})) ≫ εPre') v.op x).symm
      change IsSpaceSheaf (functorSimplicialSetVertexEquiv _ _
        ((presheavesWith.{v, u} C (nerve (Opens X))).map v.op
          ((((spaceSheaves.{u, v} X C).ι ▷ (Δ[1] : SSet.{max u v})) ≫ εPre').app d x)))
      rw [hNat]
      have hi : i0 = stdSimplex.obj₀Equiv.symm (0 : Fin 2) ∨
          i0 = stdSimplex.obj₀Equiv.symm (1 : Fin 2) := by
        rcases (by omega : (stdSimplex.obj₀Equiv i0).val = 0 ∨
            (stdSimplex.obj₀Equiv i0).val = 1) with h | h
        · left
          exact stdSimplex.obj₀Equiv.injective
            ((Fin.ext h).trans (Equiv.apply_symm_apply _ _).symm)
        · right
          exact stdSimplex.obj₀Equiv.injective
            ((Fin.ext h).trans (Equiv.apply_symm_apply _ _).symm)
      rcases hi with hi0 | hi1
      · rw [hi0]
        have hEval : (((spaceSheaves.{u, v} X C).ι ▷ (Δ[1] : SSet.{max u v})) ≫ εPre').app
            (op ⦋0⦌) (f0, stdSimplex.obj₀Equiv.symm (0 : Fin 2)) =
            (piStarLowerPresheaves.{u, v} X C ≫ piStarUpperPresheaves.{u, v} X C).app
              (op ⦋0⦌) f0.val := by
          have hApp := ConcreteCategory.congr_hom (NatTrans.congr_app hεPre0' (op ⦋0⦌)) f0.val
          exact hApp
        rw [hEval]
        have hPre1 : functorSimplicialSetVertexEquiv _ C
            ((piStarUpperPresheaves.{u, v} X C).app (op ⦋0⦌)
              ((piStarLowerPresheaves.{u, v} X C).app (op ⦋0⦌) f0.val)) =
            irreducibleMapSSet.{u, v} X ≫ functorSimplicialSetVertexEquiv _ C
              ((piStarLowerPresheaves.{u, v} X C).app (op ⦋0⦌) f0.val) :=
          vertexEquiv_pre_app (irreducibleMapSSet.{u, v} X) _
        have hPre2 : functorSimplicialSetVertexEquiv _ C
            ((piStarLowerPresheaves.{u, v} X C).app (op ⦋0⦌) f0.val) =
            piInvSSet.{u, v} X ≫ functorSimplicialSetVertexEquiv _ C f0.val :=
          vertexEquiv_pre_app (piInvSSet.{u, v} X) _
        change IsSpaceSheaf (functorSimplicialSetVertexEquiv _ C
          ((piStarUpperPresheaves.{u, v} X C).app (op ⦋0⦌)
            ((piStarLowerPresheaves.{u, v} X C).app (op ⦋0⦌) f0.val)))
        rw [hPre1, hPre2]
        exact isSpaceSheaf_piStarUpperPresheaves _
          (isSpaceSheaf_piStarLowerPresheaves _
            ((mem_spaceSheaves_vertex_iff f0.val).1 f0.property))
      · rw [hi1]
        have hEval : (((spaceSheaves.{u, v} X C).ι ▷ (Δ[1] : SSet.{max u v})) ≫ εPre').app
            (op ⦋0⦌) (f0, stdSimplex.obj₀Equiv.symm (1 : Fin 2)) = f0.val := by
          have hApp := ConcreteCategory.congr_hom (NatTrans.congr_app hεPre1' (op ⦋0⦌)) f0.val
          exact hApp
        rw [hEval]
        exact (mem_spaceSheaves_vertex_iff f0.val).1 f0.property)
  have hεCyl_ι : εCyl ≫ (spaceSheaves.{u, v} X C).ι =
      ((spaceSheaves.{u, v} X C).ι ▷ (Δ[1] : SSet.{max u v})) ≫ εPre' :=
    Subcomplex.lift_ι _ _
  have hε0 : SSet.ι₀ ≫ εCyl = piStarLower.{u, v} X C ≫ piStarUpper.{u, v} X C := by
    apply (cancel_mono (spaceSheaves.{u, v} X C).ι).1
    rw [Category.assoc, Category.assoc, hεCyl_ι, piStarUpper_ι,
      ← Category.assoc (piStarLower.{u, v} X C), piStarLower_ι, Category.assoc]
    have hLift0 : SSet.ι₀ ≫ ((spaceSheaves.{u, v} X C).ι ▷ (Δ[1] : SSet.{max u v})) =
        (spaceSheaves.{u, v} X C).ι ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    rw [← Category.assoc, hLift0, Category.assoc, hεPre0']
  have hε1 : SSet.ι₁ ≫ εCyl = 𝟙 SShv := by
    apply (cancel_mono (spaceSheaves.{u, v} X C).ι).1
    rw [Category.assoc, Category.id_comp, hεCyl_ι]
    have hLift1 : SSet.ι₁ ≫ ((spaceSheaves.{u, v} X C).ι ▷ (Δ[1] : SSet.{max u v})) =
        (spaceSheaves.{u, v} X C).ι ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    rw [← Category.assoc, hLift1, Category.assoc, hεPre1', Category.comp_id]
  have hεLeft : (piStarUpper.{u, v} X C ▷ (Δ[1] : SSet.{max u v})) ≫ εCyl =
      fst _ (Δ[1] : SSet.{max u v}) ≫ piStarUpper.{u, v} X C := by
    apply (cancel_mono (spaceSheaves.{u, v} X C).ι).1
    rw [Category.assoc, Category.assoc, hεCyl_ι, ← Category.assoc,
      ← MonoidalCategory.comp_whiskerRight, piStarUpper_ι, MonoidalCategory.comp_whiskerRight,
      Category.assoc]
    have hL : (piStarUpperPresheaves.{u, v} X C ▷ (Δ[1] : SSet.{max u v})) ≫ εPre' =
        fst _ (Δ[1] : SSet.{max u v}) ≫ piStarUpperPresheaves.{u, v} X C := hεPreLeft
    rw [hL, ← Category.assoc, CartesianMonoidalCategory.whiskerRight_fst, Category.assoc]
  have hεRight : εCyl ≫ piStarLower.{u, v} X C =
      fst SShv (Δ[1] : SSet.{max u v}) ≫ piStarLower.{u, v} X C := by
    apply (cancel_mono (spaceSheaves.{u, v} PUnit.{u + 1} C).ι).1
    rw [Category.assoc, Category.assoc, piStarLower_ι, ← Category.assoc, hεCyl_ι, Category.assoc]
    have hR : εPre' ≫ piStarLowerPresheaves.{u, v} X C =
        fst _ (Δ[1] : SSet.{max u v}) ≫ piStarLowerPresheaves.{u, v} X C := hεPreRight
    rw [hR, ← Category.assoc, CartesianMonoidalCategory.whiskerRight_fst, Category.assoc]
  let ε : SSet.Homotopy (piStarLower.{u, v} X C ≫ piStarUpper.{u, v} X C) (𝟙 SShv) :=
    simplicialHomotopyOfCylinder εCyl hε0 hε1
  exact ⟨isQuasicategoryLeftAdjoint_of_strictCoreflection
      (piStarUpper_comp_piStarLower.{u, v} X C) ε hεLeft hεRight,
    isFullyFaithful_of_strictCoreflection
      (piStarUpper_comp_piStarLower.{u, v} X C) ε hεLeft⟩

/-- **HTT Lemma 7.3.6.11 (general coefficient quasicategory).** For any irreducible topological
space `X` and any quasicategory `C`, `π^* : Shv(*; C) ⟶ Shv(X; C)` is left adjoint to
`π_* : Shv(X; C) ⟶ Shv(*; C)`. -/
theorem isQuasicategoryLeftAdjoint_piStarUpper_piStarLower (X : Type u) [TopologicalSpace X]
    [IrreducibleSpace X] (C : SSet.{max u v}) [C.Quasicategory] :
    IsQuasicategoryLeftAdjoint (piStarUpper.{u, v} X C) (piStarLower.{u, v} X C) :=
  (piStar_adjunction_and_fullyFaithful.{u, v} X C).1

/-- For an irreducible space `X` and any quasicategory `C`, `π^* : Shv(*; C) ⟶ Shv(X; C)` is
fully faithful. -/
theorem isFullyFaithful_piStarUpper (X : Type u) [TopologicalSpace X] [IrreducibleSpace X]
    (C : SSet.{max u v}) [C.Quasicategory] :
    SimplicialMap.IsFullyFaithful (piStarUpper.{u, v} X C) :=
  (piStar_adjunction_and_fullyFaithful.{u, v} X C).2

/-- The constant-sheaf functor `q^* : spaces ⟶ Shv(X; spaces)` for an irreducible space `X`. -/
def constSpaceSheaf (X : Type u) [TopologicalSpace X] [IrreducibleSpace X] :
    spaces.{u} ⟶ (spaceSheaves.{u, u + 1} X spaces.{u} : SSet.{u + 1}) :=
  pointSheavesSpacesEmbed.{u} ≫ piStarUpper.{u, u + 1} X spaces.{u}

/-- The global-sections functor `q_* : Shv(X; spaces) ⟶ spaces`. -/
def globalSections (X : Type u) [TopologicalSpace X] :
    (spaceSheaves.{u, u + 1} X spaces.{u} : SSet.{u + 1}) ⟶ spaces.{u} :=
  piStarLower.{u, u + 1} X spaces.{u} ≫ pointSheavesEvalTop.{u, u + 1} spaces.{u}

/-- For an irreducible space `X`, global sections of a constant sheaf recover the original space
strictly. -/
@[reassoc (attr := simp)]
theorem constSpaceSheaf_comp_globalSections (X : Type u) [TopologicalSpace X]
    [IrreducibleSpace X] :
    constSpaceSheaf.{u} X ≫ globalSections.{u} X = 𝟙 spaces.{u} := by
  dsimp only [constSpaceSheaf, globalSections]
  rw [Category.assoc, ← Category.assoc (piStarUpper.{u, u + 1} X spaces.{u}),
    piStarUpper_comp_piStarLower, Category.id_comp, pointSheavesSpacesEmbed_comp_evalTop]

/-- **HTT Lemma 7.3.6.11 (adjunction with spaces).** For an irreducible space `X`, the constant
sheaf functor is left adjoint to the global sections functor. -/
theorem isQuasicategoryLeftAdjoint_constSpaceSheaf_globalSections (X : Type u)
    [TopologicalSpace X] [IrreducibleSpace X] :
    IsQuasicategoryLeftAdjoint (constSpaceSheaf.{u} X) (globalSections.{u} X) :=
  isQuasicategoryLeftAdjoint_comp
    pointSheavesSpacesEmbed.{u} (piStarUpper.{u, u + 1} X spaces.{u})
    (pointSheavesEvalTop.{u, u + 1} spaces.{u}) (piStarLower.{u, u + 1} X spaces.{u})
    isQuasicategoryLeftAdjoint_pointSheavesSpacesEmbed_evalTop.{u}
    (isQuasicategoryLeftAdjoint_piStarUpper_piStarLower.{u, u + 1} X spaces.{u})

/-- For an irreducible space `X`, the constant sheaf functor `spaces ⟶ Shv(X; spaces)` is
fully faithful. -/
theorem isFullyFaithful_constSpaceSheaf (X : Type u) [TopologicalSpace X] [IrreducibleSpace X] :
    SimplicialMap.IsFullyFaithful (constSpaceSheaf.{u} X) := by
  rw [SimplicialMap.isFullyFaithful_iff Q (constSpaceSheaf.{u} X)]
  have h1 := (SimplicialMap.isFullyFaithful_iff Q pointSheavesSpacesEmbed.{u}).1
    ((EnrichedEquivalence.isEquivalence_iff _).1
      isCategoricalEquivalence_pointSheavesSpacesEmbed.{u}).1
  have h2 := (SimplicialMap.isFullyFaithful_iff Q (piStarUpper.{u, u + 1} X spaces.{u})).1
    (isFullyFaithful_piStarUpper.{u, u + 1} X spaces.{u})
  intro x y
  dsimp only [constSpaceSheaf]
  rw [← RightMappingComparison.realizedHomMap_comp (R := coherentRealization)
    (v := coherentRealizationObjectsIso) rfl rfl rfl rfl rfl rfl rfl, (Q).map_comp]
  exact isIso_comp_of_isIso (h1 x y) (h2 _ _)

private theorem admitsFiniteColimits_opSpaces : AdmitsFiniteColimits spaces.{u}.op := by
  let : spaces.{u}.op.Quasicategory := quasicategory_op
  apply (admitsFiniteColimits_iff_exists_isInfinityColimit spaces.{u}.op).2
  intro K _ p
  have hFinLim : ∀ {J : SSet.{u + 1}}, HasCardinalLT J.N Cardinal.aleph0.{u + 1} →
      ∀ q : J ⟶ spaces.{u}, ∃ c, IsInfinityLimit q c := by
    intro J hJ q
    let : J.Finite := (isKappaSmall_aleph0_iff J).1 hJ
    let : FunctorToTypes.Small.{u} J := fun _ ↦ inferInstance
    obtain ⟨c, hc, _, hL⟩ := exists_limitDiagram_spaces q
    refine ⟨(simplicialOvercategoryVertexEquiv q).symm ⟨c, hc⟩, ?_⟩
    apply (isInfinityLimit_iff_isLimitDiagram _ _).2
    simpa only [Equiv.apply_symm_apply] using hL
  exact (hasKappaSmallLimits_iff_op_hasKappaSmallColimits spaces.{u} Cardinal.aleph0.{u + 1}).1
    (fun {J} hJ q ↦ hFinLim hJ q) ((isKappaSmall_aleph0_iff K).2 inferInstance) p

private def isTerminal_sectionSpace_fixedSource_onePoint (A : SSet.{u + 1}) :
    IsTerminal (sectionSpace (fixedSourceArrowsTarget (spaces.ofKan onePointSpace.{u}))
      (SSet.const (spaces.ofKan onePointSpace.{u}) : A ⟶ spaces.{u})) := by
  let one := spaces.ofKan onePointSpace.{u}
  let p := fixedSourceArrowsTarget one
  let b : A ⟶ spaces.{u} := SSet.const one
  let eIso := fixedTargetArrowsSpacesIso.{u}
  have hHomEq : eIso.hom = fixedTargetArrowsSource spaces.{u} one := rfl
  refine IsTerminal.ofUniqueHom (fun T ↦ ?_) (fun T f ↦ ?_)
  · let h0 : A ⊗ T ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u} :=
      SSet.const one ≫ eIso.inv ≫ fixedTargetArrowsInclusion spaces.{u} one
    have h0_src : h0 ≫ arrowEndpoint spaces.{u} 0 =
        stdSimplex.isTerminalObj₀.from (A ⊗ T) ≫ SSet.const one := by
      dsimp only [h0]
      rw [Category.assoc, Category.assoc]
      change SSet.const one ≫ eIso.inv ≫ eIso.hom = _
      rw [eIso.inv_hom_id, Category.comp_id]
      rfl
    have h0_tgt : h0 ≫ arrowEndpoint spaces.{u} 1 = SSet.const one := by
      dsimp only [h0]
      rw [Category.assoc, Category.assoc]
      change SSet.const one ≫ eIso.inv ≫
        (pullback.fst (arrowEndpoint spaces.{u} 1) (SSet.const one) ≫ arrowEndpoint spaces.{u} 1) = _
      rw [pullback.condition, ← Category.assoc, ← Category.assoc]
      have hTerm : (SSet.const one ≫ eIso.inv) ≫ pullback.snd _ _ =
          stdSimplex.isTerminalObj₀.from (A ⊗ T) := stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hTerm]
      rfl
    let g0 : A ⊗ T ⟶ fixedSourceArrows one :=
      pullback.lift h0 (stdSimplex.isTerminalObj₀.from (A ⊗ T)) h0_src
    have hg0 : g0 ≫ p = fst A T ≫ b := by
      change (pullback.lift h0 (stdSimplex.isTerminalObj₀.from (A ⊗ T)) h0_src ≫
        pullback.fst (arrowEndpoint spaces.{u} 0) (SSet.const one)) ≫ arrowEndpoint spaces.{u} 1 =
        fst A T ≫ SSet.const one
      rw [pullback.lift_fst, h0_tgt]
      rfl
    exact (sectionSpaceHomEquiv p b T).symm ⟨g0, hg0⟩
  · apply (sectionSpaceHomEquiv p b T).injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply]
    let g : A ⊗ T ⟶ pullback (arrowEndpoint spaces.{u} 0) (SSet.const one) :=
      (sectionSpaceHomEquiv p b T f).val
    have hg : g ≫ p = fst A T ≫ b := (sectionSpaceHomEquiv p b T f).property
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      have hg_tgt : (g ≫ pullback.fst (arrowEndpoint spaces.{u} 0) (SSet.const one)) ≫
            arrowEndpoint spaces.{u} 1 =
          stdSimplex.isTerminalObj₀.from (A ⊗ T) ≫ SSet.const one := by
        rw [Category.assoc]
        change g ≫ p = _
        rw [hg]
        rfl
      let k : A ⊗ T ⟶ fixedTargetArrows spaces.{u} one :=
        pullback.lift (g ≫ pullback.fst (arrowEndpoint spaces.{u} 0) (SSet.const one))
          (stdSimplex.isTerminalObj₀.from (A ⊗ T)) hg_tgt
      have hk_hom : k ≫ eIso.hom = SSet.const one := by
        rw [hHomEq]
        dsimp only [fixedTargetArrowsSource, fixedTargetArrowsInclusion, k]
        rw [← Category.assoc, pullback.lift_fst, Category.assoc, pullback.condition,
          ← Category.assoc]
        have hTerm : g ≫ pullback.snd _ _ = stdSimplex.isTerminalObj₀.from (A ⊗ T) :=
          stdSimplex.isTerminalObj₀.hom_ext _ _
        rw [hTerm]
        rfl
      have hk_eq : k = SSet.const one ≫ eIso.inv := by
        rw [Iso.eq_comp_inv]
        exact hk_hom
      have hInc : k ≫ fixedTargetArrowsInclusion spaces.{u} one =
          g ≫ pullback.fst (arrowEndpoint spaces.{u} 0) (SSet.const one) := pullback.lift_fst _ _ _
      change g ≫ pullback.fst (arrowEndpoint spaces.{u} 0) (SSet.const one) = _
      rw [← hInc, hk_eq, Category.assoc]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem isLimitDiagram_const_onePointSpace {K : SSet.{u + 1}} :
    IsLimitDiagram (SSet.const (spaces.ofKan onePointSpace.{u}) :
      simplicialLeftCone K ⟶ spaces.{u}) := by
  let one := spaces.ofKan onePointSpace.{u}
  let q : simplicialLeftCone K ⟶ spaces.{u} := SSet.const one
  let i := simplicialLeftConeDiagram.app K
  rw [isLimitDiagram_iff_pointedSectionRestriction q]
  have hpoint : (onePointSpaceVertex.{u}) = SSet.const one :=
    (spaces.yonedaEquiv_symm_ofKan onePointSpace).symm
  apply (sectionSpaceRestriction_equivalence_iff_of_sectionEquivalence _
    (undercategoryToFixedSource_sectionEquivalence hpoint) q i).2
  let hS := isTerminal_sectionSpace_fixedSource_onePoint (simplicialLeftCone K)
  let hT := isTerminal_sectionSpace_fixedSource_onePoint K
  let r := sectionSpaceRestriction i (fixedSourceArrowsTarget one) q
  have hInv : IsIso r := by
    let invR := hS.from (sectionSpace (fixedSourceArrowsTarget one) (i ≫ q))
    have hqi : i ≫ q = SSet.const one := rfl
    refine ⟨invR, hS.hom_ext _ _, ?_⟩
    exact (hqi ▸ hT).hom_ext _ _
  exact ⟨inv r,
    ⟨simplicialHomotopyOfCylinder (fst _ (Δ[1] : SSet.{u + 1}))
      (by
        change SSet.ι₀ ≫ fst _ (Δ[1] : SSet.{u + 1}) = r ≫ inv r
        rw [IsIso.hom_inv_id]; simp)
      (by simp)⟩,
    ⟨simplicialHomotopyOfCylinder (fst _ (Δ[1] : SSet.{u + 1}))
      (by
        change SSet.ι₀ ≫ fst _ (Δ[1] : SSet.{u + 1}) = inv r ≫ r
        rw [IsIso.inv_hom_id]; simp)
      (by simp)⟩⟩

private theorem pre_comp_evalAtVertex {A B C : SSet.{u}} (φ : A ⟶ B) (a : A _⦋0⦌) :
    (MonoidalClosed.pre φ).app C ≫ evalAtVertex a C = evalAtVertex (φ.app (op ⦋0⦌) a) C := by
  rw [comp_evalAtVertex, evalAtVertex, uncurry_pre, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp [SSet.const_comp]
  · simp

private theorem evalAtVertex_stdSimplex_eq_arrowEndpoint {C : SSet.{u}} (i : Fin 2) :
    evalAtVertex (stdSimplex.obj₀Equiv.symm i) C = arrowEndpoint C i := by
  dsimp only [evalAtVertex, arrowEndpoint, leftCylinderEndpoint]
  rfl

private theorem constSpaceSheaf_evalAtVertex (X : Type u) [TopologicalSpace X] [IrreducibleSpace X]
    (s : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve (Opens X)).op) _⦋0⦌) :
    let U : Opens X := (((uliftNerveOpensOpIso.{u, u + 1} X).inv.app (op ⦋0⦌) s).obj 0).down.unop
    (U = ⊥ → constSpaceSheaf.{u} X ≫ (spaceSheaves.{u, u + 1} X spaces.{u}).ι ≫
        evalAtVertex s spaces.{u} = SSet.const (spaces.ofKan onePointSpace.{u})) ∧
    (U ≠ ⊥ → constSpaceSheaf.{u} X ≫ (spaceSheaves.{u, u + 1} X spaces.{u}).ι ≫
        evalAtVertex s spaces.{u} = 𝟙 spaces.{u}) := by
  classical
  intro U
  let one := spaces.ofKan onePointSpace.{u}
  let sP : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve (Opens PUnit.{u + 1})).op) _⦋0⦌ :=
    (irreducibleMapSSet.{u, u + 1} X).app (op ⦋0⦌) s
  let iDelta : (Δ[1] : SSet.{u + 1}) _⦋0⦌ :=
    (opensPUnitUliftOpIso.{u, u + 1}).hom.app (op ⦋0⦌) sP
  have hStep : constSpaceSheaf.{u} X ≫ (spaceSheaves.{u, u + 1} X spaces.{u}).ι ≫
        evalAtVertex s spaces.{u} =
      fixedTargetArrowsSpacesIso.{u}.inv ≫ fixedTargetArrowsInclusion spaces.{u} one ≫
        evalAtVertex iDelta spaces.{u} := by
    have hPi : piStarUpper.{u, u + 1} X spaces.{u} ≫ (spaceSheaves.{u, u + 1} X spaces.{u}).ι =
        (spaceSheaves.{u, u + 1} PUnit.{u + 1} spaces.{u}).ι ≫
          piStarUpperPresheaves.{u, u + 1} X spaces.{u} := piStarUpper_ι X spaces.{u}
    have hIso : (pointSheavesIsoFinalTargetArrows.{u, u + 1} spaces.{u}).inv ≫
          (spaceSheaves.{u, u + 1} PUnit.{u + 1} spaces.{u}).ι =
        (finalTargetArrows spaces.{u}).ι ≫ (pointPresheavesIsoArrow.{u, u + 1} spaces.{u}).inv := by
      dsimp only [pointSheavesIsoFinalTargetArrows]
      exact Subcomplex.lift_ι _ _
    have hEval1 : (piStarUpperPresheaves.{u, u + 1} X spaces.{u} :
          ((ihom _).obj spaces.{u} ⟶ (ihom _).obj spaces.{u})) ≫ evalAtVertex s spaces.{u} =
        evalAtVertex sP spaces.{u} := pre_comp_evalAtVertex (irreducibleMapSSet.{u, u + 1} X) s
    have hEval2 : ((pointPresheavesIsoArrow.{u, u + 1} spaces.{u}).inv :
          ((ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u} ⟶ (ihom _).obj spaces.{u})) ≫
          evalAtVertex sP spaces.{u} =
        evalAtVertex iDelta spaces.{u} :=
      pre_comp_evalAtVertex (opensPUnitUliftOpIso.{u, u + 1}).hom sP
    calc constSpaceSheaf.{u} X ≫ (spaceSheaves.{u, u + 1} X spaces.{u}).ι ≫
            evalAtVertex s spaces.{u}
        = pointSheavesSpacesEmbed.{u} ≫
            (piStarUpper.{u, u + 1} X spaces.{u} ≫ (spaceSheaves.{u, u + 1} X spaces.{u}).ι) ≫
            evalAtVertex s spaces.{u} := rfl
      _ = fixedTargetArrowsSpacesIso.{u}.inv ≫ fixedTargetArrowsToFinalTarget isFinal_onePointSpace.{u} ≫
            ((pointSheavesIsoFinalTargetArrows.{u, u + 1} spaces.{u}).inv ≫
              (spaceSheaves.{u, u + 1} PUnit.{u + 1} spaces.{u}).ι) ≫
            (piStarUpperPresheaves.{u, u + 1} X spaces.{u} ≫ evalAtVertex s spaces.{u}) := by
          rw [hPi]; rfl
      _ = fixedTargetArrowsSpacesIso.{u}.inv ≫
            (fixedTargetArrowsToFinalTarget isFinal_onePointSpace.{u} ≫
              (finalTargetArrows spaces.{u}).ι) ≫
            ((pointPresheavesIsoArrow.{u, u + 1} spaces.{u}).inv ≫ evalAtVertex sP spaces.{u}) := by
          rw [hIso, hEval1]; rfl
      _ = fixedTargetArrowsSpacesIso.{u}.inv ≫ fixedTargetArrowsInclusion spaces.{u} one ≫
            evalAtVertex iDelta spaces.{u} := by
          rw [fixedTargetArrowsToFinalTarget_ι, hEval2]
  have hVal : iDelta = stdSimplex.obj₀Equiv.symm (if U = ⊥ then (1 : Fin 2) else 0) := by
    dsimp only [iDelta, sP, opensPUnitUliftOpIso, Iso.trans_hom, Iso.symm_hom,
      irreducibleMapSSet, opensPUnitOpNerveIso]
    change (stdSimplex.isoNerve 1).inv.app (op ⦋0⦌)
      ((nerveMap opensPUnitOpOrderIso.monotone.functor).app (op ⦋0⦌)
        (((uliftNerveOpensOpIso.{u, u + 1} PUnit.{u + 1}).hom ≫
          (uliftNerveOpensOpIso.{u, u + 1} PUnit.{u + 1}).inv).app (op ⦋0⦌)
          ((nerveMap (irreducibleMapOp.{u, u + 1} X)).app (op ⦋0⦌)
            ((uliftNerveOpensOpIso.{u, u + 1} X).inv.app (op ⦋0⦌) s)))) = _
    rw [Iso.hom_inv_id]
    have hTopNe : (⊤ : Opens PUnit.{u + 1}) ≠ ⊥ := fun h ↦ by
      have : PUnit.unit ∈ (⊥ : Opens PUnit.{u + 1}) := h ▸ trivial
      exact this
    have hObjEq : (opensPUnitOpOrderIso.{u, u + 1}.monotone.functor.obj
        ((irreducibleMapOp.{u, u + 1} X).obj
          (((uliftNerveOpensOpIso.{u, u + 1} X).inv.app (op ⦋0⦌) s).obj 0))).down =
        (if U = ⊥ then (1 : Fin 2) else 0) := by
      classical
      change (if irreducibleMap X U = ⊥ then (1 : Fin 2) else 0) = if U = ⊥ then 1 else 0
      by_cases hU : U = ⊥
      · have hIrr : irreducibleMap X U = ⊥ := by
          change (if U = ⊥ then (⊥ : Opens PUnit.{u + 1}) else ⊤) = ⊥
          rw [ite_eq_left hU]
        rw [hIrr, ite_eq_left rfl, ite_eq_left hU]
      · have hIrr : irreducibleMap X U = ⊤ := by
          change (if U = ⊥ then (⊥ : Opens PUnit.{u + 1}) else ⊤) = ⊤
          rw [ite_eq_right hU]
        rw [hIrr, ite_eq_right hTopNe, ite_eq_right hU]
    apply stdSimplex.obj₀Equiv.injective
    rw [Equiv.apply_symm_apply]
    exact hObjEq
  rw [hStep, hVal]
  constructor
  · intro hU
    rw [ite_eq_left hU, evalAtVertex_stdSimplex_eq_arrowEndpoint]
    dsimp only [fixedTargetArrowsInclusion]
    rw [pullback.condition, ← Category.assoc]
    have hTerm : fixedTargetArrowsSpacesIso.{u}.inv ≫ pullback.snd _ _ =
        stdSimplex.isTerminalObj₀.from spaces.{u} := stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hTerm]
    rfl
  · intro hU
    rw [ite_eq_right hU, evalAtVertex_stdSimplex_eq_arrowEndpoint]
    exact fixedTargetArrowsSpacesIso.{u}.inv_hom_id

/-- **HTT Lemma 7.3.6.11 (left exactness).** For any irreducible topological space `X`, the
constant-sheaf functor `spaces ⟶ Shv(X; spaces)` is left exact. -/
theorem isLeftExact_constSpaceSheaf (X : Type u) [TopologicalSpace X] [IrreducibleSpace X] :
    IsLeftExact (constSpaceSheaf.{u} X) := by
  apply (isLeftExact_iff_preservesFiniteLimitDiagrams admitsFiniteColimits_opSpaces
    (constSpaceSheaf.{u} X)).2
  intro K _ q hq
  apply isLimitDiagram_of_fullyFaithful (isFullyFaithful_fullSubcategory_ι _) (q ≫ constSpaceSheaf.{u} X)
  let qPre : simplicialJoin (Δ[0] : SSet.{u + 1}) K ⟶
      (ihom ((SSet.uliftFunctor.{u + 1, u}).obj (nerve (Opens X)).op)).obj spaces.{u} :=
    q ≫ constSpaceSheaf.{u} X ≫ (spaceSheaves.{u, u + 1} X spaces.{u}).ι
  change IsLimitDiagram (K := K) qPre
  apply limitDiagram_of_pointwise
  intro s
  have hAssoc : qPre ≫ evalAtVertex s spaces.{u} =
      q ≫ constSpaceSheaf.{u} X ≫ (spaceSheaves.{u, u + 1} X spaces.{u}).ι ≫
        evalAtVertex s spaces.{u} := rfl
  change IsLimitDiagram (qPre ≫ evalAtVertex s spaces.{u})
  rw [hAssoc]
  by_cases hU : (((uliftNerveOpensOpIso.{u, u + 1} X).inv.app (op ⦋0⦌) s).obj 0).down.unop = ⊥
  · rw [(constSpaceSheaf_evalAtVertex X s).1 hU]
    exact isLimitDiagram_const_onePointSpace
  · rw [(constSpaceSheaf_evalAtVertex X s).2 hU, Category.comp_id]
    exact hq

/-- **HTT Lemma 7.3.6.11.** If `X` is an irreducible topological space, then the ∞-topos
`Shv(X)` of space-valued sheaves on `X` has trivial shape. -/
theorem hasTrivialShape_spaceSheaves_of_irreducibleSpace (X : Type u) [TopologicalSpace X]
    [IrreducibleSpace X] :
    HasTrivialShape (spaceSheaves.{u, u + 1} X spaces.{u}) :=
  ⟨constSpaceSheaf.{u} X, globalSections.{u} X,
    isQuasicategoryLeftAdjoint_constSpaceSheaf_globalSections.{u} X,
    isLeftExact_constSpaceSheaf.{u} X,
    isFullyFaithful_constSpaceSheaf.{u} X⟩

end

end HigherToposTheory.PointSheavesTrivialShape
