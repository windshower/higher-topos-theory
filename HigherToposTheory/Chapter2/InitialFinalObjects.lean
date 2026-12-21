module

public import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
public import HigherToposTheory.Chapter1.EnrichedFinality
public import HigherToposTheory.Chapter1.GeometricKanComparison
public import HigherToposTheory.Chapter1.RealizedLiftingTests
public import HigherToposTheory.Chapter1.SimplicialGeometricEquivalenceCriterion
public import HigherToposTheory.Chapter2.HFinalContractibility
public import HigherToposTheory.Chapter2.LeftMappingSpaces
public import HigherToposTheory.Chapter2.StrongFinality
public import HigherToposTheory.Chapter2.StrongInitiality
public import HigherToposTheory.Chapter2.UndercategoryFiberPushouts
public import HigherToposTheory.Chapter2.UndercategoryLeftFibration
public import LeanFormalizations.Quasicategories.InitialObjects
public import Mathlib.CategoryTheory.Enriched.Opposite
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import LeanFormalizations.Quasicategories.CoherentRealizationInnerAnodyne
import LeanFormalizations.Quasicategories.FibrationDuality
import LeanFormalizations.Quasicategories.InitialVertexLeftAnodyne
import LeanFormalizations.Quasicategories.MappingSpaceDuality
import LeanFormalizations.Quasicategories.RightMappingSpaceFinal
import LeanFormalizations.Quasicategories.RightMappingSpaceFinality
import HigherToposTheory.Chapter1.OppositeTerminal

/-!
# Initial objects and final objects of nerves

[HTT Remark 1.2.12.6, Example 1.2.12.7 and Remark 1.2.12.8, printed p. 45](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=63)
(April 9, 2017).

Remark 1.2.12.6 dualizes the discussion of final objects. An object is
H-initial if every hom object out of it is final in H. For a simplicial
category this is H-finality in the opposite simplicial category. The shared
strongly initial predicate is strong finality in the simplicial opposite. It
is characterized by the Book undercategory projection, dual to Definition
1.2.12.3, and for a quasicategory by the shared left mapping spaces, dual to
Proposition 1.2.12.4.

Example 1.2.12.7 says that an object of an ordinary category is final in its
nerve exactly when it is final in the usual sense. We prove this for strong
finality and strong initiality for every category. Every boundary of
dimension at least three extends because the nerve is `2`-coskeletal. In
dimensions one and two the extension problem asks for a morphism between two
objects and for a commuting triangle with a final last vertex, or dually an
initial first vertex. For the H-final notion of Definition 1.2.12.1, an H-final
vertex of the nerve of a small category is final. The converse holds for the
nerve of a partial order, where every coherent hom into a greatest element is
the nerve of a poset of chains with a least element. For an arbitrary small
category the converse follows from the conditional form of Corollary 1.2.12.5.
It holds once the map of Proposition 2.2.4.1 into the object is a geometric weak
equivalence from every vertex, or once its first factor `f′` is. Both premises are
proved downstream, and `HigherToposTheory.Chapter4.RightMappingComparisonConsequences`
states the final and the initial case for every small category without them.

Remark 1.2.12.8 can be read in two ways, and we give a witness for each. In the
first reading, strong finality is compared along a categorical equivalence of
simplicial sets. Every inner anodyne map, in particular the inner horn inclusion
`Λ[2, 1] ⟶ Δ[2]`, is a categorical equivalence in the sense of Definition
1.1.5.14 (Lemma 2.2.5.2, imported from `Chapter1.CategoricalEquivalenceClosure`).
The vertex `2` is strongly final in `Δ[2]` but not in `Λ[2, 1]`, which is not an
∞-category. In the second reading, the strongly final vertices of a
single simplicial set are not closed under isomorphism in its homotopy category.
Take the preorder on three objects `⋆`, `0` and `1` in which `0` and `1` are
isomorphic and `⋆` lies below both. Keep the simplices of its nerve that do not
have both `⋆` and `1` as vertices. In this simplicial set `0` is strongly final
and isomorphic to `1` in the homotopy category, while `1` is not strongly final
because no edge runs from `⋆` to `1`. The simplicial set is not an ∞-category:
the inner horn `⋆ → 0 → 1` has no filler.
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory MorphismProperty
open LeanFormalizations.Quasicategories (IsFinal boundaryLastVertex boundaryFirstVertex)

universe u v w v₁

namespace HigherToposTheory

noncomputable section

/-! ## Remark 1.2.12.6: initial objects

The strongly initial predicate is the shared `LeanFormalizations.Quasicategories.IsInitial`.
`isInitial_iff_isFinal_op` and the undercategory criterion
`isInitial_iff_trivialKanFibrations_simplicialUndercategoryProjection` are in
`HigherToposTheory.Chapter2.StrongInitiality`, which this module re-exports.
-/

/-! ### Strongly initial vertices -/

section StrongInitial

open scoped Simplicial

open SSet
open LeanFormalizations.Quasicategories (rlp_monomorphisms_op_iff leftMappingSpace
  leftMappingSpaceOpIso)

private def opTerminalIso : SSet.opFunctor.obj (⊤_ SSet.{u}) ≅ ⊤_ SSet.{u} :=
  (isTerminalOpOfIsTerminal terminalIsTerminal).uniqueUpToIso terminalIsTerminal

/-- **The dual of HTT Proposition 1.2.12.4.** A vertex of a quasicategory is strongly
initial exactly when every left mapping space out of it has trivial Kan terminal map. -/
theorem isInitial_iff_trivialKanFibrations_leftMappingSpace {C : SSet.{u}} [C.Quasicategory]
    (x : C _⦋0⦌) :
    LeanFormalizations.Quasicategories.IsInitial C x ↔
      ∀ y : C _⦋0⦌, trivialKanFibrations (terminal.from (leftMappingSpace x y)) := by
  have : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have key (y : C _⦋0⦌) :
      (monomorphisms SSet.{u}).rlp (terminal.from
        (LeanFormalizations.Quasicategories.rightMappingSpace (opObjEquiv.symm y)
          (opObjEquiv.symm x))) ↔
        trivialKanFibrations (terminal.from (leftMappingSpace x y)) := by
    let e : Arrow.mk (opFunctor.map (terminal.from (leftMappingSpace x y))) ≅
        Arrow.mk (terminal.from (LeanFormalizations.Quasicategories.rightMappingSpace
          (opObjEquiv.symm y) (opObjEquiv.symm x))) :=
      Arrow.isoMk (leftMappingSpaceOpIso x y) opTerminalIso (terminal.hom_ext _ _)
    rw [← (monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff e, rlp_monomorphisms_op_iff,
      SSet.rlp_monomorphisms]
  rw [isInitial_iff_isFinal_op,
    LeanFormalizations.Quasicategories.isFinal_iff_rlp_monomorphisms_rightMappingSpace]
  exact ⟨fun h y ↦ (key y).1 (h _), fun h z ↦ (key (opObjEquiv z)).2 (h _)⟩

end StrongInitial

/-! ### H-initial objects -/

section HInitial

open scoped Simplicial

open LeanFormalizations.Quasicategories.RightMappingComparison
open LeanFormalizations.Quasicategories.SimplicialComponents

/-- **HTT Remark 1.2.12.6** for Definition 1.2.12.1, over an arbitrary monoidal base `V`.
An object is initial if every hom object out of it is a final object of `V`. -/
@[expose] def IsEnrichedInitial (V : Type v) [Category.{w} V] [MonoidalCategory V]
    {C : Type v₁} [EnrichedCategory V C] (c : C) : Prop :=
  ∀ d : C, Nonempty (IsTerminal (c ⟶[V] d))

/-- Over a braided base an object is initial exactly when it is final in the opposite
enriched category. -/
theorem isEnrichedInitial_iff_isEnrichedFinal_op (V : Type v) [Category.{w} V]
    [MonoidalCategory V] [BraidedCategory V] {C : Type v₁} [EnrichedCategory V C] (c : C) :
    IsEnrichedInitial V c ↔ IsEnrichedFinal V (op c) :=
  ⟨fun h d ↦ h d.unop, fun h d ↦ h (op d)⟩

/-- When the unit of `V` is final, every hom object out of an initial object is
isomorphic to the unit. -/
theorem isEnrichedInitial_iff_nonempty_iso_unit {V : Type v} [Category.{w} V]
    [MonoidalCategory V] (hV : IsTerminal (𝟙_ V)) {C : Type v₁} [EnrichedCategory V C] (c : C) :
    IsEnrichedInitial V c ↔ ∀ d : C, Nonempty ((c ⟶[V] d) ≅ 𝟙_ V) :=
  forall_congr' fun _ ↦ ⟨fun ⟨t⟩ ↦ ⟨t.uniqueUpToIso hV⟩, fun ⟨e⟩ ↦ ⟨hV.ofIso e.symm⟩⟩

namespace TopologicalCategory

/-- The dual of HTT Definition 1.2.12.1 for a topological category, in the geometric
model of H. -/
abbrev IsHInitial {C : TopologicalCategory.{u, v}} (x : C) : Prop :=
  IsEnrichedInitial GeometricHomotopyCategory.{u} (C := geometricHomotopyEnrichment C) x

/-- Hom spaces out of the object weakly equivalent to the point give an initial object. -/
theorem isHInitial_of_weakEquivalence {C : TopologicalCategory.{u, v}} {x : C}
    (h : ∀ d : C, ∃ f : (x ⟶[CompactlyGeneratedWeakHausdorff.{u}] d) ⟶
      𝟙_ CompactlyGeneratedWeakHausdorff.{u}, cgWeakEquivalences f) :
    IsHInitial x := fun d ↦ by
  obtain ⟨f, hf⟩ := h d
  exact ⟨isTerminalLocalizedObjOfHom toGeometricHomotopyCategory cgWeakEquivalences
    CartesianMonoidalCategory.isTerminalTensorUnit f hf⟩

end TopologicalCategory

section SimplicialCategory

variable {C : Type v} [EnrichedCategory SSet.{u} C]

/-- The dual of HTT Definition 1.2.12.1 for a simplicial category: every hom object
out of the object is final in the simplicial presentation of H. -/
abbrev IsHInitial (x : C) : Prop :=
  IsEnrichedInitial SimplicialGeometricHomotopyCategory.{u}
    (C := simplicialGeometricHomotopyEnrichment C) x

/-- The dual definition may be tested in any localization at geometric weak equivalences. -/
theorem isHInitial_iff {H : Type w} [Category H] (L : SSet.{u} ⥤ H)
    [L.IsLocalization simplicialGeometricWeakEquivalences] (x : C) :
    IsHInitial x ↔ ∀ d : C, Nonempty (IsTerminal (L.obj (x ⟶[SSet.{u}] d))) :=
  forall_congr' fun d ↦ nonempty_isTerminal_localized_iff toSimplicialGeometricHomotopyCategory
    simplicialGeometricWeakEquivalences L (x ⟶[SSet.{u}] (show C from d))

/-- **HTT Remark 1.2.12.6** for simplicial categories. An object is H-initial exactly
when it is H-final in the opposite simplicial category. -/
theorem isHInitial_iff_isHFinal_op (x : C) : IsHInitial x ↔ IsHFinal (op x) :=
  ⟨fun h d ↦ h d.unop, fun h d ↦ h (op d)⟩

/-- Hom objects out of the object weakly equivalent to the point give an initial object. -/
theorem isHInitial_of_weakEquivalence {x : C}
    (h : ∀ d : C, ∃ f : (x ⟶[SSet.{u}] d) ⟶ Δ[0], simplicialGeometricWeakEquivalences f) :
    IsHInitial x := fun d ↦ by
  obtain ⟨f, hf⟩ := h d
  exact ⟨isTerminalLocalizedObjOfHom toSimplicialGeometricHomotopyCategory
    simplicialGeometricWeakEquivalences SSet.stdSimplex.isTerminalObj₀ f hf⟩

/-- Every hom object out of an H-initial object has a vertex. -/
theorem IsHInitial.nonempty_hom {x : C} (h : IsHInitial x) (d : C) :
    Nonempty ((x ⟶[SSet.{u}] d) _⦋0⦌) := by
  obtain ⟨t⟩ := h d
  obtain ⟨a, -⟩ := (localizedSimplexEquiv toSimplicialGeometricHomotopyCategory ⦋0⦌
    (x ⟶[SSet.{u}] d)).surjective (t.from _)
  obtain ⟨p, -⟩ := SSet.π₀.mk_surjective a
  exact ⟨p⟩

end SimplicialCategory

namespace SimplicialMap

variable {X Y : SSet.{u}}

/-- **HTT Remark 1.2.12.6** for Definition 1.2.12.1 and a simplicial set. A vertex is
initial if every coherent hom out of its object is final in H. -/
abbrev IsHInitial (x : X _⦋0⦌) : Prop :=
  IsEnrichedInitial SimplicialGeometricHomotopyCategory.{u} (homotopyEnrichmentVertex X x)

private theorem vertex_surjective (X : SSet.{u}) :
    Function.Surjective (vertex coherentRealization coherentRealizationObjectsIso (X := X)) := by
  intro a
  exact ⟨coherentRealizationObjectsIso.hom.app X a,
    ConcreteCategory.congr_hom (coherentRealizationObjectsIso.hom_inv_id_app X) a⟩

/-- It suffices to test the coherent homs out of the vertex into original vertices,
in any localization at geometric weak equivalences. -/
theorem isHInitial_iff {H : Type w} [Category H] (L : SSet.{u} ⥤ H)
    [L.IsLocalization simplicialGeometricWeakEquivalences] (x : X _⦋0⦌) :
    IsHInitial x ↔ ∀ y : X _⦋0⦌, Nonempty (IsTerminal
      (L.obj (realizedHom coherentRealization coherentRealizationObjectsIso x y))) := by
  change HigherToposTheory.IsHInitial (C := coherentRealization.obj X)
    (vertex coherentRealization coherentRealizationObjectsIso x) ↔ _
  rw [HigherToposTheory.isHInitial_iff L]
  constructor
  · exact fun h y ↦ h _
  · intro h a
    obtain ⟨y, rfl⟩ := vertex_surjective X a
    exact h y

/-- Coherent homs out of the vertex weakly equivalent to the point give an initial vertex. -/
theorem isHInitial_of_weakEquivalence {x : X _⦋0⦌}
    (h : ∀ y : X _⦋0⦌, ∃ f : realizedHom coherentRealization coherentRealizationObjectsIso x y ⟶
      Δ[0], simplicialGeometricWeakEquivalences f) :
    IsHInitial x := by
  rw [isHInitial_iff toSimplicialGeometricHomotopyCategory]
  intro y
  obtain ⟨f, hf⟩ := h y
  exact ⟨isTerminalLocalizedObjOfHom toSimplicialGeometricHomotopyCategory
    simplicialGeometricWeakEquivalences SSet.stdSimplex.isTerminalObj₀ f hf⟩

/-- Every coherent hom out of an H-initial vertex has a vertex. -/
theorem IsHInitial.nonempty_realizedHom {x : X _⦋0⦌} (h : IsHInitial x) (y : X _⦋0⦌) :
    Nonempty ((realizedHom coherentRealization coherentRealizationObjectsIso x y) _⦋0⦌) :=
  HigherToposTheory.IsHInitial.nonempty_hom (C := coherentRealization.obj X) h _

/-- An H-initial vertex is initial in the ordinary homotopy category. -/
theorem IsHInitial.isInitial_homotopyCategory {x : X _⦋0⦌} (h : IsHInitial x) :
    Nonempty (IsInitial (SSet.HomotopyCategory.mk x)) := by
  rw [isHInitial_iff toSimplicialGeometricHomotopyCategory] at h
  have u (y : X _⦋0⦌) : Unique (SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk y) := by
    have : Unique (toSimplicialGeometricHomotopyCategory.obj Δ[0] ⟶
        toSimplicialGeometricHomotopyCategory.obj
          (realizedHom coherentRealization coherentRealizationObjectsIso x y)) :=
      isTerminalEquivUnique _ _ (h y).some _
    exact (localizedCoherentHomEquiv toSimplicialGeometricHomotopyCategory x y).symm.unique
  have hom (a : X.HomotopyCategory) : Nonempty (SSet.HomotopyCategory.mk x ⟶ a) := by
    induction a using SSet.HomotopyCategory.rec with
    | mk y => exact ⟨(u y).default⟩
  have sub (a : X.HomotopyCategory) (f g : SSet.HomotopyCategory.mk x ⟶ a) : f = g := by
    induction a using SSet.HomotopyCategory.rec with
    | mk y => exact (u y).uniq f |>.trans ((u y).uniq g).symm
  exact ⟨IsInitial.ofUniqueHom (fun a ↦ Classical.choice (hom a)) fun a f ↦ sub a _ _⟩

/-- H-initiality is invariant under isomorphisms of simplicial sets. -/
theorem isHInitial_iff_of_iso (e : X ≅ Y) (x : X _⦋0⦌) :
    IsHInitial (e.hom.app _ x) ↔ IsHInitial x := by
  rw [isHInitial_iff toSimplicialGeometricHomotopyCategory,
    isHInitial_iff toSimplicialGeometricHomotopyCategory]
  have hiso (y : X _⦋0⦌) : IsIso (realizedHomMap coherentRealization coherentRealizationObjectsIso
      e.hom (x := x) (y := y) rfl rfl) := by
    have : IsIso ((coherentRealization.map e.hom).map
        (vertex coherentRealization coherentRealizationObjectsIso x)
        (vertex coherentRealization coherentRealizationObjectsIso y)) :=
      EndpointChain.homMap_isIso (coherentRealization.mapIso e) _ _
    unfold realizedHomMap homMap
    infer_instance
  have hsurj : Function.Surjective (e.hom.app (op ⦋0⦌)) :=
    ((isIso_iff_bijective _).1 (inferInstance : IsIso (e.hom.app (op ⦋0⦌)))).2
  constructor
  · intro h y
    obtain ⟨t⟩ := h (e.hom.app _ y)
    exact ⟨IsTerminal.ofIso t (asIso (toSimplicialGeometricHomotopyCategory.map
      (realizedHomMap coherentRealization coherentRealizationObjectsIso e.hom rfl rfl))).symm⟩
  · intro h y'
    obtain ⟨y, rfl⟩ := hsurj y'
    obtain ⟨t⟩ := h y
    exact ⟨IsTerminal.ofIso t (asIso (toSimplicialGeometricHomotopyCategory.map
      (realizedHomMap coherentRealization coherentRealizationObjectsIso e.hom rfl rfl)))⟩

end SimplicialMap

end HInitial

/-! ## Example 1.2.12.7: final and initial objects of nerves -/

/-! ### Triangles in an ordinary nerve -/

namespace NerveTriangle

variable {C : Type u} [Category.{v} C] (a b c : C)

/-- The objects at the three vertices. -/
private def obj : Fin 3 → C
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨_ + 2, _⟩ => c

variable {a b c} (p : a ⟶ b) (q : b ⟶ c) (r : a ⟶ c)

/-- The three edges, with identities on the degenerate edges. -/
private def hom : ∀ i j : Fin 3, i ≤ j → (obj a b c i ⟶ obj a b c j)
  | ⟨0, _⟩, ⟨0, _⟩, _ => 𝟙 a
  | ⟨0, _⟩, ⟨1, _⟩, _ => p
  | ⟨0, _⟩, ⟨_ + 2, _⟩, _ => r
  | ⟨1, _⟩, ⟨0, _⟩, h => absurd (show 1 ≤ 0 from h) (by omega)
  | ⟨1, _⟩, ⟨1, _⟩, _ => 𝟙 b
  | ⟨1, _⟩, ⟨_ + 2, _⟩, _ => q
  | ⟨k + 2, _⟩, ⟨0, _⟩, h => absurd (show k + 2 ≤ 0 from h) (by omega)
  | ⟨k + 2, _⟩, ⟨1, _⟩, h => absurd (show k + 2 ≤ 1 from h) (by omega)
  | ⟨_ + 2, _⟩, ⟨_ + 2, _⟩, _ => 𝟙 c

private theorem hom_self (i : Fin 3) (h : i ≤ i) : hom p q r i i h = 𝟙 _ := by
  fin_cases i <;> rfl

/-- Composition holds except along the nondegenerate triangle. -/
private theorem hom_comp (i j k : Fin 3) (hij : i ≤ j) (hjk : j ≤ k) (hik : i ≤ k)
    (h : ¬ (i = 0 ∧ j = 1 ∧ k = 2)) :
    hom p q r i k hik = hom p q r i j hij ≫ hom p q r j k hjk := by
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals first
    | (exfalso; revert hij; decide)
    | (exfalso; revert hjk; decide)
    | (exfalso; exact h ⟨rfl, rfl, rfl⟩)
    | exact (Category.id_comp _).symm
    | exact (Category.comp_id _).symm

/-- A chain of vertices that misses the nondegenerate triangle. -/
private def chain {k : ℕ} (s : Fin (k + 1) →o Fin 3)
    (hs : ¬ ∃ i j l, i ≤ j ∧ j ≤ l ∧ s i = 0 ∧ s j = 1 ∧ s l = 2) :
    ComposableArrows C k where
  obj j := obj a b c (s j)
  map {i j} h := hom p q r (s i) (s j) (s.monotone (leOfHom h))
  map_id _ := hom_self p q r _ _
  map_comp {i j l} h h' := hom_comp p q r _ _ _ _ _ _ fun ⟨e₀, e₁, e₂⟩ ↦
    hs ⟨i, j, l, leOfHom h, leOfHom h', e₀, e₁, e₂⟩

open scoped Simplicial

private theorem not_triangle {k : ℕ} (s : (∂Δ[2] : SSet.{w}) _⦋k⦌) :
    ¬ ∃ i j l, i ≤ j ∧ j ≤ l ∧ s.1 i = 0 ∧ s.1 j = 1 ∧ s.1 l = 2 := by
  rintro ⟨i, j, l, -, -, h₀, h₁, h₂⟩
  obtain ⟨m, hm⟩ := (SSet.mem_boundary_iff_notMem_range s.1).1 s.2
  apply hm
  fin_cases m
  exacts [⟨i, h₀⟩, ⟨j, h₁⟩, ⟨l, h₂⟩]

/-- The boundary of the `2`-simplex with edges `p`, `q` and `r`, which need not commute. -/
private def boundaryMap : (∂Δ[2] : SSet.{max u v}) ⟶ nerve C where
  app _ := ↾fun s ↦ chain p q r (SSet.stdSimplex.asOrderHom s.1) (not_triangle s)
  naturality _ _ _ := by
    ext
    rfl

/-- The face of `boundaryMap` opposite the vertex `2` is the edge `p`. -/
private theorem yonedaEquiv_ι_two : SSet.yonedaEquiv (SSet.boundary.ι 2 ≫ boundaryMap p q r) =
    ComposableArrows.mk₁ p :=
  ComposableArrows.ext₁ rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The face of `boundaryMap` opposite the vertex `0` is the edge `q`. -/
private theorem yonedaEquiv_ι_zero : SSet.yonedaEquiv (SSet.boundary.ι 0 ≫ boundaryMap p q r) =
    ComposableArrows.mk₁ q :=
  ComposableArrows.ext₁ rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The face of `boundaryMap` opposite the vertex `1` is the edge `r`. -/
private theorem yonedaEquiv_ι_one : SSet.yonedaEquiv (SSet.boundary.ι 1 ≫ boundaryMap p q r) =
    ComposableArrows.mk₁ r :=
  ComposableArrows.ext₁ rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The last vertex of `boundaryMap` is `c`. -/
private theorem boundaryMap_last :
    (boundaryMap p q r).app _ (boundaryLastVertex 1) = nerveEquiv.symm c :=
  ComposableArrows.ext₀ rfl

/-- The first vertex of `boundaryMap` is `a`. -/
private theorem boundaryMap_first :
    (boundaryMap p q r).app _ (boundaryFirstVertex 1) = nerveEquiv.symm a :=
  ComposableArrows.ext₀ rfl

end NerveTriangle

open scoped Simplicial

/-! ### Boundary extensions into an ordinary nerve -/

section NerveBoundary

open SSet

variable {C : Type u} [Category.{v} C]

private theorem δ_yonedaEquiv_of_extension {Z : SSet.{w}} {n : ℕ} {f : (∂Δ[n + 1] : SSet) ⟶ Z}
    {g : Δ[n + 1] ⟶ Z} (hg : ∂Δ[n + 1].ι ≫ g = f) (i : Fin (n + 2)) :
    Z.δ i (yonedaEquiv g) = yonedaEquiv (boundary.ι i ≫ f) := by
  rw [← stdSimplex.yonedaEquiv_δ_comp, ← boundary.ι_ι, Category.assoc, hg]

private theorem extension_of_δ {Z : SSet.{w}} {n : ℕ} {f : (∂Δ[n + 1] : SSet) ⟶ Z}
    (σ : Z _⦋n + 1⦌) (h : ∀ i, Z.δ i σ = yonedaEquiv (boundary.ι i ≫ f)) :
    ∂Δ[n + 1].ι ≫ yonedaEquiv.symm σ = f :=
  boundary.hom_ext fun i ↦ by
    rw [← Category.assoc, boundary.ι_ι, stdSimplex.δ_comp_yonedaEquiv_symm, h i,
      Equiv.symm_apply_apply]

private theorem δ_zero_mk₁ {a b : C} (p : a ⟶ b) :
    (nerve C).δ 0 (ComposableArrows.mk₁ p) = nerveEquiv.symm b :=
  ComposableArrows.ext₀ rfl

private theorem δ_one_mk₁ {a b : C} (p : a ⟶ b) :
    (nerve C).δ 1 (ComposableArrows.mk₁ p) = nerveEquiv.symm a :=
  ComposableArrows.ext₀ rfl

private theorem mk₁_injective {a b : C} {p p' : a ⟶ b}
    (h : ComposableArrows.mk₁ p = ComposableArrows.mk₁ p') : p = p' := by
  rw [← Arrow.mk_inj]
  exact congrArg ComposableArrows.arrowEquiv h

/-- The two faces of a map from `∂Δ[1]` are its two vertices. -/
private theorem boundaryOne_faces {Z : SSet.{w}} (f : (∂Δ[1] : SSet) ⟶ Z) :
    yonedaEquiv (boundary.ι 0 ≫ f) = f.app _ (boundaryLastVertex 0) ∧
      yonedaEquiv (boundary.ι 1 ≫ f) = f.app _ (boundaryFirstVertex 0) := by
  rw [yonedaEquiv_comp, yonedaEquiv_comp]
  exact ⟨congrArg (f.app _) (Subtype.ext (by decide)),
    congrArg (f.app _) (Subtype.ext (by decide))⟩

/-- A morphism between the two vertices extends a map from `∂Δ[1]` into a nerve. -/
private theorem exists_extension_boundaryOne (f : (∂Δ[1] : SSet.{max u v}) ⟶ nerve C)
    {a b : C} (p : a ⟶ b) (ha : f.app _ (boundaryFirstVertex 0) = nerveEquiv.symm a)
    (hb : f.app _ (boundaryLastVertex 0) = nerveEquiv.symm b) :
    ∃ g : Δ[1] ⟶ nerve C, ∂Δ[1].ι ≫ g = f := by
  obtain ⟨h₀, h₁⟩ := boundaryOne_faces f
  refine ⟨_, extension_of_δ (ComposableArrows.mk₁ p) fun i ↦ ?_⟩
  fin_cases i
  · exact (δ_zero_mk₁ p).trans (hb.symm.trans h₀.symm)
  · exact (δ_one_mk₁ p).trans (ha.symm.trans h₁.symm)

/-- The faces and the extreme vertices of a map from `∂Δ[2]` into a nerve. -/
private theorem exists_boundaryTwo_mk₁ (f : (∂Δ[2] : SSet.{max u v}) ⟶ nerve C) :
    ∃ (a b c : C) (p : a ⟶ b) (q : b ⟶ c) (r : a ⟶ c),
      yonedaEquiv (boundary.ι 2 ≫ f) = ComposableArrows.mk₁ p ∧
      yonedaEquiv (boundary.ι 0 ≫ f) = ComposableArrows.mk₁ q ∧
      yonedaEquiv (boundary.ι 1 ≫ f) = ComposableArrows.mk₁ r ∧
      f.app _ (boundaryFirstVertex 1) = nerveEquiv.symm a ∧
      f.app _ (boundaryLastVertex 1) = nerveEquiv.symm c := by
  have v (i : Fin 3) (j : Fin 2) : (nerve C).δ j (yonedaEquiv (boundary.ι i ≫ f)) =
      f.app _ (yonedaEquiv (stdSimplex.δ j ≫ boundary.ι i)) :=
    (stdSimplex.yonedaEquiv_δ_comp _ j).symm.trans (by rw [← Category.assoc, yonedaEquiv_comp])
  have e₁ : yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ boundary.ι.{max u v} (2 : Fin 3)) =
      yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ boundary.ι (0 : Fin 3)) := Subtype.ext (by decide)
  have e₀ : yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ boundary.ι.{max u v} (2 : Fin 3)) =
      yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ boundary.ι (1 : Fin 3)) := Subtype.ext (by decide)
  have e₂ : yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ boundary.ι.{max u v} (0 : Fin 3)) =
      yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ boundary.ι (1 : Fin 3)) := Subtype.ext (by decide)
  have first : yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ boundary.ι.{max u v} (2 : Fin 3)) =
      boundaryFirstVertex 1 := Subtype.ext (by decide)
  have last : yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ boundary.ι.{max u v} (0 : Fin 3)) =
      boundaryLastVertex 1 := Subtype.ext (by decide)
  obtain ⟨a, b, p, hp⟩ := ComposableArrows.mk₁_surjective (yonedaEquiv (boundary.ι 2 ≫ f))
  obtain ⟨b', c, q, hq⟩ := ComposableArrows.mk₁_surjective (yonedaEquiv (boundary.ι 0 ≫ f))
  obtain ⟨a', c', r, hr⟩ := ComposableArrows.mk₁_surjective (yonedaEquiv (boundary.ι 1 ≫ f))
  have hb : b = b' := by
    have h := (v 2 0).trans ((congrArg (f.app _) e₁).trans (v 0 1).symm)
    rw [hp, hq, δ_zero_mk₁, δ_one_mk₁] at h
    exact nerveEquiv.symm.injective h
  have ha : a = a' := by
    have h := (v 2 1).trans ((congrArg (f.app _) e₀).trans (v 1 1).symm)
    rw [hp, hr, δ_one_mk₁, δ_one_mk₁] at h
    exact nerveEquiv.symm.injective h
  have hc : c = c' := by
    have h := (v 0 0).trans ((congrArg (f.app _) e₂).trans (v 1 0).symm)
    rw [hq, hr, δ_zero_mk₁, δ_zero_mk₁] at h
    exact nerveEquiv.symm.injective h
  subst hb ha hc
  refine ⟨a, b, c, p, q, r, hp, hq, hr, ?_, ?_⟩
  · rw [← first, ← v 2 1, hp, δ_one_mk₁]
  · rw [← last, ← v 0 0, hq, δ_zero_mk₁]

/-- A commuting triangle extends a map from `∂Δ[2]` into a nerve. -/
private theorem exists_extension_boundaryTwo (f : (∂Δ[2] : SSet.{max u v}) ⟶ nerve C)
    {a b c : C} {p : a ⟶ b} {q : b ⟶ c} {r : a ⟶ c}
    (hp : yonedaEquiv (boundary.ι 2 ≫ f) = ComposableArrows.mk₁ p)
    (hq : yonedaEquiv (boundary.ι 0 ≫ f) = ComposableArrows.mk₁ q)
    (hr : yonedaEquiv (boundary.ι 1 ≫ f) = ComposableArrows.mk₁ r) (h : p ≫ q = r) :
    ∃ g : Δ[2] ⟶ nerve C, ∂Δ[2].ι ≫ g = f := by
  refine ⟨_, extension_of_δ (ComposableArrows.mk₂ p q) fun i ↦ ?_⟩
  fin_cases i
  · exact (nerve.δ₀_mk₂_eq p q).trans hq.symm
  · exact (nerve.δ₁_mk₂_eq p q).trans ((congrArg ComposableArrows.mk₁ h).trans hr.symm)
  · exact (nerve.δ₂_mk₂_eq p q).trans hp.symm

/-- An extension of a map from `∂Δ[2]` into a nerve makes its triangle commute. -/
private theorem comp_eq_of_extension_boundaryTwo {f : (∂Δ[2] : SSet.{max u v}) ⟶ nerve C}
    {a b c : C} {p : a ⟶ b} {q : b ⟶ c} {r : a ⟶ c}
    (hp : yonedaEquiv (boundary.ι 2 ≫ f) = ComposableArrows.mk₁ p)
    (hq : yonedaEquiv (boundary.ι 0 ≫ f) = ComposableArrows.mk₁ q)
    (hr : yonedaEquiv (boundary.ι 1 ≫ f) = ComposableArrows.mk₁ r)
    {g : Δ[2] ⟶ nerve C} (hg : ∂Δ[2].ι ≫ g = f) : p ≫ q = r := by
  obtain ⟨a', b', c', p', q', hs⟩ := ComposableArrows.mk₂_surjective (yonedaEquiv g)
  have d₀ := δ_yonedaEquiv_of_extension hg 0
  have d₁ := δ_yonedaEquiv_of_extension hg 1
  have d₂ := δ_yonedaEquiv_of_extension hg 2
  rw [hs, nerve.δ₀_mk₂_eq, hq] at d₀
  rw [hs, nerve.δ₁_mk₂_eq, hr] at d₁
  rw [hs, nerve.δ₂_mk₂_eq, hp] at d₂
  have ha : a' = a := congrArg ComposableArrows.left d₂
  have hb : b' = b := congrArg ComposableArrows.left d₀
  have hc : c' = c := congrArg ComposableArrows.right d₀
  subst ha hb hc
  rw [← mk₁_injective d₂, ← mk₁_injective d₀]
  exact mk₁_injective d₁

/-- Every map from the boundary of a simplex of dimension at least three into a
nerve extends, because the nerve is `2`-coskeletal. -/
theorem exists_extension_boundary_nerve (n : ℕ) (hn : 2 ≤ n)
    (f : (∂Δ[n + 1] : SSet.{max u v}) ⟶ nerve C) :
    ∃ g : Δ[n + 1] ⟶ nerve C, ∂Δ[n + 1].ι ≫ g = f := by
  let L := (SimplexCategory.Truncated.inclusion 2).op
  have mem (m : (SimplexCategory.Truncated 2)ᵒᵖ) (s : (Δ[n + 1] : SSet.{max u v}).obj (L.obj m)) :
      s ∈ (∂Δ[n + 1]).obj (L.obj m) := by
    obtain ⟨⟨m, hm⟩⟩ := m
    change s ∈ (∂Δ[n + 1]).obj (op ⦋m.len⦌)
    rw [boundary_obj_eq_univ m.len (n + 1) (by have := hm; omega)]
    trivial
  let τ : L ⋙ (Δ[n + 1] : SSet.{max u v}) ⟶ L ⋙ nerve C :=
    { app m := ↾fun s ↦ f.app (L.obj m) ⟨s, mem m s⟩
      naturality m m' φ := by
        ext s
        exact ConcreteCategory.congr_hom (f.naturality (L.map φ)) ⟨s, mem m s⟩ }
  refine ⟨Functor.liftOfIsRightKanExtension (nerve C) (𝟙 (L ⋙ nerve C)) _ τ, ?_⟩
  apply Functor.hom_ext_of_isRightKanExtension (nerve C) (𝟙 (L ⋙ nerve C))
  rw [Functor.whiskerLeft_comp, Category.assoc, Functor.liftOfIsRightKanExtension_fac]
  ext m s
  rfl

end NerveBoundary

/-! ### Strongly final and strongly initial objects of nerves -/

section NerveStrong

open SSet

variable {C : Type u} [Category.{v} C]

/-- **HTT Example 1.2.12.7 for strong finality (Definition 1.2.12.3).** An object of
an ordinary category is strongly final in its nerve exactly when it is final. -/
theorem isFinal_nerve_iff_nonempty_isTerminal (X : C) :
    IsFinal (nerve C) (nerveEquiv.symm X) ↔ Nonempty (IsTerminal X) := by
  constructor
  · intro h
    have hom (Y : C) : Nonempty (Y ⟶ X) := by
      obtain ⟨e, h₁, h₀⟩ := IsFinal.exists_hom h (nerveEquiv.symm Y)
      obtain ⟨a, b, p, rfl⟩ := ComposableArrows.mk₁_surjective e
      rw [δ_one_mk₁] at h₁
      rw [δ_zero_mk₁] at h₀
      obtain rfl := nerveEquiv.symm.injective h₁
      obtain rfl := nerveEquiv.symm.injective h₀
      exact ⟨p⟩
    refine ⟨IsTerminal.ofUniqueHom (fun Y ↦ (hom Y).some) fun Y m ↦ ?_⟩
    have uniq (φ ψ : Y ⟶ X) : φ = ψ := by
      obtain ⟨g, hg⟩ := h 1 (NerveTriangle.boundaryMap (𝟙 Y) φ ψ)
        (NerveTriangle.boundaryMap_last _ _ _)
      have := comp_eq_of_extension_boundaryTwo (NerveTriangle.yonedaEquiv_ι_two _ _ _)
        (NerveTriangle.yonedaEquiv_ι_zero _ _ _) (NerveTriangle.yonedaEquiv_ι_one _ _ _) hg
      rwa [Category.id_comp] at this
    exact uniq _ _
  · rintro ⟨hX⟩ n f hf
    match n with
    | 0 =>
      let a := nerveEquiv (f.app _ (boundaryFirstVertex 0))
      exact exists_extension_boundaryOne f (hX.from a) (nerveEquiv.symm_apply_apply _).symm hf
    | 1 =>
      obtain ⟨a, b, c, p, q, r, hp, hq, hr, -, hc⟩ := exists_boundaryTwo_mk₁ f
      obtain rfl := nerveEquiv.symm.injective (hc.symm.trans hf)
      exact exists_extension_boundaryTwo f hp hq hr (hX.hom_ext _ _)
    | n + 2 => exact exists_extension_boundary_nerve (n + 2) (by omega) f

/-- **HTT Example 1.2.12.7 for strong initiality (Remark 1.2.12.6).** An object of
an ordinary category is strongly initial in its nerve exactly when it is initial. -/
theorem isInitial_nerve_iff_nonempty_isInitial (X : C) :
    LeanFormalizations.Quasicategories.IsInitial (nerve C) (nerveEquiv.symm X) ↔
      Nonempty (IsInitial X) := by
  refine LeanFormalizations.Quasicategories.isInitial_iff_boundary.trans ?_
  constructor
  · intro h
    have hom (Y : C) : Nonempty (X ⟶ Y) := by
      obtain ⟨e, h₁, h₀⟩ := LeanFormalizations.Quasicategories.IsInitial.exists_hom
        (LeanFormalizations.Quasicategories.isInitial_iff_boundary.2 h) (nerveEquiv.symm Y)
      obtain ⟨a, b, p, rfl⟩ := ComposableArrows.mk₁_surjective e
      rw [δ_one_mk₁] at h₁
      rw [δ_zero_mk₁] at h₀
      obtain rfl := nerveEquiv.symm.injective h₁
      obtain rfl := nerveEquiv.symm.injective h₀
      exact ⟨p⟩
    refine ⟨IsInitial.ofUniqueHom (fun Y ↦ (hom Y).some) fun Y m ↦ ?_⟩
    have uniq (φ ψ : X ⟶ Y) : φ = ψ := by
      obtain ⟨g, hg⟩ := h 1 (NerveTriangle.boundaryMap φ (𝟙 Y) ψ)
        (NerveTriangle.boundaryMap_first _ _ _)
      have := comp_eq_of_extension_boundaryTwo (NerveTriangle.yonedaEquiv_ι_two _ _ _)
        (NerveTriangle.yonedaEquiv_ι_zero _ _ _) (NerveTriangle.yonedaEquiv_ι_one _ _ _) hg
      rwa [Category.comp_id] at this
    exact uniq _ _
  · rintro ⟨hX⟩ n f hf
    match n with
    | 0 =>
      let b := nerveEquiv (f.app _ (boundaryLastVertex 0))
      exact exists_extension_boundaryOne f (hX.to b) hf (nerveEquiv.symm_apply_apply _).symm
    | 1 =>
      obtain ⟨a, b, c, p, q, r, hp, hq, hr, ha, -⟩ := exists_boundaryTwo_mk₁ f
      obtain rfl := nerveEquiv.symm.injective (ha.symm.trans hf)
      exact exists_extension_boundaryTwo f hp hq hr (hX.hom_ext _ _)
    | n + 2 => exact exists_extension_boundary_nerve (n + 2) (by omega) f

end NerveStrong

/-! ### The Book forms of Definition 1.2.12.3 for nerves -/

section NerveProjections

variable {C : Type u} [Category.{v} C]

/-- **HTT Example 1.2.12.7 for Definition 1.2.12.3 as printed.** The projection from the
Book overcategory of an object of a nerve is a trivial Kan fibration exactly when the
object is final. -/
theorem trivialKanFibrations_simplicialOvercategoryProjection_nerve_iff (X : C) :
    trivialKanFibrations (simplicialOvercategoryProjection
      (SSet.const (nerveEquiv.symm X) : (Δ[0] : SSet.{max u v}) ⟶ nerve C)) ↔
      Nonempty (IsTerminal X) :=
  (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection _).symm.trans
    (isFinal_nerve_iff_nonempty_isTerminal X)

/-- **HTT Example 1.2.12.7 for the dual of Definition 1.2.12.3.** The projection from the
Book undercategory of an object of a nerve is a trivial Kan fibration exactly when the
object is initial. -/
theorem trivialKanFibrations_simplicialUndercategoryProjection_nerve_iff (X : C) :
    trivialKanFibrations (simplicialUndercategoryProjection
      (SSet.const (nerveEquiv.symm X) : (Δ[0] : SSet.{max u v}) ⟶ nerve C)) ↔
      Nonempty (IsInitial X) :=
  (isInitial_iff_trivialKanFibrations_simplicialUndercategoryProjection _).symm.trans
    (isInitial_nerve_iff_nonempty_isInitial X)

end NerveProjections

/-! ### H-final and H-initial objects of nerves -/

section NerveH

open LeanFormalizations.Quasicategories (toKanHomotopyCategory)

/-- A simplicial set with a strongly initial vertex is weakly contractible. -/
private theorem weakEquivalence_toPoint_of_isInitial {X : SSet.{u}} {x : X _⦋0⦌}
    (hx : LeanFormalizations.Quasicategories.IsInitial X x) :
    simplicialGeometricWeakEquivalences (SSet.stdSimplex.isTerminalObj₀.from X) := by
  have h₁ : IsIso (toKanHomotopyCategory.map (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)) :=
    isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
      (simplicialGeometricWeakEquivalences_of_anodyneExtensions
        (LeanFormalizations.Quasicategories.leftAnodyneExtensions_le_anodyneExtensions _
          hx.leftAnodyneExtensions_point))
  have h₂ : IsIso (toKanHomotopyCategory.map
      ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫ SSet.stdSimplex.isTerminalObj₀.from X)) := by
    rw [SSet.stdSimplex.isTerminalObj₀.hom_ext
      ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫ SSet.stdSimplex.isTerminalObj₀.from X) (𝟙 _),
      CategoryTheory.Functor.map_id]
    infer_instance
  rw [Functor.map_comp] at h₂
  exact simplicialGeometricWeakEquivalences_of_isIso_toKanHomotopyCategory_map _
    (IsIso.of_isIso_comp_left (toKanHomotopyCategory.map (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X))
      (toKanHomotopyCategory.map (SSet.stdSimplex.isTerminalObj₀.from X)))

variable {A : Type u} [PartialOrder A]

/-- The edge chain is the least chain with given endpoints. -/
private def isInitialEdge {a b : A} (hab : a ≤ b) : IsInitial (EndpointChain.edge hab) :=
  IsInitial.ofUniqueHom (fun s ↦ homOfLE (by
      rw [EndpointChain.le_iff]
      intro x hx
      rcases (EndpointChain.mem_edge hab x).1 hx with rfl | rfl
      exacts [s.left, s.right]))
    fun _ _ ↦ Subsingleton.elim _ _

/-- In the coherent realization of a nerve of a poset, the hom between comparable
objects is weakly contractible. -/
private theorem weakEquivalence_endpointHom {a b : A} (hab : a ≤ b) :
    simplicialGeometricWeakEquivalences (SSet.stdSimplex.isTerminalObj₀.from
      (EndpointChain.endpoint a ⟶[SSet.{u}] EndpointChain.endpoint b)) := by
  have hN := weakEquivalence_toPoint_of_isInitial
    ((isInitial_nerve_iff_nonempty_isInitial (EndpointChain.edge hab)).2 ⟨isInitialEdge hab⟩)
  have hcomp : SSet.stdSimplex.isTerminalObj₀.from
      (EndpointChain.endpoint a ⟶[SSet.{u}] EndpointChain.endpoint b) =
      (EndpointChain.homIso a b).hom ≫ SSet.stdSimplex.isTerminalObj₀.from _ :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  apply simplicialGeometricWeakEquivalences_of_isIso_toKanHomotopyCategory_map
  rw [hcomp, Functor.map_comp]
  have := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _ hN
  infer_instance

/-- **HTT Example 1.2.12.7 for posets and Definition 1.2.12.1.** A greatest element
of a partial order is an H-final vertex of its nerve. -/
theorem SimplicialMap.isHFinal_nerve_of_forall_le {b : A} (hb : ∀ a, a ≤ b) :
    SimplicialMap.IsHFinal (X := nerve A) (nerveEquiv.symm b) := by
  refine SimplicialMap.isHFinal_of_weakEquivalence fun x ↦ ?_
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
  have h := weakEquivalence_endpointHom.{u} (hb a)
  rw [← vertex_nerveEquiv_symm, ← vertex_nerveEquiv_symm] at h
  exact ⟨_, h⟩

/-- **HTT Example 1.2.12.7 for posets and the dual of Definition 1.2.12.1.** A least
element of a partial order is an H-initial vertex of its nerve. -/
theorem SimplicialMap.isHInitial_nerve_of_forall_le {a : A} (ha : ∀ b, a ≤ b) :
    SimplicialMap.IsHInitial (X := nerve A) (nerveEquiv.symm a) := by
  refine SimplicialMap.isHInitial_of_weakEquivalence fun y ↦ ?_
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective y
  have h := weakEquivalence_endpointHom.{u} (ha b)
  rw [← vertex_nerveEquiv_symm, ← vertex_nerveEquiv_symm] at h
  exact ⟨_, h⟩

end NerveH

section NerveHomotopyCategory

variable {C : Type u} [Category.{u} C]

/-- The comparison from the homotopy category of a nerve to the category. -/
private abbrev nerveHomotopyFunctor (C : Type u) [Category.{u} C] :
    (nerve C).HomotopyCategory ⥤ C :=
  SSet.Truncated.HomotopyCategory.descOfTruncation (𝟙 ((SSet.truncation 2).obj (nerve C)))

private theorem nerveHomotopyFunctor_map_homMk {X Y : C} (f : X ⟶ Y) :
    (nerveHomotopyFunctor C).map (SSet.HomotopyCategory.homMk (nerve.edgeMk f)) = f :=
  (SSet.Truncated.HomotopyCategory.descOfTruncation_map_homMk _ _).trans
    (nerve.homEquiv_edgeMk f)

/-- An H-final vertex of the nerve of a small category is a final object (HTT Example
1.2.12.7, the direction from Definition 1.2.12.1). -/
theorem SimplicialMap.IsHFinal.nonempty_isTerminal_nerve {X : C}
    (h : SimplicialMap.IsHFinal (X := nerve C) (nerveEquiv.symm X)) : Nonempty (IsTerminal X) := by
  obtain ⟨t⟩ := h.isTerminal_homotopyCategory
  refine ⟨IsTerminal.ofUniqueHom (fun Y ↦ (nerveHomotopyFunctor C).map
    (t.from (SSet.HomotopyCategory.mk (nerveEquiv.symm Y)))) fun Y m ↦ ?_⟩
  rw [← nerveHomotopyFunctor_map_homMk m]
  exact congrArg (nerveHomotopyFunctor C).map (t.hom_ext _ _)

/-- An H-initial vertex of the nerve of a small category is an initial object. -/
theorem SimplicialMap.IsHInitial.nonempty_isInitial_nerve {X : C}
    (h : SimplicialMap.IsHInitial (X := nerve C) (nerveEquiv.symm X)) : Nonempty (IsInitial X) := by
  obtain ⟨t⟩ := h.isInitial_homotopyCategory
  refine ⟨IsInitial.ofUniqueHom (fun Y ↦ (nerveHomotopyFunctor C).map
    (t.to (SSet.HomotopyCategory.mk (nerveEquiv.symm Y)))) fun Y m ↦ ?_⟩
  rw [← nerveHomotopyFunctor_map_homMk m]
  exact congrArg (nerveHomotopyFunctor C).map (t.hom_ext _ _)

end NerveHomotopyCategory

section PosetNerve

variable {A : Type u} [PartialOrder A]

/-- **HTT Example 1.2.12.7 for the nerve of a partial order (Definition 1.2.12.1).** An
element is an H-final vertex of the nerve exactly when it is a final object. -/
theorem SimplicialMap.isHFinal_nerve_iff_nonempty_isTerminal (b : A) :
    SimplicialMap.IsHFinal (X := nerve A) (nerveEquiv.symm b) ↔ Nonempty (IsTerminal b) :=
  ⟨SimplicialMap.IsHFinal.nonempty_isTerminal_nerve, fun ⟨t⟩ ↦
    SimplicialMap.isHFinal_nerve_of_forall_le fun a ↦ leOfHom (t.from a)⟩

/-- **HTT Example 1.2.12.7 for the nerve of a partial order, initial objects.** An element
is an H-initial vertex of the nerve exactly when it is an initial object. -/
theorem SimplicialMap.isHInitial_nerve_iff_nonempty_isInitial (a : A) :
    SimplicialMap.IsHInitial (X := nerve A) (nerveEquiv.symm a) ↔ Nonempty (IsInitial a) :=
  ⟨SimplicialMap.IsHInitial.nonempty_isInitial_nerve, fun ⟨t⟩ ↦
    SimplicialMap.isHInitial_nerve_of_forall_le fun b ↦ leOfHom (t.to b)⟩

end PosetNerve

section NerveHConditional

open LeanFormalizations.Quasicategories (Straightening.fiberToStraightening
  Straightening.sliceProjection)

variable {C : Type u} [Category.{u} C]

/-- **HTT Example 1.2.12.7 for Definition 1.2.12.1, conditional on Proposition 2.2.4.1.**
An object of a small category is an H-final vertex of the nerve exactly when it is final,
provided the map of Proposition 2.2.4.1 into it is a geometric weak equivalence from every
vertex. -/
theorem SimplicialMap.isHFinal_nerve_iff_nonempty_isTerminal_of_rightMappingComparison (X : C)
    (h : ∀ Y : (nerve C) _⦋0⦌,
      simplicialGeometricWeakEquivalences (rightMappingComparison Y (nerveEquiv.symm X))) :
    SimplicialMap.IsHFinal (X := nerve C) (nerveEquiv.symm X) ↔ Nonempty (IsTerminal X) :=
  (SimplicialMap.isHFinal_iff_isFinal_of_rightMappingComparison _ h).trans
    (isFinal_nerve_iff_nonempty_isTerminal X)

/-- The previous result with the hypothesis placed on the first factor `f′` of Proposition
2.2.4.1, Proposition 2.2.3.15 for the slice projection over the object. -/
theorem SimplicialMap.isHFinal_nerve_iff_nonempty_isTerminal_of_fiberToStraightening (X : C)
    (h : ∀ Y : (nerve C) _⦋0⦌, simplicialGeometricWeakEquivalences
      (Straightening.fiberToStraightening coherentRealization coherentRealizationObjectsIso
        (Straightening.sliceProjection (nerveEquiv.symm X)) Y)) :
    SimplicialMap.IsHFinal (X := nerve C) (nerveEquiv.symm X) ↔ Nonempty (IsTerminal X) :=
  (SimplicialMap.isHFinal_iff_isFinal_of_fiberToStraightening _ h).trans
    (isFinal_nerve_iff_nonempty_isTerminal X)

end NerveHConditional

/-! ### The interval -/

section Interval

private theorem isoNerve_vertex (n : ℕ) (i : Fin (n + 1)) :
    (SSet.stdSimplex.isoNerve.{u} n).hom.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i) =
      nerveEquiv.symm (ULift.up i) :=
  ComposableArrows.ext₀ rfl

/-- **Witness for the dual of HTT Definition 1.2.12.1.** The vertex 0 of Δ[1] is H-initial. -/
theorem isHInitial_stdSimplex_zero :
    SimplicialMap.IsHInitial (SSet.stdSimplex.obj₀Equiv.{u}.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌) := by
  have h := SimplicialMap.isHInitial_nerve_of_forall_le.{u} (a := (ULift.up 0 : ULift.{u} (Fin 2)))
    fun b ↦ ULift.up_le.2 (Fin.zero_le b.down)
  rw [← isoNerve_vertex] at h
  exact (SimplicialMap.isHInitial_iff_of_iso (SSet.stdSimplex.isoNerve 1) _).1 h

/-- **Witness for the dual of HTT Definition 1.2.12.1.** The vertex 1 of Δ[1] is not H-initial. -/
theorem not_isHInitial_stdSimplex_one :
    ¬ SimplicialMap.IsHInitial (SSet.stdSimplex.obj₀Equiv.{u}.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌) := by
  intro h
  rw [← SimplicialMap.isHInitial_iff_of_iso (SSet.stdSimplex.isoNerve 1), isoNerve_vertex] at h
  obtain ⟨t⟩ := h.nonempty_isInitial_nerve
  exact absurd (leOfHom (t.to (ULift.up 0 : ULift.{u} (Fin 2)))) (by decide)

end Interval

/-! ## Remark 1.2.12.8 -/

/-! ### Strong finality along a categorical equivalence -/

section InnerHorn

open SSet

/-- The vertex `i` of the inner horn Λ[2, 1]. -/
abbrev innerHornTwoOneVertex (i : Fin 3) : (Λ[2, 1] : SSet.{u}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm i, by simp⟩

/-- The inner horn Λ[2, 1] has no edge from `0` to `2`. -/
private theorem no_edge_horn_two_one (e : (Λ[2, 1] : SSet.{u}) _⦋1⦌)
    (h₁ : (Λ[2, 1] : SSet.{u}).δ 1 e = innerHornTwoOneVertex 0)
    (h₀ : (Λ[2, 1] : SSet.{u}).δ 0 e = innerHornTwoOneVertex 2) : False := by
  have s₀ : e.1 0 = 0 := congrArg (fun z : (Λ[2, 1] : SSet.{u}) _⦋0⦌ ↦ z.1 0) h₁
  have s₁ : e.1 1 = 2 := congrArg (fun z : (Λ[2, 1] : SSet.{u}) _⦋0⦌ ↦ z.1 0) h₀
  obtain ⟨j, hj, hr⟩ := (mem_horn_iff_notMem_range e.1 1).1 e.2
  fin_cases j
  · exact hr ⟨0, s₀⟩
  · exact hj rfl
  · exact hr ⟨1, s₁⟩

/-- The inner horn inclusion `Λ[2, 1] ⟶ Δ[2]` is a categorical equivalence in the sense of
HTT Definition 1.1.5.14. -/
theorem SimplicialMap.isCategoricalEquivalence_horn_two_one :
    SimplicialMap.IsCategoricalEquivalence (Λ[2, 1].ι : (Λ[2, 1] : SSet.{u}) ⟶ Δ[2]) :=
  SimplicialMap.isCategoricalEquivalence_of_innerAnodyneExtensions
    (innerAnodyneExtensions.horn_ι (by decide) (by decide))

/-- The vertex `2` of Δ[2] is strongly final. -/
theorem isFinal_stdSimplex_two_two :
    IsFinal (Δ[2] : SSet.{u}) (stdSimplex.obj₀Equiv.symm 2) := by
  have h := (isFinal_nerve_iff_nonempty_isTerminal (ULift.up 2 : ULift.{u} (Fin 3))).2
    ⟨IsTerminal.ofUniqueHom (fun a ↦ homOfLE (ULift.up_le.2 (Fin.le_last a.down)))
      fun _ _ ↦ Subsingleton.elim _ _⟩
  have := h.map_iso (stdSimplex.isoNerve 2).symm
  rwa [← isoNerve_vertex, Iso.symm_hom, Iso.hom_inv_id_app_apply] at this

/-- The vertex `2` of the inner horn Λ[2, 1] is not strongly final: there is no edge
from `0` to `2`. -/
theorem not_isFinal_horn_two_one_two :
    ¬ IsFinal (Λ[2, 1] : SSet.{u}) (innerHornTwoOneVertex 2) := by
  intro h
  obtain ⟨e, h₁, h₀⟩ := h.exists_hom (innerHornTwoOneVertex 0)
  exact no_edge_horn_two_one e h₁ h₀

/-- The inner horn Λ[2, 1] is not an ∞-category. -/
theorem not_quasicategory_horn_two_one : ¬ (Λ[2, 1] : SSet.{u}).Quasicategory := by
  intro hq
  obtain ⟨g, hg⟩ := SSet.Quasicategory.hornFilling (n := 2) (i := 1) (by decide) (by decide)
    (𝟙 (Λ[2, 1] : SSet.{u}))
  have hv (i : Fin 3) : g.app _ (stdSimplex.obj₀Equiv.symm i) = innerHornTwoOneVertex i :=
    (ConcreteCategory.congr_hom (congr_app hg (op ⦋0⦌)) (innerHornTwoOneVertex i)).symm
  have face (j : Fin 2) (i : Fin 3)
      (hi : yonedaEquiv (stdSimplex.δ j ≫ stdSimplex.δ (1 : Fin 3)) =
        stdSimplex.obj₀Equiv.symm i) :
      (Λ[2, 1] : SSet.{u}).δ j (yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ g)) =
        innerHornTwoOneVertex i := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, yonedaEquiv_comp, hi, hv]
  exact no_edge_horn_two_one _ (face 1 0 (by decide)) (face 0 2 (by decide))

/-- **HTT Remark 1.2.12.8, along a categorical equivalence.** A categorical equivalence
from a simplicial set that is not an ∞-category to an ∞-category can carry a vertex that is
not strongly final to a strongly final one. The inner horn inclusion `Λ[2, 1] ⟶ Δ[2]` does
this at the vertex `2`. -/
theorem exists_isCategoricalEquivalence_not_isFinal_isFinal :
    ∃ (X Y : SSet.{u}) (f : X ⟶ Y) (x : X _⦋0⦌), ¬ X.Quasicategory ∧ Y.Quasicategory ∧
      SimplicialMap.IsCategoricalEquivalence f ∧ ¬ IsFinal X x ∧ IsFinal Y (f.app _ x) :=
  ⟨_, _, Λ[2, 1].ι, innerHornTwoOneVertex 2, not_quasicategory_horn_two_one, inferInstance,
    SimplicialMap.isCategoricalEquivalence_horn_two_one, not_isFinal_horn_two_one_two,
    isFinal_stdSimplex_two_two⟩

end InnerHorn

/-! ### Strong finality of isomorphic vertices

The preorder below has objects `star`, `zero` and `one`, with `zero` and `one` isomorphic and
`star` below both. The simplicial set `IsoWitness.sub` keeps the simplices of its nerve that do
not have both `star` and `one` as vertices. -/

namespace IsoWitness

open SSet

/-- Three objects: `star` lies below the two isomorphic objects `zero` and `one`. -/
private inductive Obj : Type u where
  | star
  | zero
  | one
  deriving DecidableEq

private instance : Preorder Obj.{u} where
  le a b := a = .star ∨ b ≠ .star
  le_refl a := by cases a <;> simp
  le_trans a b c hab hbc := by cases a <;> cases b <;> cases c <;> simp_all

/-- The simplices of the nerve that do not have both `star` and `one` as vertices. -/
private def sub : (nerve Obj.{u}).Subcomplex where
  obj _ := {s | ∀ i j, s.obj i = .star → s.obj j ≠ .one}
  map _ _ hs := fun _ _ ↦ hs _ _

private theorem mem_sub_of_ne_star {n : SimplexCategoryᵒᵖ} {s : (nerve Obj.{u}).obj n}
    (h : ∀ i, s.obj i ≠ .star) : s ∈ sub.obj n :=
  fun i _ hi ↦ absurd hi (h i)

/-- A simplex of `sub` is determined by its vertices, since the preorder is thin. -/
private theorem sub_ext {n : ℕ} {s t : (sub.{u} : SSet.{u}) _⦋n⦌}
    (h : ∀ k, s.1.obj k = t.1.obj k) : s = t :=
  Subtype.ext (nerve.ext_of_isThin (funext h))

/-- The vertex of `sub` at an object. -/
private def vert (a : Obj.{u}) : (sub.{u} : SSet.{u}) _⦋0⦌ :=
  ⟨nerveEquiv.symm a, fun i j hi hj ↦ by
    fin_cases i; fin_cases j
    exact absurd (hi.symm.trans hj) (by decide)⟩

/-- `sub` has no edge from `star` to `one`. -/
private theorem no_edge (e : (sub.{u} : SSet.{u}) _⦋1⦌)
    (h₁ : (sub : SSet.{u}).δ 1 e = vert .star) (h₀ : (sub : SSet.{u}).δ 0 e = vert .one) :
    False :=
  e.2 0 1 (congrArg (fun z : (sub.{u} : SSet.{u}) _⦋0⦌ ↦ z.1.obj 0) h₁)
    (congrArg (fun z : (sub.{u} : SSet.{u}) _⦋0⦌ ↦ z.1.obj 0) h₀)

private theorem not_isFinal_one : ¬ IsFinal (sub.{u} : SSet.{u}) (vert .one) := fun h ↦ by
  obtain ⟨e, h₁, h₀⟩ := h.exists_hom (vert .star)
  exact no_edge e h₁ h₀

private def isTerminalZero : IsTerminal (Obj.zero : Obj.{u}) :=
  IsTerminal.ofUniqueHom (fun _ ↦ homOfLE (Or.inr (by decide))) fun _ _ ↦ Subsingleton.elim _ _

/-- The vertex `zero` is strongly final in `sub`. A boundary in `sub` with last vertex `zero`
has a filler in the nerve. In dimension at least two every pair of its vertices already lies
in a face of the boundary, and in dimension one its last vertex is `zero`, so the filler lies
in `sub`. -/
private theorem isFinal_zero : IsFinal (sub.{u} : SSet.{u}) (vert .zero) := by
  intro n f hf
  have hN := (isFinal_nerve_iff_nonempty_isTerminal (Obj.zero : Obj.{u})).2 ⟨isTerminalZero⟩
  obtain ⟨g, hg⟩ := hN n (f ≫ sub.ι) (congrArg Subtype.val hf)
  have face (k : Fin (n + 2)) : (nerve Obj.{u}).δ k (yonedaEquiv g) ∈ sub.obj _ := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← boundary.ι_ι, Category.assoc, hg, ← Category.assoc,
      yonedaEquiv_comp]
    exact Subtype.property _
  have mem : yonedaEquiv g ∈ sub.obj _ := by
    intro i j hi hj
    match n with
    | 0 =>
      have e : yonedaEquiv (boundary.ι.{u} (0 : Fin 2)) = boundaryLastVertex 0 :=
        Subtype.ext (by decide)
      have h1 : (yonedaEquiv g).obj 1 = .zero := by
        change ((nerve Obj.{u}).δ 0 (yonedaEquiv g)).obj 0 = _
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← boundary.ι_ι, Category.assoc, hg,
          ← Category.assoc, yonedaEquiv_comp, yonedaEquiv_comp, e, hf]
        rfl
      have hi1 : i ≠ 1 := by rintro rfl; exact absurd (h1.symm.trans hi) (by decide)
      have hj1 : j ≠ 1 := by rintro rfl; exact absurd (h1.symm.trans hj) (by decide)
      have key : ∀ a b : Fin 2, a ≠ 1 → b ≠ 1 → a = b := by decide
      obtain rfl := key i j hi1 hj1
      exact absurd (hi.symm.trans hj) (by decide)
    | m + 1 =>
      obtain ⟨k, hki, hkj⟩ : ∃ k : Fin (m + 3), i ≠ k ∧ j ≠ k := by
        by_contra! h
        have h0 := h ⟨0, by omega⟩
        have h1 := h ⟨1, by omega⟩
        have h2 := h ⟨2, by omega⟩
        simp only [ne_eq, Fin.ext_iff] at h0 h1 h2
        omega
      obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hki
      obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hkj
      exact face k i' j' hi hj
  refine ⟨Subcomplex.lift g ?_, ?_⟩
  · rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
    exact mem
  · rw [← cancel_mono sub.ι, Category.assoc, Subcomplex.lift_ι, hg]

/-- The chain `star ≤ zero ≤ one`. -/
private def chain : ComposableArrows Obj.{u} 2 :=
  ComposableArrows.mk₂ (homOfLE (Or.inl rfl) : (Obj.star : Obj.{u}) ⟶ .zero)
    (homOfLE (Or.inr (by decide)) : (Obj.zero : Obj.{u}) ⟶ .one)

/-- The inner horn `Λ[2, 1]` sent to the edges `star → zero → one` of `sub`. -/
private def hornMap : (Λ[2, 1] : SSet.{u}) ⟶ sub.{u} :=
  Subcomplex.lift (Λ[2, 1].ι ≫ yonedaEquiv.symm chain) (by
    rintro ⟨m⟩ _ ⟨x, rfl⟩ i j hi hj
    induction m using SimplexCategory.rec with | _ m => ?_
    obtain ⟨l, hl, hr⟩ := (mem_horn_iff_notMem_range x.1 1).1 x.2
    have h0 : ∀ a : Fin 3, chain.{u}.obj a = .star → a = 0 := by decide
    have h2 : ∀ a : Fin 3, chain.{u}.obj a = .one → a = 2 := by decide
    fin_cases l
    · exact hr ⟨i, h0 _ hi⟩
    · exact hl rfl
    · exact hr ⟨j, h2 _ hj⟩)

/-- `sub` is not an ∞-category: the inner horn `star → zero → one` has no filler. -/
private theorem not_quasicategory : ¬ (sub.{u} : SSet.{u}).Quasicategory := by
  intro hq
  obtain ⟨g, hg⟩ := SSet.Quasicategory.hornFilling (n := 2) (i := 1) (by decide) (by decide)
    hornMap.{u}
  have hv (i : Fin 3) : g.app _ (stdSimplex.obj₀Equiv.symm i) =
      hornMap.app _ (innerHornTwoOneVertex i) :=
    (ConcreteCategory.congr_hom (congr_app hg (op ⦋0⦌)) (innerHornTwoOneVertex i)).symm
  have face (j : Fin 2) (i : Fin 3)
      (hi : yonedaEquiv (stdSimplex.δ j ≫ stdSimplex.δ (1 : Fin 3)) =
        stdSimplex.obj₀Equiv.symm i) :
      (sub.{u} : SSet.{u}).δ j (yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ g)) =
        hornMap.app _ (innerHornTwoOneVertex i) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, yonedaEquiv_comp, hi, hv]
  exact no_edge _ ((face 1 0 (by decide)).trans (sub_ext fun k ↦ by fin_cases k; rfl))
    ((face 0 2 (by decide)).trans (sub_ext fun k ↦ by fin_cases k; rfl))

/-- The vertices `zero` and `one` of `sub` are isomorphic in its homotopy category, through
the edges `zero → one → zero` and the two 2-simplices `zero → one → zero` and
`one → zero → one`. -/
private theorem nonempty_iso : Nonempty (SSet.HomotopyCategory.mk (vert.{u} .zero) ≅
    SSet.HomotopyCategory.mk (vert .one)) := by
  let f : (Obj.zero : Obj.{u}) ⟶ .one := homOfLE (Or.inr (by decide))
  let g : (Obj.one : Obj.{u}) ⟶ .zero := homOfLE (Or.inr (by decide))
  let e₀₁ : Edge (vert.{u} .zero) (vert .one) :=
    Edge.mk ⟨ComposableArrows.mk₁ f, mem_sub_of_ne_star fun i ↦ by fin_cases i <;> decide⟩
      (sub_ext fun k ↦ by fin_cases k; rfl) (sub_ext fun k ↦ by fin_cases k; rfl)
  let e₁₀ : Edge (vert.{u} .one) (vert .zero) :=
    Edge.mk ⟨ComposableArrows.mk₁ g, mem_sub_of_ne_star fun i ↦ by fin_cases i <;> decide⟩
      (sub_ext fun k ↦ by fin_cases k; rfl) (sub_ext fun k ↦ by fin_cases k; rfl)
  let c₀ : Edge.CompStruct e₀₁ e₁₀ (.id _) :=
    Edge.CompStruct.mk ⟨ComposableArrows.mk₂ f g,
        mem_sub_of_ne_star fun i ↦ by fin_cases i <;> decide⟩
      (sub_ext fun k ↦ by fin_cases k <;> rfl) (sub_ext fun k ↦ by fin_cases k <;> rfl)
      (sub_ext fun k ↦ by fin_cases k <;> rfl)
  let c₁ : Edge.CompStruct e₁₀ e₀₁ (.id _) :=
    Edge.CompStruct.mk ⟨ComposableArrows.mk₂ g f,
        mem_sub_of_ne_star fun i ↦ by fin_cases i <;> decide⟩
      (sub_ext fun k ↦ by fin_cases k <;> rfl) (sub_ext fun k ↦ by fin_cases k <;> rfl)
      (sub_ext fun k ↦ by fin_cases k <;> rfl)
  exact ⟨⟨HomotopyCategory.homMk e₀₁, HomotopyCategory.homMk e₁₀,
    (HomotopyCategory.homMk_comp_homMk c₀).trans (HomotopyCategory.homMk_id _),
    (HomotopyCategory.homMk_comp_homMk c₁).trans (HomotopyCategory.homMk_id _)⟩⟩

end IsoWitness

/-- **HTT Remark 1.2.12.8, within one simplicial set.** The strongly final vertices of a
simplicial set that is not an ∞-category need not be closed under isomorphism in its
homotopy category. The witness keeps the simplices of the nerve of the preorder
`⋆ ≤ 0 ≅ 1` that do not have both `⋆` and `1` as vertices. -/
theorem exists_not_quasicategory_iso_isFinal_not_isFinal :
    ∃ (X : SSet.{u}) (x y : X _⦋0⦌), ¬ X.Quasicategory ∧
      Nonempty (SSet.HomotopyCategory.mk x ≅ SSet.HomotopyCategory.mk y) ∧
      IsFinal X x ∧ ¬ IsFinal X y :=
  ⟨_, _, _, IsoWitness.not_quasicategory, IsoWitness.nonempty_iso, IsoWitness.isFinal_zero,
    IsoWitness.not_isFinal_one⟩

end

end HigherToposTheory
