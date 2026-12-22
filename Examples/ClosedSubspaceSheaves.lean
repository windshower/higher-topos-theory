module

import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter7.ClosedSubspaceClosedComplement
import HigherToposTheory.Chapter7.PosetConeCofinality
import HigherToposTheory.Chapter7.SheafLimits
import HigherToposTheory.Chapter7.SkyscraperSheaves
import Mathlib.Topology.Order
import all HigherToposTheory.Chapter5.FilteredContractible

/-!
# Sheaves trivial on an open subset

1. The skyscraper sheaf at a point `x` is trivial on every open subset `U` which does not contain
   `x`, so it is a direct image from the complement of `U`. If its values have two elements, it is
   not trivial on the open subsets which contain `x`. On the discrete space with two points this
   gives a sheaf in `Shv(X)/U` and a sheaf outside of it.
2. The two extreme cases. Every sheaf is trivial on the empty subset, and a sheaf is trivial on `X`
   if and only if it is final.
3. On the Sierpiński space there is a sheaf `F` such that `F(X)` is contractible and `F(V)` has two
   components, where `V` is the open point. So `F` is not trivial on `X`, and contractible sections
   over `U` are not enough in `isTrivialOn_openSubterminal_iff`.
4. If `U` is not empty, then the empty subsheaf of the final sheaf gives a sheaf `F` for which
   `W ↦ F(W ∪ U)` is not a sheaf on the complement of `U`.
-/

open CategoryTheory HigherToposTheory Opposite SSet TopologicalSpace Topology
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace ClosedSubspaceSheavesExamples

noncomputable section

/-- The components of a final object of `spaces` form a type with at most one element. -/
theorem subsingleton_of_isFinal {x : spaces.{u} _⦋0⦌} (hx : IsFinal spaces.{u} x) :
    Subsingleton (π₀ (spaces.vertexEquiv x).obj) := by
  let : (spaces.vertexEquiv x).obj.KanComplex := (spaces.vertexEquiv x).property
  have h : IsHomotopyTruncated (-2) (spaces.vertexEquiv x).obj := by
    refine (isTruncatedObject_spaces_iff (-2) (spaces.vertexEquiv x).obj).1 ?_
    exact (spaces.ofKan_vertexEquiv x).symm ▸ (isTruncatedObject_neg_two_iff_isFinal x).2 hx
  exact IsWeaklyContractible.subsingleton_π₀ (by simpa [IsHomotopyTruncated] using h)

section General

variable {X : Type (u + 1)} [TopologicalSpace X]

/-! ### 1. Skyscraper sheaves -/

theorem skyscraperSheaf_isTrivialOn {x : X} {U : Opens X} (hx : x ∉ U) (A : Type u) :
    IsTrivialOn (openSubterminal U) (skyscraperSheaf x A) := by
  refine (isTrivialOn_openSubterminal_iff U _).2 fun V hV ↦ ?_
  rw [sheafValue_skyscraperSheaf]
  have : IsEmpty (PLift (x ∈ V)) := ⟨fun h ↦ hx (hV h.down)⟩
  let : Unique (PLift (x ∈ V) → A) := Pi.uniqueOfIsEmpty _
  exact isFinal_ofKan_discreteKan _

/-- The skyscraper sheaf at a point outside of `U` is equivalent to a direct image. -/
theorem exists_iso_directImage {x : X} {U : Opens X} (hx : x ∉ U) (A : Type u) :
    ∃ G, Nonempty (HomotopyCategory.mk ((sheafDirectImage
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(U : Set X)ᶜ, X)) spaces.{u}).app (op ⦋0⦌) G) ≅
        HomotopyCategory.mk (skyscraperSheaf x A)) :=
  (exists_iso_sheafDirectImage_iff _ U IsInducing.subtypeVal Subtype.range_coe _).2
    ((isTrivialOn_openSubterminal_iff U _).1 (skyscraperSheaf_isTrivialOn hx A))

theorem not_isTrivialOn_skyscraperSheaf {x : X} {U : Opens X} (hx : x ∈ U) :
    ¬ IsTrivialOn (openSubterminal U) (skyscraperSheaf x (ULift.{u} Bool)) := fun h ↦ by
  have := subsingleton_of_isFinal ((isTrivialOn_openSubterminal_iff U _).1 h U le_rfl)
  have := (skyscraperSectionsEquiv x (ULift.{u} Bool) U).symm.subsingleton
  exact Bool.false_ne_true (congrArg ULift.down
    (congrFun (Subsingleton.elim (α := PLift (x ∈ U) → ULift.{u} Bool)
      (fun _ ↦ ⟨false⟩) fun _ ↦ ⟨true⟩) ⟨hx⟩))

/-! ### 2. The empty subset and the whole space -/

theorem sheavesTrivialOn_bot (C : SSet.{u + 1}) [C.Quasicategory]
    (F : (sheavesOfSpace X C : SSet.{u + 1}) _⦋0⦌) :
    F ∈ (sheavesTrivialOn C (⊥ : Opens X)).obj (op ⦋0⦌) :=
  (mem_sheavesTrivialOn_iff F).2 fun V hV ↦ by
    obtain rfl := le_bot_iff.1 hV
    exact (isSheaf_sheafDiagram F).isFinal_bot

theorem isTrivialOn_top_iff (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    IsTrivialOn (openSubterminal ⊤) F ↔ IsFinal _ F :=
  isTrivialOn_iff_isFinal_of_isFinal isFinal_openSubterminal_top

/-! ### 4. A restriction which is not a sheaf -/

/-- If `U` is not empty, `W ↦ s(W ∪ U)` is not a sheaf on the complement of `U` for the sheaf `s`
which has a section only over the empty set. -/
theorem not_isSheaf_restriction {U : Opens X} (hU : U ≠ ⊥) :
    ¬ IsSheaf (nerveMap (opensUnion (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(U : Set X)ᶜ, X)) U
      IsInducing.subtypeVal Subtype.range_coe).monotone.functor.op ≫
        sheafDiagram (openSubterminal (⊥ : Opens X))) := fun h ↦ by
  have h' := ((isSheaf_sheafDiagram _).opensUnion_comp_iff _ U _ _).1 h
  obtain ⟨e, h₁, h₀⟩ := h'.exists_hom (spaces.ofKan onePointSpace.{u})
  exact hU (le_bot_iff.1 (nonempty_sheafSections_openSubterminal_iff.1
    ((nonempty_sheafSections_iff (openSubterminal ⊥) U).2 ⟨SSet.Edge.mk e h₁ h₀⟩)))

end General

/-! ### 1. The discrete space with two points -/

/-- The two-point discrete space. -/
abbrev TwoPoints : Type 1 := ULift.{1} Bool

/-- The open subset with the element `b`. -/
def point (b : Bool) : Opens TwoPoints := ⟨{⟨b⟩}, isOpen_discrete _⟩

example : IsTrivialOn (openSubterminal (point true))
    (skyscraperSheaf (⟨false⟩ : TwoPoints) (ULift.{0} Bool)) :=
  skyscraperSheaf_isTrivialOn (fun h ↦ Bool.false_ne_true (congrArg ULift.down h)) _

example : ¬ IsTrivialOn (openSubterminal (point true))
    (skyscraperSheaf (⟨true⟩ : TwoPoints) (ULift.{0} Bool)) :=
  not_isTrivialOn_skyscraperSheaf rfl

/-! ### 3. The Sierpiński space -/

/-- The Sierpiński space. The point `True` is open and the point `False` is closed. -/
abbrev Sierpinski : Type 1 := ULift.{1} Prop

/-- The open point. -/
def openPoint : Opens Sierpinski :=
  ⟨ULift.down ⁻¹' {True}, isOpen_singleton_true.preimage continuous_uliftDown⟩

theorem eq_top_of_mem {V : Opens Sierpinski} (h : (⟨False⟩ : Sierpinski) ∈ V) : V = ⊤ := by
  have h' : ULift.up ⁻¹' (V : Set Sierpinski) ∈ nhds False :=
    (V.isOpen.preimage continuous_uliftUp).mem_nhds h
  rw [nhds_false, Filter.mem_top] at h'
  exact top_le_iff.1 fun x _ ↦ h'.ge (Set.mem_univ x.down)

/-- Functions to `Bool` on the open point which vanish if the closed point belongs to `V`. -/
def presheaf : (Opens Sierpinski)ᵒᵖ ⥤ Type where
  obj V := {s : PLift (⟨True⟩ ∈ V.unop) → Bool // ⟨False⟩ ∈ V.unop → ∀ h, s h = false}
  map f := ↾fun s ↦ ⟨fun h ↦ s.1 ⟨leOfHom f.unop h.down⟩, fun h _ ↦ s.2 (leOfHom f.unop h) _⟩

/-- A covering sieve of a nonempty open subset `W` of the Sierpiński space contains `W`, since `W`
is the smallest open neighborhood of one of its points. So every presheaf with a final value on the
empty subset is a sheaf. -/
theorem isSheaf_presheaf : IsSheaf (discreteSpacesDiagram presheaf) := by
  intro W S hS
  by_cases hW : W ∈ S
  · exact isLimitDiagram_posetCone_of_prop _ hW
  have h₀ : (⟨False⟩ : Sierpinski) ∉ W := fun h ↦ hW <| by
    obtain ⟨V, hV, h⟩ := Set.mem_iUnion₂.1 (hS.2.2 h)
    exact le_antisymm (hS.2.1 V hV) (eq_top_of_mem h ▸ le_top) ▸ hV
  have h₁ : (⟨True⟩ : Sierpinski) ∉ W := fun h ↦ hW <| by
    obtain ⟨V, hV, h⟩ := Set.mem_iUnion₂.1 (hS.2.2 h)
    refine le_antisymm (hS.2.1 V hV) (fun x hx ↦ ?_) ▸ hV
    rcases Classical.propComplete x.down with hx' | hx'
    · exact Set.mem_of_eq_of_mem (congrArg ULift.up hx' : x = ⟨True⟩) h
    · exact (h₀ ((congrArg ULift.up hx' : x = ⟨False⟩) ▸ hx)).elim
  have hS' : S = ∅ := Set.eq_empty_of_forall_notMem fun V hV ↦ hW <| by
    refine le_antisymm (hS.2.1 V hV) (fun x hx ↦ ?_) ▸ hV
    rcases Classical.propComplete x.down with hx' | hx'
    · exact (h₁ ((congrArg ULift.up hx' : x = ⟨True⟩) ▸ hx)).elim
    · exact (h₀ ((congrArg ULift.up hx' : x = ⟨False⟩) ▸ hx)).elim
  subst hS'
  have : IsEmpty (posetSubBelow (· ∈ (∅ : Set (Opens Sierpinski))) W) := ⟨fun x ↦ x.2.2⟩
  refine (isFinal_iff_isLimitDiagram_posetCone_empty _ _ W).1 ?_
  rw [discreteSpacesDiagram_vertex]
  have : IsEmpty (PLift ((⟨True⟩ : Sierpinski) ∈ W)) := ⟨fun h ↦ h₁ h.down⟩
  let : Unique (presheaf.obj (op W)) :=
    { default := ⟨isEmptyElim, fun _ ↦ isEmptyElim⟩
      uniq _ := Subtype.ext (Subsingleton.elim _ _) }
  exact isFinal_ofKan_discreteKan _

/-- The sections over the whole space are contractible, but the sheaf is not trivial on it. -/
theorem not_isTrivialOn_of_isFinal :
    ∃ F : (sheavesOfSpace Sierpinski spaces.{0} : SSet.{1}) _⦋0⦌,
      IsFinal spaces.{0} (sheafValue F ⊤) ∧ ¬ IsTrivialOn (openSubterminal ⊤) F := by
  have hval (V : Opens Sierpinski) : sheafValue (sheafOfDiagram _ isSheaf_presheaf) V =
      spaces.ofKan (discreteKan (presheaf.obj (op V))) := by
    rw [sheafValue, sheafDiagram_sheafOfDiagram]
    exact discreteSpacesDiagram_vertex _ _
  refine ⟨sheafOfDiagram _ isSheaf_presheaf, ?_, fun h ↦ ?_⟩
  · rw [hval]
    let : Unique (presheaf.obj (op ⊤)) :=
      { default := ⟨fun _ ↦ false, fun _ _ ↦ rfl⟩
        uniq s := Subtype.ext (funext fun h ↦ s.2 trivial h) }
    exact isFinal_ofKan_discreteKan _
  · have h₁ := subsingleton_of_isFinal ((isTrivialOn_openSubterminal_iff ⊤ _).1 h openPoint le_top)
    have : Subsingleton (presheaf.obj (op openPoint)) :=
      @Equiv.subsingleton _ _ (discreteSpacesDiagramπ₀Equiv (F := presheaf)
        (sheafDiagram_sheafOfDiagram _ _) (op openPoint)).symm h₁
    have h₀ : (⟨False⟩ : Sierpinski) ∉ openPoint := fun h ↦ (cast h.symm trivial : False)
    let s (b : Bool) : presheaf.obj (op openPoint) := ⟨fun _ ↦ b, fun h ↦ (h₀ h).elim⟩
    exact Bool.false_ne_true
      (congrFun (congrArg Subtype.val (Subsingleton.elim (s false) (s true))) ⟨rfl⟩)

end

end ClosedSubspaceSheavesExamples
