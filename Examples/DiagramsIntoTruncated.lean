module

import HigherToposTheory.Chapter2.NCategoryTruncation
import HigherToposTheory.Chapter5.DiagramsIntoTruncated
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import Mathlib.CategoryTheory.SingleObj

/-!
Mapping sets of an ordinary category are discrete, so every object of the nerve of a category `D` is
`0`-truncated, and the results of `HigherToposTheory.Chapter5.DiagramsIntoTruncated` apply to
diagrams in `N(D)`.

1. Every diagram `K ⟶ N(D)` is a `0`-truncated object of `Fun(K, N(D))`.
2. A natural transformation `F ⟶ G` of functors `E ⥤ D` gives a morphism from `N(F)` to `N(G)` in
   `Fun(N(E), N(D))` with the expected values.
3. Let `D` be the group `ℤ`, seen as a category with one object. The constant diagram
   `N([1]) ⟶ N(D)` has an endomorphism for each integer, and these are pairwise distinct in the
   homotopy category of `Fun(N([1]), N(D))`. So there can be many morphisms into a diagram of
   `0`-truncated objects, and their values at the vertices tell them apart.
-/

open CategoryTheory HigherToposTheory MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open scoped Simplicial

universe u

namespace DiagramsIntoTruncatedExamples

noncomputable section

variable {D E : Type u} [SmallCategory D] [SmallCategory E]

/-- Every object of the nerve of a category is `0`-truncated. -/
theorem isTruncatedObject_nerve (x : (nerve D) _⦋0⦌) : IsTruncatedObject 0 x := fun d ↦ by
  have hid : SimplicialMap.IsCategoricalEquivalence (𝟙 (nerve D)) :=
    .of_categoricalEquivalences _ (categoricalEquivalences.of_isIso _)
  have hD : ∃ (C : SSet.{u}) (f : C ⟶ nerve D),
      IsNCategory 1 C ∧ SimplicialMap.IsCategoricalEquivalence f :=
    ⟨nerve D, 𝟙 _, isNCategory_one_nerve D, hid⟩
  have h := ((tfae_categoricalEquivalence_isNCategory (n := 1) (by norm_num)).out 2 3).1 hD
  simpa only [sub_self] using h d x

/-- 1. Diagrams in the nerve of a category are discrete objects. -/
theorem isDiscreteObject_diagram {K : SSet.{u}} (g : K ⟶ nerve D) :
    IsDiscreteObject (functionSpaceVertexEquiv K (nerve D) g) :=
  isTruncatedObject_functionSpaceVertexEquiv g fun _ ↦ isTruncatedObject_nerve _

/-- Classes of edges of a nerve compose as in the category. -/
theorem homMk_comp {x y z : (nerve D) _⦋0⦌} (e : Edge x y) (f : Edge y z) :
    HomotopyCategory.homMk e ≫ HomotopyCategory.homMk f = HomotopyCategory.homMk
      (nerve.homEquiv.symm (nerve.homEquiv e ≫ nerve.homEquiv f)) := by
  obtain ⟨k, hk⟩ := exists_edge_of_homotopyCategory_hom
    (HomotopyCategory.homMk e ≫ HomotopyCategory.homMk f)
  obtain ⟨c⟩ := compStruct_of_homMk_comp_eq hk.symm
  exact hk.symm.trans (congrArg HomotopyCategory.homMk
    (nerve.homEquiv.eq_symm_apply.2 (nerve.homEquiv_comp c).symm))

/-- Edges of a nerve with the same class are equal. -/
theorem homMk_injective {x y : (nerve D) _⦋0⦌} {e f : Edge x y}
    (h : HomotopyCategory.homMk e = HomotopyCategory.homMk f) : e = f := by
  obtain ⟨c⟩ := compStruct_of_homMk_comp_eq (e := e) (f := .id _) (g := f)
    (by rw [HomotopyCategory.homMk_id, Category.comp_id, h])
  exact nerve.homEquiv.injective ((Category.comp_id _).symm.trans
    ((congrArg (_ ≫ ·) (nerve.homEquiv_id y).symm).trans (nerve.homEquiv_comp c)))

/-- The edge of `N(D)` given by a natural transformation at an object of `E`. -/
def natTransEdge {F G : E ⥤ D} (α : F ⟶ G) (x : (nerve E) _⦋0⦌) :
    Edge ((nerveMap F).app (op ⦋0⦌) x) ((nerveMap G).app (op ⦋0⦌) x) :=
  nerve.homEquiv.symm (α.app (nerveEquiv x))

theorem homEquiv_natTransEdge {F G : E ⥤ D} (α : F ⟶ G) (x : (nerve E) _⦋0⦌) :
    nerve.homEquiv (natTransEdge α x) = α.app (nerveEquiv x) :=
  Equiv.apply_symm_apply _ _

/-- 2. A natural transformation gives a morphism between the nerves of the functors. -/
theorem exists_edge_of_natTrans {F G : E ⥤ D} (α : F ⟶ G) :
    ∃ h : Edge (functionSpaceVertexEquiv _ _ (nerveMap F))
        (functionSpaceVertexEquiv _ _ (nerveMap G)),
      ∀ x : (nerve E) _⦋0⦌, HomotopyCategory.homMk (functionSpaceEdgeValue h x) =
        HomotopyCategory.homMk (natTransEdge α x) := by
  refine exists_edge_functionSpace_of_natural _ _ (fun _ ↦ isTruncatedObject_nerve _) _ ?_
  intro x y e
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  refine (homMk_comp _ _).trans (Eq.trans ?_ (homMk_comp _ _).symm)
  refine congrArg (fun g ↦ HomotopyCategory.homMk (nerve.homEquiv.symm g)) ?_
  exact (congrArg₂ (· ≫ ·) (nerve.homEquiv_edgeMk_map_nerveMap f F)
    (homEquiv_natTransEdge α (nerveEquiv.symm y))).trans ((α.naturality f).trans
      (congrArg₂ (· ≫ ·) (homEquiv_natTransEdge α (nerveEquiv.symm x))
        (nerve.homEquiv_edgeMk_map_nerveMap f G)).symm)

/-- The constant functor from `[1]` to the group `ℤ`, seen as a category with one object. -/
abbrev constant : Fin 2 ⥤ SingleObj (Multiplicative ℤ) :=
  (Functor.const _).obj (SingleObj.star _)

/-- 3. The constant diagram has an endomorphism with value `n` for each integer `n`, and these are
pairwise distinct. -/
theorem exists_injective_endomorphisms :
    ∃ h : ℤ → Edge (functionSpaceVertexEquiv _ _ (nerveMap constant))
        (functionSpaceVertexEquiv _ _ (nerveMap constant)),
      Function.Injective fun n ↦ HomotopyCategory.homMk (h n) := by
  let α (n : ℤ) : constant ⟶ constant := (Functor.const _).map (Multiplicative.ofAdd n)
  choose h hh using fun n ↦ exists_edge_of_natTrans (α n)
  refine ⟨h, fun m n hmn ↦ ?_⟩
  let x : (nerve (Fin 2)) _⦋0⦌ := nerveEquiv.symm 0
  have := homMk_functionSpaceEdgeValue_eq hmn x
  rw [hh, hh] at this
  exact Multiplicative.ofAdd.injective ((homEquiv_natTransEdge (α m) x).symm.trans
    ((congrArg nerve.homEquiv (homMk_injective this)).trans (homEquiv_natTransEdge (α n) x)))

end

end DiagramsIntoTruncatedExamples
