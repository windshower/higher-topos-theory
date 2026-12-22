module

public import HigherToposTheory.Chapter7.HomotopyDimension
public import HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms
public import HigherToposTheory.Chapter6.SubterminalPresheaves
public import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.PrintedYonedaMapping

import all HigherToposTheory.Chapter6.SubterminalPresheaves
import all HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms
import all HigherToposTheory.Chapter7.SheafLimits
import HigherToposTheory.Chapter7.YonedaPathComponents

/-!
# Spaces and presheaves have homotopy dimension zero

[HTT Example 7.2.1.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=735) (April 9, 2017,
PDF p. 735, printed p. 717): the ∞-category `spaces` has homotopy dimension `0`, and if a small
∞-category `C` has a final object, then `P(C)` has homotopy dimension at most `0`.

## Proof

Let `t` be a final object. The morphism `F ⟶ t` is `0`-connective if and only if it is an effective
epimorphism (`isNConnective_zero_iff`). So homotopy dimension at most `0` means that there is a
morphism `t ⟶ F` whenever `F ⟶ t` is an effective epimorphism.

1. *Spaces.* By [HTT Corollary 7.2.1.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=741)
   the map `F ⟶ t` is surjective on path components. A final space has a point, so `F` has one,
   which is a map from the one-point space, and `t` maps to the one-point space.
2. *Evaluation.* Evaluation `Fun(D, spaces) ⟶ spaces` at a vertex is left exact and preserves
   colimits of simplicial objects, since colimits of diagrams of spaces are computed pointwise. By
   HTT Proposition 6.2.3.7 it preserves effective epimorphisms. The source does this for the
   functor corepresented by `j(1_C)`, which it identifies with evaluation at `1_C`.
3. *Presheaves.* So `F(c)` has a point, where `c` is final in `C`. By the Yoneda lemma (HTT
   Lemma 5.1.5.2) it gives a morphism `j(c) ⟶ F`, and `j(c)` is final since the Yoneda embedding
   preserves the limit of the empty diagram (HTT Proposition 5.1.3.2).

The empty space receives no map from a final space, so `spaces` does not have homotopy dimension
at most `−1`. Together with 1. its homotopy dimension is exactly `0`, as the source states.

## Main results

- `hasHomotopyDimensionLE_zero_spaces` and `not_hasHomotopyDimensionLE_bot_spaces`.
- `hasHomotopyDimensionLE_zero_presheaves` and `exists_isFinal_presheaves`.
- `IsEffectiveEpimorphism.map_evalAtVertex` and `IsEffectiveEpimorphism.nonempty_value_of_isFinal`:
  step 2, for diagrams on any simplicial set `D`.
- `nonempty_edge_printedYonedaVertex` and `isFinal_printedYonedaVertex`: step 3.

## Universes

`C` lies in `SSet.{u}` and `presheaves C` is the Book's `P(C)` with values in `spaces.{u}`, as
in the docstring of `presheaves`.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal exists_edge_of_homotopyCategory_hom)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The one-point space is a final object of `spaces`. -/
theorem exists_isFinal_spaces : ∃ t : spaces.{u} _⦋0⦌, IsFinal spaces.{u} t :=
  ⟨_, isFinal_onePointSpace⟩

/-- **HTT Example 7.2.1.3, first part.** The ∞-category of spaces has homotopy dimension at
most `0`: an effective epimorphism `Y ⟶ t` onto a final object has a nonempty source by HTT
Corollary 7.2.1.15, and a point of `Y` gives a map from the point. -/
theorem hasHomotopyDimensionLE_zero_spaces {t : spaces.{u} _⦋0⦌} (ht : IsFinal spaces.{u} t) :
    HasHomotopyDimensionLE spaces.{u} t 0 := by
  intro x f hf
  have hf' := (isEffectiveEpimorphism_spaces_iff_surjective_mapπ₀ f).1
    ((isNConnective_zero_iff f).1 hf)
  obtain ⟨v⟩ := nonempty_vertex_of_isFinal_spaces ht
  obtain ⟨a, -⟩ := hf' (π₀.mk v)
  obtain ⟨w, -⟩ := π₀.mk_surjective a
  obtain ⟨e⟩ := (nonempty_edge_onePointSpace_iff x).2 ⟨w⟩
  obtain ⟨g, h₁, h₀⟩ := isFinal_onePointSpace.exists_hom t
  exact ⟨(Edge.mk g h₁ h₀).comp e⟩

/-- The ∞-category of spaces does not have homotopy dimension at most `−1`: the empty space
receives no map from a final object, which has a point. -/
theorem not_hasHomotopyDimensionLE_bot_spaces {t : spaces.{u} _⦋0⦌}
    (ht : IsFinal spaces.{u} t) : ¬ HasHomotopyDimensionLE spaces.{u} t ⊥ := by
  intro h
  obtain ⟨e⟩ := (hasHomotopyDimensionLE_bot_iff ht).1 h (spaces.ofKan presheaves.emptySpace)
  obtain ⟨v⟩ := presheaves.spaceNonempty_of_edge e (nonempty_vertex_of_isFinal_spaces ht)
  exact v.elim

/-! ### Effective epimorphisms of diagrams of spaces -/

/-- Evaluation at a vertex carries effective epimorphisms of `Fun(D, spaces)` to effective
epimorphisms of `spaces`. It is left exact, and colimits of diagrams of spaces are computed
pointwise. -/
theorem IsEffectiveEpimorphism.map_evalAtVertex {D : SSet.{u + 1}}
    {F G : ((ihom D).obj spaces.{u}) _⦋0⦌} {f : Edge F G} (hf : IsEffectiveEpimorphism f)
    (s : D _⦋0⦌) : IsEffectiveEpimorphism (f.map (evalAtVertex s spaces.{u})) := by
  let : ((ihom D).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hle := presheaves.isLeftExact_value D s
  exact hf.map (hle.isLeftExactAt _) (hle.isLeftExactAt _) fun q hq ↦
    (@isColimitDiagram_functorSpaces_iff _ _ small_simplexCategoryNerve_op q).1 hq s

/-- If `F ⟶ t` is an effective epimorphism of `Fun(D, spaces)` onto a final object, then every
value of `F` is nonempty. -/
theorem IsEffectiveEpimorphism.nonempty_value_of_isFinal {D : SSet.{u + 1}}
    {F t : ((ihom D).obj spaces.{u}) _⦋0⦌} (ht : IsFinal _ t) {f : Edge F t}
    (hf : IsEffectiveEpimorphism f) (s : D _⦋0⦌) :
    Nonempty ((spaces.vertexEquiv ((evalAtVertex s spaces.{u}).app (op ⦋0⦌) F)).obj _⦋0⦌) := by
  have h := (isEffectiveEpimorphism_spaces_iff_surjective_mapπ₀ _).1
    (IsEffectiveEpimorphism.map_evalAtVertex hf s)
  obtain ⟨v⟩ := nonempty_vertex_of_isFinal_spaces
    ((presheaves.isLeftExact_value D s).isFinal_image ht)
  obtain ⟨a, -⟩ := h (π₀.mk v)
  obtain ⟨w, -⟩ := π₀.mk_surjective a
  exact ⟨w⟩

/-! ### The Yoneda embedding -/

/-- **Yoneda lemma, existence of maps.** A point of the value `F(x)` of a presheaf gives a
morphism `j(x) ⟶ F` out of the Yoneda image of `x` (HTT Lemma 5.1.5.2). -/
theorem nonempty_edge_printedYonedaVertex {A : SSet.{u}} (x : A _⦋0⦌)
    (F : (presheaves A) _⦋0⦌)
    (h : Nonempty ((spaces.vertexEquiv ((evalAtVertex (printedYonedaEvaluationVertex x)
      spaces.{u}).app (op ⦋0⦌) F)).obj _⦋0⦌)) :
    Nonempty (Edge (printedYonedaVertex x) F) := by
  obtain ⟨v⟩ := h
  obtain ⟨Y⟩ := nonempty_corepresentableBy_printedYonedaVertex x
  exact (exists_edge_of_homotopyCategory_hom
    ((Y.homEquiv (Y := HomotopyCategory.mk F)).symm (π₀.mk v))).nonempty

/-- The Yoneda image of a final object is final: the Yoneda embedding preserves the limit of
the empty diagram (HTT Proposition 5.1.3.2). -/
theorem isFinal_printedYonedaVertex {A : SSet.{u}} [A.Quasicategory] {c : A _⦋0⦌}
    (hc : IsFinal A c) : IsFinal (presheaves A) (printedYonedaVertex c) := by
  let : ((SSet.uliftFunctor.{u + 1, u}).obj A).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff A).2 inferInstance
  have h := isLimitDiagram_printedYoneda_of_lifted _
    ((isFinal_iff_constCone _).1 (final_ulift hc))
  exact (isFinal_iff_constCone _).2 ((SSet.const_comp _ _) ▸ h)

/-! ### Presheaves -/

/-- For every small simplicial set `C`, the ∞-category `P(C)` has a final object, the constant
presheaf at the one-point space. If `C` has a final object `c`, then `j(c)` is another one, by
`isFinal_printedYonedaVertex`. -/
theorem exists_isFinal_presheaves (C : SSet.{u}) :
    ∃ t : (presheaves C) _⦋0⦌, IsFinal (presheaves C) t :=
  ⟨_, isFinal_functionSpace_of_forall (SSet.const (spaces.ofKan onePointSpace))
    fun _ ↦ isFinal_onePointSpace⟩

/-- **HTT Example 7.2.1.3, second part.** If the small ∞-category `C` has a final object, then
`P(C)` has homotopy dimension at most `0`. An effective epimorphism `F ⟶ t` onto a final
presheaf is an effective epimorphism after evaluation at the final object `c` of `C`, so `F(c)`
has a point. By the Yoneda lemma it gives a morphism `j(c) ⟶ F`, and `j(c)` is final. -/
theorem hasHomotopyDimensionLE_zero_presheaves {C : SSet.{u}} [C.Quasicategory]
    (hC : ∃ c, IsFinal C c) {t : (presheaves C) _⦋0⦌} (ht : IsFinal (presheaves C) t) :
    HasHomotopyDimensionLE (presheaves C) t 0 := by
  obtain ⟨c, hc⟩ := hC
  intro F f hf
  obtain ⟨g⟩ := nonempty_edge_printedYonedaVertex c F
    (IsEffectiveEpimorphism.nonempty_value_of_isFinal ht ((isNConnective_zero_iff f).1 hf)
      (printedYonedaEvaluationVertex c))
  obtain ⟨k, h₁, h₀⟩ := (isFinal_printedYonedaVertex hc).exists_hom t
  exact ⟨(Edge.mk k h₁ h₀).comp g⟩

end

end HigherToposTheory
