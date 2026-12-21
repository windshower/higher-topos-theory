module

import HigherToposTheory.Chapter7.SkyscraperSheaves

/-!
A `module` import of `HigherToposTheory.Chapter7.SkyscraperSheaves` exposes its public declarations
and those of `HigherToposTheory.Chapter1.SpacesComponents` which its statements use.
-/

open CategoryTheory HigherToposTheory SSet TopologicalSpace
open scoped Simplicial

example : List Lean.Name :=
  [``isLimitDiagram_posetCone_of_monotone, ``skyscraperSheaf, ``sheafValue_skyscraperSheaf,
    ``isTruncatedObject_skyscraperSheaf, ``exists_edge_skyscraperSheaf,
    ``homMk_eq_iff_skyscraperSheaf, ``mapπ₀_sheafSectionsMap_restriction,
    ``functionSpaceEdgeValue_naturality, ``bijective_spacesπ₀_map, ``spacesEdgeOfHom_spacesHom]

-- Functions on vertices which are constant along edges also give morphisms.
example {X : Type 1} [TopologicalSpace X] (F : (sheavesOfSpace X spaces.{0} : SSet.{1}) _⦋0⦌)
    (x : X) (φ : ∀ V : Opens X, x ∈ V → (sheafSections F V) _⦋0⦌ → Bool)
    (hφ : ∀ (V : Opens X) (hx : x ∈ V) ⦃s t : (sheafSections F V) _⦋0⦌⦄,
      (sheafSections F V).Edge s t → φ V hx s = φ V hx t)
    (hr : ∀ ⦃V U : Opens X⦄ (h : V ≤ U) (hx : x ∈ V) (s : (sheafSections F U) _⦋0⦌),
      φ V hx ((sheafSectionsRestriction F h).app _ s) = φ U (h hx) s) :
    ∃ f : SSet.Edge F (skyscraperSheaf x Bool), ∀ (V : Opens X) (hx : x ∈ V)
      (s : (sheafSections F V) _⦋0⦌),
        skyscraperSectionsEquiv x Bool V (π₀.mk ((sheafSectionsMap f V).app _ s)) ⟨hx⟩ =
          φ V hx s := by
  obtain ⟨f, hf⟩ := exists_edge_skyscraperSheaf F x Bool (fun V hx ↦ π₀.lift (φ V hx) (hφ V hx))
    fun V U h hx c ↦ by
      induction c with | _ s
      exact hr h hx s
  exact ⟨f, fun V hx s ↦ hf V hx (π₀.mk s)⟩
