import HigherToposTheory.Chapter3.MarkedCartesianFibrations

/-! HTT §§3.1.0–3.1.1 on concrete marked simplicial sets. The shared
module `EquivalenceCoreKan` supplies a Kan complex for a generator of type (4).

The witnesses are the markings of `Δ¹`, the Cartesian fibration `Δ¹ ⟶ Δ⁰`, and the map
`(Δ¹)♯ ⟶ (Δ⁰)♯`, which fails condition (B) of Proposition 3.1.1.6. -/

open CategoryTheory Limits MorphismProperty HigherToposTheory HigherToposTheory.MarkedSSet SSet
open scoped Simplicial

universe u

namespace MarkedSimplicialSetsTests

noncomputable section

/-! ### Definition 3.1.0.1: minimal and maximal markings -/

-- The nondegenerate edge `𝟙 Δ[1]` of `Δ¹` is not degenerate.
theorem const_ne_id (x : (Δ[1] : SSet.{u}) _⦋0⦌) :
    (SSet.const x : (Δ[1] : SSet.{u}) ⟶ Δ[1]) ≠ 𝟙 _ := by
  intro h
  have h₀ := congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ Δ[1] ↦ SSet.yonedaEquiv f 0) h
  have h₁ := congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ Δ[1] ↦ SSet.yonedaEquiv f 1) h
  have h₀₁ : SSet.yonedaEquiv (SSet.const x : (Δ[1] : SSet.{u}) ⟶ Δ[1]) 0 =
      SSet.yonedaEquiv (SSet.const x : (Δ[1] : SSet.{u}) ⟶ Δ[1]) 1 := rfl
  have : (0 : Fin 2) = 1 := h₀.symm.trans (h₀₁.trans h₁)
  exact absurd this (by decide)

-- `K♭` marks only the degenerate edges and `K♯` marks every edge.
example (K : SSet.{u}) : (flat.obj K).marked = Set.range SSet.const := rfl

example (K : SSet.{u}) (e : (Δ[1] : SSet.{u}) ⟶ K) : e ∈ (sharp.obj K).marked := trivial

example : 𝟙 (Δ[1] : SSet.{u}) ∉ (flat.obj (Δ[1] : SSet.{u})).marked := by
  rintro ⟨x, hx⟩
  exact const_ne_id x hx

example : 𝟙 (Δ[1] : SSet.{u}) ∈ (sharp.obj (Δ[1] : SSet.{u})).marked := trivial

-- Morphisms preserve marked edges, and the markings are adjoint to the forgetful functor.
example {X Y : MarkedSSet.{u}} (f : X ⟶ Y) {e : (Δ[1] : SSet.{u}) ⟶ X.obj} (he : e ∈ X.marked) :
    e ≫ f.hom ∈ Y.marked :=
  comp_mem f he

example (K : SSet.{u}) (X : MarkedSSet.{u}) : (flat.obj K ⟶ X) ≃ (K ⟶ X.obj) :=
  flatAdjunction.homEquiv K X

example (X : MarkedSSet.{u}) (S : SSet.{u}) : (X ⟶ sharp.obj S) ≃ (X.obj ⟶ S) :=
  (sharpAdjunction.homEquiv X S).symm

-- The identity `Δ¹♭ ⟶ Δ¹♯` is not an isomorphism of marked simplicial sets.
example : ¬ IsIso (flatToSharp.app (Δ[1] : SSet.{u})) := by
  intro h
  have hm := comp_mem (inv (flatToSharp.app (Δ[1] : SSet.{u})))
    (show 𝟙 (Δ[1] : SSet.{u}) ∈ (sharp.obj (Δ[1] : SSet.{u})).marked from trivial)
  have hinv : (inv (flatToSharp.app (Δ[1] : SSet.{u}))).hom = 𝟙 _ := by
    have := congrArg Hom.hom (IsIso.hom_inv_id (flatToSharp.app (Δ[1] : SSet.{u})))
    exact (Category.id_comp _).symm.trans this
  rw [hinv, Category.comp_id] at hm
  obtain ⟨x, hx⟩ := hm
  exact const_ne_id x hx

/-! ### Notation 3.1.0.2 -/

example (S : SSet.{u}) : MarkedSSetOver S = Over (sharp.obj S) := rfl

example {S : SSet.{u}} (X : MarkedSSet.{u}) (p : X.obj ⟶ S) :
    (MarkedSSetOver.mk X p).hom.hom = p := rfl

/-! ### Definition 3.1.1.1 -/

-- The pushout `(Λ²₁)♯ ⊔_{(Λ²₁)♭} (Δ²)♭` in generator (3).
example : IsPushout (flatToSharp.app (Λ[2, 1] : SSet.{u})) (flat.map Λ[2, 1].ι)
    (markSubcomplexInl Λ[2, 1]) (markSubcomplexInr Λ[2, 1]) :=
  isPushout_markSubcomplex _

-- One generator of each type is marked anodyne.
example : markedAnodyne.{u} (flat.map Λ[2, 1].ι) :=
  markedAnodyne_flat_map_horn_ι (by decide) (by decide)

example : markedAnodyne.{u} (lastHornInclusion 0) := markedAnodyne_lastHornInclusion 0

example : markedAnodyne.{u} (lastHornInclusion 1) := markedAnodyne_lastHornInclusion 1

example : markedAnodyne.{u} (markSubcomplexToSharp Λ[2, 1]) :=
  markedAnodyne_markSubcomplexToSharp_horn_two_one

-- Generator (4) for the largest Kan complex contained in `Δ¹`.
example : markedAnodyne.{u} (flatToSharp.app (equivalenceCore (Δ[1] : SSet.{u}) : SSet.{u})) :=
  have := LeanFormalizations.Quasicategories.kanComplex_equivalenceCore (Δ[1] : SSet.{u})
  markedAnodyne_flatToSharp _

-- Generator (4) ranges over all Kan complexes in the universe of the marked simplicial sets.
example (K : SSet.{u}) [K.KanComplex] : kanGenerators.{u} (flatToSharp.app K) := ⟨K⟩

-- Marked anodyne maps form the smallest weakly saturated class containing the generators.
example : IsWeaklySaturated.{u} markedAnodyne.{u} := inferInstance

example {W : MorphismProperty MarkedSSet.{u}} [IsWeaklySaturated.{u} W]
    (h : markedAnodyneGenerators ≤ W) : markedAnodyne ≤ W :=
  weakSaturation_le h

/-! ### Remark 3.1.1.4 -/

example : markedAnodyne.{u} (flat.map (Λ[3, 1].ι)) :=
  markedAnodyne_flat_map (innerAnodyneExtensions.horn_ι (by decide) (by decide))

example : weakSaturation.{u} markedAnodyneGeneratorsInnerAnodyne.{u} = markedAnodyne :=
  weakSaturation_markedAnodyneGeneratorsInnerAnodyne

/-! ### Proposition 3.1.1.6 -/

/-- The map from a quasicategory to the point. -/
abbrev toPoint (C : SSet.{u}) : C ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from C

-- For a quasicategory `C`, `C♮` over the point marks exactly the equivalences, and
-- `C♮ ⟶ (Δ⁰)♯` has the right lifting property against all marked anodyne maps.
example (C : SSet.{u}) [C.Quasicategory] {x y : C _⦋0⦌} (f : Edge x y) :
    SSet.yonedaEquiv.symm f.edge ∈ (natural _ (isCartesianFibration_toPoint C)).marked ↔
      IsIso (HomotopyCategory.homMk f) :=
  isCartesianEdge_iff_isIso_homMk_of_isTerminal _ stdSimplex.isTerminalObj₀ f

example (C : SSet.{u}) [C.Quasicategory] :
    markedAnodyne.rlp (naturalHom _ (isCartesianFibration_toPoint C)) :=
  rlp_markedAnodyne_naturalHom _

theorem not_isCartesianEdge_toPoint_id :
    ¬ IsCartesianEdge (toPoint (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) :=
  not_isCartesianEdge_toPoint

-- A non-example: `(Δ¹)♯ ⟶ (Δ⁰)♯` fails (B), since the marked edge `0 ⟶ 1` is not Cartesian over
-- the point.
example : ¬ markedAnodyne.rlp (sharp.map (toPoint (Δ[1] : SSet.{u}))) := by
  intro h
  exact not_isCartesianEdge_toPoint_id
    ((((rlp_markedAnodyne_iff _).1 h).mem_marked_iff (𝟙 _)).1 trivial).2

-- Another failure of (B): in `Δ¹♭ ⟶ Δ¹♯` the edge `0 ⟶ 1` is Cartesian over its marked image
-- but not marked.
example : ¬ markedAnodyne.rlp (flatToSharp.app (Δ[1] : SSet.{u})) := by
  intro h
  obtain ⟨x, hx⟩ := (((rlp_markedAnodyne_iff _).1 h).mem_marked_iff (𝟙 _)).2
    ⟨trivial, isCartesianEdge_of_isIso (𝟙 (Δ[1] : SSet.{u})) _⟩
  exact const_ne_id x hx

/-! ### Corollary 3.1.1.7, up to the small object argument -/

example : markedAnodyne.{u}.rlp.llp (markSubcomplexToSharp Λ[2, 2]) :=
  markedAnodyne_rlp_llp_markSubcomplexToSharp_horn_two_two

example : IsPushout (flatToSharp.app (Λ[2, 2] : SSet.{u})) (flat.map Λ[2, 2].ι)
    (markSubcomplexInl Λ[2, 2]) (markSubcomplexInr Λ[2, 2]) :=
  isPushout_markSubcomplex _

/-! ### Definition 3.1.1.8 and Remark 3.1.1.9 -/

example {X S : SSet.{u}} {p : X ⟶ S} (hp : IsCartesianFibration p)
    (e : (Δ[1] : SSet.{u}) ⟶ X) : e ∈ (natural p hp).marked ↔ IsCartesianEdge p e :=
  Iff.rfl

example : ∃ (hp : IsCartesianFibration (𝟙 (Δ[1] : SSet.{u})))
    (hq : IsCartesianFibration (toPoint (Δ[1] : SSet.{u}))),
    (natural _ hp).marked ≠ (natural _ hq).marked :=
  natural_marked_ne

end

end MarkedSimplicialSetsTests
