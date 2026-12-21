import HigherToposTheory.Chapter1.FunctorSimplicialSets
import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter3.MarkedCartesianFibrations

/-! HTT Proposition 3.1.2.1.

Take `K = Δ¹` and the edge `η` of `(Δ¹)^{Δ¹}` transposed from the projection `Δ¹ × Δ¹ ⟶ Δ¹` onto
the second factor, the natural transformation from the constant functor at `0` to the constant
functor at `1`. Its value at each vertex is the nondegenerate edge of `Δ¹`. Over the identity of
`Δ¹` that edge is Cartesian, so `η` is Cartesian for the exponential of the identity. Over the
point `Δ¹ ⟶ Δ⁰` it is not, so `η` is not Cartesian for the exponential of `Δ¹ ⟶ Δ⁰`. The edge
transposed from the first projection, the identity transformation of the identity functor, takes
degenerate values and is Cartesian over the point. -/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  MorphismProperty HigherToposTheory HigherToposTheory.MarkedSSet SSet
open scoped Simplicial

universe u

namespace CartesianExponentialsTests

noncomputable section

/-- The edge `η` of `(Δ¹)^{Δ¹}` from the constant functor at `0` to the constant functor at `1`. -/
abbrev η : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj Δ[1] :=
  curry (snd _ _)

/-- The identity transformation of the identity functor of `Δ¹`. -/
abbrev ι₁ : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj Δ[1] :=
  curry (fst _ _)

theorem η_evalAtVertex (k : (Δ[1] : SSet.{u}) _⦋0⦌) : η ≫ evalAtVertex k Δ[1] = 𝟙 _ := by
  rw [comp_evalAtVertex, uncurry_curry, lift_snd]

theorem ι₁_evalAtVertex (k : (Δ[1] : SSet.{u}) _⦋0⦌) :
    ι₁ ≫ evalAtVertex k Δ[1] = SSet.const k := by
  rw [comp_evalAtVertex, uncurry_curry, lift_fst]

/-! ### Part (1) -/

-- The functor simplicial set of Notation 1.2.7.2 is the internal hom.
example {X S : SSet.{u}} {p : X ⟶ S} (hp : IsCartesianFibration p) (K : SSet.{u}) :
    IsCartesianFibration (X := functorSimplicialSet K X) (S := functorSimplicialSet K S)
      ((ihom K).map p) :=
  isCartesianFibration_ihom_map hp K

-- `K = ∂Δ¹` and the Cartesian fibration `Δ¹ ⟶ Δ⁰`.
example : IsCartesianFibration
    ((ihom (∂Δ[1] : SSet.{u})).map (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))) :=
  isCartesianFibration_ihom_map (isCartesianFibration_toPoint _) _

-- `K = Δ¹` and the identity of `Δ¹`.
example : IsCartesianFibration ((ihom (Δ[1] : SSet.{u})).map (𝟙 (Δ[1] : SSet.{u}))) :=
  isCartesianFibration_ihom_map (isCartesianFibration_of_isIso _) _

/-! ### Part (2) -/

example {X S : SSet.{u}} {p : X ⟶ S} (hp : IsCartesianFibration p) (K : SSet.{u})
    (e : (Δ[1] : SSet.{u}) ⟶ (ihom K).obj X) :
    IsCartesianEdge ((ihom K).map p) e ↔ ∀ k : K _⦋0⦌, IsCartesianEdge p (e ≫ evalAtVertex k X) :=
  isCartesianEdge_ihom_map_iff hp K e

-- Positive: over the identity of `Δ¹`, the value of `η` at each vertex is Cartesian.
example : IsCartesianEdge ((ihom (Δ[1] : SSet.{u})).map (𝟙 (Δ[1] : SSet.{u}))) η :=
  (isCartesianEdge_ihom_map_iff (isCartesianFibration_of_isIso _) _ η).2 fun k ↦ by
    rw [η_evalAtVertex]
    exact isCartesianEdge_of_isIso _ _

-- Negative: over the point, the value of `η` at a vertex is the nondegenerate edge of `Δ¹`,
-- which is not Cartesian.
example : ¬ IsCartesianEdge
    ((ihom (Δ[1] : SSet.{u})).map (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))) η := by
  rw [isCartesianEdge_ihom_map_iff (isCartesianFibration_toPoint _)]
  intro h
  have h₀ := h (stdSimplex.obj₀Equiv.symm 0)
  rw [η_evalAtVertex] at h₀
  exact not_isCartesianEdge_toPoint h₀

-- Positive over the point: the values of `ι₁` are degenerate.
example : IsCartesianEdge
    ((ihom (Δ[1] : SSet.{u})).map (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))) ι₁ :=
  (isCartesianEdge_ihom_map_iff (isCartesianFibration_toPoint _) _ ι₁).2 fun k ↦ by
    rw [ι₁_evalAtVertex]
    exact (isCartesianFibration_toPoint _).isCartesianEdge_const k

/-! ### The marked simplicial sets -/

example {X S : SSet.{u}} {p : X ⟶ S} (hp : IsCartesianFibration p) (K : SSet.{u}) :
    (ihom (flat.obj K)).obj (natural p hp) ≅
      natural ((ihom K).map p) (isCartesianFibration_ihom_map hp K) :=
  ihomFlatNaturalIso hp K

-- The underlying simplicial set of `Y^{K♭}` is all of `Yᴷ`.
example (K : SSet.{u}) (Y : MarkedSSet.{u}) : ihomSubcomplex (flat.obj K) Y = ⊤ :=
  ihomSubcomplex_flat_eq_top K Y

example (K : SSet.{u}) (Y : MarkedSSet.{u}) :
    (ihom (flat.obj K)).obj Y ≅ flatExp K Y :=
  ihomFlatIso K Y

-- An edge of `(Δ¹)^{Δ¹}` is marked in `(Δ¹)♭^{(Δ¹)♭}` only when its values are degenerate:
-- `η` is not marked.
example : η ∉ (flatExp (Δ[1] : SSet.{u}) (flat.obj Δ[1])).marked := by
  rw [mem_flatExp_marked_iff]
  intro h
  obtain ⟨x, hx⟩ := h (stdSimplex.obj₀Equiv.symm 0)
  rw [η_evalAtVertex] at hx
  have h₀ := congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ Δ[1] ↦ SSet.yonedaEquiv f 0) hx
  have h₁ := congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ Δ[1] ↦ SSet.yonedaEquiv f 1) hx
  have h₀₁ : SSet.yonedaEquiv (SSet.const x : (Δ[1] : SSet.{u}) ⟶ Δ[1]) 0 =
      SSet.yonedaEquiv (SSet.const x : (Δ[1] : SSet.{u}) ⟶ Δ[1]) 1 := rfl
  exact absurd (h₀.symm.trans (h₀₁.trans h₁)) (by decide)

-- An edge whose values at all vertices are degenerate is marked in `(Δ¹)♭^{(Δ¹)♭}`: `ι₁` is marked.
example : ι₁ ∈ (flatExp (Δ[1] : SSet.{u}) (flat.obj Δ[1])).marked := fun k ↦ by
  rw [ι₁_evalAtVertex]
  exact (flat.obj Δ[1]).const_mem k

-- `(S♯)^{K♭}` is `(Sᴷ)♯`.
example (K S : SSet.{u}) : (flatExpSharpIso K S).hom.hom = 𝟙 _ :=
  rfl

/-! ### Comparison with the shared library -/

open LeanFormalizations.Quasicategories in
-- `evalAtVertex` is the shared evaluation map.
example {K X : SSet.{u}} (k : K _⦋0⦌) : evalAtVertex k X = PointwiseIsomorphisms.evaluation K X k :=
  rfl

open LeanFormalizations.Quasicategories in
-- Over the point, part (2) gives the statement of the shared `isIso_homMk_iff`: an edge of `Qᴷ` is
-- an isomorphism exactly when its values at all vertices of `K` are.
example {K Q : SSet.{u}} [Q.Quasicategory] {v w : ((ihom K).obj Q) _⦋0⦌}
    (e : ((ihom K).obj Q).Edge v w) :
    IsIso (HomotopyCategory.homMk e) ↔ ∀ k : K _⦋0⦌,
      IsIso (HomotopyCategory.homMk (e.map (PointwiseIsomorphisms.evaluation K Q k))) := by
  have hK : IsTerminal ((ihom K).obj (Δ[0] : SSet.{u})) :=
    stdSimplex.isTerminalObj₀.isTerminalObj (ihom K) _
  rw [← isCartesianEdge_iff_isIso_homMk_of_isTerminal
      ((ihom K).map (stdSimplex.isTerminalObj₀.from Q)) hK,
    isCartesianEdge_ihom_map_iff (isCartesianFibration_toPoint Q)]
  refine forall_congr' fun k ↦ ?_
  rw [← isCartesianEdge_iff_isIso_homMk_of_isTerminal (stdSimplex.isTerminalObj₀.from Q)
      stdSimplex.isTerminalObj₀, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
  rfl

end

end CartesianExponentialsTests
