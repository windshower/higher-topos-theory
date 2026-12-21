import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.Isofibrations
import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
import HigherToposTheory.Chapter1.StandardSimplexEdges

/-! Homotopy Cartesian squares of Kan complexes and HTT Proposition 2.4.4.3 in square form. The shared modules providing the walking coherent isomorphism `J`,
its trivial fibration to the point and its explicit contraction are not imported by the Book
root. Build them first with `lake build LeanFormalizations.Quasicategories.Isofibrations
LeanFormalizations.Quasicategories.CoherentCylinder
LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite`, then run
`lake env lean -DwarningAsError=true Examples/HomotopyCartesianSquares.lean`. -/

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty HigherToposTheory SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HomotopyCartesianSquaresTests

noncomputable section

local instance : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint

local instance : coherentIso.{u}.KanComplex :=
  (isFibrant_iff _).2 ((SSet.modelCategoryQuillen.fibration_iff _).2
    (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ coherentIso.rlp_terminal_from))

private abbrev toPoint (X : SSet.{u}) : X ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from X

private theorem coherentIso_vertices_ne : coherentIso.x₀.{u} ≠ coherentIso.x₁ := fun h ↦
  Bool.false_ne_true (congrArg (fun v : coherentIso.{u} _⦋0⦌ ↦ WalkingIso.equivBool (v.obj 0)) h)

/-! ### A homotopy Cartesian square that is not a pullback

`J = coherentIso` is the nerve of the walking isomorphism, a Kan complex with two distinct
vertices. The square with corners `Δ[0]`, `J`, `Δ[0]`, `Δ[0]` and top map the vertex `x₀`
commutes. Its right leg `J ⟶ Δ[0]` is a Kan fibration and its strict pullback is `J`, so it
is not a pullback square. It is homotopy Cartesian because `J` is contractible. -/

local instance : Fibration (toPoint coherentIso.{u}) :=
  (isFibrant_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).1 inferInstance

private abbrev x₀Map : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u} := SSet.const coherentIso.x₀

private theorem contractSq :
    CommSq x₀Map.{u} (𝟙 (Δ[0] : SSet.{u})) (toPoint coherentIso.{u}) (𝟙 (Δ[0] : SSet.{u})) :=
  ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩

-- The vertex `x₀ : Δ[0] ⟶ J` is a homotopy equivalence, by the explicit shared contraction.
private theorem x₀Map_hasSimplicialHomotopyInverse : HasSimplicialHomotopyInverse x₀Map.{u} := by
  obtain ⟨h₀, h₁, -⟩ := coherentIso.sourceContraction_equations.{u}
  refine ⟨toPoint _, ⟨?_⟩, ⟨homotopyOfCoherentCylinder coherentIso.sourceContraction ?_ h₁⟩⟩
  · rw [stdSimplex.isTerminalObj₀.hom_ext (x₀Map ≫ toPoint _) (𝟙 _)]
    exact RelativeMorphism.Homotopy.refl _
  · rw [h₀]
    rfl

-- The strict gap map `Δ[0] ⟶ J ×_{Δ[0]} Δ[0]` is the vertex `x₀` up to isomorphism.
private theorem contractSq_gap :
    HasSimplicialHomotopyInverse (pullback.lift _ _ contractSq.{u}.w) := by
  have : Fibration (pullback.snd (toPoint coherentIso.{u}) (𝟙 _)) :=
    kanFibration_pullback_snd _ _
  have : (pullback (toPoint coherentIso.{u}) (𝟙 _)).KanComplex :=
    isFibrant_of_fibration (pullback.snd (toPoint coherentIso.{u}) (𝟙 _))
  exact hasSimplicialHomotopyInverse_of_iso_square x₀Map _ (𝟙 _)
    (inv (pullback.fst (toPoint coherentIso.{u}) (𝟙 _)))
    (by rw [IsIso.comp_inv_eq, Category.id_comp, pullback.lift_fst])
    x₀Map_hasSimplicialHomotopyInverse

-- The key lemma: since the right leg is a Kan fibration, the strict gap map decides.
private theorem contractSq_isHomotopyCartesian :
    IsHomotopyCartesian x₀Map.{u} (𝟙 (Δ[0] : SSet.{u})) (toPoint coherentIso.{u}) (𝟙 _) :=
  (isHomotopyCartesian_iff_of_fibration contractSq).2 contractSq_gap

-- Every replacement of the right leg then has a homotopy equivalence as gap map.
example (R : KanFibrationReplacement (toPoint coherentIso.{u})) :
    HasSimplicialHomotopyInverse (R.gap contractSq) :=
  contractSq_isHomotopyCartesian.hasSimplicialHomotopyInverse_gap R

-- The transposed square, whose replaced leg `𝟙 Δ[0]` is the other one, is homotopy Cartesian.
example : IsHomotopyCartesian (𝟙 (Δ[0] : SSet.{u})) x₀Map.{u} (𝟙 _) (toPoint coherentIso.{u}) :=
  contractSq_isHomotopyCartesian.flip

-- The square is not a pullback: `x₁` would factor through the vertex `x₀`.
example : ¬ IsPullback x₀Map.{u} (𝟙 (Δ[0] : SSet.{u})) (toPoint coherentIso.{u}) (𝟙 _) := by
  intro h
  have hl := h.lift_fst (SSet.const coherentIso.x₁) (𝟙 _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [stdSimplex.isTerminalObj₀.hom_ext (h.lift _ _ _) (𝟙 _), Category.id_comp] at hl
  apply coherentIso_vertices_ne.{u}
  rw [← SSet.yonedaEquiv_const coherentIso.x₀, ← SSet.yonedaEquiv_const coherentIso.x₁]
  exact congrArg SSet.yonedaEquiv hl

/-! ### A square that is not homotopy Cartesian

The empty simplicial set over the point: the strict pullback of `𝟙 Δ[0]` along itself is a
point, and no replacement has a gap map out of the empty simplicial set with a homotopy
inverse, because every replacement has a vertex over the point. -/

private abbrev emptySSet : SSet.{u} := (⊥ : (Δ[0] : SSet.{u}).Subcomplex).toSSet

private abbrev emptyMap : emptySSet.{u} ⟶ (Δ[0] : SSet.{u}) := (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι

example : CommSq emptyMap.{u} emptyMap (𝟙 _) (𝟙 _) := ⟨rfl⟩

example : ¬ IsHomotopyCartesian emptyMap.{u} emptyMap (𝟙 _) (𝟙 _) := by
  rintro ⟨-, R, t, -, -⟩
  let v : (Δ[0] : SSet.{u}) ⟶ pullback R.p (𝟙 _) :=
    pullback.lift R.i (𝟙 _) (by rw [R.fac, Category.id_comp])
  exact ((v ≫ t).app _ (SSet.yonedaEquiv (𝟙 _))).property.elim

/-! ### Proposition 2.4.4.3 in square form -/

local instance (X : SSet.{u}) [X.Quasicategory] : InnerFibration (toPoint X) :=
  (quasicategory_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).1 inferInstance

local instance : InnerFibration (𝟙 (Δ[1] : SSet.{u})) := ⟨innerFibrations.of_isIso _⟩

-- The right vertical map of HTT's square is a Kan fibration (Lemma 2.4.4.1).
example (x : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :
    Fibration (cartesianEdgeFiberSquareRight (toPoint (Δ[1] : SSet.{u})) (𝟙 _) x) :=
  fibration_cartesianEdgeFiberSquareRight _ _ x

-- Over an isomorphism the nondegenerate edge `0 → 1` of `Δ[1]` is Cartesian, so every
-- square of strict fibers is homotopy Cartesian.
example (x : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :
    IsHomotopyCartesian (cartesianEdgeFiberSquareTop (𝟙 (Δ[1] : SSet.{u})) x)
      (cartesianEdgeFiberSquareLeft (𝟙 (Δ[1] : SSet.{u})) (𝟙 _) x)
      (cartesianEdgeFiberSquareRight (𝟙 (Δ[1] : SSet.{u})) (𝟙 _) x)
      (cartesianEdgeFiberSquareBottom (𝟙 (Δ[1] : SSet.{u})) (𝟙 _) x) :=
  (isPCartesianEdge_iff_isHomotopyCartesian_cartesianEdgeFiberSquare _ _).1
    (isCartesianEdge_of_isIso _ _) x

-- The forward edge of `J` is invertible, hence Cartesian over the point, so every square of
-- strict fibers for it is homotopy Cartesian.
example (x : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u}) :
    IsHomotopyCartesian (cartesianEdgeFiberSquareTop (yonedaEquiv.symm coherentIso.hom.edge) x)
      (cartesianEdgeFiberSquareLeft (toPoint coherentIso.{u}) (yonedaEquiv.symm coherentIso.hom.edge) x)
      (cartesianEdgeFiberSquareRight (toPoint coherentIso.{u})
        (yonedaEquiv.symm coherentIso.hom.edge) x)
      (cartesianEdgeFiberSquareBottom (toPoint coherentIso.{u})
        (yonedaEquiv.symm coherentIso.hom.edge) x) :=
  (isPCartesianEdge_iff_isHomotopyCartesian_cartesianEdgeFiberSquare _ _).1
    ((isCartesianEdge_iff_isIso_homMk_of_isTerminal _ stdSimplex.isTerminalObj₀ _).2
      ((isIso_homMk_iff_nonempty_invStruct _).2 ⟨coherentIso.invStructHom⟩)) x

-- The nondegenerate edge `0 → 1` of `Δ[1]` has no inverse, so it is not Cartesian over the
-- point. By the converse direction some square of strict fibers is not homotopy Cartesian.
-- This direction passes through the independence of the replacement.
example : ∃ x : (Δ[0] : SSet.{u}) ⟶ Δ[1], ¬ IsHomotopyCartesian
    (cartesianEdgeFiberSquareTop (𝟙 (Δ[1] : SSet.{u})) x)
    (cartesianEdgeFiberSquareLeft (toPoint (Δ[1] : SSet.{u})) (𝟙 _) x)
    (cartesianEdgeFiberSquareRight (toPoint (Δ[1] : SSet.{u})) (𝟙 _) x)
    (cartesianEdgeFiberSquareBottom (toPoint (Δ[1] : SSet.{u})) (𝟙 _) x) := by
  refine not_forall.1 fun h ↦ ?_
  have hc := (isPCartesianEdge_iff_isHomotopyCartesian_cartesianEdgeFiberSquare
    (toPoint (Δ[1] : SSet.{u})) _).2 h
  let f := Edge.mk' (yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
  have hf : yonedaEquiv.symm f.edge = 𝟙 (Δ[1] : SSet.{u}) := Equiv.symm_apply_apply _ _
  rw [← hf] at hc
  obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct f).1
    ((isCartesianEdge_iff_isIso_homMk_of_isTerminal _ stdSimplex.isTerminalObj₀ f).1 hc)
  exact stdSimplex_one_false_of_edge I.inv rfl rfl

-- For each vertex, the square form agrees with the reduced form of #197.
example (x : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :
    IsHomotopyCartesian (cartesianEdgeFiberSquareTop (𝟙 (Δ[1] : SSet.{u})) x)
        (cartesianEdgeFiberSquareLeft (toPoint (Δ[1] : SSet.{u})) (𝟙 _) x)
        (cartesianEdgeFiberSquareRight (toPoint (Δ[1] : SSet.{u})) (𝟙 _) x)
        (cartesianEdgeFiberSquareBottom (toPoint (Δ[1] : SSet.{u})) (𝟙 _) x) ↔
      HasSimplicialHomotopyInverse
        (cartesianEdgeFiberComparison (toPoint (Δ[1] : SSet.{u})) (𝟙 _) x) :=
  isHomotopyCartesian_cartesianEdgeFiberSquare_iff _ _ x

end

end HomotopyCartesianSquaresTests
