import HigherToposTheory.Chapter2.LeftFibrationContractibleFibers
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.Isofibrations
import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
import HigherToposTheory.Chapter1.StandardSimplexEdges

/-! HTT Lemma 2.1.3.4, both of its proofs, and Proposition 2.4.4.3.
The shared modules providing the trivial fibration from the walking coherent isomorphism
to the point and its explicit contraction are not imported by the Book root. Build them
first with `lake build LeanFormalizations.Quasicategories.Isofibrations
LeanFormalizations.Quasicategories.CoherentCylinder
LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite`, then run
`lake env lean -DwarningAsError=true Examples/CartesianMappingFibers.lean`. -/

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty HigherToposTheory SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace CartesianMappingFibersTests

noncomputable section

/-! ### Lemma 2.1.3.4 on the walking coherent isomorphism

`J = coherentIso` is the nerve of the walking isomorphism. It has two distinct
vertices, so its map to the point is not an isomorphism. -/

private theorem coherentIso_vertices_ne : coherentIso.x₀.{u} ≠ coherentIso.x₁ := fun h ↦
  Bool.false_ne_true (congrArg (fun v : coherentIso.{u} _⦋0⦌ ↦ WalkingIso.equivBool (v.obj 0)) h)

example : ¬ IsIso (terminal.from coherentIso.{u}) := by
  intro _
  apply coherentIso_vertices_ne.{u}
  apply yonedaEquiv.symm.injective
  exact (cancel_mono (terminal.from coherentIso.{u})).1 (terminalIsTerminal.hom_ext _ _)

private theorem coherentIso_trivial : trivialKanFibrations (terminal.from coherentIso.{u}) := by
  rw [show trivialKanFibrations.{u} = (monomorphisms SSet.{u}).rlp from SSet.rlp_monomorphisms.symm]
  exact coherentIso.rlp_terminal_from

local instance : coherentIso.{u}.KanComplex :=
  (isFibrant_iff _).2 ((SSet.modelCategoryQuillen.fibration_iff _).2
    (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ coherentIso.rlp_terminal_from))

-- `J` is a Kan complex, so its map to the point is a left and a right fibration.
private theorem coherentIso_isLeftFibration : IsLeftFibration (terminal.from coherentIso.{u}) :=
  (isLeftFibration_terminal_iff_kanComplex _).2 inferInstance

private theorem coherentIso_isRightFibration : IsRightFibration (terminal.from coherentIso.{u}) :=
  (isRightFibration_terminal_iff_kanComplex _).2 inferInstance

-- `J` is contractible by the explicit shared contraction onto its source vertex,
-- without using that its map to the point is a trivial Kan fibration.
private theorem coherentIso_contractible :
    HasSimplicialHomotopyInverse (terminal.from coherentIso.{u}) := by
  obtain ⟨h₀, h₁, -⟩ := coherentIso.sourceContraction_equations.{u}
  refine ⟨SSet.const coherentIso.x₀,
    ⟨homotopyOfCoherentCylinder coherentIso.sourceContraction ?_ h₁⟩, ⟨?_⟩⟩
  · rw [h₀]; rfl
  · rw [terminal.hom_ext (SSet.const coherentIso.x₀ ≫ terminal.from coherentIso.{u}) (𝟙 _)]
    exact RelativeMorphism.Homotopy.refl _

-- Its strict vertex fiber is isomorphic to `J`, hence contractible.
private theorem coherentIso_fiber_contractible (t : (Δ[0] : SSet.{u}) ⟶ ⊤_ SSet.{u}) :
    HasSimplicialHomotopyInverse (terminal.from (pullback (terminal.from coherentIso.{u}) t)) := by
  have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  have : IsIso t := isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal _
  have : IsIso (pullback.fst (terminal.from coherentIso.{u}) t) := inferInstance
  have hP : (pullback (terminal.from coherentIso.{u}) t).KanComplex :=
    kanComplex_pullback_of_leftFibrations _
      ((isLeftFibration_iff_leftFibrations _).1
        ((isLeftFibration_terminal_iff_kanComplex _).2 inferInstance)) t
  have : (⊤_ SSet.{u}).KanComplex :=
    (isFibrant_iff_of_isTerminal (𝟙 (⊤_ SSet.{u})) terminalIsTerminal).2
      ((SSet.modelCategoryQuillen.fibration_iff _).2 (MorphismProperty.of_isIso _ _))
  exact hasSimplicialHomotopyInverse_of_iso_square (terminal.from coherentIso.{u}) _
    (inv (pullback.fst (terminal.from coherentIso.{u}) t)) (𝟙 _) (terminalIsTerminal.hom_ext _ _)
    coherentIso_contractible

-- The converse lemma also gives contractible fibers from the trivial fibration.
example (t : (Δ[0] : SSet.{u}) ⟶ ⊤_ SSet.{u}) :
    HasSimplicialHomotopyInverse (terminal.from (pullback (terminal.from coherentIso.{u}) t)) :=
  hasSimplicialHomotopyInverse_terminal_from_pullback_of_trivialKanFibrations coherentIso_trivial t

-- Lemma 2.1.3.4 and its dual recover the trivial fibration.
example : trivialKanFibrations (terminal.from coherentIso.{u}) :=
  trivialKanFibrations_of_isLeftFibration_of_contractibleFibers _ coherentIso_isLeftFibration
    coherentIso_fiber_contractible

example : trivialKanFibrations (terminal.from coherentIso.{u}) :=
  trivialKanFibrations_of_isRightFibration_of_contractibleFibers _ coherentIso_isRightFibration
    coherentIso_fiber_contractible

-- The second proof of Lemma 2.1.3.4, deduced from Proposition 2.1.3.1 as in the first
-- sentence of Remark 2.1.3.5, gives the same conclusion.
example : trivialKanFibrations (terminal.from coherentIso.{u}) :=
  trivialKanFibrations_of_isLeftFibration_of_contractibleFibers_viaTransport _
    coherentIso_isLeftFibration coherentIso_fiber_contractible

-- For a Kan complex, contractibility is the trivial-fibration condition on the map to the point.
example : HasSimplicialHomotopyInverse (terminal.from coherentIso.{u}) :=
  (trivialKanFibrations_terminal_from_iff_hasSimplicialHomotopyInverse _).1 coherentIso_trivial

/-! ### Proposition 2.4.4.3 -/

local instance : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint

private abbrev toPoint (X : SSet.{u}) : X ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from X

local instance (X : SSet.{u}) [X.Quasicategory] : InnerFibration (toPoint X) :=
  (quasicategory_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).1 inferInstance

local instance : InnerFibration (𝟙 (Δ[1] : SSet.{u})) := ⟨innerFibrations.of_isIso _⟩

-- Over an isomorphism the nondegenerate edge `0 → 1` of `Δ[1]` is Cartesian,
-- so every `φ_X` is a homotopy equivalence.
example (x : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :
    HasSimplicialHomotopyInverse
      (cartesianEdgeFiberComparison (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) x) :=
  (isPCartesianEdge_iff_hasSimplicialHomotopyInverse_cartesianEdgeFiberComparison _ _).1
    (isCartesianEdge_of_isIso _ _) x

-- The forward edge of `J` is invertible, hence Cartesian over the point, so every
-- `φ_X` for it is a homotopy equivalence.
example (x : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u}) :
    HasSimplicialHomotopyInverse
      (cartesianEdgeFiberComparison (toPoint coherentIso.{u})
        (yonedaEquiv.symm coherentIso.hom.edge) x) :=
  (isPCartesianEdge_iff_hasSimplicialHomotopyInverse_cartesianEdgeFiberComparison _ _).1
    ((isCartesianEdge_iff_isIso_homMk_of_isTerminal _ stdSimplex.isTerminalObj₀ _).2
      ((isIso_homMk_iff_nonempty_invStruct _).2 ⟨coherentIso.invStructHom⟩)) x

-- The nondegenerate edge `0 → 1` of `Δ[1]` has no inverse, so it is not Cartesian
-- over the point. By the converse direction some `φ_X` is not a homotopy equivalence.
example : ∃ x : (Δ[0] : SSet.{u}) ⟶ Δ[1], ¬ HasSimplicialHomotopyInverse
    (cartesianEdgeFiberComparison (toPoint (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) x) := by
  refine not_forall.1 fun h ↦ ?_
  have hc := (isPCartesianEdge_iff_hasSimplicialHomotopyInverse_cartesianEdgeFiberComparison
    (toPoint (Δ[1] : SSet.{u})) _).2 h
  let f := Edge.mk' (yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
  have hf : yonedaEquiv.symm f.edge = 𝟙 (Δ[1] : SSet.{u}) := Equiv.symm_apply_apply _ _
  rw [← hf] at hc
  obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct f).1
    ((isCartesianEdge_iff_isIso_homMk_of_isTerminal _ stdSimplex.isTerminalObj₀ f).1 hc)
  exact stdSimplex_one_false_of_edge I.inv rfl rfl

end

end CartesianMappingFibersTests
