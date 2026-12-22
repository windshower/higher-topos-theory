module

public import HigherToposTheory.Chapter7.StrictSheafExtensions
public import HigherToposTheory.Chapter7.StrictSheafGlobalSections
public import Mathlib.Topology.Metrizable.Basic

import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter6.ConnectivityInvariance
import all HigherToposTheory.Chapter6.SliceConnectivity
import HigherToposTheory.Chapter7.LocalCoveringDimension
import HigherToposTheory.Chapter7.SheafLimits
import HigherToposTheory.Chapter7.StrictSheafPresentations
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Infinitely connective sheaves on spaces of finite covering dimension

Let `X` be a topological space such that every open subset of `X` is paracompact and normal and has
finite covering dimension. For example, `X` can be a metrizable space of finite covering dimension.
We show that an object `F` of `Shv(X)` for which the
morphism to the final object is `∞`-connective is itself final. It is enough that this morphism is
`n`-connective for every natural number `n`.

If the dimensions of the open subsets have a common bound, this is a case of
[HTT Corollary 7.2.1.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=740), which says that
an `∞`-topos which is locally of homotopy dimension `≤ n` for some `n` is hypercomplete, that is,
that all `∞`-connective morphisms are equivalences. Here only morphisms to the final object are
considered, and the proof does not use Postnikov towers.

## Proof

The sheaf `F` is given by a strict simplicial sheaf `G` (`exists_strictSheaf_iso`), and connectivity
gives local extensions of maps from boundaries of simplices to sections of `G`
(`IsNConnective.isLocallyConnective`). So for every open subset `U` all maps `∂Δ[k] ⟶ G(U)` extend
to `Δ[k]` (`exists_extension_of_isLocallyConnective`). Hence all `G(U)` are contractible.

## Main results

- `isFinal_of_forall_isNConnective`: the theorem with the hypothesis in all finite degrees.
- `IsNConnective.isFinal_of_hasCoveringDimLE`: the theorem for `∞`-connective morphisms and
  paracompact Hausdorff open subsets.
- `IsNConnective.isFinal_of_metrizableSpace`: the theorem for metrizable spaces.
- `HasCoveringDimLE.isFinal_of_isNConnective_top` and
  `HasCoveringDimLE.isFinal_of_isNConnective_top_of_metrizableSpace`: the same theorems when only
  the covering dimension of `X` itself is bounded.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

/-- A Kan complex such that all maps to it extend along monomorphisms is a final object of
`spaces`. -/
theorem isFinal_ofKan_of_rlp_monomorphisms (A : KanCat.{u})
    (hA : (monomorphisms SSet.{u}).rlp (terminal.from A.obj)) :
    IsFinal spaces.{u} (spaces.ofKan A) := by
  have : A.obj.KanComplex := A.property
  let e : (⊤_ SSet.{u}) ≅ Δ[0] := terminalIsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀
  have hc : IsWeaklyContractible A.obj := by
    have h := (simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso
      (terminal.from A.obj) e.hom).2
        ((rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).1 hA)
    rwa [stdSimplex.isTerminalObj₀.hom_ext (terminal.from A.obj ≫ e.hom)
      (stdSimplex.isTerminalObj₀.from _)] at h
  refine (isTruncatedObject_neg_two_iff_isFinal _).1
    ((isTruncatedObject_spaces_iff (-2) A.obj).2 ?_)
  simpa only [IsHomotopyTruncated, le_refl, ite_eq_left] using hc

variable {X : Type u} [TopologicalSpace X]

/-- **Sheaves which are connective in all degrees are final.** Let `X` be a space such that every
open subset of `X` is paracompact and normal and has finite covering dimension. Let `F` be an object
of `Shv(X)` and `f` a morphism to a final object. If `f` is `n`-connective for every natural number
`n`, then `F` is a final object. The dimension of the open subsets need not be bounded. -/
theorem isFinal_of_forall_isNConnective [∀ U : Opens X, NormalSpace U]
    [∀ U : Opens X, ParacompactSpace U] (hX : ∀ U : Opens X, ∃ n : ℕ, HasCoveringDimLE U n)
    {F t : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌} (ht : IsFinal _ t)
    {f : Edge F t} (hf : ∀ n : ℕ, IsNConnective ((n : WithTop ℕ) : WithBot (WithTop ℕ)) f) :
    IsFinal (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) F := by
  obtain ⟨G, hG, hs, ⟨i⟩⟩ := exists_strictSheaf_iso F
  obtain ⟨f₀, h₁, h₀⟩ := ht.exists_hom (sheafOfDiagram _ hs)
  let f' := Edge.mk f₀ h₁ h₀
  have hloc (n : ℕ) : IsLocallyConnective id G n :=
    ((isNConnective_iff_of_isFinal ht ht i f f' _).1 (hf n)).isLocallyConnective ht
  rw [← SimplicialMap.isHFinal_iff_isFinal, SimplicialMap.isHFinal_iff_of_homotopyCategoryIso i,
    SimplicialMap.isHFinal_iff_isFinal, isFinal_sheavesOfSpace_iff ⟨_, isFinal_onePointSpace⟩]
  intro U
  obtain ⟨n, hn⟩ := hX ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr U)
  rw [sheafEvaluation_app_vertex, show (functionSpaceVertexEquiv _ _).symm
    (sheafOfDiagram _ hs).val = strictPresheafDiagramOfSpace G hG from Equiv.symm_apply_apply _ _,
    strictPresheafDiagram_vertex]
  exact isFinal_ofKan_of_rlp_monomorphisms _ (rlp_monomorphisms_terminalFrom_of_isLocallyConnective
    hG ((isSimplicialPresheafSheaf_iff_isSheaf _ G hG).2 hs) hloc hn)

/-- An `∞`-connective morphism is `n`-connective for every natural number `n`. -/
theorem IsNConnective.of_top {C : SSet.{u}} {x y : C _⦋0⦌} {f : Edge x y}
    (hf : IsNConnective ⊤ f) (n : ℕ) : IsNConnective ((n : WithTop ℕ) : WithBot (WithTop ℕ)) f :=
  ⟨hf.1, fun k _ ↦ hf.2 k (WithTop.coe_lt_top k)⟩

/-- **Infinitely connective sheaves are final.** Let `X` be a space such that every open subset of
`X` is paracompact Hausdorff of covering dimension at most `n`. Let `F` be an object of `Shv(X)`
such that the morphism from `F` to a final object is `∞`-connective. Then `F` is a final object.
This is the case of morphisms to the final object in
[HTT Corollary 7.2.1.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=740), for
sheaves on `X`. -/
theorem IsNConnective.isFinal_of_hasCoveringDimLE [T2Space X] [∀ U : Opens X, ParacompactSpace U]
    {n : ℕ} (hX : ∀ U : Opens X, HasCoveringDimLE U n)
    {F t : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌} (ht : IsFinal _ t)
    {f : Edge F t} (hf : IsNConnective ⊤ f) :
    IsFinal (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) F :=
  isFinal_of_forall_isNConnective (fun U ↦ ⟨n, hX U⟩) ht hf.of_top

variable (X) in
/-- Every open subset of a metrizable space is paracompact, because it is metrizable. -/
theorem paracompactSpace_opens_of_metrizableSpace [MetrizableSpace X] (U : Opens X) :
    ParacompactSpace U :=
  have := Topology.IsEmbedding.subtypeVal.metrizableSpace (X := U)
  let := metrizableSpaceMetric U
  inferInstance

/-- **Infinitely connective sheaves on metrizable spaces.** Let `X` be a metrizable space such that
every open subset of `X` has covering dimension at most `n`. Then every object `F` of `Shv(X)` for
which the morphism to a final object is `∞`-connective is final. All subspaces of `X` are
paracompact because they are metrizable. It is enough to bound the covering dimension of `X` itself,
see `HasCoveringDimLE.isFinal_of_isNConnective_top_of_metrizableSpace`. -/
theorem IsNConnective.isFinal_of_metrizableSpace [MetrizableSpace X] {n : ℕ}
    (hX : ∀ U : Opens X, HasCoveringDimLE U n)
    {F t : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌} (ht : IsFinal _ t)
    {f : Edge F t} (hf : IsNConnective ⊤ f) :
    IsFinal (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) F :=
  have := paracompactSpace_opens_of_metrizableSpace X
  hf.isFinal_of_hasCoveringDimLE hX ht

/-- **Infinitely connective sheaves and the dimension of the space.** Let `X` be a Hausdorff space
of covering dimension at most `n` all of whose open subsets are paracompact. Then every object `F`
of `Shv(X)` for which the morphism to a final object is `∞`-connective is final. The bound for the
open subsets follows from the bound for `X` (`HasCoveringDimLE.opens`). -/
theorem HasCoveringDimLE.isFinal_of_isNConnective_top [T2Space X]
    [∀ U : Opens X, ParacompactSpace U] {n : ℕ} (hX : HasCoveringDimLE X n)
    {F t : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌} (ht : IsFinal _ t)
    {f : Edge F t} (hf : IsNConnective ⊤ f) :
    IsFinal (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) F :=
  hf.isFinal_of_hasCoveringDimLE hX.opens ht

/-- On a metrizable space of finite covering dimension, every object `F` of `Shv(X)` for which the
morphism to a final object is `∞`-connective is final. -/
theorem HasCoveringDimLE.isFinal_of_isNConnective_top_of_metrizableSpace [MetrizableSpace X] {n : ℕ}
    (hX : HasCoveringDimLE X n)
    {F t : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌} (ht : IsFinal _ t)
    {f : Edge F t} (hf : IsNConnective ⊤ f) :
    IsFinal (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) F :=
  have := paracompactSpace_opens_of_metrizableSpace X
  hX.isFinal_of_isNConnective_top ht hf

end HigherToposTheory
