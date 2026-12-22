module

public import HigherToposTheory.Chapter7.CoveringDimension
public import HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections
public import HigherToposTheory.Chapter7.HomotopyDimension
public import HigherToposTheory.Chapter7.StrictSheavesOfSpace

import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter6.ConnectivityInvariance
import HigherToposTheory.Chapter7.SheafLimits
import HigherToposTheory.Chapter7.StrictSheafGlobalSections
import HigherToposTheory.Chapter7.StrictSheafPresentations

/-!
# The homotopy dimension of a paracompact space of finite covering dimension

[HTT Theorem 7.2.3.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=757) (April 9, 2017,
printed p. 739): if `X` is a paracompact topological space of covering dimension at most `n`, then
the infinity-topos `Shv(X)` has homotopy dimension at most `n`.

## How the statement is modelled

- *Paracompact* spaces are Hausdorff in the book, as usual. It gives no definition, but the proof of
  [HTT Proposition 7.1.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=709) uses that the
  points of a paracompact space are closed. In Mathlib the notion is the pair of hypotheses
  `T2Space X` and `ParacompactSpace X`.
- *Covering dimension at most `n`* is `HasCoveringDimLE X n`
  ([HTT Definition 7.2.3.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=755)).
- `Shv(X)` is `sheavesOfSpace (ULift X) spaces`, the full subcategory of `Fun(N(Open(X))ᵒᵖ, 𝒮)` on
  the sheaves, where `𝒮` is the infinity-category of `u`-small spaces. Its simplices lie in the
  next universe, so the poset of open subsets has to be indexed there too. This is the only purpose
  of the universe lift of the space `X : Type u`, which does not change its poset of open subsets.
- *Homotopy dimension at most `n`* is `HasHomotopyDimensionLE`
  ([HTT Definition 7.2.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=735)): every object
  `F` whose morphism to the final object `t` is `n`-connective receives a morphism from `t`. The
  results below hold for every final object `t`.

## Main results

- `hasHomotopyDimensionLE_sheavesOfSpace`: HTT Theorem 7.2.3.6, together with the existence of a
  final object.
- `HasCoveringDimLE.hasHomotopyDimensionLE_sheavesOfSpace`: the conclusion for a space which is
  only assumed to be paracompact and normal, not Hausdorff.
- `hasHomotopyDimensionLE_sheavesOfSpace_of_coveringDim_le`: the same in terms of `coveringDim X`.
  It includes dimension `-1`, where `X` is empty and `Shv(X)` has homotopy dimension at most `-1`.
- `hasHomotopyDimensionLE_sheavesOfSpace_iff_strict`: on any space, homotopy dimension at most `n`
  can be tested on strict simplicial sheaves.

## Proof

Let `F` be an `n`-connective object. It is equivalent to the object given by a strict simplicial
sheaf `G` (`exists_strictSheaf_iso`). Connectivity is invariant under equivalence
(`isNConnective_iff_of_isFinal`), so `G` is `n`-connective. By
`IsNConnective.nonempty_edge_of_hasCoveringDimLE` it has a global section, which gives one of `F`.
That theorem combines the local fillers obtained from connectivity with the induction over the
skeleta of the nerve of a covering in `HigherToposTheory.Chapter7.CoveringDimensionHomotopyDim`.
-/

public section

open CategoryTheory Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace HigherToposTheory

variable {X : Type u} [TopologicalSpace X]

/-- **Homotopy dimension can be tested on strict simplicial sheaves.** Let `t` be a final object of
`Shv(X)`. Then `Shv(X)` has homotopy dimension at most `n` exactly when the following holds: for
every presheaf `G` of Kan complexes on `X` whose diagram `N(Open(X))ᵒᵖ ⟶ 𝒮` is a sheaf, if the
object of `Shv(X)` given by `G` is `n`-connective, then it receives a morphism from `t`. -/
theorem hasHomotopyDimensionLE_sheavesOfSpace_iff_strict
    {t : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌} (ht : IsFinal _ t)
    (n : WithBot ℕ) :
    HasHomotopyDimensionLE (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t n ↔
      ∀ (G : (Opens X)ᵒᵖ ⥤ SSet.{u}) (hG : ∀ V, (G.obj V).KanComplex)
        (hs : IsSheaf (strictPresheafDiagramOfSpace G hG)) (f : Edge (sheafOfDiagram _ hs) t),
        IsNConnective (n.map fun k : ℕ ↦ (k : WithTop ℕ)) f →
          Nonempty (Edge t (sheafOfDiagram _ hs)) := by
  refine ⟨fun h G hG hs f hf ↦ h _ f hf, fun h F f hf ↦ ?_⟩
  obtain ⟨G, hG, hs, ⟨i⟩⟩ := exists_strictSheaf_iso F
  obtain ⟨f₀, h₁, h₀⟩ := ht.exists_hom (sheafOfDiagram _ hs)
  let f' := Edge.mk f₀ h₁ h₀
  obtain ⟨s⟩ := h G hG hs f' ((isNConnective_iff_of_isFinal ht ht i f f' _).1 hf)
  obtain ⟨e, -⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom i.inv
  exact ⟨s.comp e⟩

/-- Let `X` be a paracompact normal space of covering dimension at most `n`. Then `Shv(X)` has
homotopy dimension at most `n`. The Hausdorff condition in the printed hypotheses of
[HTT Theorem 7.2.3.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=757) is only used through
normality. See `hasHomotopyDimensionLE_sheavesOfSpace` for the printed form. -/
theorem HasCoveringDimLE.hasHomotopyDimensionLE_sheavesOfSpace [NormalSpace X] [ParacompactSpace X]
    {n : ℕ} (hX : HasCoveringDimLE X n)
    {t : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌} (ht : IsFinal _ t) :
    HasHomotopyDimensionLE (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t n :=
  (hasHomotopyDimensionLE_sheavesOfSpace_iff_strict ht n).2
    fun _ _ _ _ hf ↦ hf.nonempty_edge_of_hasCoveringDimLE hX ht

variable (X) in
/-- **HTT Theorem 7.2.3.6.** If `X` is a paracompact topological space of covering dimension `≤ n`,
then the `∞`-topos `Shv(X)` of sheaves on `X` has homotopy dimension `≤ n`.

This is the printed statement, with the convention that paracompact spaces are Hausdorff. `Shv(X)`
is formed on the universe lift of `X` only for reasons of size. The first part says that `Shv(X)`
has a final object `t`, so that the second part is not vacuous. The second part says that every
`n`-connective object of `Shv(X)` receives a morphism from `t`. -/
theorem hasHomotopyDimensionLE_sheavesOfSpace [T2Space X] [ParacompactSpace X] {n : ℕ}
    (hX : HasCoveringDimLE X n) :
    (∃ t, IsFinal (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t) ∧
      ∀ t, IsFinal (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t →
        HasHomotopyDimensionLE (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t n :=
  ⟨exists_isFinal_sheavesOfSpace _ ⟨_, isFinal_onePointSpace⟩,
    fun _ ht ↦ hX.hasHomotopyDimensionLE_sheavesOfSpace ht⟩

/-- On the empty space `Shv(X)` has homotopy dimension at most `-1`: every sheaf has a global
section. -/
theorem hasHomotopyDimensionLE_bot_sheavesOfSpace_of_isEmpty [IsEmpty X]
    {t : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌} (ht : IsFinal _ t) :
    HasHomotopyDimensionLE (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t ⊥ := by
  refine (hasHomotopyDimensionLE_sheavesOfSpace_iff_strict ht ⊥).2 fun G hG hs _ _ ↦ ?_
  rw [nonempty_edge_iff_nonempty_sheafSections_top ht, sheafSections_strictPresheafDiagramOfSpace,
    map_top]
  exact (homotopyDim_empty (isRefinableOpenBasis_opens X) G (fun _ ↦ hG _)
    ((isSimplicialPresheafSheaf_iff_isSheaf _ G hG).2 hs)).2

/-- **HTT Theorem 7.2.3.6 in every dimension from `-1` on.** Let `X` be a paracompact normal space
whose covering dimension is at most `n`, where `n` is a natural number or `-1` (written `⊥`). Then
`Shv(X)` has homotopy dimension at most `n`. -/
theorem hasHomotopyDimensionLE_sheavesOfSpace_of_coveringDim_le [NormalSpace X]
    [ParacompactSpace X] {n : WithBot ℕ} (hX : coveringDim X ≤ n.map fun k : ℕ ↦ (k : ℕ∞))
    {t : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌} (ht : IsFinal _ t) :
    HasHomotopyDimensionLE (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t n := by
  cases n with
  | bot =>
    have := (coveringDim_eq_bot_iff X).1 (le_bot_iff.1 hX)
    exact hasHomotopyDimensionLE_bot_sheavesOfSpace_of_isEmpty ht
  | coe n => exact ((coveringDim_le_nat_iff X n).1 hX).hasHomotopyDimensionLE_sheavesOfSpace ht

end HigherToposTheory
