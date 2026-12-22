module

public import HigherToposTheory.Chapter6.HypercompletionWhitehead
public import HigherToposTheory.Chapter6.InfinityConnectiveLifting
public import HigherToposTheory.Chapter7.HomotopyDimension
public import HigherToposTheory.Chapter7.InfinityToposConnectivity
public import HigherToposTheory.Chapter7.LocallyHomotopyDimension
import HigherToposTheory.Chapter6.ConnectivityBaseChange
import HigherToposTheory.Chapter6.ConnectivityInvariance
import HigherToposTheory.Chapter6.SliceConnectivity
import all HigherToposTheory.Chapter6.HypercompletionWhitehead

/-!
# ∞-topoi which are locally of finite homotopy dimension are hypercomplete

We prove [HTT Corollary 7.2.1.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=740), which
the book attributes to Jardine: if an ∞-topos `X` is locally of homotopy dimension `≤ n` for some
integer `n`, then `X` is hypercomplete, that is, every `∞`-connective morphism of `X` is an
equivalence.

* `IsLocallyOfHomotopyDimensionLE.hypercompletion_eq_top` is the corollary, for every ∞-topos.
* `IsLocallyOfHomotopyDimensionLE.isIso_homMk_of_isNConnective_top` is the statement about
  morphisms.
* `GeneratesUnderSmallColimits.isIso_homMk_of_hasFiniteHomotopyDimension` is a more general form.
  The generators may form a set of any size, the bounds may depend on the generator, and instead of
  an ∞-topos we only need the exactness properties `ConnectivityAmbient`.

## Method

The book shows that Postnikov towers in `X` converge (HTT Proposition 7.2.1.10) and uses their
existence (HTT Lemma 7.2.1.11). We use neither. At the end of its proof of Proposition 7.2.1.10 the
book shows that one particular `∞`-connective morphism `α` is an equivalence: the objects `U` for
which composition with `α` is an equivalence on the mapping spaces from `U` are closed under small
colimits, and for the generators one uses the homotopy dimension of `X_{/U}`. We apply this strategy
to an arbitrary `∞`-connective morphism, so that Postnikov towers are not needed.

Let `s : x ⟶ y` be `∞`-connective, and let `U` be an object such that `X_{/U}` has homotopy
dimension `≤ n`. The pullback of `s` along a morphism `g : U ⟶ y` is an `∞`-connective morphism with
target `U`, hence an `n`-connective object of `X_{/U}`, so it has a section. The section gives a
lift of `g` along `s`. So `U` has the lifting property `HasInfinityConnectiveLifts`. This property
is stable under small colimits (`HasInfinityConnectiveLifts.of_isColimitDiagram`), and if all
objects have it, then every `∞`-connective morphism is an equivalence
(`GeneratesUnderSmallColimits.isIso_homMk_of_isNConnective_top`).
-/

public section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u v w

namespace HigherToposTheory

/-- An `∞`-connective morphism is `n`-connective for every bound `n ≥ -1`. -/
private theorem IsNConnective.of_top_map {C : SSet.{u}} {x y : C _⦋0⦌} {s : Edge x y}
    (hs : IsNConnective ⊤ s) (n : WithBot ℕ) :
    IsNConnective (n.map (fun k : ℕ ↦ (k : WithTop ℕ))) s := by
  cases n with
  | bot => exact isNConnective_bot _
  | coe n =>
    have h := (isNConnective_coe_iff s ⊤).1 hs
    exact (isNConnective_coe_iff s n).2 ⟨h.1, fun k _ ↦ h.2 k (WithTop.coe_lt_top k)⟩

/-- **Lifts from homotopy dimension.** If the slice `C_{/U}` has homotopy dimension `≤ n`, then
every morphism `U ⟶ y` lifts along every `∞`-connective morphism `x ⟶ y`: the pullback of
`x ⟶ y` to `U` has a section. -/
theorem HasHomotopyDimensionLE.hasInfinityConnectiveLifts {C : SSet.{u}}
    (hC : ConnectivityAmbient C) {U : C _⦋0⦌} {n : WithBot ℕ}
    (hU : HasHomotopyDimensionLE (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u}) ⟶ C))
      (overcategoryVertex (Edge.id U)) n) : HasInfinityConnectiveLifts U := by
  let := hC.quasicategory
  intro x y s hs g
  obtain ⟨g, rfl⟩ : ∃ e : Edge U y, homMk e = g := exists_edge_of_homotopyCategory_hom g
  -- The pullback of `s` along `g`, as a morphism `m` with target `U`.
  obtain ⟨P⟩ := nonempty_slicePullback hC.isCartesianFibration g
  let v := overcategoryVertex s
  have hv : IsNConnective ⊤ (overVertexEdgeStruct y v) :=
    (isNConnective_iff_of_edge_eq (overVertexEdgeStruct_overcategoryVertex s) _).2 hs
  let m := overVertexEdgeStruct U (P.functor.app (op ⦋0⦌) v)
  have hm : IsNConnective ⊤ m := hC.isNConnective_functor P v hv
  -- As a morphism to the final object of the slice over `U` it has a section `σ`.
  obtain ⟨e, he⟩ := exists_edge_overcategoryVertex (f := m) (g := Edge.id U) (h := m) (by
    rw [HomotopyCategory.homMk_id, Category.comp_id])
  have he' : IsNConnective ⊤ e :=
    (isNConnective_iff_map_sliceProjection _ hC.exists_isInfinityColimit e _).2
      ((isNConnective_iff_of_areHomotopic he _).2 hm)
  obtain ⟨σ⟩ := hU _ e (he'.of_top_map n)
  obtain ⟨l, hl⟩ := exists_comp_homMk_eq_of_edge σ
  -- The section, followed by the projection of the pullback, is the lift.
  let r := (P.edge v).ofEq rfl (simplicialOvercategoryProjection_overcategoryVertex s)
  have hsq : homMk m ≫ homMk g = homMk r ≫ homMk s :=
    homMk_comp_eq_of_square (P.yonedaEquiv_symm_overVertexEdgeStruct_functor v)
      (P.objectSquare_zero v).symm (P.objectSquare_one v).symm (by
        rw [← P.yonedaEquiv_symm_overVertexEdgeStruct v, overVertexEdgeStruct_overcategoryVertex])
  exact ⟨l ≫ homMk r, by
    rw [Category.assoc, ← hsq, reassoc_of% hl, HomotopyCategory.homMk_id, Category.id_comp]⟩

/-- **Generators of finite homotopy dimension.** Suppose that `C` has the exactness properties
`ConnectivityAmbient` of an ∞-topos, and that `C` is generated under small colimits by objects `U`
such that each slice `C_{/U}` has finite homotopy dimension. Then every `∞`-connective morphism of
`C` is an equivalence. No common bound for the homotopy dimensions is needed. -/
theorem GeneratesUnderSmallColimits.isIso_homMk_of_hasFiniteHomotopyDimension {C : SSet.{u}}
    (hC : ConnectivityAmbient C) {A : Set (C _⦋0⦌)} (hA : GeneratesUnderSmallColimits.{w} A)
    (h : ∀ U ∈ A, HasFiniteHomotopyDimension
      (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u}) ⟶ C))
      (overcategoryVertex (Edge.id U)))
    {x y : C _⦋0⦌} {s : Edge x y} (hs : IsNConnective ⊤ s) : IsIso (homMk s) :=
  hA.isIso_homMk_of_isNConnective_top hC
    (fun U hU ↦ (h U hU).choose_spec.hasInfinityConnectiveLifts hC) hs

/-- HTT Corollary 7.2.1.12 for morphisms: if an ∞-topos is locally of homotopy dimension `≤ n`, then
its `∞`-connective morphisms are equivalences. -/
theorem IsLocallyOfHomotopyDimensionLE.isIso_homMk_of_isNConnective_top {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) {n : WithBot ℕ}
    (hn : IsLocallyOfHomotopyDimensionLE.{u} X n) {x y : X _⦋0⦌} {s : Edge x y}
    (hs : IsNConnective ⊤ s) : IsIso (homMk s) := by
  obtain ⟨ι, U, hU, h⟩ := hn
  refine hU.isIso_homMk_of_isNConnective_top hX.connectivityAmbient ?_ hs
  rintro _ ⟨i, rfl⟩
  exact (h i).hasInfinityConnectiveLifts hX.connectivityAmbient

/-- **HTT Corollary 7.2.1.12.** An ∞-topos which is locally of homotopy dimension `≤ n`, for some
integer `n`, is hypercomplete. The proof does not use Postnikov towers, unlike the one in the
book. -/
theorem IsLocallyOfHomotopyDimensionLE.hypercompletion_eq_top {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) {n : WithBot ℕ}
    (hn : IsLocallyOfHomotopyDimensionLE.{u} X n) : hypercompletion X = ⊤ :=
  have := hX.connectivityAmbient.quasicategory
  hypercompletion_eq_top_iff.2 fun _ hf ↦ hn.isIso_homMk_of_isNConnective_top hX hf

end HigherToposTheory
