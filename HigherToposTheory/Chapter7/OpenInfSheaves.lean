module

public import HigherToposTheory.Chapter7.SkyscraperSheaves
public import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms

import HigherToposTheory.Chapter7.PosetConeCofinality

/-!
# Sheaves pulled back along intersection with an open subset

Let `V` be an open subset of a topological space `X`. Sending an open subset `U` to `U ∩ V` is a
monotone map of `Opens X`, and precomposing a sheaf `F` with it gives the sheaf `U ↦ F(U ∩ V)`,
the direct image of the restriction of `F` to `V`. We construct it on `Shv(X; C)`
([HTT Definition 7.3.3.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=781)) as a map of
simplicial sets, without introducing the subspace `V`.

## Main results

- `isLimitDiagram_posetCone_of_monotone_of_isLimitDiagram`: the cone of a diagram pulled back along
  a monotone map over a set `Q` is a limit diagram if the image cone over a set `Q'` is one and the
  two sets correspond cofinally.
- `isSheaf_comp_infOrderHom`: the sheaf condition for `U ↦ F(U ∩ V)`.
- `infSheaves`: the map `Shv(X; C) ⟶ Shv(X; C)`, and `sheafValue_infSheaves`.
-/

public section

open CategoryTheory Opposite SSet TopologicalSpace MonoidalClosed
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory

noncomputable section

section Cones

variable {P P' : Type v} [PartialOrder P] [PartialOrder P']

/-- **Cones pulled back along a monotone map, general target.** Let `f : P ⟶ P'` be monotone,
`F` a diagram on `P'ᵒᵖ`, `u` an element of `P` and `Q`, `Q'` sets of elements. Suppose the cone of
`F` over the elements `b ≤ f u` with `Q' b` is a limit diagram, that `f` maps `Q` into `Q'`, and
that for every such `b` the set of `a ≤ u` with `Q a` and `b ≤ f a` is nonempty and directed
downwards. Then the cone of `F ∘ f` over the elements `a ≤ u` with `Q a` is a limit diagram. -/
theorem isLimitDiagram_posetCone_of_monotone_of_isLimitDiagram (f : P →o P') {C : SSet.{v}}
    [C.Quasicategory] (F : nerve P'ᵒᵖ ⟶ C) {Q : P → Prop} {Q' : P' → Prop} {u : P}
    (hQ' : IsLimitDiagram (posetCone Q' (f u) ≫ F))
    (hmap : ∀ a ≤ u, Q a → Q' (f a))
    (hne : ∀ b ≤ f u, Q' b → ∃ a ≤ u, Q a ∧ b ≤ f a)
    (hdir : ∀ b ≤ f u, Q' b → ∀ a₁ ≤ u, ∀ a₂ ≤ u, Q a₁ → Q a₂ → b ≤ f a₁ → b ≤ f a₂ →
      ∃ a, a ≤ a₁ ∧ a ≤ a₂ ∧ Q a ∧ b ≤ f a) :
    IsLimitDiagram (posetCone Q u ≫ nerveMap f.monotone.functor.op ≫ F) := by
  refine (isLimitDiagram_posetCone_comp_iff f F hmap fun b hb hb' ↦
    ⟨?_, .inr fun a₁ h₁ a₂ h₂ ↦ ?_⟩).2 hQ'
  · obtain ⟨a, ha, h⟩ := hne b hb hb'
    exact ⟨a, ha, h⟩
  · obtain ⟨a, ha₁, ha₂, h⟩ := hdir b hb hb' a₁ h₁.1 a₂ h₂.1 h₁.2.1 h₂.2.1 h₁.2.2 h₂.2.2
    exact ⟨a, ⟨ha₁.trans h₁.1, h⟩, ha₁, ha₂⟩

end Cones

variable {X : Type v} [TopologicalSpace X]

/-- Intersection with an open subset, as a monotone map of open subsets. -/
@[expose] def infOrderHom (V : Opens X) : Opens X →o Opens X where
  toFun U := U ⊓ V
  monotone' _ _ h := inf_le_inf_right V h

/-- If `F` is a sheaf, so is `U ↦ F(U ∩ V)`. -/
theorem isSheaf_comp_infOrderHom {C : SSet.{v}} [C.Quasicategory] {F : nerve (Opens X)ᵒᵖ ⟶ C}
    (hF : IsSheaf F) (V : Opens X) :
    IsSheaf (nerveMap (infOrderHom V).monotone.functor.op ≫ F) := by
  intro U S hS
  let S' : Set (Opens X) := {b | b ∈ S ∧ b ≤ V}
  have hS' : IsCoveringSieve (U ⊓ V) S' := by
    refine ⟨fun a b hab hb ↦ ⟨hS.1 hab hb.1, hab.trans hb.2⟩,
      fun b hb ↦ le_inf (hS.2.1 b hb.1) hb.2, fun x hx ↦ ?_⟩
    obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.1 (hS.2.2 hx.1)
    exact Set.mem_iUnion₂.2 ⟨a ⊓ V, ⟨hS.1 inf_le_left ha, inf_le_right⟩, hxa, hx.2⟩
  refine isLimitDiagram_posetCone_of_monotone_of_isLimitDiagram (infOrderHom V) F
    (Q' := (· ∈ S')) (hF (U ⊓ V) S' hS') (fun a _ ha ↦ ⟨hS.1 inf_le_left ha, inf_le_right⟩)
    (fun b hb hb' ↦ ⟨b, hS.2.1 b hb'.1, hb'.1, le_inf le_rfl hb'.2⟩)
    (fun b _ hb' a₁ _ a₂ _ h₁ h₂ hb₁ hb₂ ↦ ⟨a₁ ⊓ a₂, inf_le_left, inf_le_right,
      hS.1 inf_le_left h₁, le_inf (le_inf (hb₁.trans inf_le_left) (hb₂.trans inf_le_left))
        hb'.2⟩)

/-- Precomposition with intersection by `V`, on diagrams of shape `N(Opens(X)ᵒᵖ)`. -/
abbrev infPre (V : Opens X) (C : SSet.{v}) :
    (ihom (nerve (Opens X)ᵒᵖ)).obj C ⟶ (ihom (nerve (Opens X)ᵒᵖ)).obj C :=
  (pre (nerveMap (infOrderHom V).monotone.functor.op)).app C

private theorem infPre_mem (V : Opens X) {C : SSet.{v}} [C.Quasicategory]
    (y : (sheavesOfSpace X C : SSet.{v}) _⦋0⦌) :
    (infPre V C).app (op ⦋0⦌) y.1 ∈ (sheavesOfSpace X C).obj (op ⦋0⦌) := by
  rw [show y.1 = functionSpaceVertexEquiv _ _ (sheafDiagram y) from
    (Equiv.apply_symm_apply _ _).symm, functionSpaceVertexEquiv_pre, mem_sheavesOfSpace_vertex]
  exact isSheaf_comp_infOrderHom (isSheaf_sheafDiagram y) V

/-- The sheaf `U ↦ F(U ∩ V)`, as a map from `Shv(X; C)` to itself. -/
@[expose] def infSheaves (V : Opens X) (C : SSet.{v}) [C.Quasicategory] :
    (sheavesOfSpace X C : SSet.{v}) ⟶ (sheavesOfSpace X C : SSet.{v}) :=
  Subcomplex.lift ((sheavesOfSpace X C).ι ≫ infPre V C) (by
    rintro ⟨n⟩ _ ⟨x, rfl⟩
    rw [mem_fullSubcategory_obj]
    intro w
    have hnat := ConcreteCategory.congr_hom
      (((sheavesOfSpace X C).ι ≫ infPre V C).naturality w.op) x
    have h := infPre_mem V ((sheavesOfSpace X C : SSet.{v}).map w.op x)
    rw [mem_fullSubcategory_obj_zero] at h
    convert h using 2
    exact hnat.symm)

/-- The map `infSheaves V C` is precomposition with `U ↦ U ⊓ V` on underlying presheaves. -/
@[reassoc]
theorem infSheaves_ι (V : Opens X) (C : SSet.{v}) [C.Quasicategory] :
    infSheaves V C ≫ (sheavesOfSpace X C).ι = (sheavesOfSpace X C).ι ≫ infPre V C := rfl

/-- The diagram of the sheaf `U ↦ F(U ∩ V)`. -/
theorem sheafDiagram_infSheaves (V : Opens X) {C : SSet.{v}} [C.Quasicategory]
    (F : (sheavesOfSpace X C : SSet.{v}) _⦋0⦌) :
    sheafDiagram ((infSheaves V C).app (op ⦋0⦌) F) =
      nerveMap (infOrderHom V).monotone.functor.op ≫ sheafDiagram F := by
  apply (functionSpaceVertexEquiv _ C).injective
  rw [← functionSpaceVertexEquiv_pre]
  change (functionSpaceVertexEquiv _ C) ((functionSpaceVertexEquiv _ C).symm
    ((infPre V C).app _ F.1)) = _
  rw [Equiv.apply_symm_apply]
  exact congrArg _ (Equiv.apply_symm_apply _ _).symm

/-- The values of the sheaf `U ↦ F(U ∩ V)`. -/
theorem sheafValue_infSheaves (V : Opens X) {C : SSet.{v}} [C.Quasicategory]
    (F : (sheavesOfSpace X C : SSet.{v}) _⦋0⦌) (U : Opens X) :
    sheafValue ((infSheaves V C).app (op ⦋0⦌) F) U = sheafValue F (U ⊓ V) := by
  unfold sheafValue
  rw [sheafDiagram_infSheaves]
  rfl

end

end HigherToposTheory
