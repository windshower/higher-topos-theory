module

public import HigherToposTheory.Chapter7.CoveringDimensionHomotopyDim

import Mathlib.AlgebraicTopology.SimplicialSet.Presentable

/-!
# Local extension of maps of finite simplicial sets

Let `G` be a presheaf of simplicial sets on a topological space `X` and let `U` be an open subset.
Suppose that for every `V ≤ U` and every `k` each map `∂Δ[k] ⟶ G(V)` extends to `Δ[k]` near every
point of `V`. This is the condition `HasLocalBoundaryFillers G U`. It says nothing about points of
the boundary of `U`, and it holds for every `U` if `IsLocallyConnective id G k` holds for every `k`.
We show that then for every monomorphism `A ⟶ B` with `B` finite each map `A ⟶ G(U)` extends to `B`
near every point of `U` (`HasLocalBoundaryFillers.exists_local_extension`).

The proof uses the stalk of `G` at the point. Finite simplicial sets are finitely presentable, so
the hypothesis says that the stalk has fillers for the boundaries of simplices, hence extensions
along all monomorphisms. An extension of the map `A ⟶ G_x` to `B` is defined over some neighborhood,
and over a smaller one it restricts to the given map on `A`.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite SSet TopologicalSpace
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

variable {X : Type u} [TopologicalSpace X] {G : (Opens X)ᵒᵖ ⥤ SSet.{u}}

/-- **Local boundary fillers below `U`.** For all open subsets `V ≤ U` and all `k`, each map
`∂Δ[k] ⟶ G(V)` extends to `Δ[k]` over a neighborhood of each point of `V`. -/
@[expose] def HasLocalBoundaryFillers (G : (Opens X)ᵒᵖ ⥤ SSet.{u}) (U : Opens X) : Prop :=
  ∀ V ≤ U, ∀ (k : ℕ) (g : (∂Δ[k] : SSet.{u}) ⟶ G.obj (op V)), ∀ x ∈ V,
    ∃ (W : Opens X) (hWV : W ≤ V), x ∈ W ∧
      ∃ h : (Δ[k] : SSet.{u}) ⟶ G.obj (op W),
        (SSet.boundary k).ι ≫ h = g ≫ G.map (homOfLE hWV).op

/-- The condition passes to smaller open subsets. -/
theorem HasLocalBoundaryFillers.mono {U V : Opens X} (hG : HasLocalBoundaryFillers G U)
    (h : V ≤ U) : HasLocalBoundaryFillers G V :=
  fun W hW ↦ hG W (hW.trans h)

/-- A presheaf is locally `n`-connective for all `n` exactly when it has local boundary fillers
below `X`. -/
theorem hasLocalBoundaryFillers_top_iff :
    HasLocalBoundaryFillers G ⊤ ↔ ∀ n, IsLocallyConnective id G n := by
  refine ⟨fun h n U k _ g ↦ ?_, fun h V _ k g x hx ↦ ?_⟩
  · choose W hW hxW e he using fun x : U ↦ h U le_top k g x x.2
    exact ⟨U, W, hW, fun x hx ↦ Set.mem_iUnion.2 ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩, fun x ↦ ⟨e x, he x⟩⟩
  · obtain ⟨ι, W, hW, hcov, e⟩ := h k V k le_rfl g
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov hx)
    exact ⟨W i, hW i, hi, e i⟩

/-- A presheaf which is locally `n`-connective for all `n` has local boundary fillers below every
open subset. -/
theorem hasLocalBoundaryFillers_of_isLocallyConnective (hG : ∀ n, IsLocallyConnective id G n)
    (U : Opens X) : HasLocalBoundaryFillers G U :=
  (hasLocalBoundaryFillers_top_iff.2 hG).mono le_top

/-- **Local extension along finite monomorphisms.** Let `G` be a presheaf of simplicial sets on `X`
with local boundary fillers below `U`. Let `i : A ⟶ B` be a monomorphism of simplicial sets with `B`
finite. Then every map `A ⟶ G(U)` extends to `B` over a neighborhood of each point of `U`. -/
theorem HasLocalBoundaryFillers.exists_local_extension {U : Opens X}
    (hG : HasLocalBoundaryFillers G U) {A B : SSet.{u}} [B.Finite] (i : A ⟶ B) [Mono i]
    (g : A ⟶ G.obj (op U)) {x : X} (hx : x ∈ U) :
    ∃ (W : Opens X) (hWU : W ≤ U), x ∈ W ∧
      ∃ h : B ⟶ G.obj (op W), i ≫ h = g ≫ G.map (homOfLE hWU).op := by
  have : A.Finite := finite_of_mono i
  let N := {V : Opens X // x ∈ V ∧ V ≤ U}
  let : Nonempty N := ⟨⟨U, hx, le_rfl⟩⟩
  have : IsCodirectedOrder N := ⟨fun V W ↦ ⟨⟨V.1 ⊓ W.1, ⟨V.2.1, W.2.1⟩, inf_le_left.trans V.2.2⟩,
    (inf_le_left : V.1 ⊓ W.1 ≤ V.1), (inf_le_right : V.1 ⊓ W.1 ≤ W.1)⟩⟩
  have : IsCofiltered N := inferInstance
  let D : Nᵒᵖ ⥤ SSet.{u} :=
    (Subtype.mono_coe (fun V : Opens X ↦ x ∈ V ∧ V ≤ U)).functor.op ⋙ G
  let c := colimit.cocone D
  have hc : IsColimit c := colimit.isColimit D
  have hI : modelCategoryQuillen.I.rlp (terminal.from c.pt) := by
    rintro _ _ _ ⟨k⟩
    refine ⟨fun {a b} sq ↦ ?_⟩
    obtain ⟨V, a', ha'⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc a
    obtain ⟨W, hWV, hxW, h, hh⟩ := hG V.unop.1 V.unop.2.2 k a' x V.unop.2.1
    let W' : Nᵒᵖ := op ⟨W, hxW, hWV.trans V.unop.2.2⟩
    let f : V ⟶ W' := (homOfLE hWV).op
    refine ⟨⟨h ≫ c.ι.app W', ?_, terminal.hom_ext _ _⟩⟩
    rw [reassoc_of% hh, ← ha', ← c.w f]
    rfl
  rw [← SSet.rlp_monomorphisms] at hI
  have sq : CommSq (g ≫ c.ι.app (op ⟨U, hx, le_rfl⟩)) i (terminal.from c.pt) (terminal.from B) :=
    ⟨terminal.hom_ext _ _⟩
  obtain ⟨l⟩ := ((hI i (monomorphisms.infer_property i)).sq_hasLift sq).exists_lift
  obtain ⟨V, b, hb⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc l.l
  obtain ⟨W, u, v, h⟩ := IsFinitelyPresentable.exists_eq_of_isColimit hc (i := op ⟨U, hx, le_rfl⟩)
    (j := V) g (i ≫ b) (by rw [Category.assoc, hb, l.fac_left])
  exact ⟨W.unop.1, leOfHom u.unop, W.unop.2.1, b ≫ D.map v, by rw [← Category.assoc, ← h]; rfl⟩

/-- **Local extension along finite monomorphisms.** Let `G` be a presheaf of simplicial sets on `X`
such that all maps from boundaries of simplices to sections of `G` extend locally to the simplex.
Let `i : A ⟶ B` be a monomorphism of simplicial sets with `B` finite. Then every map `A ⟶ G(U)`
extends to `B` over a neighborhood of each point of `U`. -/
theorem exists_local_extension (hG : ∀ n, IsLocallyConnective id G n) {A B : SSet.{u}} [B.Finite]
    (i : A ⟶ B) [Mono i] {U : Opens X} (g : A ⟶ G.obj (op U)) {x : X} (hx : x ∈ U) :
    ∃ (W : Opens X) (hWU : W ≤ U), x ∈ W ∧
      ∃ h : B ⟶ G.obj (op W), i ≫ h = g ≫ G.map (homOfLE hWU).op :=
  (hasLocalBoundaryFillers_of_isLocallyConnective hG U).exists_local_extension i g hx

end HigherToposTheory
