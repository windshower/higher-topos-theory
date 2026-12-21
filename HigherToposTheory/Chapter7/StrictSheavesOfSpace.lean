module

public import HigherToposTheory.Chapter7.CoherentSpaceSheaves
public import HigherToposTheory.Chapter7.SieveDescentLimits

import all HigherToposTheory.Chapter4.PushoutPasting
import all HigherToposTheory.Chapter7.CoherentSpaceSheaves
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms

/-!
# Strict simplicial sheaves on a space are sheaves of spaces

Let `F` be a presheaf of Kan complexes on the opens of a topological space `X`. There are two
sheaf conditions for `F`. The strict one, `IsSimplicialPresheafSheaf` for the open covers, says
that `F` is local at covering sieves in the projective model structure
([HTT §7.1.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=715)). The other one says that
the diagram of `F` in the infinity-category `spaces` is an object of `Shv(X)`
([HTT Definition 7.3.3.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=781)). We prove
that they agree.

## Universes

`IsSheaf` takes the space and the coefficients in one universe. For `F` with values in `SSet.{u}`
the coefficients `spaces.{u}` are a simplicial set in universe `u + 1`, so the space must lie in
`Type (u + 1)` as well. We therefore use a space `Y : Type (u + 1)` with a homeomorphism
`Y ≃ₜ X`, for example `ULift X`. The nerve of the opens of `Y` is the universe lift of the nerve
of the opens of `X` (`nerveOpLiftIso`), and the lift is the source of the diagram which `F`
defines in `spaces`.

## Main results

- `strictPresheafDiagram`: the diagram in `spaces` of a presheaf of Kan complexes on a poset,
  indexed by an isomorphic poset in the next universe. Its values and restriction maps are those
  of the presheaf (`strictPresheafDiagram_vertex`, `strictPresheafDiagram_edge`).
- `isLimitDiagram_posetCone_iff_sieveCone`: the two cones over a sieve, in the two universes and
  with their two indexings, are limit cones at the same time.
- `isSimplicialPresheafSheaf_iff_isSheaf`: the two sheaf conditions agree, for any
  homeomorphism `Y ≃ₜ X`.
- `isSimplicialPresheafSheaf_iff_mem_sheavesOfSpace`: the presheaf is a strict sheaf exactly
  when its diagram on `ULift X` is a vertex of `sheavesOfSpace (ULift X) spaces`.
-/

public section

open CategoryTheory Limits Opposite SSet TopologicalSpace MonoidalClosed
open LeanFormalizations.Quasicategories HigherToposTheory.RelativeNerve
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

section LiftedNerve

/-- Two maps into the lift of the nerve of a thin category, for example of a preorder, are equal if
they agree on vertices. -/
theorem uliftNerve_hom_ext {A : Type u} [SmallCategory A] [Quiver.IsThin A] {K : SSet.{u + 1}}
    {f g : K ⟶ (SSet.uliftFunctor.{u + 1, u}).obj (nerve A)}
    (h : ∀ x : K _⦋0⦌, f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) x) : f = g := by
  ext ⟨n⟩ x
  apply ULift.ext
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) fun _ _ _ ↦ Subsingleton.elim _ _
  let v : ⦋0⦌ ⟶ n := SimplexCategory.const ⦋0⦌ n i
  have hv := (f.naturality_apply v.op x).symm.trans ((h _).trans (g.naturality_apply v.op x))
  exact congrArg (fun z : ULift.{u + 1} (ComposableArrows A 0) ↦ z.down.obj 0) hv

/-- Two cones in the lift of the nerve of a thin category are equal if their apexes and their
diagrams are equal. -/
theorem uliftNerve_leftCone_hom_ext {A : Type u} [SmallCategory A] [Quiver.IsThin A]
    {K : SSet.{u + 1}} {f g : simplicialLeftCone K ⟶ (SSet.uliftFunctor.{u + 1, u}).obj (nerve A)}
    (h₀ : simplicialLeftConePoint.app K ≫ f = simplicialLeftConePoint.app K ≫ g)
    (h₁ : simplicialLeftConeDiagram.app K ≫ f = simplicialLeftConeDiagram.app K ≫ g) : f = g := by
  apply uliftNerve_hom_ext
  intro z
  rcases simplicialJoin_vertex_mem_range (Δ[0] : SSet.{u + 1}) K z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₀ (op ⦋0⦌)) x
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) y

variable {P : Type (u + 1)} [PartialOrder P] {B : Type u} [PartialOrder B]

/-- An order isomorphism from a poset `P` in the next universe to `B` identifies the nerve of
`Pᵒᵖ` with the universe lift of the nerve of `Bᵒᵖ`. -/
@[expose] def nerveOpLiftIso (φ : P ≃o B) :
    nerve Pᵒᵖ ≅ (SSet.uliftFunctor.{u + 1, u}).obj (nerve Bᵒᵖ) where
  hom :=
    { app _ := ↾fun c ↦ ULift.up (c ⋙ φ.monotone.functor.op)
      naturality _ _ _ := rfl }
  inv :=
    { app _ := ↾fun c ↦ c.down ⋙ φ.symm.monotone.functor.op
      naturality _ _ _ := rfl }
  hom_inv_id := by
    refine NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun c ↦ ?_)
    exact CategoryTheory.Functor.ext (F := c ⋙ φ.monotone.functor.op ⋙ φ.symm.monotone.functor.op)
      (G := c) (fun i ↦ congrArg op (φ.symm_apply_apply (Opposite.unop (c.obj i))))
      fun _ _ _ ↦ Subsingleton.elim _ _
  inv_hom_id := by
    refine NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun c ↦ ?_)
    exact congrArg ULift.up (CategoryTheory.Functor.ext
      (F := c.down ⋙ φ.symm.monotone.functor.op ⋙ φ.monotone.functor.op) (G := c.down)
      (fun i ↦ congrArg op (φ.apply_symm_apply (Opposite.unop (c.down.obj i))))
      fun _ _ _ ↦ Subsingleton.elim _ _)

/-- The diagram in `spaces` of a presheaf of Kan complexes on `B`, indexed by an isomorphic poset
in the next universe. -/
@[expose] def strictPresheafDiagram (φ : P ≃o B) (F : Bᵒᵖ ⥤ SSet.{u})
    (hF : ∀ V, (F.obj V).KanComplex) : nerve Pᵒᵖ ⟶ spaces.{u} :=
  (nerveOpLiftIso φ).hom ≫ strictKanDiagramNerve F hF

/-- The value of the diagram at `U` is the Kan complex `F(φ U)`. -/
theorem strictPresheafDiagram_vertex (φ : P ≃o B) (F : Bᵒᵖ ⥤ SSet.{u})
    (hF : ∀ V, (F.obj V).KanComplex) (U : P) :
    (strictPresheafDiagram φ F hF).app (op ⦋0⦌) (posetOpVertex U) =
      spaces.ofKan ((strictKanDiagram F hF).obj (op (φ U))) := by
  refine Eq.trans ?_ (strictKanDiagramNerve_vertex F hF (op (φ U)))
  exact congrArg (fun z ↦ (strictKanDiagramNerve F hF).app (op ⦋0⦌) (ULift.up z))
    (ComposableArrows.ext₀ rfl)

/-- The edge of the diagram at `V ≤ U` is the edge of the restriction map `F(φ U) ⟶ F(φ V)`. -/
theorem strictPresheafDiagram_edge (φ : P ≃o B) (F : Bᵒᵖ ⥤ SSet.{u})
    (hF : ∀ V, (F.obj V).KanComplex) {U V : P} (h : V ≤ U) :
    (strictPresheafDiagram φ F hF).app (op ⦋1⦌) (ComposableArrows.mk₁ (homOfLE h).op) =
      (strictKanDiagramNerve F hF).app (op ⦋1⦌)
        (ULift.up (ComposableArrows.mk₁ (homOfLE (φ.monotone h)).op)) :=
  congrArg (fun z ↦ (strictKanDiagramNerve F hF).app (op ⦋1⦌) (ULift.up z))
    (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _))

/-- For a set `S` below `U` the index `{V | V ≤ U ∧ V ∈ S}` of `posetCone` is identified by `φ`
with the image of `S`. -/
private def subBelowOrderIso (φ : P ≃o B) {U : P} {S : Set P} (hU : ∀ V ∈ S, V ≤ U) :
    posetSubBelow (· ∈ S) U ≃o (φ.symm ⁻¹' S : Set B) where
  toFun V := ⟨φ V.1, show φ.symm (φ V.1) ∈ S from (φ.symm_apply_apply V.1).symm ▸ V.2.2⟩
  invFun V := ⟨φ.symm V.1, hU _ V.2, V.2⟩
  left_inv V := Subtype.ext (φ.symm_apply_apply V.1)
  right_inv V := Subtype.ext (φ.apply_symm_apply V.1)
  map_rel_iff' {_ _} := φ.le_iff_le

/-- The elements of a transported set lie below the transported bound. -/
theorem le_of_mem_symm_preimage (φ : P ≃o B) {U : P} {S : Set P}
    (hU : ∀ V ∈ S, V ≤ U) : ∀ V ∈ φ.symm ⁻¹' S, V ≤ φ U :=
  fun _ hV ↦ φ.symm_apply_le.1 (hU _ hV)

private theorem posetCone_comp_nerveOpLiftIso (φ : P ≃o B) {U : P} {S : Set P}
    (hU : ∀ V ∈ S, V ≤ U) :
    simplicialLeftConeFunctor.map (nerveOpLiftIso (subBelowOrderIso φ hU)).hom ≫
        sieveIndexCone (le_of_mem_symm_preimage φ hU) =
      posetCone (· ∈ S) U ≫ (nerveOpLiftIso φ).hom := by
  apply uliftNerve_leftCone_hom_ext
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (simplicialLeftConePoint.naturality _).symm).trans ?_)
    refine (Category.assoc _ _ _).trans ((Category.id_comp _).trans
      ((simplicialLeftConePoint_sieveIndexCone _).trans ?_))
    refine Eq.trans ?_ ((congrArg (· ≫ (nerveOpLiftIso φ).hom)
      (posetCone_inl (· ∈ S) U)).symm.trans (Category.assoc _ _ _))
    apply uliftNerve_hom_ext
    intro x
    exact congrArg ULift.up (ComposableArrows.ext₀ rfl)
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (simplicialLeftConeDiagram.naturality _).symm).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (simplicialLeftConeDiagram_sieveIndexCone _)).trans ?_)
    refine Eq.trans ?_ ((congrArg (· ≫ (nerveOpLiftIso φ).hom)
      (posetCone_inr (· ∈ S) U)).symm.trans (Category.assoc _ _ _))
    apply uliftNerve_hom_ext
    intro x
    exact congrArg ULift.up (ComposableArrows.ext₀ rfl)

/-- The cone of the diagram of `F` over the elements of `S`, indexed by `{V | V ≤ U ∧ V ∈ S}` in
the next universe, is a limit cone exactly when the cone of `F(φ U)` over the values of `F` on the
transported set is one. -/
theorem isLimitDiagram_posetCone_iff_sieveCone (φ : P ≃o B) (F : Bᵒᵖ ⥤ SSet.{u})
    (hF : ∀ V, (F.obj V).KanComplex) {U : P} {S : Set P} (hU : ∀ V ∈ S, V ≤ U) :
    IsLimitDiagram (posetCone (· ∈ S) U ≫ strictPresheafDiagram φ F hF) ↔
      IsLimitDiagram (sieveCone F hF (le_of_mem_symm_preimage φ hU)) := by
  have h : simplicialLeftConeFunctor.map (nerveOpLiftIso (subBelowOrderIso φ hU)).hom ≫
      sieveCone F hF (le_of_mem_symm_preimage φ hU) =
        posetCone (· ∈ S) U ≫ strictPresheafDiagram φ F hF := by
    rw [← sieveIndexCone_comp, ← Category.assoc, posetCone_comp_nerveOpLiftIso]
    exact Category.assoc _ _ _
  rw [← h]
  exact (isLimitDiagram_iff_of_iso (nerveOpLiftIso (subBelowOrderIso φ hU)) _).symm

/-- The strict sheaf condition for a coverage on `B` in terms of the diagram in `spaces` indexed
by `P`. Every sieve on `B` is the image of one on `P`. -/
theorem isSimplicialPresheafSheaf_iff_isLimitDiagram_posetCone (φ : P ≃o B)
    (covers : B → Set B → Prop) (F : Bᵒᵖ ⥤ SSet.{u}) (hF : ∀ V, (F.obj V).KanComplex) :
    IsSimplicialPresheafSheaf covers F ↔
      ∀ (U : P) (S : Set P), IsLowerSet S → (∀ V ∈ S, V ≤ U) → covers (φ U) (φ.symm ⁻¹' S) →
        IsLimitDiagram (posetCone (· ∈ S) U ≫ strictPresheafDiagram φ F hF) := by
  rw [isSimplicialPresheafSheaf_iff_isLimitDiagram covers F hF]
  constructor
  · intro h U S hS hU hc
    exact (isLimitDiagram_posetCone_iff_sieveCone φ F hF hU).2
      (h _ _ (hS.preimage φ.symm.monotone) _ hc)
  · intro h U S hS hU hc
    obtain ⟨U, rfl⟩ := φ.surjective U
    obtain ⟨S, rfl⟩ : ∃ T : Set P, φ.symm ⁻¹' T = S :=
      ⟨φ ⁻¹' S, by ext V; exact iff_of_eq (congrArg (· ∈ S) (φ.apply_symm_apply V))⟩
    have hU' : ∀ V ∈ S, V ≤ U := fun V hV ↦ φ.le_iff_le.1
      (hU (φ V) (show φ.symm (φ V) ∈ S from (φ.symm_apply_apply V).symm ▸ hV))
    have hS' : IsLowerSet S := fun V W hWV hV ↦ by
      have hW : φ W ∈ φ.symm ⁻¹' S := hS (φ.monotone hWV)
        (show φ.symm (φ V) ∈ S from (φ.symm_apply_apply V).symm ▸ hV)
      exact φ.symm_apply_apply W ▸ hW
    exact (isLimitDiagram_posetCone_iff_sieveCone φ F hF hU').1 (h U S hS' hU' hc)

end LiftedNerve

section Space

variable {X : Type u} [TopologicalSpace X] {Y : Type (u + 1)} [TopologicalSpace Y]

private theorem subset_iUnion_opensCongr_iff (e : Y ≃ₜ X) (U : Opens Y) (S : Set (Opens Y)) :
    ((e.opensCongr U : Opens X) : Set X) ⊆ ⋃ V ∈ e.opensCongr.symm ⁻¹' S, (V : Set X) ↔
      (U : Set Y) ⊆ ⋃ V ∈ S, (V : Set Y) := by
  constructor
  · intro h y hy
    obtain ⟨V, hV, hyV⟩ := Set.mem_iUnion₂.1
      (h (show e.symm (e y) ∈ U from (e.symm_apply_apply y).symm ▸ hy))
    exact Set.mem_iUnion₂.2 ⟨_, hV, hyV⟩
  · intro h x hx
    obtain ⟨V, hV, hxV⟩ := Set.mem_iUnion₂.1 (h (show e.symm x ∈ U from hx))
    exact Set.mem_iUnion₂.2 ⟨e.opensCongr V,
      show e.opensCongr.symm (e.opensCongr V) ∈ S from
        (e.opensCongr.symm_apply_apply V).symm ▸ hV, hxV⟩

/-- **Strict simplicial sheaves are sheaves of spaces.** Let `F` be a presheaf of Kan complexes
on `X`, and let `Y` be a space in the next universe homeomorphic to `X`. Then `F` is local at the
sieves which cover an open subset exactly when its diagram `N(Opens(Y)ᵒᵖ) ⟶ spaces` satisfies the
sheaf condition of HTT Definition 7.3.3.1. -/
theorem isSimplicialPresheafSheaf_iff_isSheaf (e : Y ≃ₜ X) (F : (Opens X)ᵒᵖ ⥤ SSet.{u})
    (hF : ∀ V, (F.obj V).KanComplex) :
    IsSimplicialPresheafSheaf
      (fun (U : Opens X) (S : Set (Opens X)) ↦ (U : Set X) ⊆ ⋃ V ∈ S, (V : Set X)) F ↔
      IsSheaf (strictPresheafDiagram e.opensCongr F hF) := by
  rw [isSimplicialPresheafSheaf_iff_isLimitDiagram_posetCone e.opensCongr _ F hF]
  exact ⟨fun h U S hS ↦ h U S hS.1 hS.2.1 ((subset_iUnion_opensCongr_iff e U S).2 hS.2.2),
    fun h U S hS hU hc ↦ h U S ⟨hS, hU, (subset_iUnion_opensCongr_iff e U S).1 hc⟩⟩

/-- The diagram in `spaces` of a presheaf of Kan complexes on `X`, on the opens of the universe
lift of `X`. -/
abbrev strictPresheafDiagramOfSpace (F : (Opens X)ᵒᵖ ⥤ SSet.{u})
    (hF : ∀ V, (F.obj V).KanComplex) : nerve (Opens (ULift.{u + 1} X))ᵒᵖ ⟶ spaces.{u} :=
  strictPresheafDiagram (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr F hF

/-- A presheaf of Kan complexes on `X` is a sheaf for the open covers exactly when its diagram is
an object of the infinity-category `Shv(X)` of sheaves of spaces, formed on the universe lift
of `X`. -/
theorem isSimplicialPresheafSheaf_iff_mem_sheavesOfSpace (F : (Opens X)ᵒᵖ ⥤ SSet.{u})
    (hF : ∀ V, (F.obj V).KanComplex) :
    IsSimplicialPresheafSheaf
      (fun (U : Opens X) (S : Set (Opens X)) ↦ (U : Set X) ⊆ ⋃ V ∈ S, (V : Set X)) F ↔
      functionSpaceVertexEquiv (nerve (Opens (ULift.{u + 1} X))ᵒᵖ) spaces.{u}
          (strictPresheafDiagramOfSpace F hF) ∈
        (sheavesOfSpace (ULift.{u + 1} X) spaces.{u}).obj (op ⦋0⦌) :=
  (isSimplicialPresheafSheaf_iff_isSheaf _ F hF).trans (mem_sheavesOfSpace_vertex _).symm

end Space

end

end HigherToposTheory
