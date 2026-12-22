module

public import HigherToposTheory.Chapter7.BasisSheaves
public import HigherToposTheory.Chapter7.ExtensionSpaces
public import HigherToposTheory.Chapter7.ParacompactOpenBasis
public import HigherToposTheory.Chapter7.RelativeSingularSectionsSheaf
public import HigherToposTheory.Chapter7.SkyscraperSheaves

import HigherToposTheory.Chapter1.RealizationHausdorff
import HigherToposTheory.Chapter4.SpacesLimitExistence
import HigherToposTheory.Chapter7.PosetConeCofinality
import all HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections
import all HigherToposTheory.Chapter7.RelativeSingularSectionsSheaf

/-!
# The sheaf of spaces of sections of a map over a paracompact space

Let `p : Y ⟶ X` be a map of topological spaces over a paracompact Hausdorff space `X`. The relative
singular complexes `Sing_X(V, Y)` of sections of `p` over the open Fσ subsets `V` of `X` satisfy
descent on this basis
([HTT Proposition 7.1.3.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=715),
`isSimplicialPresheafSheaf_relativeSingular`). Open subsets of a paracompact space need not be
paracompact, so descent is not known on all open subsets. Descent on a basis suffices to obtain an
object of `Shv(X)` (`exists_isSheaf_basisInclusion_comp_eq`), and we record what its sections are.

## Main results

- `sheafOfBasis hB G hG`: for a basis `B` of a space in `Type (u + 1)` with `Small.{u} B`, and a
  diagram `G : N(Bᵒᵖ) ⟶ spaces` with descent on `B`, an object of `Shv(X)` restricting to `G`
  (`basisInclusion_comp_sheafDiagram_sheafOfBasis`). Its values and restriction maps on `B` are
  those of `G` (`sheafValue_sheafOfBasis`, `sheafRestriction_sheafOfBasis_edge`). For `ULift X₀`
  the smallness holds for every `B` (`small_opens_ulift`).
- `relativeSingularHomEquiv`: for a finite simplicial set `K`, the maps `K ⟶ Sing_X(U, Y)` are the
  maps `U × |K| ⟶ Y` over `U`, compatibly with restriction
  (`relativeSingularHomEquiv_comp_restrict`).
  `relativeSingularVertexEquiv` describes the vertices as the continuous sections over `U`.
- `relativeSingularSheaf p`: the object of `Shv(X)` (formed on `ULift X`) given by the relative
  singular sections of `p` on the basis `liftedParacompactOpens X` of open Fσ subsets.
- `sheafSections_relativeSingularSheaf`: on a member `V` of the basis, the Kan complex of sections
  is the relative singular complex over `V` itself, and
  `sheafSectionsRestriction_relativeSingularSheaf` identifies the restriction maps.
- `relativeSingularSheafHomEquiv`: maps from a finite simplicial set `K`, such as `∂Δ[k]` or `Δ[k]`,
  to the sections over `V` are the maps `V × |K| ⟶ Y` over `V`, and the restriction maps of the
  sheaf restrict them (`relativeSingularSheafHomEquiv_comp_restriction`).
  `relativeSingularSheafSimplexEquiv` describes the `n`-simplices as the maps `V × |Δⁿ| ⟶ Y`.
- `nonempty_sheafSections_top_iff`: the whole space is a member of the basis, and
  `relativeSingularSheaf p` has a global section exactly when `p` has a continuous section.

The main example of `p` is the space `extensionOver A f₀` of extensions of a map `f₀ : A ⟶ Z`
defined on a subset `A ⊆ X`, see `HigherToposTheory.Chapter7.ExtensionSpaces`.
-/

public section

open CategoryTheory Convexity Limits Opposite SSet TopologicalSpace
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Sheaves of spaces from a basis -/

section Spaces

variable {X : Type (u + 1)} [TopologicalSpace X]

/-- **Sheaves of spaces from descent on a basis.** Let `B` be a `u`-small basis of a space `X`
in `Type (u + 1)`, and let `G : N(Bᵒᵖ) ⟶ spaces` satisfy descent on `B`. Then `G` is the
restriction of an object of `Shv(X)`. -/
theorem exists_sheaf_basisInclusion_comp_eq {B : Set (Opens X)} [Small.{u} B]
    (hB : Opens.IsBasis B) (G : nerve Bᵒᵖ ⟶ spaces.{u}) (hG : IsBasisSheaf B G) :
    ∃ F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌,
      basisInclusion B ≫ sheafDiagram F = G := by
  obtain ⟨F, hF, hFG, -⟩ := exists_isSheaf_basisInclusion_comp_eq hB G hG fun U d ↦ by
    have : Small.{u} (posetSubBelow (· ∈ B) U) :=
      small_of_injective (f := fun w ↦ (⟨w.1, w.2.2⟩ : B))
        fun a b h ↦ Subtype.ext (congrArg (fun w : B ↦ w.1) h)
    let := small_nerve_op (P := posetSubBelow (· ∈ B) U)
    obtain ⟨q, hq, -, hl⟩ := exists_limitDiagram_spaces d
    exact ⟨q, hq, hl⟩
  exact ⟨sheafOfDiagram F hF, by rw [sheafDiagram_sheafOfDiagram]; exact hFG⟩

/-- The open subsets of the universe lift of a space in `Type u` form a `u`-small type, so every
family of them satisfies the smallness assumption of `sheafOfBasis`. -/
instance small_opens_ulift (X₀ : Type u) [TopologicalSpace X₀] :
    Small.{u} (Opens (ULift.{u + 1} X₀)) :=
  small_map (Homeomorph.ulift.{u + 1, u} (X := X₀)).opensCongr.toEquiv

variable {B : Set (Opens X)} [Small.{u} B]

/-- A chosen object of `Shv(X)` restricting to a diagram `G` with descent on a basis `B`. -/
def sheafOfBasis (hB : Opens.IsBasis B) (G : nerve Bᵒᵖ ⟶ spaces.{u}) (hG : IsBasisSheaf B G) :
    (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
  (exists_sheaf_basisInclusion_comp_eq hB G hG).choose

variable (hB : Opens.IsBasis B) (G : nerve Bᵒᵖ ⟶ spaces.{u}) (hG : IsBasisSheaf B G)

theorem basisInclusion_comp_sheafDiagram_sheafOfBasis :
    basisInclusion B ≫ sheafDiagram (sheafOfBasis hB G hG) = G :=
  (exists_sheaf_basisInclusion_comp_eq hB G hG).choose_spec

/-- On a member of the basis, the value of `sheafOfBasis` is the value of `G`. -/
theorem sheafValue_sheafOfBasis {V : Opens X} (hV : V ∈ B) :
    sheafValue (sheafOfBasis hB G hG) V = G.app (op ⦋0⦌) (posetOpVertex (⟨V, hV⟩ : B)) := by
  refine Eq.trans ?_ (congrArg (fun g : nerve Bᵒᵖ ⟶ spaces.{u} ↦
    g.app (op ⦋0⦌) (posetOpVertex (⟨V, hV⟩ : B)))
      (basisInclusion_comp_sheafDiagram_sheafOfBasis hB G hG))
  exact congrArg ((sheafDiagram (sheafOfBasis hB G hG)).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

/-- Between members of the basis, the restriction of `sheafOfBasis` is the edge of `G`. -/
theorem sheafRestriction_sheafOfBasis_edge {V W : Opens X} (hV : V ∈ B) (hW : W ∈ B)
    (h : W ≤ V) :
    (sheafRestriction (sheafOfBasis hB G hG) h).edge =
      G.app (op ⦋1⦌) (ComposableArrows.mk₁
        (homOfLE (show (⟨W, hW⟩ : B) ≤ ⟨V, hV⟩ from h)).op) := by
  change (sheafDiagram (sheafOfBasis hB G hG)).app (op ⦋1⦌) _ = _
  refine Eq.trans ?_ (congrArg (fun g : nerve Bᵒᵖ ⟶ spaces.{u} ↦ g.app (op ⦋1⦌) _)
      (basisInclusion_comp_sheafDiagram_sheafOfBasis hB G hG))
  exact congrArg ((sheafDiagram (sheafOfBasis hB G hG)).app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl rfl)

end Spaces

section RelativeSingularMaps

variable {X : TopCat.{u}} (p : Over X)

/-- The vertices of a relative singular complex are the continuous sections. -/
def relativeSingularVertexEquiv (U : Opens X) :
    (relativeSingularSet p U) _⦋0⦌ ≃ { s : C(U, p.left) // ∀ x, p.hom (s x) = (x : X) } where
  toFun f := ⟨f.1.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ default)),
    fun x ↦ f.2 (x, default)⟩
  invFun s := ⟨s.1.comp ContinuousMap.fst, fun z ↦ s.2 z.1⟩
  left_inv f := by
    apply Subtype.ext
    ext z
    change f.1 (z.1, default) = f.1 z
    rw [Subsingleton.elim (default : StdSimplex ℝ (Fin 1)) z.2]
  right_inv s := rfl

/-- **Maps from a finite simplicial set.** Maps `K ⟶ Sing_X(U, Y)` from a finite simplicial set
are the maps `U × |K| ⟶ Y` over `U`. For `K = ∂Δ[k]` these are the maps of the product of `U` with
the boundary of the topological simplex. -/
def relativeSingularHomEquiv (K : SSet.{u}) [K.Finite] (U : Opens X) :
    (K ⟶ relativeSingularSet p U) ≃
      { g : C(U × |K|, p.left) // ∀ z, p.hom (g z) = (z.1 : X) } where
  toFun α :=
    let : T2Space |K| := t2Space_realization K
    ⟨⟨evaluateRealization α, continuous_evaluateRealization α⟩, fun z ↦ by
      obtain ⟨s, w, hz⟩ := exists_nonDegenerate_realizationPoint z.2
      change p.hom (evaluateRealization α (z.1, z.2)) = _
      rw [← hz, evaluateRealization_point]
      exact (α.app _ s.simplex).2 (z.1, w)⟩
  invFun g :=
    { app n := ↾fun b ↦ ⟨g.1.comp ((ContinuousMap.id _).prodMap
        ⟨realizationPoint (d := n.unop.len) b, continuous_realizationPoint b⟩), fun z ↦ g.2 _⟩
      naturality m n f := by
        apply ConcreteCategory.hom_ext
        intro b
        apply Subtype.ext
        ext z
        change g.1 (z.1, realizationPoint (K.map f b) z.2) =
          g.1 (z.1, realizationPoint (d := m.unop.len) b (z.2.map f.unop))
        rw [show f = f.unop.op from rfl, realizationPoint_map]
        rfl }
  left_inv α := by
    ext n b
    apply Subtype.ext
    ext z
    exact evaluateRealization_point α z.1 (d := n.unop.len) b z.2
  right_inv g := by
    apply Subtype.ext
    ext ⟨x, t⟩
    obtain ⟨s, w, rfl⟩ := exists_nonDegenerate_realizationPoint t
    exact evaluateRealization_point _ x s.simplex w

/-- Under `relativeSingularHomEquiv`, restriction to a smaller open subset restricts the map
`U × |K| ⟶ Y` along the inclusion. -/
theorem relativeSingularHomEquiv_comp_restrict (K : SSet.{u}) [K.Finite] {U V : Opens X}
    (h : V ≤ U) (α : K ⟶ relativeSingularSet p U) (z : V × |K|) :
    (relativeSingularHomEquiv p K V (α ≫ relativeSingularRestrict p (homOfLE h))).1 z =
      (relativeSingularHomEquiv p K U α).1 (⟨z.1, h z.1.2⟩, z.2) := by
  obtain ⟨s, w, hz⟩ := exists_nonDegenerate_realizationPoint z.2
  change evaluateRealization _ (z.1, z.2) = evaluateRealization α (_, z.2)
  rw [← hz, evaluateRealization_point, evaluateRealization_point]
  rfl

end RelativeSingularMaps

/-! ### The relative singular sections on the open Fσ basis -/

section RelativeSingular

/-- The map underlying an edge of `spaces` between strict Kan complexes, when the edge is the edge
of a map of Kan complexes. -/
private theorem spacesHom_hom_of_edge {x y : spaces.{u} _⦋0⦌} {A B : KanCat.{u}}
    (hx : x = spaces.ofKan A) (hy : y = spaces.ofKan B) (e : Edge x y) (f : A ⟶ B)
    (he : e.edge = (spacesEdgeOfHom f).edge) :
    (spacesHom e).hom = eqToHom (congrArg (fun z ↦ (spaces.vertexEquiv z).obj) hx) ≫ f.hom ≫
      eqToHom (congrArg (fun z ↦ (spaces.vertexEquiv z).obj) hy).symm := by
  subst hx hy
  obtain rfl := Edge.ext he
  rw [spacesHom_spacesEdgeOfHom]
  exact ((Category.comp_id _).trans (Category.id_comp _)).symm

variable (X : TopCat.{u})

/-- The open Fσ subsets of `X`, as a family of open subsets. -/
abbrev paracompactOpens : Set (Opens X) :=
  {V | (V : Set X) ∈ paracompactOpenBasis X}

/-- The open Fσ subsets of `X`, as open subsets of the universe lift of `X`. -/
abbrev liftedParacompactOpens : Set (Opens (ULift.{u + 1} X)) :=
  (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr ⁻¹' paracompactOpens X

/-- The identification of the open Fσ subsets of `ULift X` with those of `X`. -/
@[expose] def liftedParacompactOpensIso : liftedParacompactOpens X ≃o paracompactOpens X where
  toFun V := ⟨Homeomorph.ulift.opensCongr V.1, V.2⟩
  invFun V := ⟨Homeomorph.ulift.opensCongr.symm V.1, by
    change Homeomorph.ulift.opensCongr (Homeomorph.ulift.opensCongr.symm V.1) ∈ paracompactOpens X
    rw [OrderIso.apply_symm_apply]
    exact V.2⟩
  left_inv V := Subtype.ext (OrderIso.symm_apply_apply _ V.1)
  right_inv V := Subtype.ext (OrderIso.apply_symm_apply _ V.1)
  map_rel_iff' := Homeomorph.ulift.opensCongr.le_iff_le

@[simp]
theorem liftedParacompactOpensIso_apply_val (V : liftedParacompactOpens X) :
    (liftedParacompactOpensIso X V).1 = Homeomorph.ulift.opensCongr V.1 :=
  rfl

theorem intersection_mem_paracompactOpens (S : Finset (paracompactOpens X)) :
    RealizedCoveringNerve.intersection (id : paracompactOpens X → paracompactOpens X) S ∈
      paracompactOpens X :=
  biInter_finset_mem_paracompactOpenBasis S (fun j ↦ (j.1 : Set X)) fun j _ ↦ j.2

variable [T2Space X] [ParacompactSpace X]

/-- The open Fσ subsets of a paracompact Hausdorff space form a basis of its universe lift. -/
theorem isBasis_liftedParacompactOpens : Opens.IsBasis (liftedParacompactOpens X) := by
  rw [Opens.isBasis_iff_nbhd]
  intro U x hx
  let U₀ := Homeomorph.ulift.{u + 1, u}.opensCongr U
  obtain ⟨W, hWB, hxW, hWU⟩ :=
    (isTopologicalBasis_paracompactOpenBasis (X := X)).exists_subset_of_mem_open
      (show x.down ∈ U₀ from hx) U₀.isOpen
  let W' : Opens X := ⟨W, hWB.1⟩
  refine ⟨Homeomorph.ulift.opensCongr.symm W', ?_, hxW, fun y hy ↦ hWU hy⟩
  change Homeomorph.ulift.opensCongr (Homeomorph.ulift.opensCongr.symm W') ∈ paracompactOpens X
  rw [OrderIso.apply_symm_apply]
  exact hWB

theorem isTopologicalBasis_paracompactOpens :
    IsTopologicalBasis (Set.range fun V : paracompactOpens X ↦ (V.1 : Set X)) := by
  convert isTopologicalBasis_paracompactOpenBasis (X := X) using 1
  ext W
  exact ⟨fun ⟨V, hV⟩ ↦ hV ▸ V.2, fun hW ↦ ⟨⟨⟨W, hW.1⟩, hW⟩, rfl⟩⟩

variable {X} (p : Over X)

omit [T2Space X] [ParacompactSpace X] in
theorem relativeSingularBasisPresheaf_kan (V : (paracompactOpens X)ᵒᵖ) :
    ((relativeSingularBasisPresheaf (paracompactOpens X) p).obj V).KanComplex :=
  relativeSingularSet_kanComplex p V.unop.1

/-- The diagram in `spaces` of the relative singular sections of `p` on the open Fσ subsets,
indexed by the open Fσ subsets of `ULift X`. -/
@[expose] def relativeSingularBasisDiagram : nerve (liftedParacompactOpens X)ᵒᵖ ⟶ spaces.{u} :=
  strictPresheafDiagram (liftedParacompactOpensIso X)
    (relativeSingularBasisPresheaf (paracompactOpens X) p) (relativeSingularBasisPresheaf_kan p)

/-- **HTT Proposition 7.1.3.14, as descent on a basis of `ULift X`.** -/
theorem isBasisSheaf_relativeSingularBasisDiagram :
    IsBasisSheaf (liftedParacompactOpens X) (relativeSingularBasisDiagram p) := by
  have hS := isSimplicialPresheafSheaf_relativeSingular (B := paracompactOpens X)
    (isTopologicalBasis_paracompactOpens X) (intersection_mem_paracompactOpens X)
    (fun V ↦ paracompactSpace_of_mem_paracompactOpenBasis V.2) p
  intro U S hS' hU hc
  refine (isSimplicialPresheafSheaf_iff_isLimitDiagram_posetCone (liftedParacompactOpensIso X)
    _ _ (relativeSingularBasisPresheaf_kan p)).1 hS U S hS' hU ?_
  intro x
  obtain ⟨V, hV, hxV⟩ := Set.mem_iUnion₂.1 (hc (show ULift.up x.1 ∈ U.1 from x.2))
  exact ⟨liftedParacompactOpensIso X V, show (liftedParacompactOpensIso X).symm
    (liftedParacompactOpensIso X V) ∈ S from
      ((liftedParacompactOpensIso X).symm_apply_apply V).symm ▸ hV, hxV⟩

/-- **The sheaf of relative singular sections.** For a map `p : Y ⟶ X` over a paracompact
Hausdorff space, the object of `Shv(X)`, formed on `ULift X`, whose sections over each open Fσ
subset `V` are the relative singular complex `Sing_X(V, Y)`. -/
def relativeSingularSheaf :
    (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
  sheafOfBasis (isBasis_liftedParacompactOpens X) (relativeSingularBasisDiagram p)
    (isBasisSheaf_relativeSingularBasisDiagram p)

theorem sheafValue_relativeSingularSheaf {V : Opens (ULift.{u + 1} X)}
    (hV : V ∈ liftedParacompactOpens X) :
    sheafValue (relativeSingularSheaf p) V =
      spaces.ofKan ⟨relativeSingularSet p (Homeomorph.ulift.opensCongr V),
        relativeSingularSet_kanComplex p _⟩ :=
  (sheafValue_sheafOfBasis _ _ _ hV).trans (strictPresheafDiagram_vertex _ _ _ _)

/-- On an open Fσ subset `V`, the Kan complex of sections of `relativeSingularSheaf p` is the
relative singular complex of `p` over `V`. -/
theorem sheafSections_relativeSingularSheaf {V : Opens (ULift.{u + 1} X)}
    (hV : V ∈ liftedParacompactOpens X) :
    sheafSections (relativeSingularSheaf p) V =
      relativeSingularSet p (Homeomorph.ulift.opensCongr V) := by
  change (spaces.vertexEquiv (sheafValue (relativeSingularSheaf p) V)).obj = _
  rw [sheafValue_relativeSingularSheaf p hV]
  rfl

/-- Between open Fσ subsets, the restriction maps of `relativeSingularSheaf p` are the restriction
maps of relative singular complexes. -/
theorem sheafSectionsRestriction_relativeSingularSheaf {V W : Opens (ULift.{u + 1} X)}
    (hV : V ∈ liftedParacompactOpens X) (hW : W ∈ liftedParacompactOpens X) (h : W ≤ V) :
    sheafSectionsRestriction (relativeSingularSheaf p) h =
      eqToHom (sheafSections_relativeSingularSheaf p hV) ≫
        relativeSingularRestrict p (homOfLE (Homeomorph.ulift.opensCongr.monotone h)) ≫
        eqToHom (sheafSections_relativeSingularSheaf p hW).symm := by
  refine spacesHom_hom_of_edge (sheafValue_relativeSingularSheaf p hV)
    (sheafValue_relativeSingularSheaf p hW) _
    ((strictKanDiagram (relativeSingularBasisPresheaf (paracompactOpens X) p)
      (relativeSingularBasisPresheaf_kan p)).map
        (homOfLE (show liftedParacompactOpensIso X ⟨W, hW⟩ ≤ liftedParacompactOpensIso X ⟨V, hV⟩
          from Homeomorph.ulift.opensCongr.monotone h)).op) ?_
  refine (sheafRestriction_sheafOfBasis_edge _ _ _ hV hW h).trans ?_
  refine (strictPresheafDiagram_edge _ _ _ _).trans ?_
  exact congrArg ((ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl rfl)

/-- The `n`-simplices of the sections of `relativeSingularSheaf p` over an open Fσ subset `V` are
the maps `V × |Δⁿ| ⟶ Y` over `V`. -/
def relativeSingularSheafSimplexEquiv {V : Opens (ULift.{u + 1} X)}
    (hV : V ∈ liftedParacompactOpens X) (n : SimplexCategory) :
    (sheafSections (relativeSingularSheaf p) V).obj (op n) ≃
      RelativeSingularSimplex p (Homeomorph.ulift.opensCongr V) n :=
  Equiv.cast (congrArg (fun K : SSet.{u} ↦ K.obj (op n)) (sheafSections_relativeSingularSheaf p hV))

/-- Maps from a finite simplicial set to the sections of `relativeSingularSheaf p` over an open
Fσ subset `V` are the maps `V × |K| ⟶ Y` over `V`. -/
def relativeSingularSheafHomEquiv (K : SSet.{u}) [K.Finite] {V : Opens (ULift.{u + 1} X)}
    (hV : V ∈ liftedParacompactOpens X) :
    (K ⟶ sheafSections (relativeSingularSheaf p) V) ≃
      { g : C(Homeomorph.ulift.opensCongr V × |K|, p.left) // ∀ z, p.hom (g z) = (z.1 : X) } :=
  ((Iso.homCongr (Iso.refl K) (eqToIso (sheafSections_relativeSingularSheaf p hV)))).trans
    (relativeSingularHomEquiv p K _)

/-- Under `relativeSingularSheafHomEquiv`, the restriction maps of `relativeSingularSheaf p`
restrict maps `V × |K| ⟶ Y` along the inclusions of open Fσ subsets. -/
theorem relativeSingularSheafHomEquiv_comp_restriction (K : SSet.{u}) [K.Finite]
    {V W : Opens (ULift.{u + 1} X)} (hV : V ∈ liftedParacompactOpens X)
    (hW : W ∈ liftedParacompactOpens X) (h : W ≤ V)
    (α : K ⟶ sheafSections (relativeSingularSheaf p) V)
    (z : Homeomorph.ulift.opensCongr W × |K|) :
    (relativeSingularSheafHomEquiv p K hW (α ≫ sheafSectionsRestriction _ h)).1 z =
      (relativeSingularSheafHomEquiv p K hV α).1
        (⟨z.1, Homeomorph.ulift.opensCongr.monotone h z.1.2⟩, z.2) := by
  have hα : (α ≫ sheafSectionsRestriction _ h) ≫
      eqToHom (sheafSections_relativeSingularSheaf p hW) =
      (α ≫ eqToHom (sheafSections_relativeSingularSheaf p hV)) ≫
        relativeSingularRestrict p (homOfLE (Homeomorph.ulift.opensCongr.monotone h)) := by
    rw [sheafSectionsRestriction_relativeSingularSheaf p hV hW h]
    simp
  change (relativeSingularHomEquiv p K _ ((α ≫ sheafSectionsRestriction _ h) ≫
      eqToHom (sheafSections_relativeSingularSheaf p hW))).1 z = _
  rw [hα, relativeSingularHomEquiv_comp_restrict]
  rfl

/-- **Global sections.** The sheaf `relativeSingularSheaf p` has a global section exactly when `p`
has a continuous section. -/
theorem nonempty_sheafSections_top_iff :
    Nonempty ((sheafSections (relativeSingularSheaf p) ⊤) _⦋0⦌) ↔
      ∃ s : C(X, p.left), ∀ x, p.hom (s x) = x := by
  have hTop : (⊤ : Opens (ULift.{u + 1} X)) ∈ liftedParacompactOpens X :=
    show ((Homeomorph.ulift.opensCongr ⊤ : Opens X) : Set X) ∈ paracompactOpenBasis X by
      rw [map_top]
      exact univ_mem_paracompactOpenBasis
  let e := (relativeSingularSheafSimplexEquiv p hTop ⦋0⦌).trans (relativeSingularVertexEquiv p _)
  constructor
  · rintro ⟨v⟩
    let s := e v
    exact ⟨s.1.comp ⟨fun x ↦ ⟨x, trivial⟩, continuous_id.subtype_mk _⟩,
      fun x ↦ s.2 ⟨x, trivial⟩⟩
  · rintro ⟨s, hs⟩
    exact ⟨e.symm ⟨s.comp ⟨Subtype.val, continuous_subtype_val⟩, fun x ↦ hs x⟩⟩

end RelativeSingular

end

end HigherToposTheory
