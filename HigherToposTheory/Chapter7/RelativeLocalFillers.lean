module

public import HigherToposTheory.Chapter7.ConstantSimplicialPresheaves
public import HigherToposTheory.Chapter7.StrictSheafExtensions

import HigherToposTheory.Chapter1.GeometricKanLifting
import HigherToposTheory.Chapter4.StrictKanPullbacks
import HigherToposTheory.Chapter5.CompatibleKanFibrationReplacement
import HigherToposTheory.Chapter5.FilteredGeometricWeakEquivalences
import HigherToposTheory.Chapter7.StrictSheafPullbacks
import LeanFormalizations.Quasicategories.FilteredColimitMonoLifting
import LeanFormalizations.Quasicategories.KanVertexFiberCriterion
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.CategoryTheory.Filtered.Final

/-!
# Stalks detect equivalences of strict simplicial sheaves

Let `α : F ⟶ G` be a map of strict simplicial sheaves of Kan complexes on a space `X`, and let `U`
be an open subset which is paracompact and normal and has finite covering dimension. We show that
`F(U) ⟶ G(U)` is a weak equivalence if, for every point `x` of `U`, the map from the colimit of
`F(V)` to the colimit of `G(V)` over the open neighbourhoods `V` of `x` is a weak equivalence. The
colimits are formed in simplicial sets. They are filtered, so they are homotopy colimits.

## Proof

We may assume that all maps `F(V) ⟶ G(V)` are Kan fibrations. Then the map on colimits is a trivial
fibration, and since boundaries of simplices are finite, lifting problems for `∂Δ[k] ⟶ Δ[k]` against
`F(V) ⟶ G(V)` have solutions near every point of `V` (`HasLocalBoundaryLifts`). Let `s` be a section
of `G` over `U`, viewed as a map to `G` from the presheaf represented by `U`. The pullback `E` of
`F` along `s` is a sheaf, and it has local fillers for boundaries of simplices over the open subsets
of `U`. So `E(U)` is contractible (`rlp_monomorphisms_terminalFrom_of_hasLocalBoundaryFillers`).
This is the step which uses the covering dimension. Now `E(U)` is the fibre of `F(U) ⟶ G(U)` over
`s`.

## Main results

- `HasLocalBoundaryLifts`: lifting problems for a map of presheaves can be solved locally.
- `rlp_monomorphisms_of_hasLocalBoundaryLifts`: under this condition a pointwise Kan fibration of
  sheaves is a trivial fibration on sections over `U`.
- `exists_boundary_lift_of_filtered`: lifting problems against a map of filtered diagrams.
- `weakEquivalence_app_of_stalks`: stalks detect weak equivalences on sections over `U`.
- `isSimplicialPresheafSheaf_representable`: the presheaf represented by an open subset is a sheaf.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

variable {X : Type u} [TopologicalSpace X] {F G : (Opens X)ᵒᵖ ⥤ SSet.{u}}

/-- Let `p : F ⟶ G` be a map of presheaves of simplicial sets on `X`. This condition says that `p`
has local lifts below `U`: for `V ⊆ U`, every lifting problem for `∂Δ[k] ⟶ Δ[k]` against
`F(V) ⟶ G(V)` has a solution after restriction to some open neighbourhood of any given point of `V`.
If `G` is the final presheaf, this is `HasLocalBoundaryFillers F U`. -/
@[expose] def HasLocalBoundaryLifts (p : F ⟶ G) (U : Opens X) : Prop :=
  ∀ V ≤ U, ∀ (k : ℕ) (g : (∂Δ[k] : SSet.{u}) ⟶ F.obj (op V)) (h : (Δ[k] : SSet.{u}) ⟶ G.obj (op V)),
    (SSet.boundary k).ι ≫ h = g ≫ p.app (op V) → ∀ x ∈ V, ∃ (W : Opens X) (hWV : W ≤ V), x ∈ W ∧
      ∃ l : (Δ[k] : SSet.{u}) ⟶ F.obj (op W),
        (SSet.boundary k).ι ≫ l = g ≫ F.map (homOfLE hWV).op ∧
          l ≫ p.app (op W) = h ≫ G.map (homOfLE hWV).op

/-- The presheaf represented by an open subset `U` is a strict simplicial sheaf. Its value at `V` is
a point if `V ⊆ U` and empty otherwise. -/
theorem isSimplicialPresheafSheaf_representable (U : Opens X) :
    IsSimplicialPresheafSheaf (openCoverCoverage id) (representableSimplicialPresheaf U) := by
  let P : (Opens X)ᵒᵖ ⥤ Type u :=
    { obj V := ULift.{u} (PLift (V.unop ≤ U))
      map f := ↾fun x ↦ ULift.up (PLift.up ((leOfHom f.unop).trans x.down.down)) }
  refine (isSimplicialPresheafSheaf_constant_iff_isSheafFor P _).2 fun V S hS hSV hc x _ ↦ ?_
  have hV : V ≤ U := fun y hy ↦ by
    obtain ⟨W, hW, hyW⟩ := Set.mem_iUnion₂.1 (hc hy)
    exact (x (homOfLE (hSV W hW)) hW).down.down hyW
  exact ⟨ULift.up (PLift.up hV), fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- The values of a representable presheaf are Kan complexes. -/
private theorem kanComplex_representable (U : Opens X) (V : (Opens X)ᵒᵖ) :
    ((representableSimplicialPresheaf U).obj V).KanComplex :=
  kanComplex_constantSimplicialPresheaf (C := (Opens X)ᵒᵖ)
    { obj V := ULift.{u} (PLift (V.unop ≤ U))
      map f := ↾fun x ↦ ULift.up (PLift.up ((leOfHom f.unop).trans x.down.down)) } V

/-- A vertex of `G(U)` as a map to `G` from the presheaf represented by `U`. -/
private def sectionHom {U : Opens X} (s : (Δ[0] : SSet.{u}) ⟶ G.obj (op U)) :
    representableSimplicialPresheaf U ⟶ G where
  app V :=
    { app n := ↾fun x ↦
        (stdSimplex.isTerminalObj₀.from ((representableSimplicialPresheaf U).obj V) ≫
          s ≫ G.map (homOfLE x.down.down).op).app n x
      naturality m n f := by
        ext x
        exact (stdSimplex.isTerminalObj₀.from ((representableSimplicialPresheaf U).obj V) ≫
          s ≫ G.map (homOfLE x.down.down).op).naturality_apply f x }
  naturality V W f := by
    ext n x
    change (stdSimplex.isTerminalObj₀.from _ ≫ s ≫ G.map _).app n _ =
      ((stdSimplex.isTerminalObj₀.from _ ≫ s ≫ G.map (homOfLE x.down.down).op) ≫ G.map f).app n x
    rw [Category.assoc, Category.assoc, ← G.map_comp, ← stdSimplex.isTerminalObj₀.hom_ext
      ((representableSimplicialPresheaf U).map f ≫ stdSimplex.isTerminalObj₀.from _)
      (stdSimplex.isTerminalObj₀.from _)]
    rfl

/-- The values of a representable presheaf have at most one simplex in each degree. -/
private theorem hom_representable_ext {U V : Opens X} {K : SSet.{u}}
    (a b : K ⟶ (representableSimplicialPresheaf U).obj (op V)) : a = b := by
  ext n x
  exact Subsingleton.elim (α := ULift.{u} (PLift (V ≤ U))) _ _

/-- Over `V ⊆ U` the map `sectionHom s` is constant at the restriction of `s`. -/
private theorem comp_sectionHom {U V : Opens X} (hV : V ≤ U) (s : (Δ[0] : SSet.{u}) ⟶ G.obj (op U))
    {K : SSet.{u}} (a : K ⟶ (representableSimplicialPresheaf U).obj (op V)) :
    a ≫ (sectionHom s).app (op V) =
      stdSimplex.isTerminalObj₀.from K ≫ s ≫ G.map (homOfLE hV).op := by
  rw [← stdSimplex.isTerminalObj₀.hom_ext (a ≫ stdSimplex.isTerminalObj₀.from _)
    (stdSimplex.isTerminalObj₀.from K), Category.assoc]
  rfl

/-- **Morphisms of strict sheaves with local lifts.** Let `p : F ⟶ G` be a map of strict simplicial
sheaves of Kan complexes on `X` such that `F(V) ⟶ G(V)` is a Kan fibration for all `V`. Let `U` be
an open subset which is paracompact and normal and has finite covering dimension, such that `p` has
local lifts below `U`. Then `F(U) ⟶ G(U)` is a trivial fibration. -/
theorem rlp_monomorphisms_of_hasLocalBoundaryLifts {p : F ⟶ G} (hp : ∀ V, Fibration (p.app V))
    (hF : ∀ V, (F.obj V).KanComplex) (hG : ∀ V, (G.obj V).KanComplex)
    (hsF : IsSimplicialPresheafSheaf (openCoverCoverage id) F)
    (hsG : IsSimplicialPresheafSheaf (openCoverCoverage id) G)
    {U : Opens X} (hloc : HasLocalBoundaryLifts p U) [NormalSpace U] [ParacompactSpace U]
    {n : ℕ} (hU : HasCoveringDimLE U n) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (p.app (op U)) := by
  have := hG (op U)
  have := hp (op U)
  refine rlp_monomorphisms_of_fibration_of_trivial_vertexFibers _ fun s ↦ ?_
  let E := pullback p (sectionHom s)
  have hE : IsPullback (pullback.fst p (sectionHom s)) (pullback.snd p (sectionHom s)) p
    (sectionHom s) := IsPullback.of_hasPullback _ _
  have ev (V : Opens X) : IsPullback ((pullback.fst p (sectionHom s)).app (op V))
      ((pullback.snd p (sectionHom s)).app (op V)) (p.app (op V)) ((sectionHom s).app (op V)) :=
    hE.map ((CategoryTheory.evaluation _ SSet.{u}).obj (op V))
  have hK (V : (Opens X)ᵒᵖ) : (E.obj V).KanComplex := by
    have := hp V
    have := kanComplex_representable U V
    exact kanComplex_of_isPullback (ev V.unop)
  have hs := isSimplicialPresheafSheaf_of_isPullback hE hp hK hF hG (kanComplex_representable U)
    hsF hsG (isSimplicialPresheafSheaf_representable U)
  have hEloc : HasLocalBoundaryFillers E U := by
    intro V hV k g x hx
    obtain ⟨W, hW, hxW, l, h₁, h₂⟩ := hloc V hV k (g ≫ (pullback.fst p (sectionHom s)).app (op V))
      (stdSimplex.isTerminalObj₀.from _ ≫ s ≫ G.map (homOfLE hV).op) (by
        rw [Category.assoc]
        refine Eq.trans ?_ (congrArg (g ≫ ·) (ev V).w).symm
        refine Eq.trans ?_ (Category.assoc _ _ _)
        rw [comp_sectionHom hV, ← Category.assoc]
        exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)) x hx
    let c : (Δ[k] : SSet.{u}) ⟶ (representableSimplicialPresheaf U).obj (op W) :=
      { app _ := ↾fun _ ↦ ULift.up (PLift.up (hW.trans hV))
        naturality _ _ _ := rfl }
    refine ⟨W, hW, hxW, (ev W).lift l c ?_, (ev W).hom_ext ?_ (hom_representable_ext _ _)⟩
    · refine h₂.trans (Eq.trans ?_ (comp_sectionHom (hW.trans hV) s c).symm)
      rw [Category.assoc, Category.assoc, ← G.map_comp]
      rfl
    · rw [Category.assoc, (ev W).lift_fst, h₁, Category.assoc, Category.assoc]
      exact congrArg (g ≫ ·) ((pullback.fst p (sectionHom s)).naturality (homOfLE hW).op).symm
  have h := rlp_monomorphisms_terminalFrom_of_hasLocalBoundaryFillers hK hs hEloc hU
  -- So all maps to `E(U)` extend, and `E(U)` is the fibre of `F(U) ⟶ G(U)` over `s`.
  let c (K : SSet.{u}) : K ⟶ (representableSimplicialPresheaf U).obj (op U) :=
    { app _ := ↾fun _ ↦ ULift.up (PLift.up (le_refl U))
      naturality _ _ _ := rfl }
  have hs (K : SSet.{u}) :
      c K ≫ (sectionHom s).app (op U) = stdSimplex.isTerminalObj₀.from K ≫ s := by
    rw [comp_sectionHom le_rfl]
    exact congrArg (_ ≫ ·) ((congrArg (s ≫ ·) (G.map_id _)).trans (Category.comp_id s))
  intro K L i hi
  have := h i hi
  refine ⟨fun {a b} sq ↦ ?_⟩
  have hw : (a ≫ pullback.fst (p.app (op U)) s) ≫ p.app (op U) =
      c K ≫ (sectionHom s).app (op U) := by
    rw [hs, Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ s) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have sq' : CommSq ((ev U).lift _ _ hw) i (terminal.from _) (terminal.from L) :=
    ⟨terminal.hom_ext _ _⟩
  let l := sq'.lift
  refine ⟨⟨pullback.lift (l ≫ (pullback.fst p (sectionHom s)).app (op U))
    (stdSimplex.isTerminalObj₀.from L) ?_, ?_, terminal.hom_ext _ _⟩⟩
  · rw [← hs, Category.assoc, (ev U).w, ← Category.assoc]
    exact congrArg (· ≫ _) (hom_representable_ext _ _)
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, sq'.fac_left, (ev U).lift_fst]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-! ### Stalks -/

local instance : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

/-- The inclusion of the open neighbourhoods of `x` into all open subsets. -/
@[expose] def openNhdsInclusion (x : X) : {V : Opens X // x ∈ V}ᵒᵖ ⥤ (Opens X)ᵒᵖ :=
  (Subtype.mono_coe (x ∈ · : Opens X → Prop)).functor.op

/-- The open neighbourhoods of a point, ordered by reverse inclusion, are filtered. -/
instance isFiltered_openNhds (x : X) : IsFiltered {V : Opens X // x ∈ V}ᵒᵖ := by
  have : Nonempty {V : Opens X // x ∈ V} := ⟨⊤, trivial⟩
  have : IsCodirectedOrder {V : Opens X // x ∈ V} :=
    ⟨fun V W ↦ ⟨⟨V.1 ⊓ W.1, V.2, W.2⟩, inf_le_left (b := W.1), inf_le_right (a := V.1)⟩⟩
  have := isCofiltered_of_directed_ge_nonempty {V : Opens X // x ∈ V}
  infer_instance

/-- Let `q : A ⟶ B` be a map of filtered diagrams of simplicial sets which is a Kan fibration at
every stage and a weak equivalence on colimits. Then every lifting problem at the stage `j` for the
inclusion of the boundary of a simplex has a solution at some later stage. -/
theorem exists_boundary_lift_of_filtered {J : Type u} [SmallCategory J] [IsFiltered J]
    {A B : J ⥤ SSet.{u}} (q : A ⟶ B) (hq : ∀ j, Fibration (q.app j))
    (h : simplicialGeometricWeakEquivalences (colimMap q)) {j : J} {k : ℕ}
    (g : (∂Δ[k] : SSet.{u}) ⟶ A.obj j) (b : (Δ[k] : SSet.{u}) ⟶ B.obj j)
    (w : (SSet.boundary k).ι ≫ b = g ≫ q.app j) :
    ∃ (i : J) (e : j ⟶ i) (l : (Δ[k] : SSet.{u}) ⟶ A.obj i),
      (SSet.boundary k).ι ≫ l = g ≫ A.map e ∧ l ≫ q.app i = b ≫ B.map e := by
  have : Fibration (colimMap q) := SSet.fibration_colimMap_of_filtered _ hq
  have := (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).2
    h (SSet.boundary k).ι (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (g ≫ colimit.ι A j) (SSet.boundary k).ι (colimMap q) (b ≫ colimit.ι B j) :=
    ⟨by rw [Category.assoc, ι_colimMap, ← Category.assoc, ← Category.assoc, w]⟩
  obtain ⟨i₁, l₁, hl₁⟩ := IsFinitelyPresentable.exists_hom_of_isColimit (colimit.isColimit A)
    sq.lift
  -- Both conditions on the lift hold after passing to a later stage.
  obtain ⟨i₂, u, v, h₂⟩ := IsFinitelyPresentable.exists_eq_of_isColimit (colimit.isColimit A)
    ((SSet.boundary k).ι ≫ l₁) g (by
      rw [Category.assoc, hl₁, sq.fac_left]
      rfl)
  obtain ⟨i₃, u', v', h₃⟩ := IsFinitelyPresentable.exists_eq_of_isColimit (colimit.isColimit B)
    (l₁ ≫ A.map u ≫ q.app i₂) b (by
      change (l₁ ≫ A.map u ≫ q.app i₂) ≫ colimit.ι B i₂ = b ≫ colimit.ι B j
      change l₁ ≫ colimit.ι A i₁ = _ at hl₁
      rw [Category.assoc, Category.assoc, ← ι_colimMap, colimit.w_assoc, ← Category.assoc, hl₁,
        sq.fac_right])
  let c := IsFiltered.coeq (v ≫ u') v'
  let e := IsFiltered.coeqHom (v ≫ u') v'
  have he : v ≫ u' ≫ e = v' ≫ e := by simpa using IsFiltered.coeq_condition (v ≫ u') v'
  refine ⟨c, v' ≫ e, l₁ ≫ A.map (u ≫ u' ≫ e), ?_, ?_⟩
  · rw [← he, A.map_comp, A.map_comp, ← Category.assoc, ← Category.assoc, h₂]
    simp only [Functor.map_comp, Category.assoc]
  · rw [Category.assoc, q.naturality, B.map_comp v' e, ← Category.assoc b, ← h₃]
    simp only [Functor.map_comp, Category.assoc, NatTrans.naturality_assoc]

/-- Let `q : A ⟶ B` be a map of filtered diagrams of simplicial sets which is a weak equivalence at
a cofinal set of stages: after every stage there is one at which `q` is a weak equivalence. Then `q`
induces a weak equivalence on colimits. -/
theorem weakEquivalence_colimMap_of_cofinal {J : Type u} [SmallCategory J] [IsFiltered J]
    {A B : J ⥤ SSet.{u}} (q : A ⟶ B) (h : ∀ j, ∃ (i : J) (_ : j ⟶ i),
      simplicialGeometricWeakEquivalences (q.app i)) :
    simplicialGeometricWeakEquivalences (colimMap q) := by
  let P : ObjectProperty J := fun i ↦ simplicialGeometricWeakEquivalences (q.app i)
  have hP (j : J) : ∃ i : P.FullSubcategory, Nonempty (j ⟶ P.ι.obj i) :=
    have ⟨i, e, hi⟩ := h j
    ⟨⟨i, hi⟩, ⟨e⟩⟩
  have : CategoryTheory.IsFiltered P.FullSubcategory :=
    IsFiltered.of_exists_of_isFiltered_of_fullyFaithful P.ι hP
  have : P.ι.Final := Functor.final_of_exists_of_isFiltered_of_fullyFaithful P.ι hP
  have h₁ := simplicialGeometricWeakEquivalences_colimMap_of_filtered (Functor.whiskerLeft P.ι q)
    fun i ↦ i.property
  have e : (Functor.Final.colimitIso P.ι A).hom ≫ colimMap q =
      colimMap (Functor.whiskerLeft P.ι q) ≫ (Functor.Final.colimitIso P.ι B).hom :=
    colimit.hom_ext fun i ↦ by simp
  rw [← simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso
    (Functor.Final.colimitIso P.ι A).hom, e]
  exact (simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ _).2 h₁

/-- **Local lifts from stalks.** Let `p : F ⟶ G` be a map of presheaves which is a Kan fibration at
every open subset. If `p` induces weak equivalences on the colimits over the open neighbourhoods of
the points of `U`, then `p` has local lifts below `U`. -/
theorem hasLocalBoundaryLifts_of_stalks {p : F ⟶ G} (hp : ∀ V, Fibration (p.app V)) {U : Opens X}
    (h : ∀ x ∈ U, simplicialGeometricWeakEquivalences
      (colimMap (Functor.whiskerLeft (openNhdsInclusion x) p))) : HasLocalBoundaryLifts p U := by
  intro V hV k g b w x hx
  obtain ⟨W, e, l, h₁, h₂⟩ := exists_boundary_lift_of_filtered
    (Functor.whiskerLeft (openNhdsInclusion x) p) (fun _ ↦ hp _) (h x (hV hx))
      (j := op ⟨V, hx⟩) g b w
  exact ⟨W.unop.1, leOfHom e.unop, W.unop.2, l, h₁, h₂⟩

/-- **Stalks detect equivalences of strict sheaves.** Let `α : F ⟶ G` be a map of strict simplicial
sheaves of Kan complexes on `X`, and let `U` be an open subset which is paracompact and normal and
has finite covering dimension. If `α` induces weak equivalences on the colimits over the open
neighbourhoods of the points of `U`, then `F(U) ⟶ G(U)` is a weak equivalence. -/
theorem weakEquivalence_app_of_stalks (α : F ⟶ G)
    (hF : ∀ V, (F.obj V).KanComplex) (hG : ∀ V, (G.obj V).KanComplex)
    (hsF : IsSimplicialPresheafSheaf (openCoverCoverage id) F)
    (hsG : IsSimplicialPresheafSheaf (openCoverCoverage id) G)
    {U : Opens X} [NormalSpace U] [ParacompactSpace U] {n : ℕ} (hU : HasCoveringDimLE U n)
    (h : ∀ x ∈ U, simplicialGeometricWeakEquivalences
      (colimMap (Functor.whiskerLeft (openNhdsInclusion x) α))) :
    simplicialGeometricWeakEquivalences (α.app (op U)) := by
  obtain ⟨W, i, p, rfl, hW⟩ := exists_compatibleKanFibrationReplacement α hF hG
  have hi (V) : simplicialGeometricWeakEquivalences (i.app V) :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse (hW V).2.2.1
  have hp (V) := (hW V).2.2.2
  have hsW := (isSimplicialPresheafSheaf_iff_of_weakEquivalence _ hF (fun V ↦ (hW V).1) i hi).1 hsF
  have hloc : HasLocalBoundaryLifts p U := hasLocalBoundaryLifts_of_stalks hp fun x hx ↦ by
    have h₁ := simplicialGeometricWeakEquivalences_colimMap_of_filtered
      (Functor.whiskerLeft (openNhdsInclusion x) i) fun _ ↦ hi _
    refine simplicialGeometricWeakEquivalences.of_precomp _ _ h₁ ?_
    have e : colimMap (Functor.whiskerLeft (openNhdsInclusion x) (i ≫ p)) =
        colimMap (Functor.whiskerLeft (openNhdsInclusion x) i) ≫
          colimMap (Functor.whiskerLeft (openNhdsInclusion x) p) :=
      colimit.hom_ext fun j ↦ by simp
    exact e ▸ h x hx
  have := hp (op U)
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ (hi _)
    ((rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).1
      (rlp_monomorphisms_of_hasLocalBoundaryLifts hp (fun V ↦ (hW V).1) hG hsW hsG hloc hU))

end

end HigherToposTheory
