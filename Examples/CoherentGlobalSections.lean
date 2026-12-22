module

import HigherToposTheory.Chapter1.EnrichedFinality
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
import HigherToposTheory.Chapter5.FilteredContractible
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter7.CoherentGlobalSections
import all HigherToposTheory.Chapter7.SkyscraperSheaves
import Mathlib.Topology.Order.UpperLowerSetTopology

/-!
# Global sections and filtered colimits, with and without compactness

Let `φ₀ ⊆ φ₁ ⊆ ⋯` be an increasing sequence of proper open subsets of a space `X`, and let `sₙ` be
the subterminal sheaf of `φₙ`: its sections over `V` are a point if `V ⊆ φₙ`, and empty otherwise.
No `sₙ` has a global section.

* If `X` is coherent, then the colimit of the `sₙ` has no global section either, by
  [HTT Corollary 7.3.5.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=798).
* If the `φₙ` cover `X`, then the colimit of the `sₙ` is the final sheaf, which has a global
  section. So `Γ` does not commute with filtered colimits. Here `X` has all the properties of a
  coherent space except compactness.

Both cases occur for the initial segments `{x | x < n}`, in `WithTop ℕ` and in `ℕ` respectively.
-/

open CategoryTheory CartesianMonoidalCategory MonoidalCategory MonoidalClosed
open Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories (IsFinal)
open HigherToposTheory
open scoped Simplicial

namespace HigherToposTheory.Examples.CoherentGlobalSections

noncomputable section

/-! ### Two colimits of spaces -/

/-- A cone of contractible spaces on a weakly contractible diagram is a colimit diagram. -/
theorem isColimitDiagram_of_forall_isFinal {K : SSet.{1}} (hK : IsWeaklyContractible K)
    (q : simplicialRightCone K ⟶ spaces.{0})
    (h : ∀ z, IsFinal spaces.{0} (q.app (op ⦋0⦌) z)) : IsColimitDiagram q := by
  let D := simplicialRightCone K
  let z := spaces.ofKan onePointSpace.{0}
  let c : D ⟶ spaces.{0} := SSet.const z
  have hz : IsFinal spaces.{0} z := isFinal_onePointSpace
  have hc (d : D _⦋0⦌) : IsFinal spaces.{0} (c.app (op ⦋0⦌) d) := by
    have h : c.app (op ⦋0⦌) d = z := by simp [c]
    exact h.symm ▸ hz
  let : ((ihom D).obj spaces.{0}).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨s⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2
    (isFinal_functionSpace_of_forall q h)).isTerminal_homotopyCategory
  obtain ⟨t⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2
    (isFinal_functionSpace_of_forall c hc)).isTerminal_homotopyCategory
  have hqc : AreHomotopic q c := by
    rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
    exact ⟨s.uniqueUpToIso t⟩
  exact (isColimitDiagram_iff_of_areHomotopic hqc).2
    (isColimitDiagram_const_of_isWeaklyContractible hK z)

theorem colimitConeApex_comp {K C D : SSet.{1}} (q : simplicialRightCone K ⟶ C) (F : C ⟶ D) :
    colimitConeApex (q ≫ F) = F.app (op ⦋0⦌) (colimitConeApex q) :=
  SSet.yonedaEquiv_comp (simplicialJoinInr K (Δ[0] : SSet.{1}) ≫ q) F

theorem colimitConeApex_constCone {K C : SSet.{1}} (c : C _⦋0⦌) :
    colimitConeApex (SSet.const c : simplicialRightCone K ⟶ C) = c :=
  (congrArg SSet.yonedaEquiv (SSet.comp_const (simplicialJoinInr K (Δ[0] : SSet.{1})) c)).trans
    (SSet.yonedaEquiv_const c)

/-- The natural numbers, in the universe of the diagrams of small spaces. -/
abbrev N : Type 1 := ULift.{1} ℕ

instance : FunctorToTypes.Small.{0} (nerve N) := small_nerve_uliftNat

theorem isKappaFiltered_N : IsKappaFiltered (nerve N) Cardinal.aleph0.{0} := by
  refine (isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0).2 fun S hS ↦ ?_
  have : Finite S := (hasCardinalLT_aleph0_iff S).1 hS
  exact S.toFinite.bddAbove

/-- Every final segment `n₀ + ℕ` is cofinal in `ℕ`. -/
def shift (n₀ : ℕ) : N →o N where
  toFun n := ⟨n.down + n₀⟩
  monotone' _ _ h := Nat.add_le_add_right h n₀

theorem isCofinal_shift (n₀ : ℕ) : IsCofinal (nerveMap (shift n₀).monotone.functor) := by
  refine (isCofinal_nerveMap_iff _).2 fun d ↦ ?_
  let c : StructuredArrow d (shift n₀).monotone.functor :=
    StructuredArrow.mk (Y := (⟨d.down - n₀⟩ : N)) (homOfLE (show d.down ≤ d.down - n₀ + n₀ by lia))
  refine isWeaklyContractible_nerve_of_isInitial (c := c) (Limits.IsInitial.ofUniqueHom
    (fun a ↦ StructuredArrow.homMk (homOfLE ?_) (Subsingleton.elim _ _))
    fun _ _ ↦ StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _))
  have h : d ≤ shift n₀ a.right := leOfHom a.hom
  exact Nat.sub_le_of_le_add h

/-! ### The sheaves of an increasing sequence of open subsets -/

/-- The sets `PLift (P j)` of a monotone family of propositions: a point if `P j` holds, and empty
otherwise. -/
def truthFunctor {J : Type 1} [SmallCategory J] (P : J ⥤ ULift.{1} Prop) : J ⥤ Type where
  obj j := PLift (P.obj j).down
  map f := ↾fun h ↦ ⟨leOfHom (P.map f) h.down⟩

/-- The diagram of a constantly false family is the constant diagram at the empty space. -/
theorem discreteSpacesDiagram_truthFunctor_of_false {J : Type 1} [SmallCategory J]
    (P : J ⥤ ULift.{1} Prop) (h : ∀ j, ¬ (P.obj j).down) :
    discreteSpacesDiagram (truthFunctor P) =
      SSet.const (spaces.ofKan (discreteKan (PLift False))) := by
  have hP : truthFunctor P = (Functor.const J).obj (PLift False) :=
    CategoryTheory.Functor.ext (fun j ↦ congrArg PLift (eq_false (h j))) fun j _ _ ↦ by
      ext x
      exact (h j x.down).elim
  rw [hP]
  refine Eq.trans (congrArg (· ≫ discreteSpaces) ?_)
    ((SSet.const_comp (X := nerve J) (nerveEquiv.symm (PLift False) : (nerve Type) _⦋0⦌)
      discreteSpaces).trans (congrArg SSet.const (discreteSpaces_vertex _)))
  ext n c
  exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ rfl

variable {X : Type 1} [TopologicalSpace X]

/-- The propositions `V ≤ φ n`. -/
def belowFunctor (φ : N →o Opens X) : (Opens X)ᵒᵖ × N ⥤ ULift.{1} Prop where
  obj p := ⟨p.1.unop ≤ φ p.2⟩
  map f := homOfLE fun h ↦ (leOfHom f.1.unop).trans (h.trans (φ.monotone (leOfHom f.2)))

/-- The diagram of presheaves `n ↦ (V ↦ PLift (V ≤ φ n))`. -/
def belowPresheaves (φ : N →o Opens X) :
    nerve N ⟶ (ihom (nerve (Opens X)ᵒᵖ)).obj spaces.{0} :=
  curry ((nerveProdIso (Opens X)ᵒᵖ N).inv ≫
    discreteSpacesDiagram (truthFunctor (belowFunctor φ)))

theorem belowPresheaves_evalAtVertex (φ : N →o Opens X) (V : Opens X) :
    belowPresheaves φ ≫ evalAtVertex (posetOpVertex V) spaces.{0} =
      discreteSpacesDiagram (truthFunctor (Functor.prod' ((Functor.const N).obj (op V)) (𝟭 N) ⋙
        belowFunctor φ)) := by
  rw [comp_evalAtVertex, belowPresheaves, uncurry_curry, ← Category.assoc]
  rfl

theorem belowPresheaves_value (φ : N →o Opens X) (n : N) (V : Opens X) :
    ((functionSpaceVertexEquiv _ spaces.{0}).symm ((belowPresheaves φ).app (op ⦋0⦌)
      (nerveVertex n))).app (op ⦋0⦌) (posetOpVertex V) =
        spaces.ofKan (discreteKan (PLift (V ≤ φ n))) := by
  rw [← evalAtVertex_app_zero]
  have h := ConcreteCategory.congr_hom (congr_app (belowPresheaves_evalAtVertex φ V) (op ⦋0⦌))
    (nerveVertex n)
  exact h.trans (discreteSpacesDiagram_vertex _ n)

/-- The sheaf `V ↦ PLift (V ≤ φ n)` is the subterminal sheaf of `φ n`. These sheaves form a
sequential diagram in `Shv(X)`. -/
def sheafSequence (φ : N →o Opens X) :
    nerve N ⟶ (sheavesOfSpace X spaces.{0} : SSet.{1}) :=
  Subcomplex.lift (belowPresheaves φ) (range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
    obtain ⟨n, rfl⟩ := nerveVertex_surjective x
    refine isSheaf_of_isFinal_of_isEmpty (W := φ n) (fun V hV ↦ ?_) fun V hV ↦ ?_
    · have : Unique (PLift (V ≤ φ n)) := ⟨⟨⟨hV⟩⟩, fun _ ↦ rfl⟩
      exact (belowPresheaves_value φ n V).symm ▸ isFinal_ofKan_discreteKan _
    · refine (belowPresheaves_value φ n V).symm ▸ ?_
      rw [spaces.vertexEquiv_ofKan]
      exact ⟨fun x ↦ hV x.down⟩)

theorem sheafSequence_sections (φ : N →o Opens X) (V : Opens X) :
    sheafSequence φ ≫ sheafEvaluation spaces.{0} V =
      discreteSpacesDiagram (truthFunctor (Functor.prod' ((Functor.const N).obj (op V)) (𝟭 N) ⋙
        belowFunctor φ)) := by
  rw [← belowPresheaves_evalAtVertex, sheafEvaluation, ← Category.assoc, sheafSequence,
    Subcomplex.lift_ι]

/-- If no `φ n` contains `V`, and if the sections over `V` of a cone on the sheaves of `φ n` form a
colimit diagram, then the sheaf at the cone point has no sections over `V`. -/
theorem isEmpty_sections_of_isColimitDiagram (φ : N →o Opens X) {V : Opens X}
    (hV : ∀ n, ¬ V ≤ φ n)
    (q : simplicialRightCone (nerve N) ⟶ (sheavesOfSpace X spaces.{0} : SSet.{1}))
    (hq : simplicialRightConeDiagram.app (nerve N) ≫ q = sheafSequence φ)
    (hcolim : IsColimitDiagram (q ≫ sheafEvaluation spaces.{0} V)) :
    IsEmpty ((sheafSections (colimitConeApex q) V) _⦋0⦌) := by
  let e := spaces.ofKan (discreteKan (PLift False))
  have hbase : simplicialRightConeDiagram.app (nerve N) ≫ q ≫ sheafEvaluation spaces.{0} V =
      simplicialRightConeDiagram.app (nerve N) ≫
        (SSet.const e : simplicialRightCone (nerve N) ⟶ spaces.{0}) := by
    rw [SSet.comp_const, ← Category.assoc, hq, sheafSequence_sections]
    exact discreteSpacesDiagram_truthFunctor_of_false _ hV
  obtain ⟨i⟩ := isomorphic_colimitConeApex_of_same_base hcolim
    (isColimitDiagram_const_of_isWeaklyContractible isKappaFiltered_N.isWeaklyContractible e) hbase
  obtain ⟨f⟩ : Nonempty (SSet.Edge (sheafValue (colimitConeApex q) V) e) := by
    have hv := (colimitConeApex_comp q (sheafEvaluation spaces.{0} V)).trans
      (sheafEvaluation_app_vertex _ V)
    let i := eqToIso (congrArg HomotopyCategory.mk hv.symm) ≪≫ i ≪≫
      eqToIso (congrArg HomotopyCategory.mk (colimitConeApex_constCone e))
    obtain ⟨f, _⟩ := Truncated.HomotopyCategory₂.homMk_surjective
      ((LeanFormalizations.Quasicategories.toEdgeHomotopyCategory spaces.{0}).map i.hom)
    exact ⟨Edge.ofTruncated f⟩
  refine not_nonempty_iff.1 fun h ↦ ?_
  obtain ⟨g⟩ := (nonempty_edge_onePointSpace_iff _).2 h
  obtain ⟨x⟩ := (nonempty_edge_onePointSpace_iff _).1 ⟨g.comp f⟩
  rw [spaces.vertexEquiv_ofKan] at x
  exact x.down

/-- If the open subsets `φ n` cover `X`, then every cone on their sheaves with a final cone point is
a colimit diagram. A compact open subset `V` lies in some `φ n₀`, and the sections over `V` are
contractible from `n₀` on. -/
theorem isColimitDiagram_of_isFinal_apex [QuasiSeparatedSpace X] [PrespectralSpace X]
    [Small.{0} (CompactOpen X)] (φ : N →o Opens X) (hφ : ∀ x, ∃ n, x ∈ φ n)
    (q : simplicialRightCone (nerve N) ⟶ (sheavesOfSpace X spaces.{0} : SSet.{1}))
    (hq : simplicialRightConeDiagram.app (nerve N) ≫ q = sheafSequence φ)
    (ht : IsFinal _ (colimitConeApex q)) : IsColimitDiagram q := by
  refine (isKappaFiltered_N.isColimitDiagram_sheavesOfSpace_iff q).2 fun V hV ↦ ?_
  obtain ⟨n₀, hn₀⟩ : ∃ n, (V : Set X) ⊆ φ n :=
    hV.elim_directed_cover (fun n ↦ (φ n : Set X)) (fun n ↦ (φ n).isOpen)
      (fun x _ ↦ Set.mem_iUnion.2 (hφ x)) (φ.monotone.directed_le)
  apply (isCofinal_shift n₀.down).isColimitDiagram_reindex_iff _ |>.1
  apply isColimitDiagram_of_forall_isFinal isKappaFiltered_N.isWeaklyContractible
  intro z
  let ev := sheafEvaluation spaces.{0} V
  let s := nerveMap (shift n₀.down).monotone.functor
  rcases simplicialJoin_vertex_mem_range _ _ z with ⟨n, rfl⟩ | ⟨y, rfl⟩
  · obtain ⟨n, rfl⟩ := nerveVertex_surjective n
    have hbase : simplicialRightConeDiagram.app (nerve N) ≫
        simplicialRightConeFunctor.map s ≫ q ≫ ev = s ≫ sheafSequence φ ≫ ev := by
      rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc,
        ← Category.assoc _ q, hq]
      rfl
    have h := ConcreteCategory.congr_hom (congr_app hbase (op ⦋0⦌)) (nerveVertex n)
    have hv : (sheafSequence φ ≫ ev).app (op ⦋0⦌) (s.app (op ⦋0⦌) (nerveVertex n)) =
        spaces.ofKan (discreteKan (PLift (V ≤ φ (shift n₀.down n)))) := by
      rw [sheafSequence_sections]
      exact (congrArg _ (ComposableArrows.ext₀ rfl)).trans
        (discreteSpacesDiagram_vertex _ (shift n₀.down n))
    have hle : V ≤ φ (shift n₀.down n) :=
      le_trans hn₀ (φ.monotone (show n₀.down ≤ n.down + n₀.down from Nat.le_add_left _ _))
    have : Unique (PLift (V ≤ φ (shift n₀.down n))) := ⟨⟨⟨hle⟩⟩, fun _ ↦ rfl⟩
    exact (h.trans hv).symm ▸ isFinal_ofKan_discreteKan _
  · obtain rfl : y = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{1})) :=
      stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    have hpt : simplicialRightConePoint.app (nerve N) ≫ simplicialRightConeFunctor.map s =
        simplicialRightConePoint.app (nerve N) :=
      (simplicialRightConePoint.naturality s).symm.trans (Category.id_comp _)
    have h := ConcreteCategory.congr_hom (congr_app (congrArg (· ≫ q ≫ ev) hpt) (op ⦋0⦌))
      (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{1})))
    exact h.symm ▸ (isFinal_sheavesOfSpace_iff ⟨_, isFinal_onePointSpace⟩ _).1 ht V

/-- **`Γ` does not commute with filtered colimits on a union of an increasing sequence of proper
open subsets.** So compactness cannot be dropped in HTT Corollary 7.3.5.4. -/
theorem not_isSmallKappaContinuous_sheafGlobalSections [QuasiSeparatedSpace X] [PrespectralSpace X]
    [Small.{0} (CompactOpen X)] (φ : N →o Opens X) (hφ : ∀ x, ∃ n, x ∈ φ n) (h : ∀ n, φ n ≠ ⊤) :
    ¬ IsSmallKappaContinuous.{1, 0, 0} (sheafGlobalSections X spaces.{0}) Cardinal.aleph0 := by
  intro hΓ
  obtain ⟨t, ht⟩ := exists_isFinal_sheavesOfSpace (C := spaces.{0}) X ⟨_, isFinal_onePointSpace⟩
  obtain ⟨q, hq, hqt⟩ := exists_rightCone_of_isFinal (sheafSequence φ) ht
  have hapex : colimitConeApex q = t := by
    rw [colimitConeApex, hqt, SSet.yonedaEquiv_const]
  have hcolim := hΓ.preserves_colimit isKappaFiltered_N q
    (isColimitDiagram_of_isFinal_apex φ hφ q hq (hapex.symm ▸ ht))
  have hE : IsEmpty ((sheafSections t ⊤) _⦋0⦌) := hapex ▸
    isEmpty_sections_of_isColimitDiagram φ (fun n hn ↦ h n (top_le_iff.1 hn)) q hq hcolim
  exact not_nonempty_iff.2 hE (nonempty_sheafSections_of_isFinal ht ⊤)

/-- On a coherent space `X`, let `F` be a colimit of the sheaves of an increasing sequence of proper
open subsets. Then `F` has no global section. -/
theorem isEmpty_globalSections_of_isColimitDiagram [CompactSpace X] [QuasiSeparatedSpace X]
    [PrespectralSpace X] [Small.{0} (CompactOpen X)] (φ : N →o Opens X) (h : ∀ n, φ n ≠ ⊤)
    (q : simplicialRightCone (nerve N) ⟶ (sheavesOfSpace X spaces.{0} : SSet.{1}))
    (hq : simplicialRightConeDiagram.app (nerve N) ≫ q = sheafSequence φ)
    (hcolim : IsColimitDiagram q) :
    IsEmpty ((sheafSections (colimitConeApex q) ⊤) _⦋0⦌) :=
  isEmpty_sections_of_isColimitDiagram φ (fun n hn ↦ h n (top_le_iff.1 hn)) q hq
    ((isSmallKappaContinuous_sheafGlobalSections.{0, 0} X).preserves_colimit
      isKappaFiltered_N q hcolim)


/-! ### Initial segments of a linear order

On a linear order `α`, take the initial segments as open subsets. The compact open subsets form a
basis closed under intersections, because any two initial segments are comparable. The space `ℕ` is
not compact, while `WithTop ℕ` is compact, since `⊤` lies in no proper open subset. In both spaces
the initial segments `{k | k < n}` for `n : ℕ` are open and proper, and only in the first do they
cover the space. -/

section LinearOrder

open Topology

variable {α : Type} [LinearOrder α]

instance : QuasiSeparatedSpace (WithLowerSet α) where
  inter_isCompact U V hUo hUc hVo hVc := by
    have hU : IsLowerSet U := IsLowerSet.isOpen_iff_isLowerSet.1 hUo
    have hV : IsLowerSet V := IsLowerSet.isOpen_iff_isLowerSet.1 hVo
    rcases IsLowerSet.total (α := α) hU hV with h | h
    · rwa [Set.inter_eq_left.2 h]
    · rwa [Set.inter_eq_right.2 h]

theorem isCompact_Iic_withLowerSet (a : WithLowerSet α) : IsCompact (Set.Iic a) :=
  fun _ _ hf ↦ ⟨a, Set.mem_Iic.2 le_rfl,
    ClusterPt.of_le_nhds (hf.trans (IsLowerSet.nhds_eq_principal_Iic a).ge)⟩

instance : PrespectralSpace (WithLowerSet α) where
  isTopologicalBasis := isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.1) fun a _ ha hU ↦
    ⟨Set.Iic a, ⟨IsLowerSet.isOpen_iff_isLowerSet.2 (IsLowerSet.Iic a),
      isCompact_Iic_withLowerSet a⟩, le_rfl, (IsLowerSet.isOpen_iff_isLowerSet.1 hU).Iic_subset ha⟩

instance [OrderTop α] : CompactSpace (WithLowerSet α) where
  isCompact_univ := by
    have h : Set.Iic (WithLowerSet.toLowerSet (⊤ : α)) = Set.univ :=
      Set.eq_univ_of_forall fun a ↦ show WithLowerSet.ofLowerSet a ≤ ⊤ from le_top
    exact h ▸ isCompact_Iic_withLowerSet _

/-- The initial segments `{x | x < f n}` of `α`. -/
def segments (f : ℕ →o α) : N →o Opens (ULift.{1} (WithLowerSet α)) where
  toFun n := ⟨ULift.down ⁻¹' (WithLowerSet.ofLowerSet ⁻¹' Set.Iio (f n.down)),
    (IsLowerSet.isOpen_iff_isLowerSet.2 fun _ _ h h' ↦
      lt_of_le_of_lt (WithLowerSet.ofLowerSet_le_iff.2 h) h').preimage continuous_uliftDown⟩
  monotone' _ _ h _ hx := lt_of_lt_of_le hx (f.monotone h)

theorem mem_segments {f : ℕ →o α} {n : N} {x : ULift.{1} (WithLowerSet α)} :
    x ∈ segments f n ↔ WithLowerSet.ofLowerSet x.down < f n.down :=
  Iff.rfl

theorem segments_ne_top (f : ℕ →o α) (n : N) : segments f n ≠ ⊤ := by
  intro h
  have hn : ULift.up (WithLowerSet.toLowerSet (f n.down)) ∈ segments f n :=
    h.symm ▸ Opens.mem_top _
  exact lt_irrefl _ (mem_segments.1 hn)

/-- On the space `ℕ`, which is not compact, global sections do not commute with the colimit of the
sheaves of the open subsets `{k | k < n}`. -/
example : ¬ IsSmallKappaContinuous.{1, 0, 0}
    (sheafGlobalSections (ULift.{1} (WithLowerSet ℕ)) spaces.{0}) Cardinal.aleph0 := by
  have h := (Homeomorph.ulift.{1, 0} (X := WithLowerSet ℕ)).isOpenEmbedding
  have := h.quasiSeparatedSpace
  have := h.prespectralSpace
  exact not_isSmallKappaContinuous_sheafGlobalSections (segments OrderHom.id)
    (fun x ↦ ⟨⟨WithLowerSet.ofLowerSet x.down + 1⟩,
      mem_segments.2 (Nat.lt_succ_self (WithLowerSet.ofLowerSet x.down))⟩) (segments_ne_top _)

/-- On the coherent space `WithTop ℕ`, the sheaves of the open subsets `{x | x < n}` have a colimit,
and this colimit has no global section. -/
example : ∃ q : simplicialRightCone (nerve N) ⟶
      (sheavesOfSpace (ULift.{1} (WithLowerSet (WithTop ℕ))) spaces.{0} : SSet.{1}),
    simplicialRightConeDiagram.app (nerve N) ≫ q =
        sheafSequence (segments ⟨fun n ↦ (n : WithTop ℕ), WithTop.coe_mono⟩) ∧
      IsColimitDiagram q ∧ IsEmpty ((sheafSections (colimitConeApex q) ⊤) _⦋0⦌) := by
  have h := (Homeomorph.ulift.{1, 0} (X := WithLowerSet (WithTop ℕ))).isOpenEmbedding
  have := h.quasiSeparatedSpace
  have := h.prespectralSpace
  obtain ⟨q, hq, hcolim⟩ := (isSmallKappaContinuous_sheafGlobalSections_ulift.{0, 0}
    (WithLowerSet (WithTop ℕ))).domain.exists_colimit isKappaFiltered_N (sheafSequence _)
  exact ⟨q, hq, hcolim,
    isEmpty_globalSections_of_isColimitDiagram _ (segments_ne_top _) q hq hcolim⟩

end LinearOrder

end

end HigherToposTheory.Examples.CoherentGlobalSections
