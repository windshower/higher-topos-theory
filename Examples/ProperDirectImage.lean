module

import Examples.CoherentGlobalSections
import all Examples.CoherentGlobalSections
import Examples.CompactGlobalSections
import all Examples.CompactGlobalSections
import Examples.CompactOpenNeighborhoods
import all Examples.CompactOpenNeighborhoods
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import HigherToposTheory.Chapter7.ProperDirectImage
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.UnitInterval

/-!
# Examples for direct images under proper maps

1. Let `X` be a compact Hausdorff space and `p` the map to a point. The global sections of `p_* F`
   are those of `F`, so the theorem on filtered colimits for `p` gives back
   [HTT Corollary 7.3.4.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=794) for `X`.
2. The direct image of a `K`-sheaf `G` from two points to one point is a product: its value at the
   point is the corner of a pullback square over the final object `G(∅)`, and the other two corners
   are the values of `G` at the two points.
3. For the closed embedding of the unit interval into the real line, the direct image of a `K`-sheaf
   vanishes, i.e. has a final value, at the point `2`.
4. The discrete space of natural numbers is not compact, and the direct image of sheaves to a point
   does not preserve filtered colimits.
5. The inclusion `j` of the open interval `(0, 1)` into the real line is not proper. The preimage of
   `[0, 1]` is not compact, so the direct image of `K`-sheaves is not defined. The formula for the
   colimit over neighbourhoods fails too: `j⁻¹ {0}` is empty, but for a suitable sheaf `F` the
   colimit of `F(j⁻¹ V)` over the open sets `V` that contain `0` is not `F(∅)`.
-/

open CategoryTheory MonoidalCategory Opposite SSet TopologicalSpace
open HigherToposTheory HigherToposTheory.KSheafLocality
open HigherToposTheory.FunctorFilteredColimits
open HigherToposTheory.Examples.CoherentGlobalSections (N)
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial unitInterval

universe u v w

namespace Examples.ProperDirectImage

noncomputable section

/-! ### Maps to a point -/

/-- The map to a point. -/
def toPoint (X : Type u) [TopologicalSpace X] : C(X, PUnit.{u + 1}) := ContinuousMap.const X ⟨⟩

/-- The global sections of the direct image to a point are the global sections. -/
theorem toPoint_globalSections (X : Type u) [TopologicalSpace X] (C : SSet.{u}) [C.Quasicategory] :
    sheafDirectImage (toPoint X) C ≫ sheafGlobalSections PUnit.{u + 1} C =
      sheafGlobalSections X C :=
  sheafDirectImage_sheafEvaluation (toPoint X) C ⊤

/-- If the direct image of sheaves of spaces to a point preserves filtered colimits, then so do
global sections. -/
theorem globalSections_of_toPoint {X : Type (u + 1)} [TopologicalSpace X]
    (h : IsSmallKappaContinuous.{u + 1, v, u} (sheafDirectImage (toPoint X) spaces.{u})
      Cardinal.aleph0) :
    IsSmallKappaContinuous.{u + 1, v, u} (sheafGlobalSections X spaces.{u}) Cardinal.aleph0 := by
  have h' := isSmallKappaContinuous_sheafGlobalSections_of_t2Space.{u, v} PUnit.{u + 2}
  refine ⟨h.domain, inferInstance, fun hJ q hq ↦ ?_⟩
  exact (congrArg (fun f : simplicialRightCone _ ⟶ spaces.{u} ↦ IsColimitDiagram f)
    ((Category.assoc _ _ _).trans (congrArg (q ≫ ·) (toPoint_globalSections X _)))).mp
      (h'.preserves_colimit hJ _ (h.preserves_colimit hJ q hq))

/-- HTT Corollary 7.3.4.12 from the theorem on direct images. -/
example (X : Type (u + 1)) [TopologicalSpace X] [CompactSpace X] [T2Space X] [Small.{u} X] :
    IsSmallKappaContinuous.{u + 1, v, u} (sheafGlobalSections X spaces.{u}) Cardinal.aleph0 :=
  globalSections_of_toPoint (isSmallKappaContinuous_sheafDirectImage
    (toPoint X).continuous.isProperMap hasLeftExactFilteredColimits_spaces admitsSmallLimits_spaces)

/-- The natural numbers are not compact, and the direct image of sheaves from the discrete space of
natural numbers to a point does not preserve filtered colimits. -/
example : ¬ IsSmallKappaContinuous.{1, 0, 0} (sheafDirectImage (toPoint N) spaces.{0})
    Cardinal.aleph0 :=
  fun h ↦ Examples.CompactGlobalSections.not_isSmallKappaContinuous_sheafGlobalSections_nat
    (globalSections_of_toPoint h)

/-- The direct image from two points to one point, at the point: a product, written as a pullback
over the final object `G(∅)`. -/
example {C : SSet.{0}} [C.Quasicategory] (G : (kSheaves Bool C : SSet.{0}) _⦋0⦌) :
    ∃ s : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ C, IsPullbackSquare s ∧
      s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0) =
        (CompactOrOpen.kSheafDiagram ((kSheafDirectImage (toPoint Bool).continuous.isProperMap
          C).app (op ⦋0⦌) G)).app (op ⦋0⦌) (compactVertex ⟨{⟨⟩}, isCompact_singleton⟩) ∧
      s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0) =
        (CompactOrOpen.kSheafDiagram G).app (op ⦋0⦌)
          (compactVertex ⟨{false}, isCompact_singleton⟩) ∧
      s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1) =
        (CompactOrOpen.kSheafDiagram G).app (op ⦋0⦌)
          (compactVertex ⟨{true}, isCompact_singleton⟩) ∧
      IsFinal C (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1)) := by
  have hG := CompactOrOpen.isKSheaf_kSheafDiagram G
  let K : CompactSubsets Bool := ⟨{false}, isCompact_singleton⟩
  let K' : CompactSubsets Bool := ⟨{true}, isCompact_singleton⟩
  have hunion : unionCompact K K' = preimageCompacts (toPoint Bool).continuous.isProperMap
      ⟨{⟨⟩}, isCompact_singleton⟩ := by
    ext x
    cases x <;> simp [unionCompact, K, K', toPoint]
  have hinter : interCompact K K' = emptyCompact := by
    ext x
    cases x <;> simp [interCompact, emptyCompact, K, K']
  refine ⟨compactSquare K K' ≫ CompactOrOpen.kSheafDiagram G, hG.2.1 K K', ?_, ?_, ?_, ?_⟩
  · rw [kSheafDiagram_kSheafDirectImage]
    refine congrArg ((CompactOrOpen.kSheafDiagram G).app (op ⦋0⦌)) ?_
    exact (compactSquare_zero_zero K K').trans
      ((congrArg compactVertex hunion).trans (preimageCompactsNerve_vertex _ _).symm)
  · exact congrArg ((CompactOrOpen.kSheafDiagram G).app (op ⦋0⦌)) (compactSquare_one_zero K K')
  · exact congrArg ((CompactOrOpen.kSheafDiagram G).app (op ⦋0⦌)) (compactSquare_zero_one K K')
  · have h := (compactSquare_one_one K K').trans (congrArg compactVertex hinter)
    exact (congrArg (fun x ↦ IsFinal C ((CompactOrOpen.kSheafDiagram G).app (op ⦋0⦌) x)) h).mpr hG.1

/-! ### A closed embedding -/

/-- The value of a direct image of `K`-sheaves is final at a compact set with empty preimage. -/
theorem isFinal_kSheafDirectImage {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] [LocallyCompactSpace Y] {p : C(X, Y)} (hp : IsProperMap p)
    {C : SSet.{u}} [C.Quasicategory] (G : (kSheaves X C : SSet.{u}) _⦋0⦌) (K : CompactSubsets Y)
    (hK : p ⁻¹' K.1 = ∅) :
    IsFinal C ((CompactOrOpen.kSheafDiagram ((kSheafDirectImage hp C).app (op ⦋0⦌) G)).app
      (op ⦋0⦌) (compactVertex K)) := by
  rw [kSheafDiagram_kSheafDirectImage]
  have h : (preimageCompactsNerve hp).app (op ⦋0⦌) (compactVertex K) =
      compactVertex emptyCompact :=
    (preimageCompactsNerve_vertex hp K).trans (congrArg compactVertex (Subtype.ext hK))
  exact (congrArg (fun x ↦ IsFinal C ((CompactOrOpen.kSheafDiagram G).app (op ⦋0⦌) x)) h).mpr
    (CompactOrOpen.isKSheaf_kSheafDiagram G).1

/-- The inclusion of the unit interval into the real line. -/
def inclusion : C(I, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The direct image of a `K`-sheaf from the unit interval to the real line has a final value at the
point `2`. -/
example {C : SSet.{0}} [C.Quasicategory] (G : (kSheaves I C : SSet.{0}) _⦋0⦌) :
    IsFinal C ((CompactOrOpen.kSheafDiagram ((kSheafDirectImage
      (p := inclusion) (isClosed_Icc.isProperMap_subtypeVal) C).app (op ⦋0⦌) G)).app
        (op ⦋0⦌) (compactVertex ⟨{2}, isCompact_singleton⟩)) :=
  isFinal_kSheafDirectImage _ G _ (Set.eq_empty_iff_forall_notMem.2 fun x hx ↦ by
    have h : (x : ℝ) = 2 := hx
    linarith [x.2.2])

/-! ### An open embedding -/

/-- The inclusion of the open interval `(0, 1)` into the real line. -/
def openInclusion : C(Set.Ioo (0 : ℝ) 1, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The preimage of `[0, 1]` in the open interval is not compact. -/
example : ¬ IsCompact (openInclusion ⁻¹' Set.Icc 0 1) := fun h ↦ by
  have h' := (h.image openInclusion.continuous).isClosed
  have himage : openInclusion '' (openInclusion ⁻¹' Set.Icc 0 1) = Set.Ioo (0 : ℝ) 1 := by
    rw [Set.image_preimage_eq_inter_range]
    exact (congrArg (Set.Icc (0 : ℝ) 1 ∩ ·) Subtype.range_val).trans
      (Set.inter_eq_right.2 Set.Ioo_subset_Icc_self)
  rw [himage, ← closure_eq_iff_isClosed, closure_Ioo zero_ne_one] at h'
  exact absurd (h' ▸ Set.left_mem_Icc.2 zero_le_one : (0 : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (by simp)

section Vanishing

variable (X : Type) [TopologicalSpace X]

/-- The proposition that an open set is empty. -/
def vanishing : (Opens X)ᵒᵖ ⥤ Prop where
  obj V := V.unop = ⊥
  map f := homOfLE fun h ↦ le_bot_iff.1 ((leOfHom f.unop).trans h.le)

/-- The presheaf `V ↦ (V = ∅)` is a sheaf with values in the partially ordered set of
propositions. -/
theorem isSheaf_vanishing : IsSheaf (nerveMap (vanishing X)) := fun U S hS ↦ by
  refine (Examples.CompactOpenNeighborhoods.isLimitDiagram_iff (vanishing X) _ U).2
    ⟨?_, fun A hA (h : A) ↦ ?_⟩
  · rintro _ ⟨V, hV, _, rfl⟩ (h : U = ⊥)
    exact le_bot_iff.1 (hV.trans h.le)
  · refine Opens.ext (Set.eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_)
    obtain ⟨V, hV, hxV⟩ := Set.mem_iUnion₂.1 (hS.2.2 hx)
    have hV' : V = ⊥ := hA ⟨V, hS.2.1 V hV, hV, rfl⟩ h
    exact (hV' ▸ hxV : x ∈ (⊥ : Opens X))

end Vanishing

/-- Every open set that contains `0` meets the open interval. -/
theorem preimageOpens_openInclusion_ne_bot (V : Opens ℝ) (hV : (0 : ℝ) ∈ V) :
    preimageOpens openInclusion V ≠ ⊥ := fun h ↦ by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 V.2 0 hV
  let x : ℝ := min (ε / 2) (1 / 2)
  have hx : 0 < x := lt_min (half_pos hε) one_half_pos
  have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx, (min_le_right _ _).trans_lt one_half_lt_one⟩
  have hmem : (⟨x, hx'⟩ : Set.Ioo (0 : ℝ) 1) ∈ preimageOpens openInclusion V := hball (by
    change x ∈ Metric.ball (0 : ℝ) ε
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hx.le]
    exact (min_le_left _ _).trans_lt (half_lt_self hε))
  exact (h ▸ hmem : _ ∈ (⊥ : Opens (Set.Ioo (0 : ℝ) 1)))

/-- The colimit formula of `exists_isColimitDiagram_preimageNeighborhoods` fails for the open
interval and the point `0`. For the sheaf `F(V) = (V = ∅)`, the value at the empty preimage of `0`
is true, but the values `F(j⁻¹ V)` for the open sets `V` that contain `0` are false. -/
example : ¬ ∃ r : simplicialRightCone (nerve (posetSub fun V : Opens ℝ ↦ {0} ⊆ (V : Set ℝ))ᵒᵖ) ⟶
      nerve Prop,
    simplicialRightConeDiagram.app _ ≫ r =
      nerveMap (posetSubIncl _) ≫ nerveMap (preimageOpens openInclusion).monotone.functor.op ≫
        nerveMap (vanishing (Set.Ioo (0 : ℝ) 1)) ∧
    IsColimitDiagram r ∧
    colimitConeApex r = (nerveMap (vanishing (Set.Ioo (0 : ℝ) 1))).app (op ⦋0⦌)
      (posetOpVertex ⊥) := by
  rintro ⟨r, hr, hcolim, hapex⟩
  have h := (isColimitDiagram_nerve_iff r).1 hcolim
  have hfalse : rightConeApex r ≤ False := h.2 (by
    rintro _ ⟨V, rfl⟩
    exact (congrArg (fun f ↦ posetNerveEval f V) hr).trans_le
      (preimageOpens_openInclusion_ne_bot _ ((V.obj 0).unop.2 rfl)))
  have hpoint : (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{0}) _⦋0⦌) = SSet.yonedaEquiv (𝟙 _) :=
    stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  have hcone : (simplicialJoinInr _ (Δ[0] : SSet.{0}) ≫ r).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0) = colimitConeApex r := by
    rw [hpoint, ← SSet.yonedaEquiv_comp, Category.id_comp]
  have htrue : rightConeApex r = ((⊥ : Opens (Set.Ioo (0 : ℝ) 1)) = ⊥) :=
    congrArg nerveEquiv (hcone.trans hapex)
  exact hfalse (htrue.mpr rfl)

end

end Examples.ProperDirectImage
