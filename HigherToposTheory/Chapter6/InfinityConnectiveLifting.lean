module

public import HigherToposTheory.Chapter5.YonedaColimitGeneration
public import HigherToposTheory.Chapter6.DiagonalConnectivity
import HigherToposTheory.Chapter1.MappingSpaces
import HigherToposTheory.Chapter2.CartesianMappingFibers
import HigherToposTheory.Chapter2.HFinalContractibility
import HigherToposTheory.Chapter2.StrongFinality
import HigherToposTheory.Chapter4.CategoryOfSimplicesComma
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter6.ConnectivityBaseChange
import all HigherToposTheory.Chapter6.ConstantConeShapes
import all HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps
import LeanFormalizations.Quasicategories.MappingSpaceCylinderComparison
import LeanFormalizations.Quasicategories.ArrowHomotopyFull

/-!
# Lifting along ∞-connective morphisms

We say that an object `V` *has lifts along `∞`-connective morphisms* (`HasInfinityConnectiveLifts`)
if for every `∞`-connective morphism `s : x ⟶ y` every morphism `V ⟶ y` factors through `s` up to
homotopy. The factorization is an equation in the homotopy category. We prove the following
Whitehead type theorem, for a quasicategory `C` with the exactness properties `ConnectivityAmbient`
of an ∞-topos.

* `GeneratesUnderSmallColimits.isIso_homMk_of_isNConnective_top`: if `C` is generated under small
  colimits by objects which have such lifts, then every `∞`-connective morphism of `C` is an
  equivalence.

## Method

Let `s : x ⟶ y` be `∞`-connective, regarded as an object of the slice `C_{/y}`.

1. The constant maps `s ⟶ s ^ ∂Δ[n + 1]` in `C_{/y}` are again `∞`-connective
   (`ConnectivityAmbient.isNConnective_top_constantSpheres`). For `n = 0` this is the diagonal of
   `s`, and the constant spheres of the diagonal are those of `s` in the next dimension.
2. If `V` has lifts, then for every `g : V ⟶ y` the space of morphisms from `g` to `s` in `C_{/y}`
   is contractible. Existence of a point is a lift along `s`, and the extension of a map from
   `∂Δ[n + 1]` to `Δ[n + 1]` is a lift along the constant map of step 1.
3. So the objects with lifts are stable under colimits. Given a colimit cone with apex `V` and a
   morphism `g : V ⟶ y`, the cone lifts to `C_{/y}`. By step 2 the morphisms from the objects of the
   diagram to `s` can be chosen compatibly, and they induce a morphism from `g` to `s`.
4. If all objects have lifts, then `s` is a final object of `C_{/y}` by step 2, so `s` is an
   equivalence.

The argument does not use truncations or Postnikov towers.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal exists_edge_of_homotopyCategory_hom
  leftMappingSpace leftMappingSpaceHomEquiv
  rlp_monomorphisms_of_rightFibrations_of_trivial_vertexFibers)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u w

namespace HigherToposTheory

noncomputable section

variable {C : SSet.{u}}

/-- Every morphism out of `V`, in the homotopy category, lifts along every `∞`-connective
morphism. -/
@[expose] def HasInfinityConnectiveLifts (V : C _⦋0⦌) : Prop :=
  ∀ ⦃x y : C _⦋0⦌⦄ (s : Edge x y), IsNConnective ⊤ s →
    ∀ g : HomotopyCategory.mk V ⟶ HomotopyCategory.mk y,
      ∃ l : HomotopyCategory.mk V ⟶ HomotopyCategory.mk x, l ≫ homMk s = g

/-- A morphism `f ⟶ g` of the slice over `y` gives a factorization of `f` through `g` in the
homotopy category. The converse is `exists_edge_overcategoryVertex`. -/
theorem exists_comp_homMk_eq_of_edge [C.Quasicategory] {a b y : C _⦋0⦌} {f : Edge a y}
    {g : Edge b y} (e : Edge (overcategoryVertex f) (overcategoryVertex g)) :
    ∃ l : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b, l ≫ homMk g = homMk f :=
  ⟨sourceHom (homMk e), sourceHom_comp_homMk _⟩

/-! ### Constant spheres -/

private theorem isNConnective_top_iff' {x y : C _⦋0⦌} {s : Edge x y} :
    IsNConnective ⊤ s ↔ ∀ m : ℕ, IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) s :=
  ⟨fun h _ ↦ ⟨h.1, fun k _ ↦ h.2 k (WithTop.coe_lt_top k)⟩,
    fun h ↦ ⟨(h 0).1, fun k _ ↦ (h (k + 1)).2 k (by exact_mod_cast k.lt_succ_self)⟩⟩

/-- The diagonal of an `∞`-connective morphism is `∞`-connective. -/
theorem ConnectivityAmbient.isNConnective_top_diagonal (hC : ConnectivityAmbient C) {x y : C _⦋0⦌}
    {s : Edge x y} (hs : IsNConnective ⊤ s)
    {q : simplicialJoin (Δ[0] : SSet.{u}) twoPoints ⟶
      simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)}
    {κ : simplicialJoin (Δ[1] : SSet.{u}) twoPoints ⟶
      simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)}
    (h : IsConstantConeMorphism (overcategoryVertex s) q κ) (hlim : IsLimitDiagram q) :
    IsNConnective ⊤ (h.apexEdge.map (simplicialOvercategoryProjection _)) :=
  isNConnective_top_iff'.2 fun m ↦
    ((hC.isNConnective_succ_iff h hlim m).1 (isNConnective_top_iff'.1 hs (m + 1))).2

/-- Let `s : x ⟶ y` be an `∞`-connective morphism. Then the constant maps `s ⟶ s ^ ∂Δ[n + 1]`, for a
cotensor in the slice over `y`, are given by `∞`-connective morphisms of `C`. -/
theorem ConnectivityAmbient.isNConnective_top_constantSpheres (hC : ConnectivityAmbient C) (n : ℕ) :
    ∀ {x y : C _⦋0⦌} {s : Edge x y}, IsNConnective ⊤ s →
    ∀ {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶
      simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)}
    {κ : simplicialJoin (Δ[1] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶
      simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)}
    (h : IsConstantConeMorphism (overcategoryVertex s) q κ), IsLimitDiagram q →
    IsNConnective ⊤ (h.apexEdge.map (simplicialOvercategoryProjection _)) := by
  let := hC.quasicategory
  have hpts : (twoPoints : SSet.{u}).Finite := SSet.finite_of_iso twoPointsBoundaryIso.symm
  induction n with
  | zero =>
    intro x y s hs q κ h hlim
    let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    obtain ⟨q₀, hq₀, hlim₀⟩ := hC.exists_isLimitDiagram_overcategory y twoPoints
      (SSet.const (overcategoryVertex s))
    obtain ⟨κ₀, h₀⟩ := hlim₀.exists_isConstantConeMorphism hq₀
    exact (isNConnective_iff_of_areHomotopic (h.areHomotopic_diagonal hlim h₀ hlim₀) _).2
      (hC.isNConnective_top_diagonal hs h₀ hlim₀)
  | succ n ih =>
    intro x y s hs q κ h hlim
    let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    obtain ⟨q₀, hq₀, hlim₀⟩ := hC.exists_isLimitDiagram_overcategory y twoPoints
      (SSet.const (overcategoryVertex s))
    obtain ⟨κ₀, h₀⟩ := hlim₀.exists_isConstantConeMorphism hq₀
    obtain ⟨q', κ', h', hlim', hh⟩ := h₀.exists_constantSpheres_diagonal hlim₀ h hlim
    exact (isNConnective_iff_of_areHomotopic hh _).2
      (ih (hC.isNConnective_top_diagonal hs h₀ hlim₀) h' hlim')

/-! ### Mapping spaces -/

/-- Let `p : E ⟶ X` be a right fibration and let `α : a ⟶ q` and `κ : c ⟶ q` be morphisms of `E`.
If `p(α)` factors through `p(κ)` up to homotopy, then there is a morphism `a ⟶ c`. -/
theorem IsRightFibration.nonempty_edge_of_comp_eq {E X : SSet.{u}} [X.Quasicategory] {p : E ⟶ X}
    (hp : IsRightFibration p) {a c q : E _⦋0⦌} (α : Edge a q) (κ : Edge c q)
    {l : HomotopyCategory.mk (p.app (op ⦋0⦌) a) ⟶ HomotopyCategory.mk (p.app (op ⦋0⦌) c)}
    (h : l ≫ homMk (κ.map p) = homMk (α.map p)) : Nonempty (Edge a c) := by
  obtain ⟨l, rfl⟩ : ∃ e : Edge (p.app (op ⦋0⦌) a) (p.app (op ⦋0⦌) c), homMk e = l :=
    exists_edge_of_homotopyCategory_hom l
  obtain ⟨cs⟩ := compStruct_of_homMk_comp_eq h
  have hκ : IsCartesianEdge p (SSet.yonedaEquiv.symm κ.edge) :=
    ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge p).1 hp).2 _
  obtain ⟨σ, hσ₀, hσ₁, -⟩ := hκ.exists_triangle (SSet.yonedaEquiv.symm α.edge)
    (by rw [Edge.δ_zero_yonedaEquiv_symm, Edge.δ_zero_yonedaEquiv_symm])
    (SSet.yonedaEquiv.symm cs.simplex)
    (by rw [Edge.CompStruct.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp]; rfl)
    (by rw [Edge.CompStruct.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp]; rfl)
  refine ⟨Edge.mk (SSet.yonedaEquiv (stdSimplex.δ 2 ≫ σ)) ?_ ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, stdSimplex_δ_one_δ_two,
      Category.assoc, hσ₁, Edge.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, stdSimplex_δ_zero_δ_two,
      Category.assoc, hσ₀, Edge.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply]

private theorem lifts_of_edge_eq {X : SSet.{u}} {a x y x' y' : X _⦋0⦌} {f : Edge x y}
    {f' : Edge x' y'} (hf : f.edge = f'.edge)
    (h : ∀ g : HomotopyCategory.mk a ⟶ HomotopyCategory.mk y, ∃ l, l ≫ homMk f = g)
    (g : HomotopyCategory.mk a ⟶ HomotopyCategory.mk y') : ∃ l, l ≫ homMk f' = g := by
  obtain rfl : x = x' := by rw [← f.src_eq, hf, f'.src_eq]
  obtain rfl : y = y' := by rw [← f.tgt_eq, hf, f'.tgt_eq]
  obtain rfl : f = f' := Edge.ext hf
  exact h g

/-- **Extension of cones.** Let `i : K ⟶ L` be a monomorphism, and suppose that `D` has the cotensor
`v ^ K`, given by the limit cone `q`. Let `F` be a cone on the constant diagram `K ⟶ D` at `v`, and
let `p` be a right fibration out of `D`. If every morphism from the image of the apex of `F` to
`p(v ^ K)` factors through the image of the constant map `v ⟶ v ^ K`, then `F` extends to a cone on
the constant diagram `L ⟶ D` at `v`. -/
theorem IsConstantConeMorphism.exists_cone_extension {D X K L : SSet.{u}} [D.Quasicategory]
    [X.Quasicategory] {p : D ⟶ X} (hp : IsRightFibration p) {v : D _⦋0⦌} (i : K ⟶ L) [Mono i]
    {q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ D} {κ : simplicialJoin (Δ[1] : SSet.{u}) K ⟶ D}
    (h : IsConstantConeMorphism v q κ) (hlim : IsLimitDiagram q)
    (F : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ D)
    (hF : simplicialJoinInr _ _ ≫ F = SSet.const v) {a : X _⦋0⦌}
    (ha : simplicialJoinInl _ _ ≫ F ≫ p = SSet.const a)
    (hl : ∀ g : HomotopyCategory.mk a ⟶ HomotopyCategory.mk (p.app (op ⦋0⦌) _),
      ∃ l, l ≫ homMk (h.apexEdge.map p) = g) :
    ∃ G : simplicialJoin (Δ[0] : SSet.{u}) L ⟶ D, simplicialJoinInr _ _ ≫ G = SSet.const v ∧
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ i) ≫ G = F := by
  let c : K ⟶ D := SSet.const v
  let c' : L ⟶ D := SSet.const v
  have hc : i ≫ c' = c := SSet.comp_const _ _
  let : (simplicialOvercategory c).Quasicategory := quasicategory_simplicialOvercategory c
  let r := simplicialOvercategoryProjection c ≫ p
  have hr : IsRightFibration r := by
    have h₁ := isRightFibration_simplicialOvercategoryProjection c
    intro n i hi
    have := h₁ n i hi
    have := hp n i hi
    infer_instance
  let e := simplicialOvercategoryVertexEquiv c
  obtain ⟨κ', hκ'⟩ := exists_sliceEdge h
  have hfin := isFinal_coneVertex_of_eq hlim h.inr_comp_target
  obtain ⟨α, hα₁, hα₀⟩ := hfin.exists_hom (e.symm ⟨F, hF⟩)
  have ha' : r.app (op ⦋0⦌) (e.symm ⟨F, hF⟩) = a := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, ← Category.assoc, simplicialOvercategoryProjection_homEquiv,
      ← simplicialOvercategoryVertexEquiv_apply_val, Equiv.apply_symm_apply,
      SSet.yonedaEquiv_symm_zero,
      Category.assoc, ha]
  have hκ : (h.apexEdge.map p).edge = (κ'.map r).edge := by
    apply SSet.yonedaEquiv.symm.injective
    refine (SSet.yonedaEquiv_symm_comp h.apexEdge.edge p).symm.trans (Eq.trans ?_
      (SSet.yonedaEquiv_symm_comp κ'.edge r))
    rw [← hκ', Category.assoc]
  subst ha'
  obtain ⟨l, hl⟩ := lifts_of_edge_eq hκ hl (homMk ((Edge.mk α hα₁ hα₀).map r))
  obtain ⟨β⟩ := hr.nonempty_edge_of_comp_eq _ _ hl
  -- The constant cone extends, and extensions pass to the source of a morphism of cones.
  let R := simplicialOvercategoryRestrict i hc
  have hR := ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge R).1
    (isRightFibration_simplicialOvercategoryRestrict i hc)).1
  let z : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory c' :=
    (simplicialOvercategoryHomEquiv c' _).symm ⟨SSet.const v, SSet.comp_const _ _⟩
  obtain ⟨γ, -, hγ, -⟩ := hR.2 (SSet.yonedaEquiv.symm β.edge) z (by
    rw [Edge.δ_zero_yonedaEquiv_symm]
    apply (simplicialOvercategoryHomEquiv c _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_restrict, Equiv.apply_symm_apply,
      ← simplicialOvercategoryVertexEquiv_apply_val, Equiv.apply_symm_apply, SSet.comp_const])
  let G := simplicialOvercategoryHomEquiv c' _ (stdSimplex.δ 1 ≫ γ)
  refine ⟨G.val, G.property, ?_⟩
  rw [← simplicialOvercategoryHomEquiv_restrict i hc, Category.assoc, hγ,
    Edge.δ_one_yonedaEquiv_symm, ← simplicialOvercategoryVertexEquiv_apply_val,
    Equiv.apply_symm_apply]

/-- An edge from `a` to `b` is a point of the space of morphisms from `a` to `b`. -/
private theorem nonempty_hom_leftMappingSpace {D : SSet.{u}} {a b : D _⦋0⦌} (e : Edge a b) :
    Nonempty ((Δ[0] : SSet.{u}) ⟶ leftMappingSpace a b) := by
  have h₁ : simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
      (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm e.edge = SSet.const a := by
    rw [← Category.assoc, simplicialJoinStdIso_inl,
      ← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl,
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl,
      e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  have h₂ : simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
      (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm e.edge = SSet.const b := by
    rw [← Category.assoc, simplicialJoinStdIso_inr,
      ← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr,
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr,
      e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  exact ⟨(leftMappingSpaceHomEquiv _ a b).symm ⟨_, h₁, h₂⟩⟩

/-- **Contractible mapping spaces.** Let `V` lift along `∞`-connective morphisms, and let
`s : x ⟶ y` be `∞`-connective. Then for every morphism `g : V ⟶ y` the space of lifts of
`g` along `s`, which is the space of morphisms from `g` to `s` in the slice over `y`, is
contractible. -/
theorem HasInfinityConnectiveLifts.rlp_leftMappingSpace (hC : ConnectivityAmbient C) {V : C _⦋0⦌}
    (hV : HasInfinityConnectiveLifts V) {x y : C _⦋0⦌} {s : Edge x y} (hs : IsNConnective ⊤ s)
    (g : Edge V y) : (monomorphisms SSet.{u}).rlp
      (terminal.from (leftMappingSpace (overcategoryVertex g) (overcategoryVertex s))) := by
  let := hC.quasicategory
  let D := simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
  let : D.Quasicategory := quasicategory_simplicialOvercategory _
  let π := simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
  have hπ : IsRightFibration π := isRightFibration_simplicialOvercategoryProjection _
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {f f'} _ ↦ ?_⟩
  suffices ∃ φ : (Δ[n] : SSet.{u}) ⟶ leftMappingSpace (overcategoryVertex g) (overcategoryVertex s),
      (SSet.boundary n).ι ≫ φ = f by
    obtain ⟨φ, hφ⟩ := this
    exact ⟨⟨φ, hφ, terminal.hom_ext _ _⟩⟩
  cases n with
  | zero =>
    obtain ⟨l, hl⟩ := hV s hs (homMk g)
    obtain ⟨l, rfl⟩ : ∃ e : Edge V x, homMk e = l := exists_edge_of_homotopyCategory_hom l
    obtain ⟨e, -⟩ := exists_edge_overcategoryVertex hl
    obtain ⟨φ⟩ := nonempty_hom_leftMappingSpace e
    refine ⟨φ, ?_⟩
    ext
  | succ n =>
    obtain ⟨q, hq, hlim⟩ := hC.exists_isLimitDiagram_overcategory y (∂Δ[n + 1] : SSet.{u})
      (SSet.const (overcategoryVertex s))
    obtain ⟨κ, h⟩ := hlim.exists_isConstantConeMorphism hq
    let e := leftMappingSpaceHomEquiv (X := D) (∂Δ[n + 1] : SSet.{u}) (overcategoryVertex g)
      (overcategoryVertex s)
    obtain ⟨G, hG, hG'⟩ := h.exists_cone_extension hπ (SSet.boundary (n + 1)).ι hlim (e f).val
      (e f).property.2 (a := V) (by
        refine (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ π) (e f).property.1).trans ((SSet.const_comp _ _).trans ?_))
        exact congrArg _ (simplicialOvercategoryProjection_overcategoryVertex g))
      (hV _ (hC.isNConnective_top_constantSpheres n hs h hlim))
    refine ⟨(leftMappingSpaceHomEquiv (X := D) _ _ _).symm ⟨G, ?_, hG⟩, ?_⟩
    · refine Eq.trans ?_ (e f).property.1
      refine Eq.trans ?_ (congrArg (simplicialJoinInl _ _ ≫ ·) hG')
      refine Eq.trans ?_ (Category.assoc _ _ _)
      exact congrArg (· ≫ G) ((Category.id_comp _).symm.trans
        (simplicialJoinInl_naturality (𝟙 (Δ[0] : SSet.{u})) (SSet.boundary (n + 1)).ι).symm)
    · apply e.injective
      apply Subtype.ext
      refine
        (LeanFormalizations.Quasicategories.leftMappingSpaceHomEquiv_naturality _ _ _ _).trans ?_
      rw [Equiv.apply_symm_apply]
      exact hG'

/-- The contractibility of `HasInfinityConnectiveLifts.rlp_leftMappingSpace` for the right mapping
space of an arbitrary object `d` of the slice. -/
theorem HasInfinityConnectiveLifts.trivialKanFibrations_rightMappingSpace
    (hC : ConnectivityAmbient C) {x y : C _⦋0⦌} {s : Edge x y} (hs : IsNConnective ⊤ s)
    (d : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (hd : HasInfinityConnectiveLifts ((simplicialOvercategoryProjection _).app (op ⦋0⦌) d)) :
    trivialKanFibrations (terminal.from (rightMappingSpace d (overcategoryVertex s))) := by
  let := hC.quasicategory
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have h := hd.rlp_leftMappingSpace hC hs (overVertexEdgeStruct y d)
  rw [overcategoryVertex_overVertexEdgeStruct] at h
  obtain ⟨f, hf⟩ := exists_hasSimplicialHomotopyInverse_rightMappingSpace_leftMappingSpace d
    (overcategoryVertex s)
  have := rightMappingSpace_kanComplex d (overcategoryVertex s)
  have := LeanFormalizations.Quasicategories.leftMappingSpace_kanComplex d (overcategoryVertex s)
  rw [← trivialKanFibrations_eq_rlp_monomorphisms,
    ← simplicialGeometricWeakEquivalences_toPoint_iff_trivialKanFibrations] at h
  exact (simplicialGeometricWeakEquivalences_toPoint_iff_trivialKanFibrations _).1
    ((isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
      (simplicialGeometricWeakEquivalences_of_homotopyInverse hf)).2 h)

/-- **Closure under colimits.** If the objects of a diagram lift along `∞`-connective morphisms,
then so does its colimit. -/
theorem HasInfinityConnectiveLifts.of_isColimitDiagram (hC : ConnectivityAmbient C) {K : SSet.{u}}
    {c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C} (hc : IsColimitDiagram c)
    (hK : ∀ k : K _⦋0⦌,
      HasInfinityConnectiveLifts ((simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ c).app (op ⦋0⦌) k)) :
    HasInfinityConnectiveLifts (SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ c)) := by
  let := hC.quasicategory
  intro x y s hs g
  obtain ⟨g, rfl⟩ : ∃ e : Edge (SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ c)) y,
      homMk e = g := exists_edge_of_homotopyCategory_hom g
  let D := simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
  let : D.Quasicategory := quasicategory_simplicialOvercategory _
  let π := simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
  have hπ : IsRightFibration π := isRightFibration_simplicialOvercategoryProjection _
  let v := overcategoryVertex s
  -- The colimit cone lifts to the slice over `y`.
  have : HasLiftingProperty (simplicialJoinInr K (Δ[0] : SSet.{u})) π :=
    isRightAnodyne_simplicialRightConePoint K π hπ
  have sq : CommSq (SSet.const (overcategoryVertex g))
      (simplicialJoinInr K (Δ[0] : SSet.{u})) π c :=
    ⟨by rw [SSet.const_comp, simplicialOvercategoryProjection_overcategoryVertex,
      ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]⟩
  let c' : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ D := sq.lift
  have hc'π : c' ≫ π = c := sq.fac_right
  have hc'v : simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ c' = SSet.const (overcategoryVertex g) :=
    sq.fac_left
  have hc' : IsColimitDiagram c' := by
    refine (isColimitDiagram_iff_isColimitDiagram_comp_projection _ c' ?_).2 (hc'π.symm ▸ hc)
    have h (d : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) (hd : c = d) :
        ∃ c₀, IsInfinityColimit (simplicialJoinInl K Δ[0] ≫ d) c₀ := by
      subst hd
      exact ⟨_, hc⟩
    exact h _ hc'π.symm
  -- The spaces of lifts are contractible over the diagram, so the lifts form a compatible family.
  let p : K ⟶ D := simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ c'
  let W := simplicialOvercategoryProjection (SSet.const v : (Δ[0] : SSet.{u}) ⟶ D)
  have hW : (monomorphisms SSet.{u}).rlp (pullback.snd W p) := by
    refine rlp_monomorphisms_of_rightFibrations_of_trivial_vertexFibers _
      (MorphismProperty.pullback_snd _ _ ((isRightFibration_iff_rightFibrations _).1
        (isRightFibration_simplicialOvercategoryProjection _))) fun k ↦ ?_
    obtain ⟨k, rfl⟩ : ∃ k' : K _⦋0⦌, SSet.const k' = k :=
      ⟨SSet.yonedaEquiv k, by rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]⟩
    have hk : HasInfinityConnectiveLifts (π.app (op ⦋0⦌) (p.app (op ⦋0⦌) k)) := by
      have h := hK k
      rwa [← hc'π] at h
    have h := HasInfinityConnectiveLifts.trivialKanFibrations_rightMappingSpace hC hs _ hk
    rw [SSet.rlp_monomorphisms]
    let i : pullback (pullback.snd W p) (SSet.const k) ≅
        rightMappingSpace (p.app (op ⦋0⦌) k) v :=
      pullbackLeftPullbackSndIso W p (SSet.const k) ≪≫
        eqToIso (congrArg (fun t ↦ pullback W t) (SSet.const_comp k p))
    exact (trivialKanFibrations.arrow_mk_iso_iff
      (Arrow.isoMk i (Iso.refl _) (terminal.hom_ext _ _))).2 h
  obtain ⟨σ, _, hσ, -⟩ := exists_coherentSection_of_rlp_monomorphisms hW
  let F := simplicialOvercategoryHomEquiv (SSet.const v : (Δ[0] : SSet.{u}) ⟶ D) K
    (σ ≫ pullback.fst W p)
  have hF : simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ F.val = p := by
    rw [← simplicialOvercategoryProjection_homEquiv, Category.assoc, pullback.condition,
      ← Category.assoc, hσ, Category.id_comp]
  -- The family of lifts gives a morphism out of the colimit.
  obtain ⟨e, he₁, he₀⟩ := LeanFormalizations.Quasicategories.IsInitial.exists_hom hc'
    ((simplicialUndercategoryVertexEquiv _).symm ⟨F.val, hF⟩)
  have hproj (f : { f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ D //
        simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ f = p }) {d : D _⦋0⦌}
      (hd : simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ f.val = SSet.const d) :
      (simplicialUndercategoryProjection p).app (op ⦋0⦌)
        ((simplicialUndercategoryVertexEquiv p).symm f) = d := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, simplicialUndercategoryProjection_homEquiv,
      ← simplicialUndercategoryVertexEquiv_apply_val, Equiv.apply_symm_apply, hd,
      SSet.yonedaEquiv_symm_zero]
  let k := ((Edge.mk e he₁ he₀).map (simplicialUndercategoryProjection p)).ofEq
    (hproj ⟨c', rfl⟩ hc'v) (hproj ⟨F.val, hF⟩ F.property)
  exact exists_comp_homMk_eq_of_edge k

/-- If every object lifts along `∞`-connective morphisms, then `∞`-connective morphisms are
equivalences. -/
theorem isIso_homMk_of_forall_hasInfinityConnectiveLifts (hC : ConnectivityAmbient C)
    (h : ∀ V : C _⦋0⦌, HasInfinityConnectiveLifts V) {x y : C _⦋0⦌} {s : Edge x y}
    (hs : IsNConnective ⊤ s) : IsIso (homMk s) := by
  let := hC.quasicategory
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  rw [← isTruncatedMorphism_neg_two_iff_isIso,
    isTruncatedMorphism_iff_isTruncatedObject_overcategory,
    isTruncatedObject_neg_two_iff_isFinal,
    isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection,
    trivialKanFibrations_simplicialOvercategoryProjection_iff_rightMappingSpace]
  exact fun d ↦ HasInfinityConnectiveLifts.trivialKanFibrations_rightMappingSpace hC hs d (h _)

/-- **Generators.** Suppose that the objects of `A` generate `C` under small colimits and lift along
`∞`-connective morphisms. Then every `∞`-connective morphism of `C` is an equivalence. -/
theorem GeneratesUnderSmallColimits.isIso_homMk_of_isNConnective_top (hC : ConnectivityAmbient C)
    {A : Set (C _⦋0⦌)} (hA : GeneratesUnderSmallColimits.{w} A)
    (h : ∀ V ∈ A, HasInfinityConnectiveLifts V) {x y : C _⦋0⦌} {s : Edge x y}
    (hs : IsNConnective ⊤ s) : IsIso (homMk s) := by
  let P : ObjectProperty C.HomotopyCategory :=
    fun V ↦ HasInfinityConnectiveLifts (HomotopyCategory.objEquiv V)
  have hP : fullSubcategory C P = ⊤ := by
    refine hA P h fun {K} _ p c hpc hc ↦ ?_
    let c₀ : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C := c
    have hpc' : simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ c₀ = p ≫ (fullSubcategory C P).ι := hpc
    have hV := HasInfinityConnectiveLifts.of_isColimitDiagram hC (c := c₀) hc fun k ↦ by
      rw [hpc']
      exact (mem_fullSubcategory_obj_zero P _).1 (p.app (op ⦋0⦌) k).2
    have hr : Subcomplex.range c₀ ≤ fullSubcategory C P := by
      refine simplicialJoin_range_le_fullSubcategory P _ ?_ ?_
      · rw [hpc']
        rintro d _ ⟨a, rfl⟩
        exact (p.app d a).2
      · refine range_le_fullSubcategory_of_vertices P _ fun a ↦ ?_
        obtain rfl : a = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) := by
          apply stdSimplex.ext
          intro i
          exact Subsingleton.elim (α := Fin 1) _ _
        rw [← SSet.yonedaEquiv_comp, Category.id_comp]
        exact hV
    refine ⟨Subcomplex.lift c₀ hr, ?_, Subcomplex.lift_ι _ _⟩
    rw [← cancel_mono (fullSubcategory C P).ι]
    exact (Category.assoc _ _ _).trans ((congrArg _ (Subcomplex.lift_ι _ _)).trans hpc)
  refine isIso_homMk_of_forall_hasInfinityConnectiveLifts hC (fun V ↦ ?_) hs
  exact (mem_fullSubcategory_obj_zero P V).1 (hP ▸ Set.mem_univ V)

end

end HigherToposTheory
