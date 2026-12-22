module

public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter7.HomotopyDimension
public import HigherToposTheory.Chapter7.InfinityToposConnectivity
import HigherToposTheory.Chapter6.ConnectivityInvariance
import HigherToposTheory.Chapter7.PresheafHomotopyDimension
import HigherToposTheory.Chapter7.SpacesPointClasses
import HigherToposTheory.Chapter6.LimitsInSlices
import HigherToposTheory.Chapter6.SliceConnectivity
import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import all HigherToposTheory.Chapter7.SheafLimits

/-!
# Homotopy dimension of a geometric morphism

HTT Definition 7.2.1.6 and Lemma 7.2.1.7. A geometric morphism `f : X → Y` has homotopy dimension
`≤ n` if, for every `k ≥ n`, its direct image takes `k`-connective morphisms to `(k - n)`-connective
morphisms.

* `GeometricMorphism.HasHomotopyDimensionLE` is the definition. It is a condition on the direct
  image alone (`LowersConnectivityByLE`), and
  `GeometricMorphism.hasHomotopyDimensionLE_iff_of_areHomotopic` shows that it depends on the
  direct image only up to equivalence.
* `GeometricMorphism.hasHomotopyDimensionLE_iff` is the lemma: for every geometric morphism
  `f : X → spaces`, the ∞-topos `X` has homotopy dimension `≤ n` if and only if `f` does.

## Indexing

The bound `n` runs through `WithBot ℕ`, as in `HasHomotopyDimensionLE` for an ∞-topos, and `⊥`
stands for `-1`. The degree `k` runs through `n ≤ k ≤ ∞`. We index by the difference `m = k - n`,
which runs through `0 ≤ m ≤ ∞` (`m : WithTop ℕ`), and write `k = n + m` (`connectivityDegree n m`).
So no truncated subtraction occurs. `lowersConnectivityByLE_coe_iff` and
`lowersConnectivityByLE_bot_iff` give the printed form with `k`, for `n ≥ 0` and for `n = -1`.

## Proof of the lemma

If `f` has homotopy dimension `≤ n` and `x → 1` is `n`-connective, then `f_* x` is nonempty, and a
point of it is a morphism `1 → x`. For the converse we show by induction on `m` that `f_* s` is
`m`-connective if `s` is `(n + m)`-connective. For `m = 0` a point of the target of `f_* s` is a
morphism from the final object to the target of `s`, and the pullback of `s` along it is
`n`-connective, hence has a section. For the step, a morphism is `(m + 1)`-connective if and only if
it is an effective epimorphism with an `m`-connective diagonal (HTT Proposition 6.5.1.18), and `f_*`
preserves diagonals.

## Universes

`spaces.{u}` lies in `SSet.{u + 1}`, and a `GeometricMorphism` has its source and its target in the
same universe. So the lemma is about ∞-topoi `X : SSet.{u + 1}`, without further restriction.
-/

public section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory

/-- The degree `k` with `k - n = m`, for a bound `n ≥ -1` and a target degree `0 ≤ m ≤ ∞`.
Bottom stands for `-1` and top for `∞`. -/
@[expose] def connectivityDegree (n : WithBot ℕ) (m : WithTop ℕ) : WithBot (WithTop ℕ) :=
  match n with
  | some n => (((n : WithTop ℕ) + m : WithTop ℕ) : WithBot (WithTop ℕ))
  | none =>
    match m with
    | none => ⊤
    | some 0 => ⊥
    | some (m + 1) => ((m : WithTop ℕ) : WithBot (WithTop ℕ))

/-- The condition of HTT Definition 7.2.1.6, for a functor `F`: for all `0 ≤ m ≤ ∞`, morphisms of
connectivity `n + m` go to `m`-connective morphisms. -/
@[expose] def LowersConnectivityByLE {X Y : SSet.{u}} (F : X ⟶ Y) (n : WithBot ℕ) : Prop :=
  ∀ (m : WithTop ℕ) {x x' : X _⦋0⦌} (s : Edge x x'),
    IsNConnective (connectivityDegree n m) s → IsNConnective (m : WithBot (WithTop ℕ)) (s.map F)

set_option linter.checkUnivs false in
/-- **HTT Definition 7.2.1.6.** The geometric morphism `f` has homotopy dimension `≤ n` if, for
every `k` with `n ≤ k ≤ ∞`, the direct image `f_*` takes `k`-connective morphisms to
`(k - n)`-connective morphisms. The bound `n = ⊥` stands for `-1`, as in
`HigherToposTheory.HasHomotopyDimensionLE`. The condition is indexed by `m = k - n`; see
`lowersConnectivityByLE_coe_iff` and `lowersConnectivityByLE_bot_iff` for the form with `k`. -/
@[expose] def GeometricMorphism.HasHomotopyDimensionLE {X Y : SSet.{max (u + 1) v}}
    (f : GeometricMorphism.{u, v} X Y) (n : WithBot ℕ) : Prop :=
  LowersConnectivityByLE f.pushforward n

/-- The condition for `n ≥ 0` in terms of `k`. In the finite part `n ≤ k`, so `k - n` is the
difference of integers, and `∞ - n = ∞`. -/
theorem lowersConnectivityByLE_coe_iff {X Y : SSet.{u}} (F : X ⟶ Y) (n : ℕ) :
    LowersConnectivityByLE F n ↔
      (∀ (k : ℕ), n ≤ k → ∀ {x x' : X _⦋0⦌} (s : Edge x x'),
        IsNConnective ((k : WithTop ℕ) : WithBot (WithTop ℕ)) s →
          IsNConnective (((k - n : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) (s.map F)) ∧
      ∀ {x x' : X _⦋0⦌} (s : Edge x x'), IsNConnective ⊤ s → IsNConnective ⊤ (s.map F) := by
  constructor
  · intro h
    refine ⟨fun k hk x x' s hs ↦ h ((k - n : ℕ) : WithTop ℕ) s ?_, fun s hs ↦ h ⊤ s ?_⟩
    · change IsNConnective (((n : WithTop ℕ) + ((k - n : ℕ) : WithTop ℕ) : WithTop ℕ) : WithBot _) s
      rwa [← Nat.cast_add, Nat.add_sub_cancel' hk]
    · change IsNConnective (((n : WithTop ℕ) + ⊤ : WithTop ℕ) : WithBot (WithTop ℕ)) s
      rwa [WithTop.add_top]
  · rintro ⟨h, h'⟩ m x x' s hs
    induction m using WithTop.recTopCoe with
    | top => exact h' s (by
        change IsNConnective (((n : WithTop ℕ) + ⊤ : WithTop ℕ) : WithBot (WithTop ℕ)) s at hs
        rwa [WithTop.add_top] at hs)
    | coe m =>
      have := h (n + m) (Nat.le_add_right n m) s (by
        change IsNConnective (((n : WithTop ℕ) + (m : WithTop ℕ) : WithTop ℕ) :
          WithBot (WithTop ℕ)) s at hs
        rwa [← Nat.cast_add] at hs)
      rwa [Nat.add_sub_cancel_left] at this

/-- The condition for `n = -1` in terms of `k`. The three parts are `k = -1`, where every morphism
is `k`-connective, then `0 ≤ k < ∞`, and `k = ∞`. -/
theorem lowersConnectivityByLE_bot_iff {X Y : SSet.{u}} (F : X ⟶ Y) :
    LowersConnectivityByLE F ⊥ ↔
      (∀ {x x' : X _⦋0⦌} (s : Edge x x'), IsEffectiveEpimorphism (s.map F)) ∧
      (∀ (k : ℕ) {x x' : X _⦋0⦌} (s : Edge x x'),
        IsNConnective ((k : WithTop ℕ) : WithBot (WithTop ℕ)) s →
          IsNConnective (((k + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) (s.map F)) ∧
      ∀ {x x' : X _⦋0⦌} (s : Edge x x'), IsNConnective ⊤ s → IsNConnective ⊤ (s.map F) := by
  constructor
  · intro h
    exact ⟨fun s ↦ (isNConnective_zero_iff _).1 (h ((0 : ℕ) : WithTop ℕ) s (isNConnective_bot s)),
      fun k _ _ s hs ↦ h ((k + 1 : ℕ) : WithTop ℕ) s hs, fun s hs ↦ h ⊤ s hs⟩
  · rintro ⟨h₀, h, h'⟩ m x x' s hs
    induction m using WithTop.recTopCoe with
    | top => exact h' s hs
    | coe m =>
      cases m with
      | zero => exact (isNConnective_zero_iff _).2 (h₀ s)
      | succ m => exact h m s hs

/-- The condition of HTT Definition 7.2.1.6 does not change when the functor is replaced by an
equivalent one. -/
theorem lowersConnectivityByLE_iff_of_areHomotopic {X Y : SSet.{u}} [Y.Quasicategory]
    {F G : X ⟶ Y} (h : AreHomotopic F G) (n : WithBot ℕ) :
    LowersConnectivityByLE F n ↔ LowersConnectivityByLE G n := by
  refine forall_congr' fun m ↦ forall_congr' fun x ↦ forall_congr' fun x' ↦
    forall_congr' fun s ↦ imp_congr_right fun _ ↦ isNConnective_iff_of_areHomotopic ?_ _
  have := h.comp_left (SSet.yonedaEquiv.symm s.edge)
  rwa [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp] at this

set_option linter.checkUnivs false in
/-- **HTT Definition 7.2.1.6, the remark in parentheses.** The homotopy dimension of a geometric
morphism depends only on the equivalence class of its direct image. -/
theorem GeometricMorphism.hasHomotopyDimensionLE_iff_of_areHomotopic {X Y : SSet.{max (u + 1) v}}
    {f g : GeometricMorphism.{u, v} X Y} (h : AreHomotopic f.pushforward g.pushforward)
    (n : WithBot ℕ) : f.HasHomotopyDimensionLE n ↔ g.HasHomotopyDimensionLE n := by
  obtain ⟨_, _, _, _, ⟨M, -, -⟩, -⟩ := f.targetTopos
  have : Y.Quasicategory := M.targetQuasicategory
  exact lowersConnectivityByLE_iff_of_areHomotopic h n

/-- A right adjoint preserves final objects. -/
theorem IsQuasicategoryLeftAdjoint.isFinal_map {C D : SSet.{u}} {L : C ⟶ D} {R : D ⟶ C}
    (hAdj : IsQuasicategoryLeftAdjoint L R) {t : D _⦋0⦌} (ht : IsFinal D t) :
    IsFinal C (R.app (op ⦋0⦌) t) := by
  have hM := hAdj
  obtain ⟨M, -, -⟩ := hM
  have : C.Quasicategory := M.sourceQuasicategory
  have : D.Quasicategory := M.targetQuasicategory
  have h := hAdj.isLimitDiagram_comp _ ((isFinal_iff_constCone t).1 ht)
  rw [SSet.const_comp] at h
  exact (isFinal_iff_constCone _).2 h

section GlobalSections

variable {X : SSet.{u + 1}}

/-- Suppose that a left adjoint `L` of `F : X ⟶ 𝒮` preserves final objects. Then an object `x` of
`X` has a section from the final object as soon as `F(x)` is nonempty. -/
theorem nonempty_edge_of_nonempty_pushforward {F : X ⟶ spaces.{u}} {L : spaces.{u} ⟶ X}
    (hAdj : IsQuasicategoryLeftAdjoint L F)
    (hL : IsFinal X (L.app (op ⦋0⦌) (spaces.ofKan onePointSpace))) {t : X _⦋0⦌}
    (x : X _⦋0⦌)
    (hx : Nonempty ((spaces.vertexEquiv (F.app (op ⦋0⦌) x)).obj _⦋0⦌)) : Nonempty (Edge t x) := by
  have hM := hAdj
  obtain ⟨M, -, -⟩ := hM
  have : X.Quasicategory := M.targetQuasicategory
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation L F).1 hAdj
  obtain ⟨e⟩ := (nonempty_edge_onePointSpace_iff _).2 hx
  obtain ⟨g, -⟩ := exists_edge_of_homotopyCategory_hom
    (((ordinaryAdjunction η hη).homEquiv (HomotopyCategory.mk (spaces.ofKan onePointSpace))
      (HomotopyCategory.mk x)).symm (HomotopyCategory.homMk e))
  obtain ⟨p, h₁, h₀⟩ := hL.exists_hom t
  exact ⟨(Edge.mk p h₁ h₀).comp g⟩

/-- The implication (2) ⇒ (1) of HTT Lemma 7.2.1.7. -/
theorem LowersConnectivityByLE.hasHomotopyDimensionLE {F : X ⟶ spaces.{u}} {L : spaces.{u} ⟶ X}
    (hAdj : IsQuasicategoryLeftAdjoint L F) (hL : IsLeftExact L) {n : WithBot ℕ}
    (h : LowersConnectivityByLE F n) {t : X _⦋0⦌} (ht : IsFinal X t) :
    HigherToposTheory.HasHomotopyDimensionLE X t n := by
  intro x f hf
  have hdeg : connectivityDegree n 0 = n.map (fun k : ℕ ↦ (k : WithTop ℕ)) := by
    cases n with
    | bot => rfl
    | coe n => exact congrArg (fun a : WithTop ℕ ↦ (a : WithBot (WithTop ℕ))) (add_zero _)
  have h₀ := h 0 f (hdeg ▸ hf)
  have hs := (isEffectiveEpimorphism_spaces_iff_surjective_mapπ₀ _).1
    ((isNConnective_zero_iff _).1 h₀)
  obtain ⟨v⟩ := nonempty_vertex_of_isFinal_spaces (hAdj.isFinal_map ht)
  obtain ⟨a, -⟩ := hs (π₀.mk v)
  obtain ⟨w, -⟩ := π₀.mk_surjective a
  exact nonempty_edge_of_nonempty_pushforward hAdj (hL.isFinal_image isFinal_onePointSpace) x ⟨w⟩

/-- **The induction start.** Let `X` have homotopy dimension `≤ n` and let `s` be an `n`-connective
morphism. Then `F(s)` is surjective on path components. A point of `F(x')` is a morphism `e` from
the final object to `x'`, and the pullback of `s` along `e` has a section. -/
theorem HasHomotopyDimensionLE.isEffectiveEpimorphism_pushforward {F : X ⟶ spaces.{u}}
    {L : spaces.{u} ⟶ X} (hX : ConnectivityAmbient X) (hAdj : IsQuasicategoryLeftAdjoint L F)
    (hL : IsLeftExact L) {n : WithBot ℕ} {t : X _⦋0⦌} (ht : IsFinal X t)
    (hn : HigherToposTheory.HasHomotopyDimensionLE X t n) {x x' : X _⦋0⦌} (s : Edge x x')
    (hs : IsNConnective (n.map (fun k : ℕ ↦ (k : WithTop ℕ))) s) :
    IsEffectiveEpimorphism (s.map F) := by
  let := hX.quasicategory
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation L F).1 hAdj
  let adj := ordinaryAdjunction η hη
  let pt := spaces.ofKan onePointSpace.{u}
  have hfin (z : X _⦋0⦌) (hz : IsFinal X z) :
      Nonempty (Limits.IsTerminal (HomotopyCategory.mk z)) :=
    ((isTruncatedObject_neg_two_iff_isHFinal _).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2 hz)).isTerminal_homotopyCategory
  obtain ⟨hT⟩ := hfin t ht
  obtain ⟨hT'⟩ := hfin _ (hL.isFinal_image isFinal_onePointSpace)
  refine (isEffectiveEpimorphism_spaces_iff_surjective_mapπ₀ _).2 fun b ↦ ?_
  obtain ⟨b, rfl⟩ := π₀.mk_surjective b
  obtain ⟨b', hb'⟩ := exists_edge_onePointSpace _ b
  let e' : HomotopyCategory.mk (L.app (op ⦋0⦌) pt) ⟶ HomotopyCategory.mk x' :=
    (adj.homEquiv _ (HomotopyCategory.mk x')).symm (homMk b')
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom
    ((hT.uniqueUpToIso hT').hom ≫ e')
  change Edge t x' at e
  obtain ⟨P⟩ := nonempty_slicePullback hX.isCartesianFibration e
  let v := overcategoryVertex s
  have hv : IsNConnective (n.map (fun k : ℕ ↦ (k : WithTop ℕ))) (overVertexEdgeStruct x' v) :=
    (isNConnective_iff_of_edge_eq (overVertexEdgeStruct_overcategoryVertex s) _).2 hs
  let m := overVertexEdgeStruct t (P.functor.app (op ⦋0⦌) v)
  obtain ⟨σ⟩ := hn _ m (hX.isNConnective_functor P v hv)
  let r := (P.edge v).ofEq rfl (simplicialOvercategoryProjection_overcategoryVertex s)
  have hsq : homMk m ≫ homMk e = homMk r ≫ homMk s :=
    homMk_comp_eq_of_square (P.yonedaEquiv_symm_overVertexEdgeStruct_functor v)
      (P.objectSquare_zero v).symm (P.objectSquare_one v).symm (by
        rw [← P.yonedaEquiv_symm_overVertexEdgeStruct v, overVertexEdgeStruct_overcategoryVertex])
  -- The section of the pullback, seen as a morphism to `x`, and its transpose.
  let T := adj.homEquiv (HomotopyCategory.mk pt) (HomotopyCategory.mk x)
  let ψ : HomotopyCategory.mk (L.app (op ⦋0⦌) pt) ⟶ HomotopyCategory.mk x :=
    (hT.uniqueUpToIso hT').inv ≫ homMk σ ≫ homMk r
  have hψ : ψ ≫ homMk s = e' := by
    have hσ : homMk σ ≫ homMk m = 𝟙 _ := hT.hom_ext _ _
    dsimp only [ψ]
    rw [Category.assoc, Category.assoc, ← hsq, reassoc_of% hσ]
    exact (Iso.inv_comp_eq _).2 he
  have hψ' : T ψ ≫ homMk (s.map F) = homMk b' := by
    refine (adj.homEquiv_naturality_right (X := HomotopyCategory.mk pt) ψ (homMk s)).symm.trans ?_
    exact (congrArg (adj.homEquiv (HomotopyCategory.mk pt) (HomotopyCategory.mk x')) hψ).trans
      ((adj.homEquiv _ _).apply_symm_apply _)
  let u : spacesπ₀.obj (HomotopyCategory.mk pt) := π₀.mk (X := onePointSpace.obj) PUnit.unit
  refine ⟨spacesπ₀.map (T ψ) u, ?_⟩
  refine (spacesπ₀_map_homMk (s.map F) _).symm.trans ?_
  refine (Functor.map_comp_apply spacesπ₀ (T ψ) (homMk (s.map F)) u).symm.trans ?_
  refine (congrArg (fun g ↦ spacesπ₀.map g u) hψ').trans ?_
  exact (spacesπ₀_map_homMk b' u).trans (congrArg π₀.mk hb')

private theorem connectivityDegree_coe_coe (n k : ℕ) :
    connectivityDegree (WithBot.some n) (k : WithTop ℕ) =
      (((n + k : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) := by
  rw [Nat.cast_add]
  rfl

private theorem isNConnective_of_degree {Y : SSet.{u}} {x y : Y _⦋0⦌} {s : Edge x y}
    {n : WithBot ℕ} {m : ℕ} (hs : IsNConnective (connectivityDegree n (m : WithTop ℕ)) s) :
    IsNConnective (n.map (fun k : ℕ ↦ (k : WithTop ℕ))) s := by
  cases n with
  | bot => exact isNConnective_bot _
  | coe n =>
    rw [connectivityDegree_coe_coe, isNConnective_coe_iff] at hs
    exact (isNConnective_coe_iff s n).2 ⟨hs.1, fun k hk ↦
      hs.2 k (hk.trans_le (by exact_mod_cast Nat.le_add_right n m))⟩

/-- The connectivity of a diagonal drops by at most one. -/
private theorem isNConnective_diagonal_degree {Y : SSet.{u}} (hY : ConnectivityAmbient Y)
    {x y : Y _⦋0⦌} {s : Edge x y}
    {q : simplicialJoin (Δ[0] : SSet.{u}) twoPoints ⟶
      simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y)}
    {κ : simplicialJoin (Δ[1] : SSet.{u}) twoPoints ⟶
      simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y)}
    (h : IsConstantConeMorphism (overcategoryVertex s) q κ) (hlim : IsLimitDiagram q)
    (n : WithBot ℕ) (m : ℕ)
    (hs : IsNConnective (connectivityDegree n ((m + 1 : ℕ) : WithTop ℕ)) s) :
    IsNConnective (connectivityDegree n (m : WithTop ℕ))
      (h.apexEdge.map (simplicialOvercategoryProjection _)) := by
  cases n with
  | bot =>
    cases m with
    | zero => exact isNConnective_bot _
    | succ m => exact ((hY.isNConnective_succ_iff h hlim m).1 hs).2
  | coe n =>
    rw [connectivityDegree_coe_coe] at hs ⊢
    exact ((hY.isNConnective_succ_iff h hlim (n + m)).1 hs).2

/-- **The induction.** If `X` has homotopy dimension `≤ n`, then `F` takes morphisms of connectivity
`n + m` to `m`-connective morphisms, for finite `m`. -/
theorem HasHomotopyDimensionLE.isNConnective_pushforward {F : X ⟶ spaces.{u}}
    {L : spaces.{u} ⟶ X} (hX : ConnectivityAmbient X) (hS : ConnectivityAmbient spaces.{u})
    (hAdj : IsQuasicategoryLeftAdjoint L F)
    (hL : IsLeftExact L) {n : WithBot ℕ} {t : X _⦋0⦌} (ht : IsFinal X t)
    (hn : HigherToposTheory.HasHomotopyDimensionLE X t n) (m : ℕ) :
    ∀ {x x' : X _⦋0⦌} (s : Edge x x'), IsNConnective (connectivityDegree n (m : WithTop ℕ)) s →
      IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) (s.map F) := by
  let := hX.quasicategory
  have h₀ {x x' : X _⦋0⦌} (s : Edge x x') (m : ℕ)
      (hs : IsNConnective (connectivityDegree n (m : WithTop ℕ)) s) :
      IsEffectiveEpimorphism (s.map F) :=
    hn.isEffectiveEpimorphism_pushforward hX hAdj hL ht s (isNConnective_of_degree hs)
  induction m with
  | zero => exact fun s hs ↦ (isNConnective_zero_iff _).2 (h₀ s 0 hs)
  | succ m ih =>
    intro x x' s hs
    let π := simplicialOvercategoryProjection (SSet.const x' : (Δ[0] : SSet.{u + 1}) ⟶ X)
    let Ψ := pointSliceMap F x'
    have : (twoPoints : SSet.{u + 1}).Finite :=
      SSet.finite_of_iso twoPointsBoundaryIso.symm
    obtain ⟨q, hq, hlim⟩ := hX.exists_isLimitDiagram_overcategory x' twoPoints
      (SSet.const (overcategoryVertex s))
    let : (simplicialOvercategory (SSet.const x' : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    obtain ⟨κ, h⟩ := hlim.exists_isConstantConeMorphism hq
    have h' := h.comp Ψ
    rw [show Ψ.app (op ⦋0⦌) (overcategoryVertex s) = overcategoryVertex (s.map F) from
      pointSliceMap_overcategoryVertex F s] at h'
    refine (hS.isNConnective_succ_iff h' (isLimitDiagram_comp_pointSliceMap F x' hlim
      fun r hr ↦ hAdj.isLimitDiagram_comp r hr) m).2 ⟨h₀ s _ hs, ?_⟩
    refine (isNConnective_iff_of_edge_eq ?_ _).1
      (ih _ (isNConnective_diagonal_degree hX h hlim n m hs))
    apply SSet.yonedaEquiv.symm.injective
    refine (SSet.yonedaEquiv_symm_comp _ F).symm.trans (Eq.trans ?_ (SSet.yonedaEquiv_symm_comp
      h'.apexEdge.edge (simplicialOvercategoryProjection _)))
    rw [h'.yonedaEquiv_symm_apexEdge_edge]
    refine (congrArg (· ≫ F) (SSet.yonedaEquiv_symm_comp h.apexEdge.edge π).symm).trans ?_
    rw [h.yonedaEquiv_symm_apexEdge_edge]
    simp only [Category.assoc]
    exact congrArg (fun f ↦ simplicialJoinInl (Δ[1] : SSet.{u + 1}) _ ≫ κ ≫ f)
      (pointSliceMap_projection F x').symm

/-- The implication (1) ⇒ (2) of HTT Lemma 7.2.1.7. -/
theorem HasHomotopyDimensionLE.lowersConnectivityByLE {F : X ⟶ spaces.{u}}
    {L : spaces.{u} ⟶ X} (hX : ConnectivityAmbient X) (hS : ConnectivityAmbient spaces.{u})
    (hAdj : IsQuasicategoryLeftAdjoint L F) (hL : IsLeftExact L) {n : WithBot ℕ} {t : X _⦋0⦌}
    (ht : IsFinal X t) (hn : HigherToposTheory.HasHomotopyDimensionLE X t n) :
    LowersConnectivityByLE F n := by
  intro m x x' s hs
  induction m using WithTop.recTopCoe with
  | coe m => exact hn.isNConnective_pushforward hX hS hAdj hL ht m s hs
  | top =>
    have hs' : IsNConnective ⊤ s := by
      cases n with
      | bot => exact hs
      | coe n =>
        change IsNConnective (((n : WithTop ℕ) + ⊤ : WithTop ℕ) : WithBot (WithTop ℕ)) s at hs
        rwa [WithTop.add_top] at hs
    have hfin (m : ℕ) : IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) s :=
      (isNConnective_coe_iff s m).2 ⟨((isNConnective_coe_iff s ⊤).1 hs').1,
        fun k _ ↦ ((isNConnective_coe_iff s ⊤).1 hs').2 k (WithTop.coe_lt_top k)⟩
    have h (m : ℕ) := hn.isNConnective_pushforward hX hS hAdj hL ht m s (by
      cases n with
      | bot =>
        cases m with
        | zero => exact isNConnective_bot _
        | succ m => exact hfin m
      | coe n =>
        rw [connectivityDegree_coe_coe]
        exact hfin _)
    exact (isNConnective_coe_iff _ ⊤).2 ⟨((isNConnective_coe_iff _ _).1 (h 0)).1, fun k _ ↦
      ((isNConnective_coe_iff _ _).1 (h (k + 1))).2 k (by exact_mod_cast k.lt_succ_self)⟩

/-- **HTT Lemma 7.2.1.7.** Let `X` be an ∞-topos and let `f : X → spaces` be a geometric morphism.
Then `X` has homotopy dimension `≤ n` if and only if `f` has homotopy dimension `≤ n`. Every
geometric morphism and every final object `t` of `X` are allowed, and `n = ⊥` stands for `-1`. -/
theorem GeometricMorphism.hasHomotopyDimensionLE_iff
    (f : GeometricMorphism.{u, u + 1} X spaces.{u}) {t : X _⦋0⦌} (ht : IsFinal X t)
    (n : WithBot ℕ) :
    f.HasHomotopyDimensionLE n ↔ HigherToposTheory.HasHomotopyDimensionLE X t n :=
  ⟨fun h ↦ LowersConnectivityByLE.hasHomotopyDimensionLE f.adjunction f.leftExact h ht,
    fun h ↦ h.lowersConnectivityByLE f.sourceTopos.connectivityAmbient
      f.targetTopos.connectivityAmbient f.adjunction f.leftExact ht⟩

end GlobalSections

end HigherToposTheory
