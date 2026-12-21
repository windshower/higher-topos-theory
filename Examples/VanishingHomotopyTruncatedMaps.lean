module

import all HigherToposTheory.Chapter5.TruncatedMorphisms
import all HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps
import all HigherToposTheory.Chapter6.SliceConnectivity
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter6.SpacesPullbacks
import HigherToposTheory.Chapter6.GrothendieckTopologies
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import HigherToposTheory.Chapter2.LowKanTruncation
import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter4.InfinityColimitComparison
import HigherToposTheory.Chapter2.StrongFinality
import HigherToposTheory.Chapter2.PathSpaceTruncation
import HigherToposTheory.Chapter4.SpacesLimitExistence
import LeanFormalizations.Quasicategories.CylinderMappingComponents
import all HigherToposTheory.Chapter1.SimplicialJoin
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion

/-! Witnesses for the factorization of maps from a sphere cotensor to a discrete object.

- A `(-1)`-truncated object has trivial homotopy groups in every degree, as soon as its sphere
  cotensors exist. In the quasicategory of spaces this applies to the point, which is final, and
  to the empty space, which is not. The bijection theorem then applies to their cotensors.
- A `0`-truncated object whose homotopy group in degree zero is trivial receives at most one map
  from each object, up to homotopy. The factorization theorem identifies the two evaluations of
  the cotensor with the zero-sphere.
- In the quasicategory of spaces the discrete space with two points has a nontrivial homotopy
  group in degree zero, and its map to the point is not `1`-connective. -/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint IsFinal boundaryLastVertex
  exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory.Examples

noncomputable section

private theorem comp_eq_of_edge_eq {C : SSet.{u}} {x y z x' y' z' : C _⦋0⦌} {e₁ : Edge x y}
    {e₂ : Edge y z} {e₃ : Edge x z} {d₁ : Edge x' y'} {d₂ : Edge y' z'} {d₃ : Edge x' z'}
    (h₁ : e₁.edge = d₁.edge) (h₂ : e₂.edge = d₂.edge) (h₃ : e₃.edge = d₃.edge)
    (h : homMk e₁ ≫ homMk e₂ = homMk e₃) : homMk d₁ ≫ homMk d₂ = homMk d₃ := by
  have hx : x = x' := by rw [← e₁.src_eq, h₁, d₁.src_eq]
  have hy : y = y' := by rw [← e₁.tgt_eq, h₁, d₁.tgt_eq]
  have hz : z = z' := by rw [← e₂.tgt_eq, h₂, d₂.tgt_eq]
  subst hx hy hz
  rwa [← Edge.ext h₁, ← Edge.ext h₂, ← Edge.ext h₃]

private theorem const_boundaryLastVertex_zero :
    (SSet.const (boundaryLastVertex 0) : (Δ[0] : SSet.{u}) ⟶ (∂Δ[1] : SSet.{u})) =
      boundaryOneInr := by
  rw [← cancel_mono (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι, boundaryOneInr_ι,
    stdSimplex.δ_zero_eq_const]
  rfl

private theorem boundaryOneInl_const {C : SSet.{u}} (x : C _⦋0⦌) :
    boundaryOneInl.{u} ≫ (SSet.const x : (∂Δ[1] : SSet.{u}) ⟶ C) = SSet.const x :=
  SSet.comp_const _ _

private theorem boundaryOneInr_const {C : SSet.{u}} (x : C _⦋0⦌) :
    boundaryOneInr.{u} ≫ (SSet.const x : (∂Δ[1] : SSet.{u}) ⟶ C) = SSet.const x :=
  SSet.comp_const _ _

/-- Two maps `z → x` form a cone with apex `z` on the constant zero-sphere at `x`. -/
private theorem exists_pair_cone {C : SSet.{u}} {x z : C _⦋0⦌} (f g : Edge z x) :
    ∃ w : (simplicialOvercategory (SSet.const x : (∂Δ[1] : SSet.{u}) ⟶ C)) _⦋0⦌,
      (simplicialOvercategoryRestrict _ (boundaryOneInl_const x)).app (op ⦋0⦌) w =
          overcategoryVertex f ∧
        (simplicialOvercategoryRestrict _ (boundaryOneInr_const x)).app (op ⦋0⦌) w =
          overcategoryVertex g := by
  let i : ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ Δ[0] :=
    Subcomplex.isInitialBot.to _
  let r := i ≫ (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
  have hpb := isPullback_simplicialOvercategoryRestrict_of_isPushout isPushout_boundaryOne
    (boundaryOneInl_const x) (boundaryOneInr_const x) (pA := r) rfl rfl
  have : IsIso (simplicialOvercategoryProjection r) :=
    isIso_simplicialOvercategoryProjection_of_isInitial Subcomplex.isInitialBot r
  let l := hpb.lift (SSet.yonedaEquiv.symm (overcategoryVertex f))
    (SSet.yonedaEquiv.symm (overcategoryVertex g)) (by
      rw [← cancel_mono (simplicialOvercategoryProjection r), Category.assoc, Category.assoc,
        simplicialOvercategoryRestrict_projection,
        SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp,
        simplicialOvercategoryProjection_overcategoryVertex,
        simplicialOvercategoryProjection_overcategoryVertex])
  refine ⟨SSet.yonedaEquiv l, ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_comp, hpb.lift_fst, Equiv.apply_symm_apply]
  · rw [← SSet.yonedaEquiv_comp, hpb.lift_snd, Equiv.apply_symm_apply]

/-- For a cone on the constant sphere at `x`, the edge from the apex obtained by restriction to a
vertex of the sphere maps to the slice projection of the cone. -/
private theorem restrict_projection_edge {C : SSet.{u}} {x : C _⦋0⦌}
    (j : (Δ[0] : SSet.{u}) ⟶ (∂Δ[1] : SSet.{u}))
    (hj : j ≫ (SSet.const x : (∂Δ[1] : SSet.{u}) ⟶ C) = SSet.const x)
    {w v : (simplicialOvercategory (SSet.const x : (∂Δ[1] : SSet.{u}) ⟶ C)) _⦋0⦌} (E : Edge w v)
    {a z : C _⦋0⦌} {f : Edge z x} {e : Edge a x}
    (hw : (simplicialOvercategoryRestrict j hj).app (op ⦋0⦌) w = overcategoryVertex f)
    (hv : (simplicialOvercategoryRestrict j hj).app (op ⦋0⦌) v = overcategoryVertex e)
    {l : Edge z a} (hl : (E.map (simplicialOvercategoryProjection _)).edge = l.edge) :
    homMk l ≫ homMk e = homMk f := by
  have h := overEdge_comp_homMk x (E.map (simplicialOvercategoryRestrict j hj))
  refine comp_eq_of_edge_eq ?_ ?_ ?_ h
  · rw [← hl]
    change ((simplicialOvercategoryRestrict j hj ≫ simplicialOvercategoryProjection _).app
      (op ⦋1⦌)) E.edge = _
    rw [simplicialOvercategoryRestrict_projection]
    rfl
  · rw [hv, overVertexEdgeStruct_overcategoryVertex_edge]
  · rw [hw, overVertexEdgeStruct_overcategoryVertex_edge]

/-- Every vertex of a point slice is given by an edge. -/
private theorem exists_edge_eq_overcategoryVertex {C : SSet.{u}} {a x : C _⦋0⦌}
    (v : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (ha : (simplicialOvercategoryProjection _).app (op ⦋0⦌) v = a) :
    ∃ e : Edge a x, v = overcategoryVertex e := by
  subst ha
  refine ⟨overVertexEdgeStruct x v, ?_⟩
  apply (simplicialOvercategoryVertexEquiv _).injective
  apply Subtype.ext
  rw [simplicialOvercategoryVertexEquiv_overcategoryVertex]
  change _ = (simplicialJoinStdIso 0 0).hom ≫
    SSet.yonedaEquiv.symm (SSet.yonedaEquiv (overVertexEdge x v))
  rw [Equiv.symm_apply_apply, overVertexEdge, Iso.hom_inv_id_assoc]

private theorem projection_restrict {C : SSet.{u}} {a x : C _⦋0⦌}
    {j : (Δ[0] : SSet.{u}) ⟶ (∂Δ[1] : SSet.{u})}
    {hj : j ≫ (SSet.const x : (∂Δ[1] : SSet.{u}) ⟶ C) = SSet.const x}
    {v : (simplicialOvercategory (SSet.const x : (∂Δ[1] : SSet.{u}) ⟶ C)) _⦋0⦌} {e : Edge a x}
    (hv : (simplicialOvercategoryRestrict j hj).app (op ⦋0⦌) v = overcategoryVertex e) :
    (simplicialOvercategoryProjection _).app (op ⦋0⦌) v = a := by
  rw [← simplicialOvercategoryProjection_overcategoryVertex e, ← hv,
    ← simplicialOvercategoryRestrict_projection j hj]
  rfl

/-- **A discrete object with trivial `π₀` is subterminal.** If `T` is `0`-truncated and its
homotopy group in degree zero is trivial, then any two maps into `T` agree in the homotopy
category. The two evaluations of the cotensor of `T` with the zero-sphere are identified by the
factorization theorem, and two maps `f g : z → T` form a cone on that sphere. -/
theorem homMk_eq_of_hasTrivialHomotopyGroup_zero {C : SSet.{u}} [C.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint C 1)) {t : C _⦋0⦌} (ht : IsFinal C t)
    {T : C _⦋0⦌} (hT : IsTruncatedObject 0 T) (h : HasTrivialHomotopyGroup T 0) {z : C _⦋0⦌}
    (f g : Edge z T) : homMk f = homMk g := by
  obtain ⟨q, hq, hlim, a, ev, hev, -⟩ := id h
  let v := coneVertex q hq
  have hvR : (simplicialOvercategoryRestrict _ (boundaryOneInr_const T)).app (op ⦋0⦌) v =
      overcategoryVertex ev := by
    have := restrict_coneVertex hq hev
    simpa only [const_boundaryLastVertex_zero] using this
  have hva := projection_restrict hvR
  -- The evaluation at the other vertex of the zero-sphere.
  obtain ⟨ev₁, hvL⟩ : ∃ ev₁ : Edge a T,
      (simplicialOvercategoryRestrict _ (boundaryOneInl_const T)).app (op ⦋0⦌) v =
        overcategoryVertex ev₁ :=
    exists_edge_eq_overcategoryVertex _ (by
      rw [← hva, ← simplicialOvercategoryRestrict_projection _ (boundaryOneInl_const T)]
      rfl)
  obtain ⟨hterm⟩ := (isHFinal_coneVertex hq hlim).isTerminal_homotopyCategory
  let := quasicategory_simplicialOvercategory (SSet.const T : (∂Δ[1] : SSet.{u}) ⟶ C)
  have pair {y : C _⦋0⦌} (d e : Edge y T) : ∃ l : HomotopyCategory.mk y ⟶ HomotopyCategory.mk a,
      l ≫ homMk ev₁ = homMk d ∧ l ≫ homMk ev = homMk e := by
    obtain ⟨w, hwL, hwR⟩ := exists_pair_cone d e
    obtain ⟨E, -⟩ := exists_edge_of_homotopyCategory_hom (hterm.from (HomotopyCategory.mk w))
    let E' := E.map (simplicialOvercategoryProjection _)
    let l : Edge y a := Edge.mk E'.edge (E'.src_eq.trans (projection_restrict hwL))
      (E'.tgt_eq.trans hva)
    exact ⟨homMk l, restrict_projection_edge _ _ E hwL hvL rfl,
      restrict_projection_edge _ _ E hwR hvR rfl⟩
  obtain ⟨χ, hχ⟩ := h.exists_sphereEvaluation_comp_eq hp ht hq hlim hev hT (homMk ev₁)
  obtain ⟨c, hc₁, hc⟩ := pair (Edge.id T) (Edge.id T)
  have hid : χ = 𝟙 _ := by
    rw [← HomotopyCategory.homMk_id, ← hc₁, ← hχ, reassoc_of% hc, HomotopyCategory.homMk_id,
      Category.id_comp]
  rw [hid, Category.comp_id] at hχ
  obtain ⟨l, hl₁, hl⟩ := pair f g
  rw [← hl₁, ← hl, hχ]

/-! ### The two-point space -/

private abbrev twoPoints : SSet.{0} := (discreteKan Bool).obj

private theorem not_isHomotopyTruncated_twoPoints : ¬ IsHomotopyTruncated (-1) twoPoints := by
  intro h
  have h₀ : Subsingleton (ZerothHomotopy |twoPoints|) := by
    unfold IsHomotopyTruncated at h
    rw [ite_eq_right (by decide : ¬ (-1 : ℤ) ≤ -2)] at h
    exact h.1 (by decide)
  let label : π₀ twoPoints → Bool := π₀.lift (fun x ↦ x) fun _ _ a ↦
    a.src_eq.symm.trans a.tgt_eq
  have eq := (realizationComponentEquiv twoPoints).injective
    (h₀.elim (realizationComponentEquiv twoPoints (π₀.mk (show twoPoints _⦋0⦌ from false)))
      (realizationComponentEquiv twoPoints (π₀.mk (show twoPoints _⦋0⦌ from true))))
  exact Bool.false_ne_true (congrArg label eq)

/-- **The hypothesis on the homotopy group is needed.** The discrete space with two points is
`0`-truncated in the quasicategory of spaces, which has pullbacks and a final object. Its
homotopy group in degree zero is not trivial. Otherwise the identity would agree with a constant
map, and the space would be contractible. -/
theorem not_hasTrivialHomotopyGroup_twoPoints :
    IsTruncatedObject 0 (spaces.ofKan (discreteKan Bool)) ∧
      ¬ HasTrivialHomotopyGroup (spaces.ofKan (discreteKan Bool)) 0 := by
  have htr : IsTruncatedObject 0 (spaces.ofKan (discreteKan Bool)) :=
    (isTruncatedObject_spaces_iff 0 twoPoints).2 (isHomotopyTruncated_zero_const Bool)
  refine ⟨htr, fun h ↦ ?_⟩
  obtain ⟨hterm⟩ :=
    (SimplicialMap.isHFinal_of_isFinal isFinal_onePointSpace.{0}).isTerminal_homotopyCategory
  let c : Edge (spaces.ofKan onePointSpace.{0}) (spaces.ofKan (discreteKan Bool)) :=
    spacesEdge (SSet.const (show twoPoints _⦋0⦌ from true))
  obtain ⟨r, hr⟩ : ∃ r : Edge (spaces.ofKan (discreteKan Bool)) (spaces.ofKan (discreteKan Bool)),
      homMk r = hterm.from _ ≫ homMk c :=
    exists_edge_of_homotopyCategory_hom
      (hterm.from (HomotopyCategory.mk (spaces.ofKan (discreteKan Bool))) ≫ homMk c)
  let i : HomotopyCategory.mk (spaces.ofKan onePointSpace.{0}) ≅
      HomotopyCategory.mk (spaces.ofKan (discreteKan Bool)) :=
    ⟨homMk c, hterm.from _, hterm.hom_ext _ _, by
      rw [← hr, homMk_eq_of_hasTrivialHomotopyGroup_zero spaces_arrowTarget_isCartesianFibration
        isFinal_onePointSpace.{0} htr h r (Edge.id _), HomotopyCategory.homMk_id]⟩
  exact not_isHomotopyTruncated_twoPoints ((isTruncatedObject_spaces_iff (-1) twoPoints).1
    (((isTruncatedObject_iff_of_iso i (-2)).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2 isFinal_onePointSpace.{0})).mono (by decide)))

/-- The two-point space is not connected: no map from it to the point is `1`-connective. -/
theorem not_isNConnective_one_twoPoints
    (f : Edge (spaces.ofKan (discreteKan Bool)) (spaces.ofKan onePointSpace.{0})) :
    ¬ IsNConnective (1 : WithBot (WithTop ℕ)) f := fun hf ↦
  not_hasTrivialHomotopyGroup_twoPoints.2
    (hf.hasTrivialHomotopyGroup_source isFinal_onePointSpace.{0} (k := 0) (by decide))

/-! ### Subterminal objects have trivial homotopy groups -/

private theorem subsingleton_hom_of_isTruncatedObject_neg_one {C : SSet.{u}} [C.Quasicategory]
    {x : C _⦋0⦌} (hx : IsTruncatedObject (-1) x) (z : C _⦋0⦌) :
    Subsingleton (HomotopyCategory.mk z ⟶ HomotopyCategory.mk x) := by
  have : (rightMappingSpace z x).KanComplex := rightMappingSpace_kanComplex z x
  have hbij : Function.Bijective (mapπ₀ (rightMappingSpaceToCylinderMappingFiber z x)) :=
    (isIso_iff_bijective (π₀Functor.map (rightMappingSpaceToCylinderMappingFiber z x))).mp
      (simplicialGeometricWeakEquivalences_invertedBy_components _
        (rightMappingSpaceToCylinderMappingFiber_geometricWeakEquivalence z x))
  have hπ : Subsingleton (π₀ (rightMappingSpace z x)) := by
    rcases isHomotopyTruncated_neg_one_iff.1 (hx z) with h | h
    · have := nonempty_isInitial_iff_isEmpty.1 h
      exact ⟨fun p ↦ by
        induction p using π₀.rec with
        | mk v => exact (this.false v).elim⟩
    · let t := stdSimplex.isTerminalObj₀.from (rightMappingSpace z x)
      have ht : Function.Injective (mapπ₀ t) :=
        ((isIso_iff_bijective (π₀Functor.map t)).mp
          (simplicialGeometricWeakEquivalences_invertedBy_components _
            (simplicialGeometricWeakEquivalences_of_homotopyInverse h))).1
      have : Subsingleton ((Δ[0] : SSet.{u}) _⦋0⦌) :=
        ⟨fun _ _ ↦ SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
      have : Subsingleton (π₀ (Δ[0] : SSet.{u})) := π₀.mk_surjective.subsingleton
      exact ht.subsingleton
  exact ((Equiv.ofBijective _ hbij).trans
    (LeanFormalizations.Quasicategories.cylinderMappingFiberComponentsEquiv z x)).symm.subsingleton

/-- If the evaluation of one sphere cotensor is an equivalence, then the homotopy group is
trivial: the evaluation is its own `0`-truncation, and it is final in the slice. -/
private theorem hasTrivialHomotopyGroup_of_isIso_evaluation {C : SSet.{u}} [C.Quasicategory]
    {x a : C _⦋0⦌} {n : ℕ} {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶ C}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hlim : IsLimitDiagram q) {ev : Edge a x}
    (hev : SSet.yonedaEquiv.symm ev.edge = sphereEvaluationEdge n ≫ q)
    (h : IsIso (homMk ev)) : HasTrivialHomotopyGroup x n := by
  let := quasicategory_simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
  have hfin : IsTruncatedObject (-2) (overcategoryVertex ev) :=
    (isTruncatedMorphism_iff_isTruncatedObject_overcategory (-2) ev).1
      ((isTruncatedMorphism_neg_two_iff_isIso ev).2 h)
  refine ⟨q, hq, hlim, a, ev, hev, overcategoryVertex ev, hfin, Edge.id _, ?_⟩
  refine (isLocalizationMorphism_iff_isIso_precompose_edge _ _).2
    ⟨hfin.mono (by norm_num), fun z _ ↦ ?_⟩
  have : IsIso (eEdge (Edge.id (overcategoryVertex ev))) :=
    (isIso_eEdge_iff _).2 (by rw [HomotopyCategory.homMk_id]; infer_instance)
  exact isIso_preHom (eEdge (Edge.id (overcategoryVertex ev))) (eVertex _ z)

/-- The evaluation edge of a cone on the constant sphere. -/
private theorem exists_evaluation {C : SSet.{u}} {x : C _⦋0⦌} {n : ℕ}
    {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶ C}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) :
    ∃ ev : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)) x,
      SSet.yonedaEquiv.symm ev.edge = sphereEvaluationEdge n ≫ q := by
  let v := (simplicialOvercategoryRestrict _ (const_boundaryLastVertex_comp x n)).app (op ⦋0⦌)
    (coneVertex q hq)
  have hval : overVertexEdge x v = sphereEvaluationEdge n ≫ q := by
    rw [overVertexEdge, simplicialOvercategoryVertexEquiv_apply_val,
      ← SSet.yonedaEquiv_symm_comp, simplicialOvercategoryHomEquiv_restrict,
      ← simplicialOvercategoryVertexEquiv_apply_val, coneVertex, Equiv.apply_symm_apply,
      sphereEvaluationEdge_eq]
    exact (Category.assoc _ _ _).symm
  refine ⟨Edge.mk (overVertexEdgeStruct x v).edge ?_ (overVertexEdgeStruct x v).tgt_eq, ?_⟩
  · rw [(overVertexEdgeStruct x v).src_eq]
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, Category.assoc,
      simplicialOvercategoryRestrict_projection, simplicialOvercategoryProjection_homEquiv,
      ← simplicialOvercategoryVertexEquiv_apply_val, coneVertex, Equiv.apply_symm_apply,
      Equiv.symm_apply_apply]
  · change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (overVertexEdge x v)) = _
    rw [Equiv.symm_apply_apply, hval]

/-- **A subterminal object has trivial homotopy groups in every degree.** The cotensor with a
sphere is again `(-1)`-truncated, so the constant spheres are inverse to the evaluation. -/
theorem hasTrivialHomotopyGroup_of_isTruncatedObject_neg_one {C : SSet.{u}} [C.Quasicategory]
    {x : C _⦋0⦌} (hx : IsTruncatedObject (-1) x) {n : ℕ}
    {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶ C}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hlim : IsLimitDiagram q) :
    HasTrivialHomotopyGroup x n := by
  obtain ⟨ev, hev⟩ := exists_evaluation hq
  obtain ⟨k⟩ := nonempty_evaluation_hom (ev := Edge.id x) (SSet.comp_const _ x) hq hlim (by
    rw [SSet.comp_const]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)) x,
      stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]) hev
  have ha : IsTruncatedObject (-1) (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)) :=
    hlim.isTruncatedObject fun v ↦ by
      have hv := congrArg SSet.yonedaEquiv
        (SSet.comp_const (SSet.yonedaEquiv.symm v : (Δ[0] : SSet.{u}) ⟶ _) x)
      rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at hv
      rw [hq, hv]
      exact hx
  have := subsingleton_hom_of_isTruncatedObject_neg_one ha
  have := subsingleton_hom_of_isTruncatedObject_neg_one hx
  exact hasTrivialHomotopyGroup_of_isIso_evaluation hq hlim hev
    ⟨sourceHom k, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

private theorem hasInverse_discreteKan_of_unique (A : Type) [Unique A] :
    LeanFormalizations.Quasicategories.HasSimplicialHomotopyInverse
      (stdSimplex.isTerminalObj₀.from (discreteKan A).obj) := by
  let : (Δ[0] : SSet.{0}).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_standardPoint
  have : IsIso (stdSimplex.isTerminalObj₀.from (discreteKan A).obj) :=
    isIso_of_isTerminal (Functor.isTerminalConst _ ((Types.isTerminalEquivUnique A).symm
      inferInstance)) stdSimplex.isTerminalObj₀ _
  exact (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    inferInstance

/-- Among the discrete spaces below, the one-point space is final and the empty space is not. -/
theorem isFinal_discreteKan_unit_and_not_empty :
    IsFinal spaces.{0} (spaces.ofKan (discreteKan Unit)) ∧
      ¬ IsFinal spaces.{0} (spaces.ofKan (discreteKan PEmpty)) := by
  constructor
  · exact (isTruncatedObject_neg_two_iff_isFinal _).1
      ((isTruncatedObject_spaces_iff (-2) (discreteKan Unit).obj).2
        (isHomotopyTruncated_neg_two_iff.2 (hasInverse_discreteKan_of_unique Unit)))
  · intro h
    obtain ⟨g, -⟩ := isHomotopyTruncated_neg_two_iff.1
      ((isTruncatedObject_spaces_iff (-2) (discreteKan PEmpty).obj).1
        ((isTruncatedObject_neg_two_iff_isFinal _).2 h))
    exact PEmpty.elim (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))

/-- The discrete space on a set with at most one element has trivial homotopy groups in every
degree. This covers the one-point space and the empty space. Its sphere cotensors exist,
and for every set `B` precomposition with the evaluation is a bijection from the maps to the
discrete space `B` to the maps from the cotensor to `B`. -/
theorem bijective_sphereEvaluation_comp_discreteKan (A : Type) [Subsingleton A] (n : ℕ) :
    HasTrivialHomotopyGroup (spaces.ofKan (discreteKan A)) n ∧
      ∃ (q : simplicialJoin (Δ[0] : SSet.{1}) (∂Δ[n + 1] : SSet.{1}) ⟶ spaces.{0})
        (a : spaces.{0} _⦋0⦌) (ev : Edge a (spaces.ofKan (discreteKan A))),
        IsLimitDiagram q ∧ SSet.yonedaEquiv.symm ev.edge = sphereEvaluationEdge n ≫ q ∧
          ∀ B : Type, Function.Bijective
            fun χ : HomotopyCategory.mk (spaces.ofKan (discreteKan A)) ⟶
              HomotopyCategory.mk (spaces.ofKan (discreteKan B)) ↦ homMk ev ≫ χ := by
  have hA : IsTruncatedObject (-1) (spaces.ofKan (discreteKan A)) := by
    refine (isTruncatedObject_spaces_iff (-1) (discreteKan A).obj).2 ?_
    rcases isEmpty_or_nonempty A with h | ⟨⟨x⟩⟩
    · exact isHomotopyTruncated_neg_one_iff.2 (Or.inl (nonempty_isInitial_iff_isEmpty.2 h))
    · have : Unique A := ⟨⟨x⟩, fun _ ↦ Subsingleton.elim _ _⟩
      exact isHomotopyTruncated_neg_one_iff.2 (Or.inr (hasInverse_discreteKan_of_unique A))
  let : FunctorToTypes.Small.{0} (∂Δ[n + 1] : SSet.{1}) := fun _ ↦ inferInstance
  obtain ⟨q, hq, -, hlim⟩ := exists_limitDiagram_spaces
    (SSet.const (spaces.ofKan (discreteKan A)) : (∂Δ[n + 1] : SSet.{1}) ⟶ spaces.{0})
  have h := hasTrivialHomotopyGroup_of_isTruncatedObject_neg_one hA hq hlim
  obtain ⟨ev, hev⟩ := exists_evaluation hq
  exact ⟨h, q, _, ev, hlim, hev, fun B ↦ h.bijective_sphereEvaluation_comp
    spaces_arrowTarget_isCartesianFibration isFinal_onePointSpace.{0} hq hlim hev
      ((isTruncatedObject_spaces_iff 0 (discreteKan B).obj).2 (isHomotopyTruncated_zero_const B))⟩

end

end HigherToposTheory.Examples
