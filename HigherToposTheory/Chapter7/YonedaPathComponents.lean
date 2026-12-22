module

public import HigherToposTheory.Chapter1.SpacesComponents
public import HigherToposTheory.Chapter4.ClassifiedLeftFibrationColimits
public import HigherToposTheory.Chapter5.PrintedYonedaMapping
public import Mathlib.CategoryTheory.Yoneda

import all HigherToposTheory.Chapter5.CompletelyCompactPresheaves
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import HigherToposTheory.Chapter2.CovariantGeometricEquivalence
import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter4.InitialObjectDuality
import HigherToposTheory.Chapter5.PrintedPresheafEvaluation
import HigherToposTheory.Chapter7.SpacesPointClasses
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.LeftFibrationCategoricalEquivalence

/-!
# The Yoneda lemma on path components

[HTT Lemma 5.1.5.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=342)
(April 9, 2017, printed pp. 324–325) says that the Yoneda image `j(x)` corepresents the evaluation
`P(A) ⟶ spaces` at `x`. The Book states this as an equivalence of left fibrations over `P(A)`
(`printedYonedaEvaluation_corepresentable`). Here we extract its consequence for the homotopy
category: morphisms `j(x) ⟶ F` in the homotopy category of `P(A)` are the path components of
`F(x)`, naturally in `F`.

## The argument

1. The undercategory `C_{y/}` has the initial vertex `id_y`. Equivalences of left fibrations over
   `C` preserve and detect initial vertices over a given vertex of `C`, so every left fibration
   equivalent to `C_{y/}` has an initial vertex over `y`.
2. For `q : D ⟶ C` and `x` in `C`, a vertex of `D ×_C C_{x/}` over `d` is an edge `x ⟶ q(d)`, and
   an edge over `r : d ⟶ d'` is a commutative triangle. So a vertex `u : x ⟶ q(y)` is initial only
   if every class `x ⟶ q(d)` is `u` followed by `q(r)` for a unique class `r : y ⟶ d`.
3. For `D = P(A)`, `C = spaces`, the evaluation `q` at `x`, and the one-point space, this gives
   the universal point `u` of `j(x)(x)`. Classes of maps from the one-point space to a space are
   its path components (`homMk_eq_of_π₀_mk_eq`).

Naturality is part of the form of the bijection: it sends `h : j(x) ⟶ F` to the image of the
universal component under `h`, which is the component attached to the identity of `j(x)`.

## Main results

- `LeftFibrationCovariantZigzag.exists_isInitial_iff`: step 1.
- `spacesπ₀CorepresentableBy`: path components are corepresented by the one-point space.
- `nonempty_corepresentableBy_spacesπ₀_of_zigzag`: steps 1 and 2 for any functor to spaces.
- `nonempty_corepresentableBy_printedYonedaVertex`: the Yoneda lemma on path components.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open HigherToposTheory.SimplicialMap
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Initial vertices of equivalent left fibrations -/

/-- Vertices in one path component of the source of a map from a Kan complex have isomorphic images
in the homotopy category of the target. -/
private theorem nonempty_iso_of_π₀_mk_eq {F E : SSet.{u}} [F.KanComplex] (i : F ⟶ E)
    {v w : F _⦋0⦌} (h : π₀.mk v = π₀.mk w) :
    Nonempty (HomotopyCategory.mk (i.app (op ⦋0⦌) v) ≅
      HomotopyCategory.mk (i.app (op ⦋0⦌) w)) := by
  have := homotopyCategory_isGroupoid_of_kanComplex (X := F)
  rw [π₀.mk_eq_mk_iff] at h
  induction h with
  | rel a b hab =>
    obtain ⟨e⟩ := hab
    exact ⟨(mapHomotopyCategory i).mapIso (asIso (homMk e))⟩
  | refl => exact ⟨Iso.refl _⟩
  | symm _ _ _ ih => exact ih.map Iso.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.elim fun a ↦ ih₂.map fun b ↦ a ≪≫ b

private theorem quasicategory_of_leftFibrations {E S : SSet.{u}} [S.Quasicategory] {p : E ⟶ S}
    (hp : leftFibrations p) : E.Quasicategory := by
  let : InnerFibration p := (innerFibration_iff _).2 (leftFibrations_le_innerFibrations _ hp)
  exact quasicategory_of_innerFibration p

private theorem exists_isInitial_iff_of_covariantHEquivalences {S : SSet.{u}} [S.Quasicategory]
    {P Q : Over S} (f : P ⟶ Q) (hp : leftFibrations P.hom) (hq : leftFibrations Q.hom)
    (hf : covariantHEquivalences S f) (s : S _⦋0⦌) :
    (∃ v : P.left _⦋0⦌, P.hom.app (op ⦋0⦌) v = s ∧ IsInitial P.left v) ↔
      ∃ v : Q.left _⦋0⦌, Q.hom.app (op ⦋0⦌) v = s ∧ IsInitial Q.left v := by
  have := quasicategory_of_leftFibrations hp
  have := quasicategory_of_leftFibrations hq
  have hfib := (covariantHEquivalences_iff_geometric_vertexFibres f hp hq).1 hf
  have hcat : IsCategoricalEquivalence f.left :=
    (isCategoricalEquivalence_iff_categoricalEquivalences _).2
      (categoricalEquivalences_of_leftFibrations_of_vertexFibers f hp hq fun v ↦
        isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _ (hfib v))
  have hinit (v : P.left _⦋0⦌) :
      IsInitial Q.left (f.left.app (op ⦋0⦌) v) ↔ IsInitial P.left v := by
    rw [← isHInitial_iff_isInitial, ← isHInitial_iff_isInitial]
    exact isHInitial_iff_of_isCategoricalEquivalence hcat v
  constructor
  · rintro ⟨v, hv, hi⟩
    refine ⟨f.left.app (op ⦋0⦌) v, ?_, (hinit v).2 hi⟩
    rw [← hv, ← Over.w f]
    rfl
  · rintro ⟨w, hw, hi⟩
    let b : (Δ[0] : SSet.{u}) ⟶ S := SSet.const s
    have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
    have := kanComplex_pullback_of_leftFibrations Q.hom hq b
    let wF : (Δ[0] : SSet.{u}) ⟶ pullback Q.hom b :=
      pullback.lift (SSet.const w) (𝟙 _) (by rw [SSet.const_comp, hw, Category.id_comp])
    obtain ⟨c, hc⟩ := component_surjective _ (hfib b) (π₀.mk (SSet.yonedaEquiv wF))
    obtain ⟨z, rfl⟩ := π₀.mk_surjective c
    refine ⟨(pullback.fst P.hom b).app (op ⦋0⦌) z, ?_, ?_⟩
    · have h : (SSet.const z : (Δ[0] : SSet.{u}) ⟶ _) ≫ pullback.fst P.hom b ≫ P.hom =
          SSet.const s := by
        rw [pullback.condition, SSet.comp_const, SSet.comp_const]
      rw [SSet.const_comp] at h
      exact (SSet.yonedaEquiv_const _).symm.trans
        ((congrArg SSet.yonedaEquiv h).trans (SSet.yonedaEquiv_const s))
    · obtain ⟨i⟩ := nonempty_iso_of_π₀_mk_eq (pullback.fst Q.hom b)
        ((mapπ₀_mk _ z).symm.trans hc)
      have h₁ : (pullback.fst Q.hom b).app (op ⦋0⦌)
            (((Over.pullback b).map f).left.app (op ⦋0⦌) z) =
          f.left.app (op ⦋0⦌) ((pullback.fst P.hom b).app (op ⦋0⦌) z) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app
          (show ((Over.pullback b).map f).left ≫ pullback.fst Q.hom b =
            pullback.fst P.hom b ≫ f.left from pullback.lift_fst _ _ _) (op ⦋0⦌)) z
      have h₂ : (pullback.fst Q.hom b).app (op ⦋0⦌) (SSet.yonedaEquiv wF) = w := by
        rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
      rw [← hinit, ← h₁, ← isHInitial_iff_isInitial, isHInitial_iff_of_homotopyCategoryIso i, h₂,
        isHInitial_iff_isInitial]
      exact hi

/-- Equivalent left fibrations over a quasicategory have initial vertices over the same vertices
of the base. -/
theorem LeftFibrationCovariantZigzag.exists_isInitial_iff {S : SSet.{u}} [S.Quasicategory]
    {P Q : Over S} (h : LeftFibrationCovariantZigzag P Q) (s : S _⦋0⦌) :
    (∃ v : P.left _⦋0⦌, P.hom.app (op ⦋0⦌) v = s ∧ IsInitial P.left v) ↔
      ∃ v : Q.left _⦋0⦌, Q.hom.app (op ⦋0⦌) v = s ∧ IsInitial Q.left v := by
  induction h with
  | rel _ _ hfg =>
    obtain ⟨hp, hq, f, hf⟩ := hfg
    exact exists_isInitial_iff_of_covariantHEquivalences f hp hq hf s
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The undercategory of `y` has an initial vertex over `y`, the identity. -/
private theorem exists_isInitial_undercategory {C : SSet.{u}} [C.Quasicategory] (y : C _⦋0⦌) :
    ∃ v : (Over.mk (underProjection y)).left _⦋0⦌,
      (Over.mk (underProjection y)).hom.app (op ⦋0⦌) v = y ∧
        IsInitial (Over.mk (underProjection y)).left v := by
  let i := simplicialUndercategoryIsoShared (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
  refine ⟨i.inv.app (op ⦋0⦌) (pointUndercategoryIdentity y), ?_,
    IsFinal.map_iso (isInitial_pointUndercategoryIdentity y) (SSet.opFunctor.mapIso i.symm)⟩
  have h : i.inv ≫ underProjection y = joinExtensionsProjection (SSet.const y) := by
    rw [Iso.inv_comp_eq]
    exact (simplicialUndercategoryIsoShared_projection _).symm
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) _).trans
    (joinExtensionsProjection_app_identity y)

/-! ### Initial vertices of comma categories -/

private theorem underPointOfEdge_underArrow {C : SSet.{u}} {x y : C _⦋0⦌}
    (a : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (SSet.const (X := Δ[0]) x))
    (ha : a ≫ underProjection x = SSet.const y) : underPointOfEdge (underArrow a ha) = a := by
  apply (underJoin x _).injective
  apply Subtype.ext
  rw [underPointOfEdge, Equiv.apply_symm_apply]
  change (simplicialJoinStdIso.{u} 0 0).hom ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv
    ((simplicialJoinStdIso.{u} 0 0).inv ≫ (underJoin x _ a).val)) = _
  rw [Equiv.symm_apply_apply, Iso.hom_inv_id_assoc]

/-- A commutative triangle with first vertex `x` gives an edge in the undercategory of `x` over
its last side, between the vertices given by its other sides. -/
private theorem exists_underEdge_of_compStruct {C : SSet.{u}} {x y z : C _⦋0⦌} {a : Edge x y}
    {r : Edge y z} {b : Edge x z} (t : Edge.CompStruct a r b) :
    ∃ l : (Δ[1] : SSet.{u}) ⟶ simplicialUndercategory (SSet.const (X := Δ[0]) x),
      l ≫ underProjection x = SSet.yonedaEquiv.symm r.edge ∧
        stdSimplex.δ (1 : Fin 2) ≫ l = underPointOfEdge a ∧
        stdSimplex.δ (0 : Fin 2) ≫ l = underPointOfEdge b := by
  let T := (simplicialJoinStdIso.{u} 0 1).hom ≫ SSet.yonedaEquiv.symm t.simplex
  have hinl : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[1] ≫ T = SSet.const x := by
    have h : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[1] ≫ (simplicialJoinStdIso.{u} 0 1).hom =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
      rw [HigherToposTheory.simplicialJoinStdIso_inl]
      exact (congrArg stdSimplex.map (by decide)).trans (Functor.map_comp _ _ _)
    dsimp only [T]
    rw [← Category.assoc, h, Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, t.d₂,
      stdSimplex.δ_comp_yonedaEquiv_symm, a.src_eq, SSet.yonedaEquiv_symm_zero]
  have hface (i : Fin 2) {w : C _⦋0⦌} (e : Edge x w) (he : C.δ i.succ t.simplex = e.edge) :
      stdSimplex.δ i ≫ (underJoin x Δ[1]).symm ⟨T, hinl⟩ = underPointOfEdge e := by
    apply (underJoin x _).injective
    apply Subtype.ext
    rw [underPointOfEdge, Equiv.apply_symm_apply, simplicialUndercategoryHomEquiv_naturality,
      Equiv.apply_symm_apply]
    have h := prefixedPointCoface.{u} i
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp] at h
    dsimp only [T]
    rw [← Category.assoc, ← h, Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, he]
  refine ⟨(underJoin x Δ[1]).symm ⟨T, hinl⟩, ?_, hface 1 a t.d₂, hface 0 b t.d₁⟩
  rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply, ← prefixedPointFreeEdge]
  dsimp only [T]
  rw [Category.assoc, Iso.inv_hom_id_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, t.d₀]

/-- Let `q : D ⟶ C`. If `D ×_C C_{x/}` has an initial vertex over `y`, then it is given by an edge
`x ⟶ q(y)` such that every class `x ⟶ q(d)` factors through it by the image of a unique class
`y ⟶ d`. -/
private theorem exists_universal_of_isInitial {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (q : D ⟶ C) (x : C _⦋0⦌) (y : D _⦋0⦌)
    (h : ∃ v : (pullback (underProjection x) q) _⦋0⦌,
      (pullback.snd (underProjection x) q).app (op ⦋0⦌) v = y ∧
        IsInitial (pullback (underProjection x) q) v) :
    ∃ u : HomotopyCategory.mk x ⟶ HomotopyCategory.mk (q.app (op ⦋0⦌) y),
      ∀ d : D _⦋0⦌, Function.Bijective
        fun r : HomotopyCategory.mk y ⟶ HomotopyCategory.mk d ↦
          (u ≫ (mapHomotopyCategory q).map r :
            HomotopyCategory.mk x ⟶ HomotopyCategory.mk (q.app (op ⦋0⦌) d)) := by
  obtain ⟨v, rfl, hv⟩ := h
  let E := pullback (underProjection x) q
  let pr : E ⟶ D := pullback.snd _ _
  let fs : E ⟶ simplicialUndercategory (SSet.const (X := Δ[0]) x) := pullback.fst _ _
  have := quasicategory_of_leftFibrations (leftFibrations.pullback_snd _ q
    ((isLeftFibration_iff_leftFibrations _).1
      (isLeftFibration_simplicialUndercategoryProjection (SSet.const (X := Δ[0]) x))))
  have hpt (w : E _⦋0⦌) : (SSet.const w ≫ fs : (Δ[0] : SSet.{u}) ⟶ _) ≫ underProjection x =
      SSet.const (q.app (op ⦋0⦌) (pr.app (op ⦋0⦌) w)) := by
    rw [Category.assoc, pullback.condition, SSet.const_comp]
    rfl
  let arrow (w : E _⦋0⦌) : Edge x (q.app (op ⦋0⦌) (pr.app (op ⦋0⦌) w)) :=
    underArrow (SSet.const w ≫ fs) (hpt w)
  -- An edge of the comma category is a commutative triangle.
  have htri {w w' : E _⦋0⦌} (e : Edge w w') :
      homMk (arrow w) ≫ homMk ((e.map pr).map q) = homMk (arrow w') := by
    let l := SSet.yonedaEquiv.symm e.edge ≫ fs
    have h₀ : stdSimplex.δ (1 : Fin 2) ≫ l = SSet.const w ≫ fs := by
      rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq,
        SSet.yonedaEquiv_symm_zero]
    have h₁ : stdSimplex.δ (0 : Fin 2) ≫ l = SSet.const w' ≫ fs := by
      rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq,
        SSet.yonedaEquiv_symm_zero]
    have t := underArrow_triangle l ((e.map pr).map q)
      (by
        rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.yonedaEquiv_symm_comp,
          SSet.yonedaEquiv_symm_comp]
        rfl)
      (by rw [h₀, hpt]) (by rw [h₁, hpt])
    have eq := HomotopyCategory.homMk_comp_homMk t
    simpa only [h₀, h₁] using eq
  -- Every arrow `x ⟶ q(d)` is a vertex of the comma category.
  have hvert {d : D _⦋0⦌} (a : Edge x (q.app (op ⦋0⦌) d)) :
      ∃ w : E _⦋0⦌, pr.app (op ⦋0⦌) w = d ∧ SSet.const w ≫ fs = underPointOfEdge a := by
    let m : (Δ[0] : SSet.{u}) ⟶ E := pullback.lift (underPointOfEdge a) (SSet.const d)
      ((underPointOfEdge_projection a).trans (SSet.const_comp d q).symm)
    refine ⟨SSet.yonedaEquiv m, ?_, ?_⟩
    · rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, SSet.yonedaEquiv_const]
    · exact (congrArg (· ≫ fs) ((SSet.yonedaEquiv_symm_zero _).symm.trans
        (SSet.yonedaEquiv.symm_apply_apply m))).trans (pullback.lift_fst _ _ _)
  have harrow {w : E _⦋0⦌} (a : Edge x (q.app (op ⦋0⦌) (pr.app (op ⦋0⦌) w)))
      (h : SSet.const w ≫ fs = underPointOfEdge a) : arrow w = a := by
    have : ∀ (m : (Δ[0] : SSet.{u}) ⟶ _) (hm : m ≫ underProjection x = _),
        m = underPointOfEdge a → underArrow m hm = a := by
      rintro _ _ rfl
      exact underArrow_pointOfEdge a
    exact this _ _ h
  refine ⟨homMk (arrow v), fun d ↦ ⟨fun r r' hr ↦ ?_, fun g ↦ ?_⟩⟩
  · obtain ⟨r, rfl⟩ := exists_edge_of_homotopyCategory_hom r
    obtain ⟨r', rfl⟩ := exists_edge_of_homotopyCategory_hom r'
    change Edge (pr.app (op ⦋0⦌) v) d at r r'
    obtain ⟨a, ha⟩ := exists_edge_of_homotopyCategory_hom
      (homMk (arrow v) ≫ (mapHomotopyCategory q).map (homMk r))
    change Edge x (q.app (op ⦋0⦌) d) at a
    obtain ⟨w, rfl, hw⟩ := hvert a
    have lift (r : Edge (pr.app (op ⦋0⦌) v) (pr.app (op ⦋0⦌) w))
        (h : homMk (arrow v) ≫ homMk (r.map q) = homMk a) : ∃ e : Edge v w, e.map pr = r := by
      obtain ⟨t⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq h
      obtain ⟨l, hl, hl₀, hl₁⟩ := exists_underEdge_of_compStruct t
      let m : (Δ[1] : SSet.{u}) ⟶ E := pullback.lift l (SSet.yonedaEquiv.symm r.edge)
        (hl.trans (SSet.yonedaEquiv_symm_comp _ _).symm)
      have hv' : SSet.const v ≫ fs = underPointOfEdge (arrow v) :=
        (underPointOfEdge_underArrow _ (hpt v)).symm
      have hm (i : Fin 2) (z : E _⦋0⦌) (h₁ : stdSimplex.δ i ≫ l = SSet.const z ≫ fs)
          (h₂ : D.δ i r.edge = pr.app (op ⦋0⦌) z) : E.δ i (SSet.yonedaEquiv m) = z := by
        rw [← stdSimplex.yonedaEquiv_δ_comp]
        apply SSet.yonedaEquiv.symm.injective
        rw [Equiv.symm_apply_apply, SSet.yonedaEquiv_symm_zero]
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst]
          exact h₁
        · rw [Category.assoc, pullback.lift_snd, stdSimplex.δ_comp_yonedaEquiv_symm, h₂,
            SSet.yonedaEquiv_symm_zero, SSet.const_comp]
      refine ⟨Edge.mk (SSet.yonedaEquiv m) (hm 1 v (hl₀.trans hv'.symm) r.src_eq)
        (hm 0 w (hl₁.trans hw.symm) r.tgt_eq), Edge.ext ?_⟩
      change pr.app (op ⦋1⦌) (SSet.yonedaEquiv m) = r.edge
      rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
    obtain ⟨e, rfl⟩ := lift r ha.symm
    obtain ⟨e', rfl⟩ := lift r' ((hr.symm.trans ha.symm))
    obtain ⟨hi⟩ := ((isHInitial_iff_isInitial v).2 hv).isInitial_homotopyCategory
    exact congrArg (mapHomotopyCategory pr).map (hi.hom_ext (homMk e) (homMk e'))
  · obtain ⟨a, rfl⟩ := exists_edge_of_homotopyCategory_hom g
    change Edge x (q.app (op ⦋0⦌) d) at a
    obtain ⟨w, rfl, hw⟩ := hvert a
    obtain ⟨e, h₁, h₀⟩ := hv.exists_hom w
    exact ⟨homMk ((Edge.mk e h₁ h₀).map pr), (htri (Edge.mk e h₁ h₀)).trans
      (congrArg homMk (harrow a hw))⟩

/-! ### Path components -/

/-- Path components of spaces are corepresented by the one-point space, by evaluation at its
point. -/
def spacesπ₀CorepresentableBy :
    spacesπ₀.{u}.CorepresentableBy (HomotopyCategory.mk (spaces.ofKan onePointSpace)) where
  homEquiv {x} := Equiv.ofBijective
    (fun f ↦ spacesπ₀.map f (π₀.mk (X := onePointSpace.{u}.obj) PUnit.unit)) (by
      induction x using SSet.HomotopyCategory.rec with | mk x
      constructor
      · intro f g h
        obtain ⟨f, rfl⟩ := exists_edge_of_homotopyCategory_hom f
        obtain ⟨g, rfl⟩ := exists_edge_of_homotopyCategory_hom g
        exact homMk_eq_of_π₀_mk_eq f g h
      · intro c
        obtain ⟨b, rfl⟩ := π₀.mk_surjective c
        obtain ⟨e, he⟩ := exists_edge_onePointSpace x b
        exact ⟨homMk e, congrArg π₀.mk he⟩)
  homEquiv_comp g f := by
    exact ConcreteCategory.congr_hom (spacesπ₀.map_comp f g) _

/-- The vertex classifying pointed spaces is the one-point space. -/
private theorem onePointSpaceVertex_eq :
    onePointSpaceVertex.{u} = SSet.const (spaces.ofKan onePointSpace.{u}) := by
  rw [← SSet.yonedaEquiv_symm_zero]
  rfl

/-- Let `q : D ⟶ spaces` be a functor whose left fibration of points is equivalent to the
undercategory of `y`. Then `y` corepresents the path components of `q` on the homotopy category
of `D`. -/
theorem nonempty_corepresentableBy_spacesπ₀_of_zigzag {D : SSet.{u + 1}} [D.Quasicategory]
    (q : D ⟶ spaces.{u}) (y : D _⦋0⦌)
    (h : LeftFibrationCovariantZigzag
      (Over.mk (simplicialUndercategoryProjection (SSet.const y : Δ[0] ⟶ D)))
      (Over.mk (pullback.snd pointedSpacesProjection q))) :
    Nonempty ((mapHomotopyCategory q ⋙ spacesπ₀).CorepresentableBy (HomotopyCategory.mk y)) := by
  have h' := (h.exists_isInitial_iff y).1 (exists_isInitial_undercategory y)
  have h'' : ∀ p : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u},
      p = SSet.const (spaces.ofKan onePointSpace.{u}) →
      (∃ v : (pullback (simplicialUndercategoryProjection p) q) _⦋0⦌,
        (pullback.snd (simplicialUndercategoryProjection p) q).app (op ⦋0⦌) v = y ∧
          IsInitial (pullback (simplicialUndercategoryProjection p) q) v) →
      ∃ v : (pullback (underProjection (spaces.ofKan onePointSpace.{u})) q) _⦋0⦌,
        (pullback.snd (underProjection (spaces.ofKan onePointSpace.{u})) q).app (op ⦋0⦌) v = y ∧
          IsInitial (pullback (underProjection (spaces.ofKan onePointSpace.{u})) q) v := by
    rintro _ rfl h
    exact h
  obtain ⟨u, hu⟩ := exists_universal_of_isInitial q _ y (h'' _ onePointSpaceVertex_eq h')
  exact ⟨{
    homEquiv {d} := (Equiv.ofBijective _ (hu (HomotopyCategory.objEquiv d))).trans
      spacesπ₀CorepresentableBy.homEquiv
    homEquiv_comp g f := by
      change spacesπ₀CorepresentableBy.homEquiv (u ≫ (mapHomotopyCategory q).map (f ≫ g)) =
        spacesπ₀.map ((mapHomotopyCategory q).map g)
          (spacesπ₀CorepresentableBy.homEquiv (u ≫ (mapHomotopyCategory q).map f))
      rw [← spacesπ₀CorepresentableBy.homEquiv_comp, Functor.map_comp]
      exact congrArg _ (Category.assoc _ _ _).symm }⟩

/-- **The Yoneda lemma on path components** (HTT Lemma 5.1.5.2). In the homotopy category of
`P(A)` the Yoneda image `j(x)` corepresents the functor sending a presheaf `F` to the path
components of its value `F(x)`. The bijection sends the identity of `j(x)` to a universal
component of `j(x)(x)` and a morphism `h : j(x) ⟶ F` to the image of this component under `h`. -/
theorem nonempty_corepresentableBy_printedYonedaVertex {A : SSet.{u}} (x : A _⦋0⦌) :
    Nonempty ((mapHomotopyCategory (evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}) ⋙
      spacesπ₀).CorepresentableBy (HomotopyCategory.mk (printedYonedaVertex x))) := by
  let : (printedPresheaves A).Quasicategory := functorSimplicialSet_quasicategory _ _
  exact nonempty_corepresentableBy_spacesπ₀_of_zigzag _ _
    (printedYonedaEvaluation_corepresentable x)

end

end HigherToposTheory
