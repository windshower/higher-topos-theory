module

public import HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter4.FiniteColimits

import HigherToposTheory.Chapter5.UndercategoryFilteredColimits
import HigherToposTheory.Chapter5.PresheafSequentialColimits

import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter4.RightAnodyneJoins
import HigherToposTheory.Chapter4.CofinalPushouts
import all HigherToposTheory.Chapter5.LocallySmallQuasicategories
import HigherToposTheory.Chapter4.LeftFibrationColimitCones
import all HigherToposTheory.Chapter6.ArrowPullbacks
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import LeanFormalizations.Quasicategories.MappingSpaceCylinderComparison

/-!
# Small colimits in strongly saturated undercategories

[HTT Lemma 5.5.4.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=496).
Adjoin the identity of the base object to the given undercategory diagram. The
resulting shape is weakly contractible, and its target cone is the join
transpose of the given cocone. Pointwise colimit detection then applies to
its arrow diagram.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

namespace HigherToposTheory
namespace LocalEquivalences

universe u w

noncomputable section

set_option backward.isDefEq.respectTransparency false

local notation "join" => LeanFormalizations.Quasicategories.simplicialJoin
local notation "joinInl" => LeanFormalizations.Quasicategories.simplicialJoinInl
local notation "joinInr" => LeanFormalizations.Quasicategories.simplicialJoinInr
local notation "joinMap" => LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map

private abbrev Point := (Δ[0] : SSet.{u})
private abbrev Interval := (Δ[1] : SSet.{u})
private abbrev UnderPoint {C : SSet.{u}} (c : C _⦋0⦌) :=
  simplicialUndercategory (SSet.const (X := Point) c)

private abbrev point : Point.{u} _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

/-- The actual arrow associated to a vertex of the literal undercategory of `c`. -/
@[expose]
def undercategoryEdge {C : SSet.{u}} {c : C _⦋0⦌} (x : (simplicialUndercategory (SSet.const (X := Δ[0]) c)) _⦋0⦌) :
    (Δ[1] : SSet.{u}) ⟶ C :=
  (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
    (simplicialUndercategoryVertexEquiv (SSet.const c) x).val

/-- The edge read from the undercategory has the specified source. -/
@[simp]
theorem undercategoryEdge_source {C : SSet.{u}} {c : C _⦋0⦌} (x : (simplicialUndercategory (SSet.const (X := Δ[0]) c)) _⦋0⦌) :
    stdSimplex.δ (1 : Fin 2) ≫ undercategoryEdge x = SSet.const c := by
  rw [undercategoryEdge, ← Category.assoc]
  have h : stdSimplex.δ (1 : Fin 2) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv = joinInl Point Point := by
    apply (Iso.comp_inv_eq _).2
    exact LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl.symm
  rw [h]
  exact (simplicialUndercategoryVertexEquiv (SSet.const c) x).property

/-- The full subcategory of the literal undercategory on arrows in `S`. -/
def undercategoryOfEdges {C : SSet.{u}} (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) (c : C _⦋0⦌) :
    (simplicialUndercategory (SSet.const (X := Δ[0]) c)).Subcomplex :=
  fullSubcategory _ (fun x ↦ undercategoryEdge (SSet.HomotopyCategory.objEquiv x) ∈ S)

@[simp]
theorem mem_undercategoryOfEdges_vertex {C : SSet.{u}} {S : Set ((Δ[1] : SSet.{u}) ⟶ C)}
    {c : C _⦋0⦌} (x : (simplicialUndercategory (SSet.const (X := Δ[0]) c)) _⦋0⦌) :
    x ∈ (undercategoryOfEdges S c).obj (op ⦋0⦌) ↔ undercategoryEdge x ∈ S := by
  unfold undercategoryOfEdges
  rw [mem_fullSubcategory_obj_zero]
  change undercategoryEdge (SSet.HomotopyCategory.objEquiv
    (SSet.HomotopyCategory.objEquiv.symm x)) ∈ S ↔ _
  rw [Equiv.apply_symm_apply]

private abbrev underToArrows {C : SSet.{u}} (c : C _⦋0⦌) :
    UnderPoint c ⟶ (ihom Interval).obj C :=
  (simplicialUndercategoryIsoShared (SSet.const c)).hom ≫
    pointUndercategoryToFixedSourceArrows c ≫ fixedSourceArrowsInclusion c

private theorem underToArrows_source {C : SSet.{u}} (c : C _⦋0⦌) :
    underToArrows c ≫ arrowEndpoint C 0 = SSet.const c := by
  unfold underToArrows fixedSourceArrowsInclusion
  rw [Category.assoc, Category.assoc, pullback.condition]
  simp [SSet.comp_const]

private theorem underToArrows_target {C : SSet.{u}} (c : C _⦋0⦌) :
    underToArrows c ≫ arrowEndpoint C 1 = simplicialUndercategoryProjection (SSet.const c) := by
  change ((simplicialUndercategoryIsoShared (SSet.const c)).hom ≫
    pointUndercategoryToFixedSourceArrows c) ≫ fixedSourceArrowsTarget c = _
  rw [Category.assoc, pointUndercategoryToFixedSourceArrows_target]
  exact simplicialUndercategoryIsoShared_projection _

private theorem edgeAt_curry {C T : SSet.{u}} (f : Interval ⊗ T ⟶ C) (v : T _⦋0⦌) :
    edgeOfArrowVertex ((curry f).app (op ⦋0⦌) v) =
      lift (𝟙 Interval) (SSet.const v) ≫ f := by
  rw [edgeOfArrowVertex, ← SSet.yonedaEquiv_symm_comp, uncurry_natural_left,
    uncurry_curry, ← Category.assoc, SSet.yonedaEquiv_symm_zero]
  congr 1

private theorem underToArrows_edge {C : SSet.{u}} {c : C _⦋0⦌}
    (x : (UnderPoint c) _⦋0⦌) :
    edgeOfArrowVertex ((underToArrows c).app (op ⦋0⦌) x) = undercategoryEdge x := by
  let a : Point ⟶ UnderPoint c := SSet.yonedaEquiv.symm x
  let b := a ≫ (simplicialUndercategoryIsoShared (SSet.const c)).hom
  have hx : SSet.yonedaEquiv (a ≫ underToArrows c) = (underToArrows c).app (op ⦋0⦌) x := by
    change SSet.yonedaEquiv (SSet.yonedaEquiv.symm x ≫ underToArrows c) = _
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [← hx]
  unfold edgeOfArrowVertex undercategoryEdge
  rw [Equiv.symm_apply_apply]
  change lift (𝟙 Interval) (stdSimplex.isTerminalObj₀.from Interval) ≫
    uncurry ((b ≫ pointUndercategoryToFixedSourceArrows c) ≫ fixedSourceArrowsInclusion c) = _
  rw [← fixedSourceArrowsHomEquiv_uncurry, pointUndercategoryToFixedSourceArrows_computation,
    ← Category.assoc]
  let e := (simplicialJoinUnderLeftAdjunction Point).homEquiv Point (Under.mk (SSet.const c))
  have ht := simplicialJoinUnderLeft_homEquiv_app_right (e.symm b) (op ⦋0⦌)
    (SSet.yonedaEquiv (𝟙 Point))
  change ((e (e.symm b)).app (op ⦋0⦌) _).right = _ at ht
  rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply, ← prod_id,
    CategoryTheory.Functor.map_id, Category.id_comp] at ht
  have hb : (e.symm b).right = (simplicialUndercategoryVertexEquiv (SSet.const c) x).val := by
    rw [← ht]
    change ((a ≫ (simplicialUndercategoryIsoShared (SSet.const c)).hom).app (op ⦋0⦌)
      (SSet.yonedaEquiv (𝟙 Point))).right = _
    have ha : a.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 Point)) = x := by
      rw [← SSet.yonedaEquiv_comp, Category.id_comp]
      exact Equiv.apply_symm_apply _ _
    rw [NatTrans.comp_app, comp_apply, ha, simplicialUndercategoryIsoShared_hom_app_right,
      simplicialUndercategoryVertexEquiv_apply_val, simplicialUndercategoryHomEquiv_stdSimplex_right,
      Equiv.apply_symm_apply]
  have h : lift (𝟙 Interval) (stdSimplex.isTerminalObj₀.from Interval) ≫
      cylinderToPrefixPointJoin 0 = (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv := by
    let e := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0
    have he : (lift (𝟙 Interval) (stdSimplex.isTerminalObj₀.from Interval) ≫
        cylinderToPrefixPointJoin 0) ≫ e.hom = 𝟙 _ := by
      change (_ ≫ _) ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom = _
      rw [Category.assoc, cylinderToPrefixPointJoin_zero_comp_std, lift_fst]
    exact ((Iso.eq_comp_inv e).2 he).trans (Category.id_comp _)
  change (lift (𝟙 Interval) (stdSimplex.isTerminalObj₀.from Interval) ≫
    cylinderToPrefixPointJoin 0) ≫ (e.symm b).right = _
  rw [hb, h]

private theorem eval_eq_endpoint (C : SSet.{u}) (i : Fin 2) :
    evalAtVertex (stdSimplex.obj₀Equiv.symm i) C = arrowEndpoint C i := by
  rfl

private theorem colimit_of_arrowEndpoints {C K : SSet.{u}} [C.Quasicategory]
    (q : simplicialRightCone K ⟶ (ihom Interval).obj C)
    (h : ∀ i, IsColimitDiagram (q ≫ arrowEndpoint C i)) : IsColimitDiagram q := by
  have he (s : Interval.{u} _⦋0⦌) : IsColimitDiagram (q ≫ evalAtVertex s C) := by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
    rw [eval_eq_endpoint]
    exact h i
  exact (isColimitDiagram_functorSimplicialSet_iff q
    (fun s ↦ ⟨q ≫ evalAtVertex s C, (Category.assoc _ _ _).symm, he s⟩)).2 he

private theorem arrowColimit_of_sliceColimit {C K : SSet.{u}} [C.Quasicategory]
    {c : C _⦋0⦌} {q : simplicialRightCone K ⟶ UnderPoint c}
    (hK : IsWeaklyContractible K) (hq : IsColimitDiagram q) :
    IsColimitDiagram (q ≫ underToArrows c) := by
  apply colimit_of_arrowEndpoints
  intro i
  fin_cases i
  · change IsColimitDiagram ((q ≫ underToArrows c) ≫ arrowEndpoint C 0)
    rw [Category.assoc, underToArrows_source, SSet.comp_const]
    exact isColimitDiagram_const_of_isWeaklyContractible hK c
  · change IsColimitDiagram ((q ≫ underToArrows c) ≫ arrowEndpoint C 1)
    rw [Category.assoc, underToArrows_target]
    exact (isColimitDiagram_iff_comp_of_isLeftFibration _ (isLeftFibration_simplicialUndercategoryProjection _)
      hK q).1 hq

/-! ### The identity at the added vertex -/

private abbrev identities (C : SSet.{u}) : C ⟶ (ihom Interval).obj C :=
  curry (snd Interval C)

private theorem identities_edge {C : SSet.{u}} (x : C _⦋0⦌) :
    edgeOfArrowVertex ((identities C).app (op ⦋0⦌) x) = SSet.const x := by
  rw [identities, edgeAt_curry, lift_snd]

private theorem identities_endpoint (C : SSet.{u}) (i : Fin 2) :
    identities C ≫ arrowEndpoint C i = 𝟙 C := by
  rw [identities, curry_arrowEndpoint]
  simp [leftCylinderEndpoint]

private theorem emptySimplex {d : SimplexCategoryᵒᵖ} (x : (⊥_ SSet.{u}).obj d) : False :=
  PEmpty.elim ((initial.to ((Functor.const _).obj (PEmpty : Type u))).app d x)

private theorem smallInitial : FunctorToTypes.Small.{w} (⊥_ SSet.{u}) := by
  intro d
  exact small_of_injective (f := fun _ ↦ (PUnit.unit : PUnit.{1})) (fun x _ _ ↦ (emptySimplex x).elim)

private theorem initialIdentity_mem {C : SSet.{u}} [C.Quasicategory]
    {S : Set (Interval.{u} ⟶ C)} (hS : IsStronglySaturated.{u,w} S)
    {i : C _⦋0⦌} (hi : IsInitial C i) : (SSet.const i : Interval ⟶ C) ∈ S := by
  let q : simplicialRightCone (⊥_ SSet.{u}) ⟶ (ihom Interval).obj C :=
    SSet.const i ≫ identities C
  have hq : IsColimitDiagram q := by
    apply colimit_of_arrowEndpoints
    intro j
    change IsColimitDiagram ((SSet.const i ≫ identities C) ≫ arrowEndpoint C j)
    rw [Category.assoc, identities_endpoint, Category.comp_id]
    apply (isColimitDiagram_iff_isInitial_of_isInitial (initialIsInitial (C := SSet.{u})) _).2
    simpa only [SSet.comp_const, SSet.yonedaEquiv_const] using hi
  have h := hS.colimit (q := q) smallInitial hq (fun x ↦ (emptySimplex x).elim)
  have hc : SSet.yonedaEquiv
      (SSet.yonedaEquiv.symm (simplicialRightConeVertex (⊥_ SSet.{u})) ≫ SSet.const i) = i := by
    rw [SSet.comp_const, SSet.yonedaEquiv_const]
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hc
  simpa only [q, NatTrans.comp_app, comp_apply, hc, identities_edge] using h

private abbrev toPoint (K : SSet.{u}) : K ⟶ Point :=
  stdSimplex.isTerminalObj₀.from K

private def spanCollapse : (Λ[2, 0] : SSet.{u}) ⟶ Interval :=
  horn₂₀.isPushout.desc (toPoint Interval ≫ stdSimplex.δ 1) (𝟙 Interval) (by
    rw [← Category.assoc, Category.comp_id, stdSimplex.isTerminalObj₀.hom_ext
      (stdSimplex.δ 1 ≫ toPoint Interval) (𝟙 Point), Category.id_comp])

private theorem spanCollapse_first :
    horn₂₀.ι₀₁ ≫ spanCollapse.{u} = toPoint Interval ≫ stdSimplex.δ 1 :=
  horn₂₀.isPushout.inl_desc _ _ _

private theorem spanCollapse_second : horn₂₀.ι₀₂ ≫ spanCollapse.{u} = 𝟙 Interval :=
  horn₂₀.isPushout.inr_desc _ _ _

private theorem spanCollapse_cofinal : IsCofinal spanCollapse.{u} := by
  have h : IsPushout SSet.horn₂₀.ι₀₁ (toPoint Interval.{u}) spanCollapse (stdSimplex.δ 1) := by
    refine IsPushout.of_top ?_ spanCollapse_first horn₂₀.isPushout.flip
    rw [spanCollapse_second, stdSimplex.isTerminalObj₀.hom_ext
      (stdSimplex.δ 1 ≫ toPoint Interval) (𝟙 Point)]
    exact IsPushout.of_vert_isIso ⟨by simp⟩
  let : Mono SSet.horn₂₀.ι₀₁.{u} :=
    CategoryTheory.mono_of_mono_fac (show SSet.horn₂₀.ι₀₁ ≫ Λ[2, 0].ι = stdSimplex.δ 2 from rfl)
  exact isCofinal_of_isPushout_of_mono_top h
    ((isCofinal_terminal_iff_isWeaklyContractible _).2 (isWeaklyContractible_stdSimplex ⦋1⦌))

private abbrev intervalCocone : join Interval.{u} Point ⟶ Interval :=
  (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).hom ≫ stdSimplex.σ 1

private theorem intervalCocone_isColimit {C : SSet.{u}} [C.Quasicategory] (f : Interval ⟶ C) :
    IsColimitDiagram (intervalCocone ≫ f) := by
  apply (isColimitDiagram_restrict_iff isCofinal_terminalEndpoint _).2
  have hr :
      joinMap (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 Point.{u}) ≫ intervalCocone =
        SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
    rw [intervalCocone, ← Category.assoc]
    have hn := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{u}
      (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)
    rw [CategoryTheory.Functor.map_id] at hn
    change (joinMap (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ×ₘ 𝟙 Point) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).hom) ≫ _ = _
    rw [hn, Category.assoc]
    change (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫
      stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)) ≫
      stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) = _
    rw [← CategoryTheory.Functor.map_comp]
    have hc : stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌) ≫ SimplexCategory.σ 1) =
          (SSet.const (stdSimplex.obj₀Equiv.symm 1) : Interval.{u} ⟶ Interval) := by
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.ext
      intro j
      fin_cases j <;> rfl
    rw [hc, SSet.comp_const]
  change IsColimitDiagram
    (joinMap (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 Point) ≫ intervalCocone ≫ f)
  rw [← Category.assoc, hr, SSet.const_comp]
  exact isColimitDiagram_const_of_isWeaklyContractible (isWeaklyContractible_stdSimplex ⦋0⦌) _

private theorem identitySquare_projection :
    fiberCofiberSquareShapeIso.{u}.inv ≫ cospanConeProductIso.hom ≫ fst Interval Interval =
      joinMap (spanCollapse ×ₘ 𝟙 Point) ≫ intervalCocone := by
  have fold (leg : Interval ⟶ (Λ[2, 0] : SSet.{u})) :
      spanCoconeTriangle leg ≫ joinMap (spanCollapse ×ₘ 𝟙 Point) ≫ intervalCocone =
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).inv ≫
          joinMap ((leg ≫ spanCollapse) ×ₘ 𝟙 Point) ≫ intervalCocone := by
    change (_ ≫ joinMap (leg ×ₘ 𝟙 Point)) ≫ _ = _
    simp only [Category.assoc, ← CategoryTheory.Functor.map_comp_assoc, prod_comp, Category.id_comp]
  have foldFirst : (toPoint Interval ≫ stdSimplex.δ (1 : Fin 2) : Interval.{u} ⟶ Interval) =
      stdSimplex.map (SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2)) := by
    rw [CategoryTheory.Functor.map_comp]
    exact congrArg (· ≫ stdSimplex.δ (1 : Fin 2)) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have fstTriangle (i : Fin 2) :
      squareTriangle.{u} i ≫ fst Interval Interval = stdSimplex.σ i := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro j
    fin_cases i <;> fin_cases j <;> rfl
  apply isPushout_spanCocone.hom_ext
  · have h : spanCoconeTriangle SSet.horn₂₀.ι₀₁ ≫ fiberCofiberSquareShapeIso.inv =
          cospanConeTriangle SSet.horn₂₂.ι₀₂ := by
      rw [← fiberCofiberSquareShapeIso_first_triangle, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← Category.assoc (spanCoconeTriangle _) fiberCofiberSquareShapeIso.inv, h,
      ← Category.assoc, cospanConeProductIso_triangleZero, fstTriangle, fold, spanCollapse_first,
      foldFirst, intervalCocone]
    have hn := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{u}
      (SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)
    rw [CategoryTheory.Functor.map_id] at hn
    change stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).inv ≫
        joinMap (stdSimplex.map (SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2)) ×ₘ
          𝟙 Point) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).hom ≫
        stdSimplex.map (SimplexCategory.σ (1 : Fin 2))
    rw [← Category.assoc (joinMap _), hn, Category.assoc _ (stdSimplex.map _),
      Iso.inv_hom_id_assoc, ← CategoryTheory.Functor.map_comp]
    exact congrArg SSet.stdSimplex.map (by decide)
  · have h : spanCoconeTriangle SSet.horn₂₀.ι₀₂ ≫ fiberCofiberSquareShapeIso.inv =
          cospanConeTriangle SSet.horn₂₂.ι₁₂ := by
      rw [← fiberCofiberSquareShapeIso_second_triangle, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← Category.assoc (spanCoconeTriangle _) fiberCofiberSquareShapeIso.inv, h,
      ← Category.assoc, cospanConeProductIso_triangleOne, fstTriangle, fold, spanCollapse_second]
    have hi : joinMap (𝟙 Interval ×ₘ 𝟙 Point.{u}) = 𝟙 _ :=
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_id _
    rw [hi, Category.id_comp, intervalCocone, Iso.inv_hom_id_assoc]

private theorem identitySquare_colimit {C : SSet.{u}} [C.Quasicategory] (f : Interval ⟶ C) :
    IsColimitDiagram (arrowCoherentPushoutSquare (f ≫ identities C)) := by
  have hs : arrowCoherentPushoutSquare (f ≫ identities C) =
      (fiberCofiberSquareShapeIso.inv ≫ cospanConeProductIso.hom ≫ fst Interval Interval) ≫ f := by
    rw [arrowCoherentPushoutSquare, arrowCoherentSquare_eq, identities, uncurry_natural_left,
      uncurry_curry]
    simp only [Category.assoc]
    change _ ≫ _ ≫ (β_ Interval Interval).hom ≫ (Interval ◁ f) ≫ snd Interval C = _
    rw [whiskerLeft_snd, braiding_hom_snd_assoc]
  rw [hs, identitySquare_projection, Category.assoc]
  exact (isColimitDiagram_restrict_iff spanCollapse_cofinal _).1 (intervalCocone_isColimit f)

private theorem identity_mem {C : SSet.{u}} [C.Quasicategory]
    {S : Set (Interval.{u} ⟶ C)} (hS : IsStronglySaturated.{u,w} S)
    (hInit : HasInitialObject C) (c : C _⦋0⦌) : (SSet.const c : Interval ⟶ C) ∈ S := by
  obtain ⟨i, hi⟩ := hInit
  obtain ⟨e, hs, ht⟩ := hi.exists_hom c
  let f : Interval ⟶ C := SSet.yonedaEquiv.symm e
  have hs' : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = i := by
    rw [← SSet.yonedaEquiv_const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)),
      ← SSet.yonedaEquiv_comp, ← stdSimplex.δ_one_eq_const, stdSimplex.yonedaEquiv_δ_comp,
      show f = SSet.yonedaEquiv.symm e from rfl, Equiv.apply_symm_apply]
    exact hs
  have ht' : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = c := by
    rw [← SSet.yonedaEquiv_const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)),
      ← SSet.yonedaEquiv_comp, ← stdSimplex.δ_zero_eq_const, stdSimplex.yonedaEquiv_δ_comp,
      show f = SSet.yonedaEquiv.symm e from rfl, Equiv.apply_symm_apply]
    exact ht
  have hstart : edgeOfArrowVertex ((f ≫ identities C).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0)) ∈ S := by
    simpa only [NatTrans.comp_app, comp_apply, identities_edge, hs'] using initialIdentity_mem hS hi
  simpa only [NatTrans.comp_app, comp_apply, identities_edge, ht'] using
    hS.pushout (identitySquare_colimit f) hstart

/-! ### Adding the base point to the diagram -/

private abbrev collapsePoints : join Point.{u} Point ⟶ Point :=
  stdSimplex.isTerminalObj₀.from _

private def repeatPoint (T : SSet.{u}) :
    join Point (join Point T) ⟶ join Point T :=
  (simplicialJoinAssociator Point Point T).inv ≫
    joinMap (collapsePoints ×ₘ 𝟙 T)

private theorem repeatPoint_left (T : SSet.{u}) :
    joinInl Point (join Point T) ≫ repeatPoint T =
      joinInl Point T := by
  have h :
      joinInl Point (join Point T) ≫ (simplicialJoinAssociator Point Point T).inv =
        joinInl Point Point ≫ joinInl (join Point Point) T := by
    symm
    apply (Iso.eq_comp_inv _).2
    rw [Category.assoc, simplicialJoinInl_comp_associator, LeanFormalizations.Quasicategories.simplicialJoinInl_naturality,
      Category.id_comp]
  rw [repeatPoint, ← Category.assoc, h, Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInl_naturality,
    ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
      (joinInl Point Point ≫ collapsePoints) (𝟙 Point), Category.id_comp]

private theorem repeatPoint_right (T : SSet.{u}) :
    joinInr Point (join Point T) ≫ repeatPoint T = 𝟙 _ := by
  have h :
      joinInr Point (join Point T) ≫ (simplicialJoinAssociator Point Point T).inv =
        joinMap (joinInr Point Point ×ₘ 𝟙 T) :=
    ((Iso.eq_comp_inv _).2 (simplicialJoinMapInr_comp_associator _ _ _)).symm
  rw [repeatPoint, ← Category.assoc, h, ← Functor.map_comp, prod_comp,
    stdSimplex.isTerminalObj₀.hom_ext (joinInr Point Point ≫ collapsePoints) (𝟙 Point),
    Category.id_comp]
  exact LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_id _

private def addIdentity {C T : SSet.{u}} {c : C _⦋0⦌}
    (q : T ⟶ UnderPoint c) : join Point T ⟶ UnderPoint c :=
  (simplicialUndercategoryHomEquiv (SSet.const c) _).symm
    ⟨repeatPoint T ≫ (simplicialUndercategoryHomEquiv (SSet.const c) T q).val, by
      change joinInl Point (join Point T) ≫ repeatPoint T ≫ _ = _
      rw [← Category.assoc, repeatPoint_left]
      exact (simplicialUndercategoryHomEquiv (SSet.const c) T q).property⟩

private theorem addIdentity_right {C T : SSet.{u}} {c : C _⦋0⦌}
    (q : T ⟶ UnderPoint c) :
    joinInr Point T ≫ addIdentity q = q := by
  apply (simplicialUndercategoryHomEquiv (SSet.const c) T).injective
  apply Subtype.ext
  rw [simplicialUndercategoryHomEquiv_naturality, addIdentity, Equiv.apply_symm_apply]
  change joinMap (𝟙 Point ×ₘ joinInr Point T) ≫ repeatPoint T ≫ _ = _
  rw [← Category.assoc]
  suffices hh : joinMap (𝟙 Point ×ₘ joinInr Point T) ≫ repeatPoint T = 𝟙 _ by
    rw [hh, Category.id_comp]
  have h : joinMap (𝟙 Point ×ₘ joinInr Point T) ≫ (simplicialJoinAssociator Point Point T).inv =
      joinMap (joinInl Point Point ×ₘ 𝟙 T) :=
    ((Iso.eq_comp_inv _).2 (simplicialJoinMapInl_comp_associator _ _ _)).symm
  rw [repeatPoint, ← Category.assoc, h, ← CategoryTheory.Functor.map_comp, prod_comp,
    stdSimplex.isTerminalObj₀.hom_ext (joinInl Point Point ≫ collapsePoints) (𝟙 Point), Category.id_comp]
  exact LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_id _

private theorem addIdentity_target {C T : SSet.{u}} {c : C _⦋0⦌}
    (q : T ⟶ UnderPoint c) :
    addIdentity q ≫ simplicialUndercategoryProjection (SSet.const c) =
      (simplicialUndercategoryHomEquiv (SSet.const c) T q).val := by
  rw [simplicialUndercategoryProjection_homEquiv, addIdentity, Equiv.apply_symm_apply]
  change joinInr Point (join Point T) ≫ repeatPoint T ≫ _ = _
  rw [← Category.assoc, repeatPoint_right, Category.id_comp]

private theorem addIdentity_left {C T : SSet.{u}} {c : C _⦋0⦌}
    (q : T ⟶ UnderPoint c) :
    undercategoryEdge ((joinInl Point T ≫ addIdentity q).app (op ⦋0⦌) point) =
      SSet.const c := by
  have hp : SSet.yonedaEquiv (𝟙 Point.{u}) = point :=
    stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
  have hname : SSet.yonedaEquiv.symm ((joinInl Point T ≫ addIdentity q).app (op ⦋0⦌) point) =
      joinInl Point T ≫ addIdentity q := by
    rw [← hp, ← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply, Category.id_comp]
  unfold undercategoryEdge
  rw [simplicialUndercategoryVertexEquiv_apply_val, hname,
    simplicialUndercategoryHomEquiv_naturality, addIdentity, Equiv.apply_symm_apply]
  change (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
    (joinMap (𝟙 Point ×ₘ joinInl Point T) ≫
    repeatPoint T ≫ (simplicialUndercategoryHomEquiv (SSet.const c) T q).val) = _
  have h : joinMap (𝟙 Point ×ₘ joinInl Point T) ≫
      (simplicialJoinAssociator Point Point T).inv = joinInl (join Point Point) T :=
    ((Iso.eq_comp_inv _).2 (simplicialJoinInl_comp_associator _ _ _)).symm
  have h' : joinMap (𝟙 Point ×ₘ joinInl Point T) ≫ repeatPoint T = collapsePoints ≫ joinInl Point T := by
    rw [repeatPoint, ← Category.assoc, h, LeanFormalizations.Quasicategories.simplicialJoinInl_naturality]
  rw [← Category.assoc (joinMap (𝟙 Point ×ₘ joinInl Point T)), h', Category.assoc collapsePoints]
  change _ ≫ collapsePoints ≫ (simplicialJoinInl _ _ ≫ _) = _
  rw [(simplicialUndercategoryHomEquiv (SSet.const c) T q).property, SSet.comp_const, SSet.comp_const]

private theorem smallLeftCone {K : SSet.{u}} (hK : FunctorToTypes.Small.{w} K) :
    FunctorToTypes.Small.{w} (join Point K) :=
  smallJoin (smallStdSimplex 0) hK

private theorem weaklyContractible_leftCone (K : SSet.{u}) :
    IsWeaklyContractible (join Point K) := by
  exact isWeaklyContractible_of_anodyne_vertex (joinInl Point K)
    (leftAnodyneExtensions_le_anodyneExtensions _ (leftAnodyneExtensions_simplicialJoinInl_point K))

private theorem apex_assoc (K : SSet.{u}) :
    simplicialRightConePoint.app (join Point K) ≫
      (simplicialJoinAssociator Point K Point).hom =
    simplicialRightConePoint.app K ≫ joinInr Point (simplicialRightCone K) := by
  change joinInr (join Point K) Point ≫ (simplicialJoinAssociator Point K Point).hom =
    joinInr K Point ≫ joinInr Point (join K Point)
  rw [← simplicialJoinMapInr_comp_associator Point K Point, ← Category.assoc,
    LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp]

/-- In the literal undercategory of `c`, a colimit of a degreewise `w`-small
diagram of arrows in a strongly saturated class is again an arrow in that class.
The conclusion concerns the apex of the supplied cocone. Only the existence of
an initial object of the ambient quasicategory is needed. -/
theorem IsStronglySaturated.undercategory_colimit {C K : SSet.{u}} [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} (hS : IsStronglySaturated.{u,w} S)
    (hInit : HasInitialObject C) {c : C _⦋0⦌}
    (hK : FunctorToTypes.Small.{w} K)
    (q : simplicialRightCone K ⟶ simplicialUndercategory (SSet.const (X := Δ[0]) c))
    (hq : IsColimitDiagram q)
    (hVert : ∀ x : K _⦋0⦌,
      undercategoryEdge ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) x) ∈ S) :
    undercategoryEdge (q.app (op ⦋0⦌) (simplicialRightConeVertex K)) ∈ S := by
  let L := join Point K
  let a := (simplicialJoinAssociator Point K Point).hom
  let q' : simplicialRightCone L ⟶ UnderPoint c := a ≫ addIdentity q
  let hL : IsWeaklyContractible L := weaklyContractible_leftCone K
  have hq' : IsColimitDiagram q' := by
    apply (isColimitDiagram_iff_comp_of_isLeftFibration _ (isLeftFibration_simplicialUndercategoryProjection _)
      hL q').2
    change IsColimitDiagram ((a ≫ addIdentity q) ≫ simplicialUndercategoryProjection (SSet.const c))
    rw [Category.assoc, addIdentity_target]
    exact (isColimitDiagram_iff_isColimitDiagram_joinTranspose q).1 hq
  have hRight : simplicialRightConeDiagram.app L ≫ q' =
      joinMap (𝟙 Point ×ₘ simplicialRightConeDiagram.app K) ≫ addIdentity q := by
    change (joinInl L Point) ≫ (a ≫ addIdentity q) =
      joinMap (𝟙 Point ×ₘ simplicialRightConeDiagram.app K) ≫ addIdentity q
    rw [← Category.assoc]
    exact congrArg (· ≫ addIdentity q) (simplicialJoinInl_comp_associator Point K Point)
  have hStage (x : L _⦋0⦌) :
      undercategoryEdge ((simplicialRightConeDiagram.app L ≫ q').app (op ⦋0⦌) x) ∈ S := by
    rw [hRight]
    rcases simplicialJoin_vertex_mem_range Point K x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · have hy : y = point := stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
      subst y
      have hl : joinInl Point K ≫
          (joinMap (𝟙 Point ×ₘ simplicialRightConeDiagram.app K) ≫ addIdentity q) =
          joinInl Point (simplicialRightCone K) ≫ addIdentity q := by
        rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.id_comp]
      change undercategoryEdge ((joinInl Point K ≫
        (joinMap (𝟙 Point ×ₘ simplicialRightConeDiagram.app K) ≫ addIdentity q)).app (op ⦋0⦌) point) ∈ S
      rw [hl, addIdentity_left]
      exact identity_mem hS hInit c
    · have hr : joinInr Point K ≫
          (joinMap (𝟙 Point ×ₘ simplicialRightConeDiagram.app K) ≫ addIdentity q) =
          simplicialRightConeDiagram.app K ≫ q := by
        rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.assoc, addIdentity_right]
      change undercategoryEdge ((joinInr Point K ≫
        (joinMap (𝟙 Point ×ₘ simplicialRightConeDiagram.app K) ≫ addIdentity q)).app (op ⦋0⦌) y) ∈ S
      rw [hr]
      exact hVert y
  have h := hS.colimit (K := L) (q := q' ≫ underToArrows c) (smallLeftCone hK)
    (arrowColimit_of_sliceColimit hL hq') (fun x ↦ by
      rw [← Category.assoc, NatTrans.comp_app, comp_apply, underToArrows_edge]
      exact hStage x)
  rw [NatTrans.comp_app, comp_apply, underToArrows_edge] at h
  have ha : q'.app (op ⦋0⦌) (simplicialRightConeVertex L) =
      q.app (op ⦋0⦌) (simplicialRightConeVertex K) := by
    unfold simplicialRightConeVertex
    rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
    congr 1
    change simplicialRightConePoint.app L ≫ (a ≫ addIdentity q) = _
    rw [← Category.assoc, show simplicialRightConePoint.app L ≫ a = _ from apex_assoc K,
      Category.assoc, addIdentity_right]
  rwa [ha] at h

/-- HTT Lemma 5.5.4.12. The full subcategory of `C_{c/}` spanned by edges
belonging to `S` contains the apex of every supplied small ambient colimit
whose base diagram is in that full subcategory. -/
theorem IsStronglySaturated.undercategoryOfEdges_colimit {C K : SSet.{u}} [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} (hS : IsStronglySaturated.{u,w} S)
    (hC : PresheafAmbient.AdmitsSmallColimits.{w,u} C) {c : C _⦋0⦌}
    (hK : FunctorToTypes.Small.{w} K)
    (q : simplicialRightCone K ⟶ simplicialUndercategory (SSet.const (X := Δ[0]) c))
    (hq : IsColimitDiagram q)
    (hBase : Subcomplex.range (simplicialRightConeDiagram.app K ≫ q) ≤ undercategoryOfEdges S c) :
    q.app (op ⦋0⦌) (simplicialRightConeVertex K) ∈ (undercategoryOfEdges S c).obj (op ⦋0⦌) := by
  have hInit : HasInitialObject C := by
    let : FunctorToTypes.Small.{w} (⊥_ SSet.{u}) := smallInitial
    obtain ⟨r, _, hr⟩ := hC (initial.to C)
    exact ⟨_, (isColimitDiagram_iff_isInitial_of_isInitial (initialIsInitial (C := SSet.{u})) r).1 hr⟩
  apply (mem_undercategoryOfEdges_vertex _).2
  exact hS.undercategory_colimit hInit hK q hq
    (fun x ↦ (mem_undercategoryOfEdges_vertex _).1 (hBase _ ⟨x, rfl⟩))

/-- The entire given colimit cocone lands in the full subcategory. Its
factorization through the inclusion is the subcomplex lift of the same cocone. -/
theorem IsStronglySaturated.undercategoryOfEdges_colimit_range {C K : SSet.{u}} [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} (hS : IsStronglySaturated.{u,w} S)
    (hC : PresheafAmbient.AdmitsSmallColimits.{w,u} C) {c : C _⦋0⦌}
    (hK : FunctorToTypes.Small.{w} K)
    (q : simplicialRightCone K ⟶ simplicialUndercategory (SSet.const (X := Δ[0]) c))
    (hq : IsColimitDiagram q)
    (hBase : Subcomplex.range (simplicialRightConeDiagram.app K ≫ q) ≤ undercategoryOfEdges S c) :
    Subcomplex.range q ≤ undercategoryOfEdges S c := by
  have hApex := (mem_undercategoryOfEdges_vertex _).1
    (hS.undercategoryOfEdges_colimit hC hK q hq hBase)
  unfold undercategoryOfEdges at hBase ⊢
  apply simplicialJoin_range_le_fullSubcategory _ _ hBase
  apply range_le_fullSubcategory_of_vertices
  intro x
  have hx : x = SSet.yonedaEquiv (𝟙 Point.{u}) :=
    stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
  rw [hx]
  have hVertex :
      ((simplicialRightConePoint.app K ≫ q).app (op ⦋0⦌)) (SSet.yonedaEquiv (𝟙 Point)) =
      (q.app (op ⦋0⦌)) (simplicialRightConeVertex K) := by
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, SSet.yonedaEquiv_comp]
    rfl
  change undercategoryEdge ((simplicialRightConePoint.app K ≫ q).app (op ⦋0⦌)
    (SSet.yonedaEquiv (𝟙 Point))) ∈ S
  rwa [hVertex]

end
end LocalEquivalences
end HigherToposTheory
