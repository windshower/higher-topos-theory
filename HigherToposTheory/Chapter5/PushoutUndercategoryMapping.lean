module

public import HigherToposTheory.Chapter4.PushoutPasting
public import HigherToposTheory.Chapter5.UndercategoryMappingFiber
import all HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter2.UndercategoryFiberHomotopy
import all HigherToposTheory.Chapter2.UndercategoryFiberLimits
import HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
import LeanFormalizations.Quasicategories.RightConeAnodyne

/-!
# Mapping spaces under a pushout

[HTT Lemma 5.5.5.13, April 2017, PDF p. 508](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=508).
The strict spaces of cones with fixed target turn the two edges of the span
into a pullback. The colimit comparison comes from restricting extensions of
the original square. Taking the fiber at the identity of the lower-left
vertex gives the comparison of the original undercategory mapping spaces.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty SSet
open scoped Simplicial CategoryTheory.Prod MonoidalCategory SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories
open HigherToposTheory.UndercategoryMappingFiber

namespace HigherToposTheory.PushoutUndercategoryMapping

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev point := (Δ[0] : SSet.{u})
private abbrev span := (Λ[2, 0] : SSet.{u})
private abbrev squareCone := simplicialJoin span.{u} point.{u}

private abbrev topEdge : ArrowShape.{u} ⟶ span.{u} :=
  arrowShapeIso.hom ≫ horn₂₀.ι₀₁

private abbrev leftEdge : ArrowShape.{u} ⟶ span.{u} :=
  arrowShapeIso.hom ≫ horn₂₀.ι₀₂

private abbrev lowerVertex : point.{u} ⟶ span.{u} := targetPoint ≫ leftEdge

private theorem span_source : sourcePoint ≫ leftEdge.{u} = sourcePoint ≫ topEdge.{u} := by
  change sourcePoint ≫ arrowShapeIso.hom ≫ horn₂₀.ι₀₂ =
    sourcePoint ≫ arrowShapeIso.hom ≫ horn₂₀.ι₀₁
  rw [sourcePoint_arrowShapeIso_assoc, sourcePoint_arrowShapeIso_assoc]
  exact horn₂₀.isPushout.w.symm

/-- The top arrow in the original square, in the joined-point coordinates of
the precomposition-fiber comparison. -/
def top {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : ArrowShape.{u} ⟶ C :=
  topEdge ≫ simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom ≫ σ

/-- The left arrow in the original square. -/
def left {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : ArrowShape.{u} ⟶ C :=
  leftEdge ≫ simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom ≫ σ

/-- The bottom arrow in the original square. -/
def bottom {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : ArrowShape.{u} ⟶ C :=
  simplicialJoinBifunctor.map (lowerVertex ×ₘ 𝟙 point) ≫ horn20RightConeIsoSquare.hom ≫ σ

private abbrev square := ((Δ[1] : SSet.{u}) ⊗ Δ[1])
private abbrev rightConeBase : span.{u} ⟶ square.{u} :=
  simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom

private abbrev horizontalEdge (i : Fin 2) : (Δ[1] : SSet.{u}) ⟶ square.{u} :=
  CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i))
private abbrev verticalEdge (i : Fin 2) : (Δ[1] : SSet.{u}) ⟶ square.{u} :=
  CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _)

private theorem topEdge_comp : horn₂₀.ι₀₁ ≫ rightConeBase.{u} = horizontalEdge 0 := by
  apply (cancel_mono squareIsoNerve.hom).1
  rw [Category.assoc, Category.assoc, horn20RightConeIsoSquare_hom_inl]
  apply SSet.yonedaEquiv.injective
  apply CategoryTheory.Functor.ext _ (fun _ _ _ ↦ Subsingleton.elim _ _)
  intro i
  fin_cases i <;> rfl

private theorem leftEdge_comp : horn₂₀.ι₀₂ ≫ rightConeBase.{u} = verticalEdge 0 := by
  apply (cancel_mono squareIsoNerve.hom).1
  rw [Category.assoc, Category.assoc, horn20RightConeIsoSquare_hom_inl]
  apply SSet.yonedaEquiv.injective
  apply CategoryTheory.Functor.ext _ (fun _ _ _ ↦ Subsingleton.elim _ _)
  intro i
  fin_cases i <;> rfl

private theorem bottomEdge_comp :
    simplicialJoinBifunctor.map (lowerVertex ×ₘ 𝟙 point.{u}) ≫
      horn20RightConeIsoSquare.hom = arrowCone (horizontalEdge 1) := by
  apply (cancel_mono squareIsoNerve.hom).1
  apply nerve_poset_join_hom_ext
  · intro x
    have hh : sourcePoint ≫
        (simplicialJoinBifunctor.map (lowerVertex ×ₘ 𝟙 point.{u}) ≫
          horn20RightConeIsoSquare.hom) ≫ squareIsoNerve.hom =
        (stdSimplex.δ (0 : Fin 2) ≫ verticalEdge 0) ≫ squareIsoNerve.hom := by
      rw [← Category.assoc sourcePoint, ← Category.assoc sourcePoint, sourcePoint,
        simplicialJoinInl_naturality, Category.assoc]
      simp only [lowerVertex, leftEdge, Category.assoc, targetPoint_arrowShapeIso_assoc]
      simpa only [Category.assoc, rightConeBase] using
        (stdSimplex.δ (0 : Fin 2) ≫= leftEdge_comp.{u}) =≫ squareIsoNerve.hom
    simp only [Category.assoc] at hh ⊢
    rw [show simplicialJoinInl point point = sourcePoint from rfl, hh, arrowCone]
    simp only [Category.assoc, sourcePoint_arrowShapeIso_assoc]
    rw [show x = stdSimplex.obj₀Equiv.symm 0 from
      stdSimplex.obj₀Equiv.injective (by rw [Equiv.apply_symm_apply]; exact Fin.eq_zero _)]
    apply CategoryTheory.Functor.ext _ (fun _ _ _ ↦ Subsingleton.elim _ _)
    intro j
    fin_cases j
    rfl
  · intro x
    have hh : targetPoint ≫
        (simplicialJoinBifunctor.map (lowerVertex ×ₘ 𝟙 point.{u}) ≫
          horn20RightConeIsoSquare.hom) ≫ squareIsoNerve.hom =
        SSet.const ((Functor.const _).obj (⟨(1, 1)⟩ : SquarePoset.{u})) := by
      rw [← Category.assoc targetPoint, ← Category.assoc targetPoint, targetPoint,
        simplicialJoinInr_naturality, Category.id_comp, Category.assoc,
        horn20RightConeIsoSquare_hom_inr]
    simp only [Category.assoc] at hh ⊢
    rw [show simplicialJoinInr point point = targetPoint from rfl, hh, arrowCone]
    simp only [Category.assoc, targetPoint_arrowShapeIso_assoc]
    rw [show x = stdSimplex.obj₀Equiv.symm 0 from
      stdSimplex.obj₀Equiv.injective (by rw [Equiv.apply_symm_apply]; exact Fin.eq_zero _)]
    apply CategoryTheory.Functor.ext _ (fun _ _ _ ↦ Subsingleton.elim _ _)
    intro j
    fin_cases j
    rfl

/-- The upper horizontal edge is the restriction at second coordinate zero. -/
theorem top_eq_arrowCone {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    top σ = arrowCone (CartesianMonoidalCategory.lift (𝟙 _)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ σ) := by
  simpa only [top, arrowCone, rightConeBase, Category.assoc] using
    (arrowShapeIso.hom ≫= topEdge_comp.{u}) =≫ σ

/-- The left vertical edge is the restriction at first coordinate zero. -/
theorem left_eq_arrowCone {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    left σ = arrowCone (CartesianMonoidalCategory.lift
      (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ σ) := by
  simpa only [left, arrowCone, rightConeBase, Category.assoc] using
    (arrowShapeIso.hom ≫= leftEdge_comp.{u}) =≫ σ

/-- The lower horizontal edge is the restriction at second coordinate one. -/
theorem bottom_eq_arrowCone {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    bottom σ = arrowCone (CartesianMonoidalCategory.lift (𝟙 _)
      (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ σ) := by
  simpa only [bottom, arrowCone, Category.assoc] using bottomEdge_comp.{u} =≫ σ

theorem sameSource {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    sourcePoint ≫ left σ = sourcePoint ≫ top σ := by
  simpa only [left, top, Category.assoc] using
    span_source.{u} =≫ (simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom ≫ σ)

theorem bottomSource {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    sourcePoint ≫ bottom σ = targetPoint ≫ left σ := by
  unfold bottom left
  rw [← Category.assoc sourcePoint, sourcePoint, simplicialJoinInl_naturality]
  simp only [lowerVertex, Category.assoc]

/-- The degenerate identity of the original lower-left vertex. -/
@[expose]
def identity {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : ArrowShape.{u} ⟶ C :=
  stdSimplex.isTerminalObj₀.from _ ≫ targetPoint ≫ left σ

theorem identitySource {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    sourcePoint ≫ identity σ = sourcePoint ≫ bottom σ := by
  rw [bottomSource, identity, ← Category.assoc sourcePoint]
  rw [stdSimplex.isTerminalObj₀.hom_ext (sourcePoint ≫ _) (𝟙 _), Category.id_comp]

private abbrev fiber {K C : SSet.{u}} (p : K ⟶ C) (y : point.{u} ⟶ C) :=
  simplicialUndercategoryFiber p y

private abbrev restrict {A K C : SSet.{u}} (p : K ⟶ C) (k : A ⟶ K) {r : A ⟶ C}
    (h : k ≫ p = r) (y : point.{u} ⟶ C) : fiber p y ⟶ fiber r y :=
  simplicialUndercategoryFiberRestrictTo p k h y

private theorem restrict_comp {A B K C : SSet.{u}} {p : K ⟶ C} {r : B ⟶ C} {s : A ⟶ C}
    (i : A ⟶ B) (j : B ⟶ K) (hj : j ≫ p = r) (hi : i ≫ r = s) (y : point.{u} ⟶ C) :
    restrict p j hj y ≫ restrict r i hi y =
      restrict p (i ≫ j) (by rw [Category.assoc, hj, hi]) y := by
  let f : Over.mk r ⟶ Over.mk p := Over.homMk j hj
  let g : Over.mk s ⟶ Over.mk r := Over.homMk i hi
  exact ((simplicialUndercategoryStrictFiberFunctor y).map_comp f.op g.op).symm

private theorem restrict_probe {A K C T : SSet.{u}} (p : K ⟶ C) (k : A ⟶ K) {r : A ⟶ C}
    (h : k ≫ p = r) (y : point.{u} ⟶ C) (z : T ⟶ fiber p y) :
    (simplicialUndercategoryFiberHomEquiv r y T (z ≫ restrict p k h y)).val =
      simplicialJoinBifunctor.map (k ×ₘ 𝟙 T) ≫ (simplicialUndercategoryFiberHomEquiv p y T z).val := by
  change (simplicialUndercategoryHomEquiv r T
    ((z ≫ restrict p k h y) ≫ pullback.fst (simplicialUndercategoryProjection r) y)).val = _
  rw [Category.assoc]
  unfold restrict simplicialUndercategoryFiberRestrictTo
  rw [simplicialUndercategoryFiberChange_fst, ← Category.assoc,
    simplicialUndercategoryHomEquiv_change, Category.comp_id]
  rfl

private def collapseTip : simplicialJoin ArrowShape.{u} point.{u} ⟶ ArrowShape.{u} :=
  simplicialJoinBifunctor.map (arrowShapeIso.hom ×ₘ 𝟙 point) ≫
    (simplicialJoinStdIso 1 0).hom ≫ stdSimplex.σ (1 : Fin 2) ≫ arrowShapeIso.inv

private theorem collapseTip_inl :
    simplicialJoinInl _ _ ≫ collapseTip.{u} = 𝟙 _ := by
  rw [collapseTip, ← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality,
    Category.assoc arrowShapeIso.hom, ← Category.assoc (simplicialJoinInl _ _),
    simplicialJoinStdIso_inl, CosimplicialObject.σ, ← Functor.map_comp_assoc]
  rw [show AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 _ by decide]
  simp

private theorem collapseTip_inr :
    simplicialJoinInr _ _ ≫ collapseTip.{u} = targetPoint := by
  rw [collapseTip, ← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality,
    Category.id_comp, ← Category.assoc (simplicialJoinInr _ _), simplicialJoinStdIso_inr,
    CosimplicialObject.σ, ← Functor.map_comp_assoc, Iso.comp_inv_eq, targetPoint_arrowShapeIso,
    CosimplicialObject.δ]
  exact congrArg stdSimplex.{u}.map (by decide)

private theorem collapseTip_restrict (v : point.{u} ⟶ ArrowShape) (i : Fin 2)
    (hv : v ≫ arrowShapeIso.hom = stdSimplex.δ i) :
    simplicialJoinBifunctor.map (v ×ₘ 𝟙 point) ≫ collapseTip =
      arrowShapeIso.hom ≫ stdSimplex.map
        (SimplexCategory.δ (Fin.castSucc i) ≫ SimplexCategory.σ (1 : Fin 2)) ≫ arrowShapeIso.inv := by
  rw [collapseTip, ← Functor.map_comp_assoc, prod_comp, Category.id_comp, hv]
  change simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 point) ≫ _ = _
  rw [← stdSimplex.map_id (⦋0⦌), CosimplicialObject.δ, ← Category.assoc
    (simplicialJoinBifunctor.map _), simplicialJoinStdIso_naturality, Category.assoc,
    CosimplicialObject.σ, ← Functor.map_comp_assoc]
  change arrowShapeIso.hom ≫ _ = arrowShapeIso.hom ≫ _
  congr 2
  apply congrArg stdSimplex.{u}.map
  fin_cases i <;> decide

private theorem collapseTip_source :
    simplicialJoinBifunctor.map (sourcePoint.{u} ×ₘ 𝟙 point) ≫ collapseTip = 𝟙 _ := by
  rw [collapseTip_restrict _ _ sourcePoint_arrowShapeIso]
  rw [show SimplexCategory.δ (Fin.castSucc (1 : Fin 2)) ≫ SimplexCategory.σ (1 : Fin 2) =
    𝟙 _ by decide]
  simp

private theorem collapseTip_target :
    simplicialJoinBifunctor.map (targetPoint.{u} ×ₘ 𝟙 point) ≫ collapseTip =
      stdSimplex.isTerminalObj₀.from _ ≫ targetPoint := by
  rw [collapseTip_restrict _ _ targetPoint_arrowShapeIso]
  rw [← Category.assoc arrowShapeIso.hom, Iso.comp_inv_eq]
  rw [Category.assoc, targetPoint_arrowShapeIso, CosimplicialObject.δ]
  rw [← stdSimplex.isTerminalObj₀.hom_ext (arrowShapeIso.hom ≫ stdSimplex.σ (0 : Fin 1))
    (stdSimplex.isTerminalObj₀.from ArrowShape), Category.assoc, CosimplicialObject.σ,
    ← Functor.map_comp]
  exact congrArg (fun k ↦ arrowShapeIso.hom ≫ stdSimplex.{u}.map k) (by decide)

private def extendArrow {C : SSet.{u}} (g : ArrowShape.{u} ⟶ C) :
    point.{u} ⟶ fiber g (targetPoint ≫ g) :=
  (simplicialUndercategoryFiberHomEquiv _ _ _).symm
    ⟨collapseTip ≫ g, by simp [← Category.assoc, collapseTip_inl, collapseTip_inr]⟩

private theorem originalPointStrict_probe {C : SSet.{u}} (f g : ArrowShape.{u} ⟶ C)
    (h : sourcePoint ≫ g = sourcePoint ≫ f) :
    (simplicialUndercategoryFiberHomEquiv _ _ _ (originalPointStrict f g h)).val = g := by
  change (simplicialUndercategoryHomEquiv _ _
    (originalPointStrict f g h ≫ pullback.fst _ _)).val = g
  rw [originalPointStrict_fst, ← SSet.yonedaEquiv_symm_zero,
    ← simplicialUndercategoryVertexEquiv_apply_val, sliceArrow, Equiv.apply_symm_apply]

private def arrowPoint {C : SSet.{u}} {a y : point.{u} ⟶ C} (g : ArrowShape.{u} ⟶ C)
    (ha : sourcePoint ≫ g = a) (hy : targetPoint ≫ g = y) : point.{u} ⟶ fiber a y :=
  (simplicialUndercategoryFiberHomEquiv a y _).symm
    ⟨g, ha, by
      rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from _) (𝟙 _),
        Category.id_comp, hy]⟩

private theorem arrowPoint_eq {C : SSet.{u}} (f g : ArrowShape.{u} ⟶ C)
    (h : sourcePoint ≫ g = sourcePoint ≫ f) :
    arrowPoint g h rfl = originalPointStrict f g h := by
  apply (simplicialUndercategoryFiberHomEquiv _ _ _).injective
  apply Subtype.ext
  rw [arrowPoint, Equiv.apply_symm_apply, originalPointStrict_probe]

private theorem extendArrow_restrict {C : SSet.{u}} (g : ArrowShape.{u} ⟶ C)
    (v : point.{u} ⟶ ArrowShape) (w : ArrowShape.{u} ⟶ C) {a : point.{u} ⟶ C}
    (h : v ≫ g = a) (ha : sourcePoint ≫ w = a) (hy : targetPoint ≫ w = targetPoint ≫ g)
    (he : simplicialJoinBifunctor.map (v ×ₘ 𝟙 point) ≫ collapseTip ≫ g = w) :
    extendArrow g ≫ restrict g v h (targetPoint ≫ g) = arrowPoint w ha hy := by
  apply (simplicialUndercategoryFiberHomEquiv _ _ _).injective
  apply Subtype.ext
  rw [restrict_probe, extendArrow, arrowPoint, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact he

private theorem spanPushout :
    IsPushout sourcePoint.{u} sourcePoint.{u} topEdge.{u} leftEdge.{u} := by
  exact horn₂₀.isPushout.of_iso' (Iso.refl _) arrowShapeIso arrowShapeIso (Iso.refl _)
    (by simpa only [Iso.refl_hom, Category.id_comp] using sourcePoint_arrowShapeIso.symm)
    (by simpa only [Iso.refl_hom, Category.id_comp] using sourcePoint_arrowShapeIso.symm)
    (Category.comp_id _).symm (Category.comp_id _).symm

private instance pointMono {K : SSet.{u}} (a : point.{u} ⟶ K) : Mono a :=
  ⟨fun g h _ ↦ stdSimplex.isTerminalObj₀.hom_ext g h⟩

private theorem fibrationRestrict {A K C : SSet.{u}} [C.Quasicategory]
    (p : K ⟶ C) (k : A ⟶ K) [Mono k] {r : A ⟶ C} (h : k ≫ p = r)
    (y : point.{u} ⟶ C) : Fibration (restrict p k h y) := by
  subst r
  exact fibration_simplicialUndercategoryFiberRestrict p k y

private theorem trivialRestrict {A K C : SSet.{u}} [C.Quasicategory]
    (p : K ⟶ C) (k : A ⟶ K) {r : A ⟶ C} (h : k ≫ p = r) (hk : IsRightAnodyne k)
    (y : point.{u} ⟶ C) : trivialKanFibrations (restrict p k h y) := by
  subst r
  exact trivialKanFibrations_simplicialUndercategoryFiberRestrict p k hk y

private theorem trivialConeRestriction {K C : SSet.{u}}
    (q : simplicialJoin K point.{u} ⟶ C) (hq : IsColimitDiagram q) (y : point.{u} ⟶ C) :
    trivialKanFibrations (simplicialUndercategoryFiberRestrict q (simplicialJoinInl _ _) y) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  apply (monomorphisms SSet.{u}).rlp.of_isPullback
    (isPullback_simplicialUndercategoryFiberRestrict q (simplicialJoinInl _ _) y).flip
  rw [← trivialKanFibrations_eq_rlp_monomorphisms]
  exact (isColimitDiagram_iff_trivialKanFibrations_coneRestriction q).1 hq

private theorem homotopyInverseOfTrivial {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : trivialKanFibrations f) : HasSimplicialHomotopyInverse f := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hf
  exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ hf

private def isoOfHomotopyInverse {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    (f : X ⟶ Y) (h : HasSimplicialHomotopyInverse f) :
    toKanHomotopyCategory.obj X ≅ toKanHomotopyCategory.obj Y :=
  letI := (isIso_toKanHomotopyCategory_map_iff_of_kan f).2 h
  asIso (toKanHomotopyCategory.map f)

private instance pointKan : point.{u}.KanComplex :=
  (isFibrant_iff_of_isTerminal (𝟙 point.{u}) stdSimplex.isTerminalObj₀).2 inferInstance

attribute [local instance] kanComplex_simplicialUndercategoryFiber

private def basedIso {A B S : SSet.{u}} [A.KanComplex] [B.KanComplex] [S.KanComplex]
    {p : A ⟶ S} {q : B ⟶ S} [Fibration p] [Fibration q]
    (f : A ⟶ B) (h : f ≫ q = p) (t : point.{u} ⟶ S) (hf : HasSimplicialHomotopyInverse f) :
    toKanHomotopyCategory.obj (pullback p t) ≅ toKanHomotopyCategory.obj (pullback q t) := by
  letI := kanFibration_pullback_snd p t
  letI := kanFibration_pullback_snd q t
  letI : (pullback p t).KanComplex := isFibrant_of_fibration (pullback.snd p t)
  letI : (pullback q t).KanComplex := isFibrant_of_fibration (pullback.snd q t)
  exact isoOfHomotopyInverse (kanPullbackMapOver f h t)
    (hasSimplicialHomotopyInverse_pullbackMap_of_kanFibrations f h t hf)

private def underMappingIso {C : SSet.{u}} (f g : ArrowShape.{u} ⟶ C)
    (h : sourcePoint ≫ g = sourcePoint ≫ f) {a y : point.{u} ⟶ C}
    (ha : sourcePoint ≫ f = a) (hy : targetPoint ≫ g = y) :
    toKanHomotopyCategory.obj (pullback (restrict f sourcePoint ha y) (arrowPoint g (h.trans ha) hy)) ≅
      toKanHomotopyCategory.obj (leftMappingSpace (sliceArrow f f rfl) (sliceArrow f g h)) := by
  subst a
  subst y
  rw [arrowPoint_eq f g h]
  let e := pointFiberIso (sourcePoint ≫ f) (targetPoint ≫ g)
  let m := restrict f sourcePoint rfl (targetPoint ≫ g)
  let v := originalPointStrict f g h
  let pb : IsPullback (pullback.fst m v) (pullback.snd m v) (m ≫ e.hom) (v ≫ e.hom) :=
    (IsPullback.of_hasPullback m v).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e
      (by simp) (by simp) (by simp) (by simp)
  exact toKanHomotopyCategory.mapIso (pb.isoPullback ≪≫ precompositionFiberIso f g h)

private theorem hasSimplicialHomotopyInverse_pointIntoTrivialFiber {A S : SSet.{u}} (p : A ⟶ S) [Fibration p]
    (t : point.{u} ⟶ S) (hp : trivialKanFibrations p)
    (v : point.{u} ⟶ pullback p t) : HasSimplicialHomotopyInverse v := by
  have h : (monomorphisms SSet.{u}).rlp (pullback.snd p t) :=
    (monomorphisms SSet.{u}).rlp.of_isPullback (IsPullback.of_hasPullback p t)
      (by rwa [← trivialKanFibrations_eq_rlp_monomorphisms])
  have hf := hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ h
  let : Fibration (pullback.snd p t) := kanFibration_pullback_snd p t
  let : (pullback p t).KanComplex := isFibrant_of_fibration (pullback.snd p t)
  let H := toKanHomotopyCategory.{u}
  let : IsIso (H.map (pullback.snd p t)) := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hf
  have hv : v ≫ pullback.snd p t = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  have : IsIso (H.map v ≫ H.map (pullback.snd p t)) := by
    rw [← H.map_comp, hv, H.map_id]
    infer_instance
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan v).1
    (IsIso.of_isIso_comp_right _ (H.map (pullback.snd p t)))

private def replacementMappingIso {C : SSet.{u}} [C.Quasicategory] (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (hσ : IsPushoutSquare σ) :
    toKanHomotopyCategory.obj
      (leftMappingSpace (sliceArrow (top σ) (top σ) rfl)
        (sliceArrow (top σ) (left σ) (sameSource σ))) ≅
    toKanHomotopyCategory.obj
      (leftMappingSpace (sliceArrow (bottom σ) (bottom σ) rfl)
        (sliceArrow (bottom σ) (identity σ) (identitySource σ))) := by
  let f := top σ
  let g := left σ
  let b := bottom σ
  let y := targetPoint ≫ g
  let q : squareCone.{u} ⟶ C := horn20RightConeIsoSquare.hom ≫ σ
  let p := simplicialJoinInl _ _ ≫ q
  let i : ArrowShape.{u} ⟶ squareCone.{u} := simplicialJoinBifunctor.map (lowerVertex ×ₘ 𝟙 point)
  have hi : IsRightAnodyne i :=
    (isRightAnodyne_iff_rightAnodyneExtensions _).2
      (rightAnodyneExtensions_simplicialJoin_map_point lowerVertex)
  have hidTarget : targetPoint ≫ identity σ = y := by
    rw [identity, ← Category.assoc targetPoint,
      stdSimplex.isTerminalObj₀.hom_ext (targetPoint ≫ _) (𝟙 _), Category.id_comp]
  have hidSource : sourcePoint ≫ identity σ = y := (identitySource σ).trans (bottomSource σ)
  let idY : point.{u} ⟶ fiber y y := arrowPoint (identity σ) hidSource hidTarget
  let gPoint := arrowPoint g (sameSource σ) rfl
  let rF := restrict f sourcePoint rfl y
  let rG := restrict g sourcePoint (sameSource σ) y
  let tG := restrict g targetPoint rfl y
  let rB := restrict b sourcePoint (bottomSource σ) y
  let col := restrict q (simplicialJoinInl _ _) rfl y
  let bot := restrict q i rfl y
  let toG := restrict p leftEdge rfl y
  -- The two span edges glue along the original upper-left vertex.
  let sq := isPullback_simplicialUndercategoryFiberRestrictTo_of_isPushout spanPushout
    (p := p) (pK := f) (pL := g) (pA := sourcePoint ≫ f) rfl rfl rfl (sameSource σ) y
  let toSpan := col ≫ sq.isoPullback.hom
  let s := pullback.snd rF rG ≫ tG
  have hw : toSpan ≫ s = bot ≫ rB := by
    change (col ≫ sq.isoPullback.hom) ≫ pullback.snd rF rG ≫ tG = bot ≫ rB
    rw [Category.assoc, sq.isoPullback_hom_snd_assoc]
    dsimp only [col, toG, bot, rB, tG]
    have hl : (sourcePoint : point.{u} ⟶ ArrowShape) ≫ i =
        targetPoint ≫ leftEdge ≫ simplicialJoinInl _ _ := by
      change simplicialJoinInl _ _ ≫ simplicialJoinBifunctor.map (lowerVertex ×ₘ 𝟙 point) = _
      rw [simplicialJoinInl_naturality, Category.assoc]
    rw [← Category.assoc, restrict_comp, restrict_comp]
    refine Eq.trans ?_ (restrict_comp sourcePoint i (rfl : i ≫ q = b) (bottomSource σ) y).symm
    congr 1
    exact hl.symm
  let P := pullback rF rG
  letI : Fibration rF := fibrationRestrict f sourcePoint rfl y
  letI : Fibration rG :=
    fibrationRestrict g sourcePoint (sameSource σ) y
  letI : Fibration tG := fibrationRestrict g targetPoint rfl y
  letI : Fibration rB :=
    fibrationRestrict b sourcePoint (bottomSource σ) y
  letI : Fibration (pullback.snd rF rG) := kanFibration_pullback_snd rF rG
  letI : P.KanComplex := isFibrant_of_fibration (pullback.snd rF rG)
  letI : Fibration s := by dsimp only [s]; infer_instance
  letI : Fibration (bot ≫ rB) := by
    let : Mono i := simplicialJoin_map_mono lowerVertex (𝟙 point)
    let : Fibration bot := fibrationRestrict q i rfl y
    infer_instance
  let H := toKanHomotopyCategory.{u}
  have hcol : HasSimplicialHomotopyInverse col :=
    homotopyInverseOfTrivial (trivialConeRestriction q hσ y)
  have hspan : HasSimplicialHomotopyInverse toSpan := by
    let : IsIso (H.map col) := (isIso_toKanHomotopyCategory_map_iff_of_kan col).2 hcol
    apply (isIso_toKanHomotopyCategory_map_iff_of_kan toSpan).1
    change IsIso (H.map (col ≫ sq.isoPullback.hom))
    rw [Functor.map_comp]
    infer_instance
  -- Both restrictions are over the lower-left vertex and preserve its identity fiber.
  let cSpan := basedIso toSpan hw idY hspan
  let cBottom := basedIso (p := bot ≫ rB) (q := rB) bot rfl idY
    (homotopyInverseOfTrivial (trivialRestrict q i rfl hi y))
  -- The degenerate extension of the left edge has endpoints g and the identity.
  let dg := extendArrow g
  have hdTarget : dg ≫ tG = idY := by
    apply extendArrow_restrict g targetPoint (identity σ) rfl hidSource hidTarget
    rw [← Category.assoc, collapseTip_target, identity, Category.assoc]
  have hdSource : dg ≫ rG = gPoint := by
    apply extendArrow_restrict g sourcePoint g (sameSource σ) (sameSource σ) rfl
    rw [← Category.assoc, collapseTip_source, Category.id_comp]
  let v : point.{u} ⟶ pullback tG idY := pullback.lift dg (𝟙 _) (by simpa using hdTarget)
  letI : Fibration (pullback.snd tG idY) := kanFibration_pullback_snd tG idY
  letI : (pullback tG idY).KanComplex := isFibrant_of_fibration (pullback.snd tG idY)
  have hv : HasSimplicialHomotopyInverse v := by
    have ht := trivialKanFibrations_terminalComparison g y
    have htG : trivialKanFibrations tG := by
      change trivialKanFibrations
        (simplicialUndercategoryFiberRestrict g targetPoint y ≫ (pointFiberIso y y).hom) at ht
      rwa [trivialKanFibrations.cancel_right_of_respectsIso] at ht
    exact hasSimplicialHomotopyInverse_pointIntoTrivialFiber tG idY htG v
  -- Paste the two pullbacks, then replace the contractible fiber by its specified point.
  let e := pullbackAssoc rF rG tG idY
  let k := pullback.fst tG idY ≫ rG
  have hvk : v ≫ k = gPoint := by
    simp only [k, ← Category.assoc, v, pullback.lift_fst, hdSource]
  let m := pullback.map rF gPoint rF k (𝟙 _) v (𝟙 _)
    (by simp) (by simpa using hvk.symm)
  have hid {X : SSet.{u}} [X.KanComplex] : HasSimplicialHomotopyInverse (𝟙 X) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).1 inferInstance
  have hm : HasSimplicialHomotopyInverse m :=
    hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans v (𝟙 _) (𝟙 _)
      (by simpa using hvk) (by simp) hv hid hid
  letI : Fibration (pullback.snd rF gPoint) := kanFibration_pullback_snd rF gPoint
  letI : Fibration (pullback.snd rF k) := kanFibration_pullback_snd rF k
  letI : (pullback rF gPoint).KanComplex := isFibrant_of_fibration (pullback.snd rF gPoint)
  letI : (pullback rF k).KanComplex := isFibrant_of_fibration (pullback.snd rF k)
  exact (underMappingIso f g (sameSource σ) rfl rfl).symm ≪≫ isoOfHomotopyInverse m hm ≪≫
    (H.mapIso e).symm ≪≫ cSpan.symm ≪≫ cBottom ≪≫
      underMappingIso b (identity σ) (identitySource σ) (bottomSource σ) hidTarget

attribute [local instance] quasicategory_simplicialUndercategory

private def originalKanIso (X : KanHomotopyCategory.{u}) :
    X ≅ toKanHomotopyCategory.obj X.obj := by
  let : X.obj.KanComplex := X.isKan
  let j := KanHomotopyCategory.classOf (X := X) (Y := replacementClassObj X.obj)
    (kanReplacementUnit.app X.obj)
  letI : IsIso j := (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
    (hasSimplicialHomotopyInverse_kanReplacementUnit X.obj)
  exact asIso j

/-- **HTT Lemma 5.5.5.13.** The two original undercategory mapping spaces are
isomorphic in the Kan homotopy category. The lower comparison is based at the
degenerate identity of the original lower-left vertex. -/
def mappingIso {C : SSet.{u}} [C.Quasicategory] (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (hσ : IsPushoutSquare σ) :
    leftMappingKan (sliceArrow (top σ) (top σ) rfl) (sliceArrow (top σ) (left σ) (sameSource σ)) ≅
      leftMappingKan (sliceArrow (bottom σ) (bottom σ) rfl)
        (sliceArrow (bottom σ) (identity σ) (identitySource σ)) :=
  originalKanIso (leftMappingKan (sliceArrow (top σ) (top σ) rfl)
    (sliceArrow (top σ) (left σ) (sameSource σ))) ≪≫ replacementMappingIso σ hσ ≪≫
      (originalKanIso (leftMappingKan (sliceArrow (bottom σ) (bottom σ) rfl)
        (sliceArrow (bottom σ) (identity σ) (identitySource σ)))).symm

end

end HigherToposTheory.PushoutUndercategoryMapping
