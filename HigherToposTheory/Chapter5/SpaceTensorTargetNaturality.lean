module

public import HigherToposTheory.Chapter5.SpaceTensors
import all HigherToposTheory.Chapter5.SpaceTensors
public import HigherToposTheory.Chapter5.SpaceTensorEnrichedComparison
public import HigherToposTheory.Chapter5.SpaceTensorCotensorTransport
import all HigherToposTheory.Chapter5.SpaceTensorEnrichedComparison
import all HigherToposTheory.Chapter4.PointedMappingFiberComparison
import all HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
import HigherToposTheory.Chapter4.PointedYonedaTransport

/-!
# Transport of space-tensor mapping objects in the testing variable

The full postcomposition action on the exponential is adjoint to
postcomposition in the original fixed-source arrow fibration.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {B C K : SSet.{u}} [C.Quasicategory] {x z w : C _⦋0⦌}

/-- Postcomposition on the exponential by a family of target arrows,
using the original target postcomposition on both mapping objects. -/
def cotensorPostcomposition (K : SSet.{u}) (x z w : C _⦋0⦌) :
    ((ihom K).obj (cylinderMappingFiber x z)) ⊗ cylinderMappingFiber z w ⟶ ((ihom K).obj (cylinderMappingFiber x w)) :=
  curry (CartesianMonoidalCategory.lift
    (uncurry (fst (((ihom K).obj (cylinderMappingFiber x z))) (cylinderMappingFiber z w))) (snd K _ ≫ snd _ _) ≫
    cylinderPostcomposition x z w)

/-- Probing the whole cotensor action with two maps gives the adjoint of
ordinary cylinder postcomposition on the original families. -/
theorem lift_cotensorPostcomposition (s : B ⟶ ((ihom K).obj (cylinderMappingFiber x z))) (b : B ⟶ cylinderMappingFiber z w) :
    CartesianMonoidalCategory.lift s b ≫ cotensorPostcomposition K x z w =
      curry (CartesianMonoidalCategory.lift (uncurry s) (snd K B ≫ b) ≫
        cylinderPostcomposition x z w) := by
  rw [cotensorPostcomposition, ← curry_natural_left, ← Category.assoc]
  congr 1

/-- For a lift of a whole cotensor family, the strict endpoint represents
the actual postcomposition map on the exponential in H. -/
theorem fixedSourceCotensor_transport_class
    (b : B ⟶ cylinderMappingFiber z w) (s : B ⟶ ((ihom K).obj (cylinderMappingFiber x z))) (t : B ⟶ ((ihom K).obj (cylinderMappingFiber x w)))
    (l : B ⊗ Δ[1] ⟶ leftFibrationCotensor (fixedSourceArrowsTarget x) K)
    (hl : l ≫ leftFibrationCotensorProjection (fixedSourceArrowsTarget x) K = cylinderFamilyPrism b)
    (hs : SSet.ι₀ ≫ l = s ≫ fixedSourceCotensorFiberMap x z)
    (ht : SSet.ι₁ ≫ l = t ≫ fixedSourceCotensorFiberMap x w) :
    toKanHomotopyCategory.map t =
      toKanHomotopyCategory.map
        (CartesianMonoidalCategory.lift s b ≫ cotensorPostcomposition K x z w) := by
  obtain ⟨hl', hs', ht'⟩ := fixedSourceCotensorUncurryCylinder b s t l hl hs ht
  let L : CylinderTargetLift (uncurry s) (snd K B ≫ b) :=
    ⟨leftFibrationCotensorUncurryCylinder (fixedSourceArrowsTarget x) l, hl', hs'⟩
  have hL : L.result = uncurry t := by
    let := cylinderToFixedSource_mono x w
    apply (cancel_mono (cylinderToFixedSource x w)).1
    rw [L.result_fixedSource, ← ht']
  let := cylinderMappingFiber_kanComplex x w
  have h := (toKanHomotopyCategory_map_eq_iff_homotopy _ _).1 L.result_class
  rw [hL] at h
  obtain ⟨H⟩ := h
  rw [lift_cotensorPostcomposition]
  apply (toKanHomotopyCategory_map_eq_iff_homotopy _ _).2
  exact ⟨by simpa only [curry_uncurry] using curryHomotopy H⟩

/-- Restriction of the indexing shape commutes with the full testing-variable
action on the original cotensor. -/
theorem cotensorPostcomposition_restrictShape {A : SSet.{u}} (k : A ⟶ K)
    (x z w : C _⦋0⦌) :
    cotensorPostcomposition K x z w ≫ (pre k).app (cylinderMappingFiber x w) =
      (((pre k).app (cylinderMappingFiber x z)) ⊗ₘ 𝟙 (cylinderMappingFiber z w)) ≫
        cotensorPostcomposition A x z w := by
  have h₁ : (((pre k).app (cylinderMappingFiber x z)) ⊗ₘ
      𝟙 (cylinderMappingFiber z w)) = CartesianMonoidalCategory.lift
        (fst _ _ ≫ (pre k).app (cylinderMappingFiber x z)) (snd _ _) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, tensorHom_fst]
    · rw [lift_snd, tensorHom_snd, Category.comp_id]
  rw [h₁, lift_cotensorPostcomposition]
  apply uncurry_injective
  rw [uncurry_pre_app, cotensorPostcomposition, uncurry_curry, uncurry_curry]
  rw [← Category.assoc]
  congr 1


section ConeTransport

variable (t : SpaceTensor C x K)

private abbrev apexIncl (v : C _⦋0⦌) :
    leftMappingSpace t.apex v ⟶ cylinderMappingFiber t.apex v :=
  leftMappingSpaceToCylinderFiber t.apex v

private abbrev yc (v : C _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ C := SSet.const v

private abbrev liftPart (v : C _⦋0⦌) :=
  colimitConeApexFiberSection t.cone v

private abbrev apexMap (v : C _⦋0⦌) :
    simplicialUndercategoryFiber t.cone (yc v) ⟶ leftMappingSpace t.apex v :=
  simplicialUndercategoryFiberRestrict t.cone (simplicialJoinInr K Δ[0]) (yc v) ≫
    (colimitConeApexFiberIso t.cone v).hom

private abbrev diagramCast :
    Over.mk (simplicialUndercategoryProjection (colimitConeDiagram t.cone)) ⟶
      Over.mk (simplicialUndercategoryProjection (SSet.const x : K ⟶ C)) :=
  eqToHom (congrArg (fun p ↦ Over.mk (simplicialUndercategoryProjection p)) t.diagram)

private abbrev coneToCotensor :
    t.extensions ⟶
      Over.mk (leftFibrationCotensorProjection (fixedSourceArrowsTarget x) K) :=
  t.extensionsToDiagram ≫ diagramCast t ≫ constantConeToCotensor x

private abbrev coneToFixedSource :
    t.extensions ⟶ Over.mk (fixedSourceArrowsTarget t.apex) :=
  t.extensionsToApex ≫ Over.homMk (undercategoryToFixedSource (colimitConeApex_const t.cone).symm)
    (undercategoryToFixedSource_projection _)

private abbrev coneFiberToCotensor (v : C _⦋0⦌) :
    simplicialUndercategoryFiber t.cone (yc v) ⟶ ((ihom K).obj (cylinderMappingFiber x v)) :=
  ((Over.pullback (yc v)).map (coneToCotensor t)).left ≫
    (leftFibrationCotensorFibreIso (fixedSourceArrowsTarget x) K (yc v)).hom ≫
    (ihom K).map (fixedSourceTargetFiberIso x v).hom

omit [C.Quasicategory] in
private theorem fiberOver_map_fst {U V : SSet.{u}} {p : U ⟶ C} {q : V ⟶ C}
    (g : Over.mk p ⟶ Over.mk q) (v : C _⦋0⦌) :
    ((Over.pullback (yc v)).map g).left ≫ pullback.fst q (yc v) =
      pullback.fst p (yc v) ≫ g.left :=
  pullback.lift_fst _ _ _

omit [C.Quasicategory] in
private theorem coneFiberToCotensor_inclusion (v : C _⦋0⦌) :
    coneFiberToCotensor t v ≫ fixedSourceCotensorFiberMap x v =
      pullback.fst (simplicialUndercategoryProjection t.cone) (yc v) ≫ (coneToCotensor t).left := by
  let p := fixedSourceArrowsTarget x
  let F := ((Over.pullback (yc v)).map (coneToCotensor t)).left
  let i := leftFibrationCotensorFibreIso p K (yc v)
  let e := fixedSourceTargetFiberIso x v
  change (F ≫ i.hom ≫ (ihom K).map e.hom) ≫
    (ihom K).map e.inv ≫ i.inv ≫ pullback.fst (leftFibrationCotensorProjection p K) (yc v) = _
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, Iso.hom_inv_id, (ihom K).map_id, Category.id_comp,
    Iso.hom_inv_id_assoc]
  exact fiberOver_map_fst (coneToCotensor t) v

omit [C.Quasicategory] in
private theorem coneFiberToFixedSource_inclusion (v : C _⦋0⦌) :
    apexMap t v ≫ apexIncl t v ≫ cylinderToFixedSource t.apex v =
      pullback.fst (simplicialUndercategoryProjection t.cone) (yc v) ≫
        (coneToFixedSource t).left := by
  have hi := undercategoryToFixedSource_fiber (colimitConeApex_const t.cone).symm v
  dsimp only [apexMap, apexIncl, colimitConeApexFiberIso, Iso.trans_hom, cylinderToFixedSource,
    coneToFixedSource, Over.comp_left, Over.homMk_left]
  simp only [Category.assoc]
  rw [hi, simplicialUndercategoryFiberRestrict, simplicialUndercategoryFiberChange_fst_assoc]
  rfl

private theorem liftPart_apexMap (v : C _⦋0⦌) :
    (colimitConeApexFiberIso t.cone v).inv ≫ liftPart t v ≫ apexMap t v = 𝟙 _ := by
  simp only [apexMap, colimitConeApexFiberSection_restriction_assoc, Iso.inv_hom_id]

omit [C.Quasicategory] in
private theorem fiber_diagramCast_left (v : C _⦋0⦌) :
    ((Over.pullback (yc v)).map (diagramCast t)).left =
      eqToHom (congrArg (fun p ↦ simplicialUndercategoryFiber p (yc v)) t.diagram) := by
  have aux (p q : K ⟶ C) (h : p = q) :
      ((Over.pullback (yc v)).map (eqToHom (congrArg
        (fun r ↦ Over.mk (simplicialUndercategoryProjection r)) h))).left =
      eqToHom (congrArg (fun r ↦ simplicialUndercategoryFiber r (yc v)) h) := by
    subst q
    simp
  exact aux _ _ t.diagram

private theorem liftPart_coneFiberToCotensor (v : C _⦋0⦌) :
    (colimitConeApexFiberIso t.cone v).inv ≫ liftPart t v ≫ coneFiberToCotensor t v =
      constantConeMappingSpaceComposition t.cone t.diagram v := by
  rw [t.constantConeMappingSpaceComposition_factor]
  simp only [coneFiberToCotensor, coneToCotensor, Functor.map_comp, Over.comp_left,
    Category.assoc, colimitConeFiberComposition, fiber_diagramCast_left]
  have h : ((Over.pullback (yc v)).map t.extensionsToDiagram).left =
      simplicialUndercategoryFiberRestrict t.cone (simplicialJoinInl K Δ[0]) (yc v) := by
    apply pullback.hom_ext
    · change _ ≫ pullback.fst (simplicialUndercategoryProjection (colimitConeDiagram t.cone))
        (yc v) = _ ≫ pullback.fst (simplicialUndercategoryProjection (colimitConeDiagram t.cone)) (yc v)
      rw [fiberOver_map_fst (p := simplicialUndercategoryProjection t.cone)
        (q := simplicialUndercategoryProjection (colimitConeDiagram t.cone)) t.extensionsToDiagram v,
        simplicialUndercategoryFiberRestrict, simplicialUndercategoryFiberChange_fst]
      rfl
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [h]

private theorem coneFiberToCotensor_class (v : C _⦋0⦌) :
    toKanHomotopyCategory.map (coneFiberToCotensor t v) =
      toKanHomotopyCategory.map
        (apexMap t v ≫ constantConeMappingSpaceComposition t.cone t.diagram v) := by
  let a := (colimitConeApexFiberIso t.cone v).inv ≫ liftPart t v
  have ha : a ≫ apexMap t v = 𝟙 _ := liftPart_apexMap t v
  let : IsIso (toKanHomotopyCategory.map (apexMap t v)) := by
    rw [Functor.map_comp]
    let : IsIso (toKanHomotopyCategory.map
        (simplicialUndercategoryFiberRestrict t.cone (simplicialJoinInr K Δ[0]) (yc v))) :=
      isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
        (simplicialGeometricWeakEquivalences_of_trivialKanFibrations
          (trivialKanFibrations_coneApexFiberRestriction t.cone v))
    infer_instance
  have hf :
      toKanHomotopyCategory.map a ≫ toKanHomotopyCategory.map (apexMap t v) = 𝟙 _ := by
    rw [← Functor.map_comp, ha, toKanHomotopyCategory.map_id]
  let : IsIso (toKanHomotopyCategory.map a ≫ toKanHomotopyCategory.map (apexMap t v)) := by
    rw [hf]
    infer_instance
  let := IsIso.of_isIso_comp_right (toKanHomotopyCategory.map a) (toKanHomotopyCategory.map (apexMap t v))
  apply (cancel_epi (toKanHomotopyCategory.map a)).1
  rw [← Functor.map_comp, ← Functor.map_comp]
  change toKanHomotopyCategory.map (a ≫ coneFiberToCotensor t v) = toKanHomotopyCategory.map
    (a ≫ (apexMap t v ≫ constantConeMappingSpaceComposition t.cone t.diagram v))
  have hright : a ≫ (apexMap t v ≫ constantConeMappingSpaceComposition t.cone t.diagram v) =
      constantConeMappingSpaceComposition t.cone t.diagram v := by
    calc
      _ = (a ≫ apexMap t v) ≫ _ := (Category.assoc _ _ _).symm
      _ = _ := by rw [ha, Category.id_comp]
  apply congrArg (toKanHomotopyCategory.map)
  have hleft : a ≫ coneFiberToCotensor t v =
      constantConeMappingSpaceComposition t.cone t.diagram v := by
    simpa only [a, Category.assoc] using liftPart_coneFiberToCotensor t v
  exact hleft.trans hright.symm


/-- A joint lift in the original cone extension produces the actual
postcomposition out of its apex and in the exponential with the same
family of target arrows. -/
theorem SpaceTensor.exists_targetPostcomposition
    (a : B ⟶ leftMappingSpace t.apex z) (b : B ⟶ cylinderMappingFiber z w) :
    ∃ c : B ⟶ leftMappingSpace t.apex w,
      (toKanHomotopyCategory.map (c ≫ leftMappingSpaceToCylinderFiber _ _) =
        toKanHomotopyCategory.map
          (CartesianMonoidalCategory.lift (a ≫ leftMappingSpaceToCylinderFiber _ _) b ≫
            cylinderPostcomposition t.apex z w)) ∧
      (toKanHomotopyCategory.map (c ≫ constantConeMappingSpaceComposition t.cone t.diagram w) =
        toKanHomotopyCategory.map
          (CartesianMonoidalCategory.lift (a ≫ constantConeMappingSpaceComposition t.cone t.diagram z) b ≫
            cotensorPostcomposition K x z w)) := by
  let p := simplicialUndercategoryProjection t.cone
  let f := a ≫ (colimitConeApexFiberIso t.cone z).inv ≫ liftPart t z
  let sq : CommSq (f ≫ pullback.fst p (yc z)) SSet.ι₀ p (cylinderFamilyPrism b) :=
    ⟨by rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const, cylinderFamilyPrism_zero]⟩
  have hp := (isLeftFibration_iff_leftFibrations p).1
    (isLeftFibration_simplicialUndercategoryProjection t.cone)
  obtain ⟨l⟩ := ((leftAnodyneExtensions_initialCylinderEndpoint B p hp).sq_hasLift sq).exists_lift
  let g : B ⟶ simplicialUndercategoryFiber t.cone (yc w) :=
    pullback.lift (SSet.ι₁ ≫ l.l) (stdSimplex.isTerminalObj₀.from B)
      (by rw [Category.assoc, l.fac_right, cylinderFamilyPrism_one, SSet.comp_const])
  have hg : g ≫ pullback.fst p (yc w) = SSet.ι₁ ≫ l.l := pullback.lift_fst _ _ _
  let c := g ≫ apexMap t w
  have hf : f ≫ apexMap t z = a := by
    rw [Category.assoc, Category.assoc, liftPart_apexMap, Category.comp_id]
  have hft : f ≫ coneFiberToCotensor t z =
      a ≫ constantConeMappingSpaceComposition t.cone t.diagram z := by
    rw [Category.assoc, Category.assoc, liftPart_coneFiberToCotensor]
  let L : CylinderTargetLift (a ≫ apexIncl t z) b := {
    lift := l.l ≫ (coneToFixedSource t).left
    target := by
      rw [Category.assoc]
      exact ((congrArg (l.l ≫ ·) (coneToFixedSource t).w).trans l.fac_right)
    source := by
      rw [← Category.assoc, l.fac_left, Category.assoc, ← coneFiberToFixedSource_inclusion,
        ← Category.assoc f, hf, Category.assoc] }
  have hc : L.result = c ≫ apexIncl t w := by
    let := cylinderToFixedSource_mono t.apex w
    apply (cancel_mono (cylinderToFixedSource t.apex w)).1
    rw [L.result_fixedSource, Category.assoc, Category.assoc, coneFiberToFixedSource_inclusion]
    change SSet.ι₁ ≫ (l.l ≫ (coneToFixedSource t).left) =
      g ≫ pullback.fst p (yc w) ≫ (coneToFixedSource t).left
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (coneToFixedSource t).left) hg.symm).trans (Category.assoc _ _ _))
  have hclass := L.result_class
  rw [hc] at hclass
  refine ⟨c, hclass, ?_⟩
  let m := l.l ≫ (coneToCotensor t).left
  have hm : m ≫ leftFibrationCotensorProjection (fixedSourceArrowsTarget x) K = cylinderFamilyPrism b := by
    rw [Category.assoc]
    exact ((congrArg (l.l ≫ ·) (coneToCotensor t).w).trans l.fac_right)
  have h₀ : SSet.ι₀ ≫ m =
      (a ≫ constantConeMappingSpaceComposition t.cone t.diagram z) ≫ fixedSourceCotensorFiberMap x z := by
    rw [← hft, Category.assoc, coneFiberToCotensor_inclusion]
    change SSet.ι₀ ≫ (l.l ≫ (coneToCotensor t).left) =
      f ≫ pullback.fst p (yc z) ≫ (coneToCotensor t).left
    rw [← Category.assoc, l.fac_left, Category.assoc]
  have h₁ : SSet.ι₁ ≫ m = (g ≫ coneFiberToCotensor t w) ≫ fixedSourceCotensorFiberMap x w := by
    rw [Category.assoc, coneFiberToCotensor_inclusion]
    change SSet.ι₁ ≫ (l.l ≫ (coneToCotensor t).left) =
      g ≫ pullback.fst p (yc w) ≫ (coneToCotensor t).left
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (coneToCotensor t).left) hg.symm).trans (Category.assoc _ _ _))
  have ht := fixedSourceCotensor_transport_class b _ _ m hm h₀ h₁
  rw [Functor.map_comp, coneFiberToCotensor_class, ← Functor.map_comp, ← Category.assoc] at ht
  exact ht

/-- The full testing-variable action on the original left mapping object
out of the specified tensor apex. -/
def SpaceTensor.apexPostcomposition (z w : C _⦋0⦌) :
    leftMappingSpace t.apex z ⊗ cylinderMappingFiber z w ⟶ leftMappingSpace t.apex w :=
  (t.exists_targetPostcomposition (fst (leftMappingSpace t.apex z) (cylinderMappingFiber z w)) (snd _ _)).choose

/-- The apex action agrees with the full postcomposition in the mapping
objects of the ambient quasicategory. -/
theorem SpaceTensor.apexPostcomposition_cylinder (z w : C _⦋0⦌) :
    toKanHomotopyCategory.map (t.apexPostcomposition z w ≫ leftMappingSpaceToCylinderFiber _ _) =
      toKanHomotopyCategory.map
        ((leftMappingSpaceToCylinderFiber t.apex z ⊗ₘ 𝟙 (cylinderMappingFiber z w)) ≫
          cylinderPostcomposition t.apex z w) := by
  have h := (t.exists_targetPostcomposition (fst (leftMappingSpace t.apex z) (cylinderMappingFiber z w)) (snd _ _)).choose_spec.1
  exact h

/-- The original representing map intertwines the full actions in the
testing variable. The map on the right is the cotensor of postcomposition. -/
theorem SpaceTensor.apexPostcomposition_mappingSpaceIso (z w : C _⦋0⦌) :
    toKanHomotopyCategory.map (t.apexPostcomposition z w) ≫ (t.mappingSpaceIso w).hom =
      toKanHomotopyCategory.map
        ((constantConeMappingSpaceComposition t.cone t.diagram z ⊗ₘ 𝟙 (cylinderMappingFiber z w)) ≫
          cotensorPostcomposition K x z w) := by
  rw [t.mappingSpaceIso_hom, ← Functor.map_comp]
  exact (t.exists_targetPostcomposition (fst (leftMappingSpace t.apex z) (cylinderMappingFiber z w)) (snd _ _)).choose_spec.2

end ConeTransport

end

end HigherToposTheory
