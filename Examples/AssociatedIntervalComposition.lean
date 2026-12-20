module

import HigherToposTheory.Chapter5.AssociatedIntervalComposition
import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
import HigherToposTheory.Chapter2.QuasicategoryKanCriterion

open HigherToposTheory HigherToposTheory.IntervalCorrespondence
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet
open scoped Simplicial

noncomputable section

private abbrev K := (SimplicialObject.const (Type 0)).obj (Fin 3)
private abbrev B := (Δ[2] : SSet.{0})
private abbrev p : K ⊗ B ⟶ B := snd K B
private abbrev point := (Δ[0] : SSet.{0})
private abbrev fromK : K ⟶ point := stdSimplex.isTerminalObj₀.from K
private abbrev v (i : Fin 3) := triangleVertex (𝟙 B) i

private def label (i : Fin 3) : K ≅ K :=
  (SimplicialObject.const (Type 0)).mapIso
    ((if i = 1 then Equiv.swap (0 : Fin 3) 1
      else if i = 2 then Equiv.swap (1 : Fin 3) 2 else Equiv.refl (Fin 3)).toIso)

private def fiberIso (i : Fin 3) : K ≅ pullback p (v i) where
  hom := pullback.lift (lift (𝟙 K) (fromK ≫ v i)) fromK (lift_snd _ _)
  inv := pullback.fst _ _ ≫ fst K B
  hom_inv_id := by rw [pullback.lift_fst_assoc, lift_fst]
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, lift_fst, Category.comp_id]
      · change ((pullback.fst p (v i) ≫ fst K B) ≫ lift (𝟙 K) (fromK ≫ v i)) ≫ snd K B =
          pullback.fst p (v i) ≫ p
        rw [Category.assoc, lift_snd, pullback.condition, ← Category.assoc]
        exact congrArg (· ≫ v i) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private abbrev endpoints (i : Fin 3) : K ⟶ pullback p (v i) :=
  ((label i) ≪≫ fiberIso i).hom

private theorem endpointsCategorical (i : Fin 3) : categoricalEquivalences (endpoints i) :=
  MorphismProperty.of_isIso _ _

private theorem endpoints_fst (i : Fin 3) :
    endpoints i ≫ pullback.fst _ _ = lift (label i).hom (fromK ≫ v i) := by
  change ((label i).hom ≫ (fiberIso i).hom) ≫ pullback.fst _ _ = _
  rw [Category.assoc, fiberIso, pullback.lift_fst, comp_lift, Category.comp_id, ← Category.assoc]
  exact congrArg (lift (label i).hom) (congrArg (· ≫ v i) (stdSimplex.isTerminalObj₀.hom_ext _ _))

private theorem productPullback :
    IsPullback (fst K B) p (terminal.from K) (terminal.from B) :=
  IsPullback.of_isLimit_binaryFan_of_isTerminal (tensorProductIsBinaryProduct K B) terminalIsTerminal

private theorem terminalCartesian : IsCartesianFibration (terminal.from K) :=
  ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1
    ((isRightFibration_terminal_iff_kanComplex K).2 inferInstance)).1

private theorem pCartesian : IsCartesianFibration p :=
  isCartesianFibration_of_isPullback productPullback terminalCartesian

private abbrev correspondence (i : Fin 3) :=
  triangleEdge p (𝟙 B) (fun _ ↦ K) endpoints endpointsCategorical i

private abbrev transport (i : Fin 3) : K ⟶ K :=
  (label (i.succAbove 1)).hom ≫ (label (i.succAbove 0)).inv

private theorem transport_associated (i : Fin 3) :
    (correspondence i).IsAssociatedRight (transport i) := by
  apply (isAssociatedRight_triangleEdge_iff p (𝟙 B) (fun _ ↦ K)
    endpoints endpointsCategorical pCartesian i _).2
  let F := lift (fst K Δ[1] ≫ (label (i.succAbove 1)).hom) (snd K Δ[1] ≫ stdSimplex.δ i)
  have face (j : Fin 2) :
      intervalFace K j ≫ F = lift (label (i.succAbove 1)).hom (fromK ≫ v (i.succAbove j)) := by
    dsimp only [F]
    rw [intervalFace, comp_lift, ← Category.assoc, lift_fst, Category.id_comp,
      ← Category.assoc, lift_snd]
    congr 1
  refine ⟨F, ?_, ?_, ?_, fun y ↦ ?_⟩
  · change F ≫ snd K B = snd K Δ[1] ≫ stdSimplex.δ i ≫ 𝟙 B
    dsimp only [F]
    rw [lift_snd, Category.comp_id]
  · rw [face, endpoints_fst]
    change lift (label (i.succAbove 1)).hom (fromK ≫ v (i.succAbove 0)) =
      ((label (i.succAbove 1)).hom ≫ (label (i.succAbove 0)).inv) ≫ _
    have hPoint : ((label (i.succAbove 1)).hom ≫ (label (i.succAbove 0)).inv) ≫ fromK = fromK :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [comp_lift, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    simpa only [Category.assoc] using congrArg (lift (label (i.succAbove 1)).hom)
      (congrArg (· ≫ v (i.succAbove 0)) hPoint).symm
  · rw [face, endpoints_fst]
  · apply isCartesianEdge_of_isPullback productPullback
    dsimp only [F]
    rw [Category.assoc, lift_fst, ← Category.assoc, intervalEdge, lift_fst, SSet.const_comp]
    exact terminalCartesian.isCartesianEdge_const _

-- On the product with a discrete three-point fiber, the consecutive
-- presentations use different transpositions. Order matters for the composite.
example : transport 0 ≫ transport 2 ≠ transport 2 ≫ transport 0 := by
  intro h
  have e := congrArg (fun k : K ⟶ K ↦ k.app (Opposite.op ⦋0⦌) (0 : Fin 3)) h
  exact (by decide : (0 : Fin 3) ≠ 2) e

example : (correspondence 1).IsAssociatedRight (transport 0 ≫ transport 2) :=
  isAssociatedRight_triangleEdge_comp p (𝟙 B) (fun _ ↦ K)
    endpoints endpointsCategorical pCartesian (transport_associated 2) (transport_associated 0)
