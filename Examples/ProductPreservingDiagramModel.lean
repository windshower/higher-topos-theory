module

import HigherToposTheory.Chapter5.ProductPreservingDiagramModel
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import Mathlib.CategoryTheory.Limits.FintypeCat
import LeanFormalizations.CompleteSegalSpaces.DiscreteFibrations

open CategoryTheory CategoryTheory.Functor Limits Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

private abbrev FiniteShape := FintypeCat.Skeleton.{0}
private abbrev one := FintypeCat.Skeleton.mk 1
private abbrev two := FintypeCat.Skeleton.mk 2
private abbrev four := FintypeCat.Skeleton.mk 4

private local instance : HasFiniteLimits FiniteShape where
  out _J _ _ := Adjunction.hasLimitsOfShape_of_equivalence FintypeCat.Skeleton.incl

private abbrev strictOrdinary : FiniteShape ⥤ SSet.{0} :=
  coyoneda.obj (op one) ⋙ SimplicialObject.const (Type 0)

example : PreservesFiniteProducts strictOrdinary := inferInstance

private abbrev productCoordinates : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv
private def first : four ⟶ two := fun x ↦ ⟨(productCoordinates.symm x.down).1⟩
private def second : four ⟶ two := fun x ↦ ⟨(productCoordinates.symm x.down).2⟩

private def productFan : BinaryFan two two := BinaryFan.mk first second

private def productFanIsLimit : IsLimit productFan := by
  refine BinaryFan.isLimitMk (fst := first) (snd := second)
    (fun s p ↦ ⟨productCoordinates ((BinaryFan.fst s p).down, (BinaryFan.snd s p).down)⟩) ?_ ?_ ?_
  · intro s
    funext p
    exact ULift.ext (congrArg Prod.fst (productCoordinates.symm_apply_apply _))
  · intro s
    funext p
    exact ULift.ext (congrArg Prod.snd (productCoordinates.symm_apply_apply _))
  · intro s m h₁ h₂
    funext p
    have hleft := congrFun h₁ p
    have hright := congrFun h₂ p
    apply ULift.ext
    apply productCoordinates.symm.injective
    exact (Prod.ext (congrArg ULift.down hleft) (congrArg ULift.down hright)).trans
      (productCoordinates.symm_apply_apply _).symm

private def sample : (strictOrdinary.obj four).obj (op ⦋1⦌) :=
  show one ⟶ four from fun _ ↦ ⟨productCoordinates (0, 1)⟩

example : (strictOrdinary.map first).app (op ⦋1⦌) sample ≠
    (strictOrdinary.map second).app (op ⦋1⦌) sample := by
  intro eq
  have e := congrArg (fun f : one ⟶ two ↦ (f ⟨(0 : Fin 1)⟩).down) eq
  change (productCoordinates.symm (productCoordinates (0, 1))).1 =
    (productCoordinates.symm (productCoordinates (0, 1))).2 at e
  rw [Equiv.symm_apply_apply] at e
  exact (by decide : (0 : Fin 2) ≠ 1) e

private def oneIsTerminal : IsTerminal one :=
  IsTerminal.ofUniqueHom (fun _ _ ↦ ⟨(0 : Fin 1)⟩) (by
    intro X f
    funext x
    exact ULift.ext (Fin.eq_zero _))

example : IsTerminal (strictOrdinary.obj one) := oneIsTerminal.isTerminalObj strictOrdinary

example : IsLimit (strictOrdinary.mapCone productFan) :=
  isLimitOfPreserves strictOrdinary productFanIsLimit

open HigherToposTheory.ProductPreservingDiagramModel HomotopicalAlgebra

private def strictExample : Diagram FiniteShape := ⟨strictOrdinary, inferInstance⟩

private def squareDiagram : Diagram FiniteShape :=
  ⟨coyoneda.obj (op two) ⋙ SimplicialObject.const (Type 0), inferInstance⟩

private def collapseInputs : two ⟶ one := oneIsTerminal.from two

private def diagonal : strictExample ⟶ squareDiagram :=
  ⟨whiskerRight (coyoneda.map collapseInputs.op) (SimplicialObject.const (Type 0))⟩

example :
    letI := modelCategory (C := FiniteShape)
    Fibration diagonal ∧ ¬ WeakEquivalence diagonal := by
  let := modelCategory (C := FiniteShape)
  constructor
  · apply (fibration_iff _).2
    apply (fibrations_iff _).2
    intro X
    exact (SSet.modelCategoryQuillen.fibration_iff _).1 (SSet.fibration_of_const _)
  · intro h
    have pointwise := (weakEquivalences_iff _).1 ((weakEquivalence_iff _).1 h)
    have hi := HigherToposTheory.simplicialGeometricWeakEquivalences_invertedBy_components
      _ (pointwise two)
    have onto := ((isIso_iff_bijective (π₀Functor.map (diagonal.hom.app two))).1 hi).surjective
    obtain ⟨y, hy⟩ := onto (π₀.mk (𝟙 two))
    obtain ⟨x, rfl⟩ := π₀.mk_surjective y
    let decode : π₀ (squareDiagram.obj.obj two) → (two ⟶ two) :=
      π₀.lift id (fun _ _ e ↦ e.src_eq.symm.trans e.tgt_eq)
    change mapπ₀ (diagonal.hom.app two) (π₀.mk x) = _ at hy
    rw [mapπ₀_mk] at hy
    have hxy : collapseInputs ≫ x = 𝟙 two := congrArg decode hy
    have same : (collapseInputs ≫ x) ⟨(0 : Fin 2)⟩ = (collapseInputs ≫ x) ⟨(1 : Fin 2)⟩ :=
      congrArg x (ULift.ext ((Fin.eq_zero _).trans (Fin.eq_zero _).symm))
    rw [hxy] at same
    exact (by decide : (0 : Fin 2) ≠ 1) (congrArg ULift.down same)

example (K : SSet.{0}) :
    ((cotensor.obj (op K)).obj strictExample).obj.obj four =
      (CategoryTheory.MonoidalClosed.internalHom.obj (op K)).obj (strictOrdinary.obj four) := rfl
