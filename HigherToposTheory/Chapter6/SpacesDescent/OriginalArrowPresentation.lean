module

public import HigherToposTheory.Chapter6.SpacesDescent.OriginalArrowModelEdge
public import HigherToposTheory.Chapter5.PresheafSequentialColimits
public import LeanFormalizations.Quasicategories.CylinderMappingFiber
import LeanFormalizations.Quasicategories.CategoricalEquivalenceCoproducts
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import all HigherToposTheory.Chapter3.CartesianExponentials
import all LeanFormalizations.Quasicategories.PointwiseIsomorphisms

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed SSet HomotopicalAlgebra
open LeanFormalizations.Quasicategories
  (arrowEndpoint leftCylinderEndpoint exists_coherentCylinder_of_functionSpaceIsoClass_eq
    functionSpaceIsoClass_eq_of_coherentCylinder)
open CartesianMonoidalCategory
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

local instance originalArrowPresentationKanModel : ModelCategory SSet.{u} := kanQuillenModelCategory

abbrev SpaceArrows := (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}
abbrev SpaceArrowSquare := ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) ⟶ SpaceArrows.{u}

namespace OriginalArrowSquare

/-- The horizontal edge at a fixed vertical coordinate. -/
def horizontal (i : Fin 2) :
    (Δ[1] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] :=
  lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i))

/-- The vertical edge at a fixed horizontal coordinate. -/
def vertical (i : Fin 2) :
    (Δ[1] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _)

abbrev Cartesian (e : (Δ[1] : SSet.{u + 1}) ⟶ SpaceArrows.{u}) :=
  IsCartesianEdge (arrowEndpoint spaces.{u} 1) e

end OriginalArrowSquare

theorem isPushoutSquare_spaceArrows_iff (s : SpaceArrowSquare.{u}) :
    IsPushoutSquare s ↔ IsPushoutSquare (s ≫ arrowEndpoint spaces.{u} 0) ∧
      IsPushoutSquare (s ≫ arrowEndpoint spaces.{u} 1) := by
  let K := (Λ[2, 0] : SSet.{u + 1})
  let : FunctorToTypes.Small.{u} K := fun d ↦
    small_of_injective (f := fun v : K.obj d ↦ SSet.stdSimplex.objEquiv v.val)
      (fun _ _ h ↦ Subtype.ext (SSet.stdSimplex.objEquiv.injective h))
  have test := isColimitDiagram_functorSpaces_iff (K := K)
    (S := (Δ[1] : SSet.{u + 1})) (horn20RightConeIsoSquare.hom ≫ s)
  have ev (i : Fin 2) :
      evalAtVertex (stdSimplex.obj₀Equiv.symm i : (Δ[1] : SSet.{u + 1}) _⦋0⦌) spaces.{u} =
        arrowEndpoint spaces.{u} i := rfl
  have ht (i : Fin 2) :
      IsColimitDiagram ((horn20RightConeIsoSquare.hom ≫ s) ≫
        evalAtVertex (stdSimplex.obj₀Equiv.symm i) spaces.{u}) ↔
        IsPushoutSquare (s ≫ arrowEndpoint spaces.{u} i) := by
    exact Iff.of_eq (congrArg (fun f : simplicialRightCone K ⟶ spaces.{u} ↦ IsColimitDiagram f)
      ((congrArg ((horn20RightConeIsoSquare.hom ≫ s) ≫ ·) (ev i)).trans (Category.assoc _ _ _)))
  constructor
  · intro h
    have h' := test.1 h
    exact ⟨(ht 0).1 (h' _), (ht 1).1 (h' _)⟩
  · rintro ⟨h₀, h₁⟩
    apply test.2
    intro v
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    fin_cases i
    · exact (ht 0).2 h₀
    · exact (ht 1).2 h₁

namespace OriginalArrowSquare

/-- A restriction of one coherent square comparison identifies the original
Cartesian edge with the homotopy-Cartesian condition on its model square. -/
theorem cartesian_iff_model_of_comparison {s t : SpaceArrowSquare.{u}} (h : AreHomotopic s t)
    (e : (Δ[1] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ⊗ Δ[1])
    {P Q : Arrow SSet.{u}}
    [P.left.KanComplex] [P.right.KanComplex] [Q.left.KanComplex] [Q.right.KanComplex]
    (a : P ⟶ Q) (he : e ≫ t =
      horizontalArrowDiagram (strictKanSquareNerve a.left P.hom Q.hom a.right (Arrow.w a))) :
    Cartesian (e ≫ s) ↔ IsKanHomotopyCartesian a := by
  let I : SSet.{u + 1} := Δ[1]
  let J : SSet.{u + 1} := SSet.coherentIso
  have : SpaceArrows.{u}.Quasicategory := functorSimplicialSet_quasicategory I spaces.{u}
  obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (h.comp_left e))
  let H' : (I ⊗ I) ⊗ J ⟶ spaces.{u} :=
    ((β_ I I).hom ▷ J) ≫ (α_ I I J).hom ≫ uncurry H
  have hend (x : J _⦋0⦌) :
      lift (𝟙 (I ⊗ I)) (SSet.const x) ≫ H' =
        (β_ I I).hom ≫ uncurry (lift (𝟙 I) (SSet.const x) ≫ H) := by
    rw [uncurry_natural_left]
    change lift (𝟙 (I ⊗ I)) (SSet.const x) ≫ _ ≫ _ ≫ uncurry H = _
    simp only [← Category.assoc]
    congr 1
  have hun := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    (functionSpaceIsoClass_eq_of_coherentCylinder H'
      ((hend SSet.coherentIso.x₀).trans
        (congrArg (fun f ↦ (β_ I I).hom ≫ uncurry f) h₀))
      ((hend SSet.coherentIso.x₁).trans
        (congrArg (fun f ↦ (β_ I I).hom ≫ uncurry f) h₁)))

  change AreHomotopic ((β_ (Δ[1] : SSet.{u+1}) Δ[1]).hom ≫ uncurry (e ≫ s))
    ((β_ (Δ[1] : SSet.{u+1}) Δ[1]).hom ≫ uncurry (e ≫ t)) at hun
  rw [he, uncurry_horizontalArrowDiagram] at hun
  exact originalArrowCartesian_iff_isKanHomotopyCartesian a (e ≫ s) hun

end OriginalArrowSquare
end
end HigherToposTheory
