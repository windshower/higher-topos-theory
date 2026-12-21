module

public import HigherToposTheory.Chapter5.AdjointCompactObjects
public import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import all HigherToposTheory.Chapter5.AdjointCompactObjects
import all HigherToposTheory.Chapter5.CompletelyCompactPresheaves

/-!
# Relative compactness over a filtered colimit

[HTT Definition 6.1.6.4 and Lemma 6.1.6.5, printed p. 567](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=585).
A compact test arrow into the colimit factors through an original vertex leg.
The resulting pullback prism compares the original test square to a pullback
of the original vertex map.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

local notation "I" => Δ[1]

/-- HTT Definition 6.1.6.4. In every actual pullback square with this right
side, compactness of the lower left vertex implies compactness of the upper
left vertex. -/
def IsRelativelyKappaCompact {X : SSet.{u}} (κ : Cardinal.{v}) (f : I ⟶ X) : Prop :=
  ∀ P : I ⊗ I ⟶ X, leftCylinderEndpoint 1 I ≫ P = f → IsPullbackSquare P →
    IsKappaCompactObject.{u,v,w} κ ((SSet.ι₁ ≫ P).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) →
    IsKappaCompactObject.{u,v,w} κ ((SSet.ι₀ ≫ P).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))

set_option backward.isDefEq.respectTransparency false in
/-- An original map from a κ-compact object to the apex of a small
κ-filtered colimit factors through a literal vertex leg. The long edge of
the returned triangle is the supplied map. -/
theorem IsKappaCompactObject.exists_triangle_along_filteredConeLeg
    {X K : SSet.{u}} [X.Quasicategory] [FunctorToTypes.Small.{w} K] {κ : Cardinal.{v}}
    {x y : X _⦋0⦌} (hx : IsKappaCompactObject.{u,v,w} κ x)
    (hK : IsKappaFiltered K κ) (c : simplicialRightCone K ⟶ X)
    (hc : IsColimitDiagram c) (hy : simplicialRightConePoint.app K ≫ c = SSet.const y)
    (g : X.Edge x y) :
    ∃ (k : K _⦋0⦌) (T : (Δ[2] : SSet.{u}) ⟶ X),
      stdSimplex.δ (0 : Fin 3) ≫ T =
        (simplicialJoinStdIso 0 0).inv ≫ simplicialRightConeFunctor.map (SSet.const k) ≫ c ∧
      stdSimplex.δ (1 : Fin 3) ≫ T = SSet.yonedaEquiv.symm g.edge := by
  have hgeom := (compactTestCone_iff_geometric x c).1 (hx.2 hK c hc)
  obtain ⟨k, i, ⟨t⟩⟩ := factor_along_cone_leg c hy g hgeom
  refine ⟨k, SSet.yonedaEquiv.symm t.simplex, ?_, ?_⟩
  · apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, t.d₀]
    rfl
  · apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, t.d₁, Equiv.apply_symm_apply]

private theorem bottomRight_corner {X : SSet.{u}} (P : I ⊗ I ⟶ X) :
    stdSimplex.δ (0 : Fin 2) ≫ (SSet.ι₁ ≫ P) =
      stdSimplex.δ (0 : Fin 2) ≫ (leftCylinderEndpoint 1 I ≫ P) := by
  simp only [← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [leftCylinderEndpoint, SSet.ι₁, stdSimplex.δ_zero_eq_const]

private theorem leftSquare_rightSide :
    leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ leftSquareInclusion =
      leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) ≫ rightSquareInclusion := by
  apply SSet.yonedaEquiv.injective
  rfl

private theorem bottomLeft_corner_of_leftSquare :
    stdSimplex.δ (1 : Fin 2) ≫ (SSet.ι₁ ≫ leftSquareInclusion) =
      stdSimplex.δ (1 : Fin 2) ≫ (SSet.ι₁ ≫ outerSquareInclusion.{u}) := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [leftSquareInclusion, outerSquareInclusion, SSet.ι₁]
  exact (CosimplicialObject.δ_comp_δ_self stdSimplex (i := 1)).symm

private theorem topLeft_corner_of_leftSquare :
    stdSimplex.δ (1 : Fin 2) ≫ (SSet.ι₀ ≫ leftSquareInclusion) =
      stdSimplex.δ (1 : Fin 2) ≫ (SSet.ι₀ ≫ outerSquareInclusion.{u}) := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [leftSquareInclusion, outerSquareInclusion, SSet.ι₀]
  exact (CosimplicialObject.δ_comp_δ_self stdSimplex (i := 1)).symm

/-- HTT Lemma 6.1.6.5. Relative κ-compactness of the supplied pullbacks along
the original vertex legs detects relative κ-compactness at the original apex. -/
theorem isRelativelyKappaCompact_of_filteredConePullbacks
    {X K : SSet.{u}} [X.Quasicategory] [FunctorToTypes.Small.{w} K] {κ : Cardinal.{v}}
    (hK : IsKappaFiltered K κ) (c : simplicialRightCone K ⟶ X) (hc : IsColimitDiagram c)
    (f : I ⟶ X) (hf : stdSimplex.δ (0 : Fin 2) ≫ f = simplicialRightConePoint.app K ≫ c)
    (R : K _⦋0⦌ → (I ⊗ I ⟶ X))
    (hR : ∀ k, IsPullbackSquare (R k))
    (hRight : ∀ k, leftCylinderEndpoint 1 I ≫ R k = f)
    (hBase : ∀ k, SSet.ι₁ ≫ R k =
      (simplicialJoinStdIso 0 0).inv ≫ simplicialRightConeFunctor.map (SSet.const k) ≫ c)
    (hCompact : ∀ k, IsRelativelyKappaCompact.{u,v,w} κ (leftCylinderEndpoint 0 I ≫ R k)) :
    IsRelativelyKappaCompact.{u,v,w} κ f := by
  intro O hO hPull hZ
  let p := SSet.ι₁ ≫ O
  let x := p.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  let y := SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c)
  have hy : simplicialRightConePoint.app K ≫ c = SSet.const y :=
    (Equiv.symm_apply_apply _ _).symm.trans (SSet.yonedaEquiv_symm_zero y)
  let g : X.Edge x y := Edge.mk (SSet.yonedaEquiv p)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.const_comp,
      SSet.yonedaEquiv_const])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, bottomRight_corner, hO, hf])
  obtain ⟨k, T, h₀, h₁⟩ := hZ.exists_triangle_along_filteredConeLeg hK c hc hy g
  have hLong : stdSimplex.δ (1 : Fin 3) ≫ T = SSet.ι₁ ≫ O := h₁.trans (Equiv.symm_apply_apply _ _)
  obtain ⟨P, hPr, hPo, _, hPl⟩ := exists_pullbackPrism_of_triangle O (R k) T (hR k)
    (hO.trans (hRight k).symm) (h₀.trans (hBase k).symm) hLong
  have hSide : leftCylinderEndpoint 1 I ≫ (leftSquareInclusion ≫ P) = leftCylinderEndpoint 0 I ≫ R k := by
    rw [← Category.assoc, leftSquare_rightSide, Category.assoc, hPr]
  have hBottom : stdSimplex.δ (1 : Fin 2) ≫ (SSet.ι₁ ≫ (leftSquareInclusion ≫ P)) =
      stdSimplex.δ (1 : Fin 2) ≫ (SSet.ι₁ ≫ O) := by
    rw [← hPo]
    simp only [← Category.assoc]
    exact congrArg (· ≫ P) (by simpa only [Category.assoc] using bottomLeft_corner_of_leftSquare.{u})
  have hTop : stdSimplex.δ (1 : Fin 2) ≫ (SSet.ι₀ ≫ (leftSquareInclusion ≫ P)) =
      stdSimplex.δ (1 : Fin 2) ≫ (SSet.ι₀ ≫ O) := by
    rw [← hPo]
    simp only [← Category.assoc]
    exact congrArg (· ≫ P) (by simpa only [Category.assoc] using topLeft_corner_of_leftSquare.{u})
  have atZero {a b : I ⟶ X} (h : stdSimplex.δ (1 : Fin 2) ≫ a = stdSimplex.δ (1 : Fin 2) ≫ b) :
      a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = b.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
    have he := congrArg SSet.yonedaEquiv h
    simpa only [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const] using he
  exact (atZero hTop) ▸ hCompact k _ hSide (hPl.2 hPull) ((atZero hBottom).symm ▸ hZ)

end

end HigherToposTheory
