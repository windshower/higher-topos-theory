module

public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import LeanFormalizations.Quasicategories.CocartesianTriangleCancellation

/-!
# Composing coCartesian cylinders over a triangle

The common parameter simplicial set is tensored with the inner horn of a
prescribed base triangle. The two short-edge cylinders give its two maps,
and inner fibrancy supplies a filler over the original triangle. The long
edge preserves the outer diagrams and its components are coCartesian. This
is the composition of the associated left functors used in HTT Proposition
5.2.2.6, the dual of Proposition 5.2.1.5 (April 2017, printed pp. 339–342,
[PDF pp. 357–360](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=357)).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.IntervalCorrespondence

noncomputable section

variable {K X S : SSet.{u}}

private theorem whiskerLeft_face (K : SSet.{u}) (i : Fin 2) :
    K ◁ stdSimplex.δ i = fst K Δ[0] ≫ intervalFace K i.rev := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [whiskerLeft_fst, Category.assoc, intervalFace, lift_fst, Category.comp_id]
  · rw [whiskerLeft_snd, Category.assoc, intervalFace, lift_snd]
    have hi : stdSimplex.δ.{u} i = SSet.const (stdSimplex.obj₀Equiv.symm i.rev) := by
      simpa only [Fin.rev_rev] using stdSimplex_δ_rev.{u} i.rev
    rw [hi, SSet.comp_const, SSet.comp_const]

/-- Two cylinders over the short faces of a prescribed triangle admit a
single relative inner-horn filler, with both short faces fixed. -/
theorem exists_triangleCylinder (p : X ⟶ S) [InnerFibration p]
    (σ : (Δ[2] : SSet.{u}) ⟶ S) (F G : K ⊗ (Δ[1] : SSet.{u}) ⟶ X)
    (hJoin : intervalFace K 1 ≫ F = intervalFace K 0 ≫ G)
    (hF : F ≫ p = snd K Δ[1] ≫ stdSimplex.δ (2 : Fin 3) ≫ σ)
    (hG : G ≫ p = snd K Δ[1] ≫ stdSimplex.δ (0 : Fin 3) ≫ σ) :
    ∃ T : K ⊗ (Δ[2] : SSet.{u}) ⟶ X,
      T ≫ p = snd K Δ[2] ≫ σ ∧
      (K ◁ stdSimplex.δ (2 : Fin 3)) ≫ T = F ∧
      (K ◁ stdSimplex.δ (0 : Fin 3)) ≫ T = G := by
  let P := horn₂₁.isPushout.map (tensorLeft K)
  have hCommon : (K ◁ stdSimplex.δ (0 : Fin 2)) ≫ F =
      (K ◁ stdSimplex.δ (1 : Fin 2)) ≫ G := by
    rw [whiskerLeft_face, whiskerLeft_face, Category.assoc, Category.assoc]
    exact congrArg (fst K Δ[0] ≫ ·) hJoin
  let H := P.desc F G hCommon
  have hH2 : (K ◁ horn₂₁.ι₀₁) ≫ H = F := P.inl_desc _ _ _
  have hH0 : (K ◁ horn₂₁.ι₁₂) ≫ H = G := P.inr_desc _ _ _
  let i := K ◁ (horn.{u} 2 1).ι
  let b := snd K (Δ[2] : SSet.{u}) ≫ σ
  have hδ2 : horn₂₁.ι₀₁.{u} ≫ (horn 2 1).ι = stdSimplex.δ (2 : Fin 3) := by simp
  have hδ0 : horn₂₁.ι₁₂.{u} ≫ (horn 2 1).ι = stdSimplex.δ (0 : Fin 3) := by simp
  have sq : CommSq H i p b := ⟨by
    apply P.hom_ext
    · change (K ◁ horn₂₁.ι₀₁) ≫ H ≫ p = (K ◁ horn₂₁.ι₀₁) ≫ i ≫ b
      rw [← Category.assoc, hH2, hF]
      dsimp only [i, b]
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, hδ2, whiskerLeft_snd_assoc]
    · change (K ◁ horn₂₁.ι₁₂) ≫ H ≫ p = (K ◁ horn₂₁.ι₁₂) ≫ i ≫ b
      rw [← Category.assoc, hH0, hG]
      dsimp only [i, b]
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, hδ0, whiskerLeft_snd_assoc]⟩
  have hi : innerAnodyneExtensions i :=
    (innerAnodyneExtensions.horn_ι (n := 2) (i := 1) (by decide) (by decide)).whiskerLeft K
  obtain ⟨T⟩ := ((hi p (mem_innerFibrations p)).sq_hasLift sq).exists_lift
  refine ⟨T.l, T.fac_right, ?_, ?_⟩
  · rw [← hδ2, MonoidalCategory.whiskerLeft_comp, Category.assoc, T.fac_left, hH2]
  · rw [← hδ0, MonoidalCategory.whiskerLeft_comp, Category.assoc, T.fac_left, hH0]

/-- The long side of the relative triangle of two coCartesian cylinders
has coCartesian components and the prescribed outer diagrams. -/
theorem exists_cocartesianCylinder_comp (p : X ⟶ S) [S.Quasicategory] [InnerFibration p]
    (σ : (Δ[2] : SSet.{u}) ⟶ S) (F G : K ⊗ (Δ[1] : SSet.{u}) ⟶ X)
    (hJoin : intervalFace K 1 ≫ F = intervalFace K 0 ≫ G)
    (hFp : F ≫ p = snd K Δ[1] ≫ stdSimplex.δ (2 : Fin 3) ≫ σ)
    (hGp : G ≫ p = snd K Δ[1] ≫ stdSimplex.δ (0 : Fin 3) ≫ σ)
    (hF : ∀ x, IsCocartesianEdge p (intervalEdge x ≫ F))
    (hG : ∀ x, IsCocartesianEdge p (intervalEdge x ≫ G)) :
    ∃ H : K ⊗ (Δ[1] : SSet.{u}) ⟶ X,
      H ≫ p = snd K Δ[1] ≫ stdSimplex.δ (1 : Fin 3) ≫ σ ∧
      intervalFace K 0 ≫ H = intervalFace K 0 ≫ F ∧
      intervalFace K 1 ≫ H = intervalFace K 1 ≫ G ∧
      ∀ x, IsCocartesianEdge p (intervalEdge x ≫ H) := by
  obtain ⟨T, hTp, hT2, hT0⟩ := exists_triangleCylinder p σ F G hJoin hFp hGp
  refine ⟨(K ◁ stdSimplex.δ (1 : Fin 3)) ≫ T, ?_, ?_, ?_, fun x ↦ ?_⟩
  · rw [Category.assoc, hTp, whiskerLeft_snd_assoc]
  · have h : intervalFace K 0 ≫ (K ◁ stdSimplex.δ (1 : Fin 3)) =
        intervalFace K 0 ≫ (K ◁ stdSimplex.δ (2 : Fin 3)) := by
      rw [intervalFace, lift_whiskerLeft, lift_whiskerLeft]
      congr 1
    rw [← Category.assoc, h, Category.assoc, hT2]
  · have h : intervalFace K 1 ≫ (K ◁ stdSimplex.δ (1 : Fin 3)) =
        intervalFace K 1 ≫ (K ◁ stdSimplex.δ (0 : Fin 3)) := by
      rw [intervalFace, lift_whiskerLeft, lift_whiskerLeft]
      congr 1
    rw [← Category.assoc, h, Category.assoc, hT0]
  · let τ : (Δ[2] : SSet.{u}) ⟶ X := lift (SSet.const x) (𝟙 _) ≫ T
    have face (k : Fin 3) : stdSimplex.δ k ≫ τ = intervalEdge x ≫ (K ◁ stdSimplex.δ k) ≫ T := by
      calc
        stdSimplex.δ k ≫ τ = lift (SSet.const x) (stdSimplex.δ k) ≫ T := by
          dsimp only [τ]
          rw [← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id]
        _ = _ := by
          rw [intervalEdge, ← Category.assoc]
          congr 1
    rw [← face]
    exact (isCocartesianEdge_iff_shared _ _).2
      ((LeanFormalizations.Quasicategories.isCocartesianEdge_last_iff_long_of_isCocartesianEdge_first
        p τ (by rw [face, hT2]; exact (isCocartesianEdge_iff_shared _ _).1 (hF x))).1
          (by rw [face, hT0]; exact (isCocartesianEdge_iff_shared _ _).1 (hG x)))

/-- Composition of left-associated total-space cylinders. The two short
cylinders exhibit the original functors `f` and `g` at the specified diagrams;
the long cylinder exhibits their literal composite `f ≫ g`. -/
theorem exists_cocartesianCylinder_of_composable {C D E : SSet.{u}}
    (p : X ⟶ S) [S.Quasicategory] [InnerFibration p] (σ : (Δ[2] : SSet.{u}) ⟶ S)
    (a : C ⟶ X) (b : D ⟶ X) (c : E ⟶ X) (f : C ⟶ D) (g : D ⟶ E)
    (F : C ⊗ (Δ[1] : SSet.{u}) ⟶ X) (G : D ⊗ (Δ[1] : SSet.{u}) ⟶ X)
    (hFp : F ≫ p = snd C Δ[1] ≫ stdSimplex.δ (2 : Fin 3) ≫ σ)
    (hGp : G ≫ p = snd D Δ[1] ≫ stdSimplex.δ (0 : Fin 3) ≫ σ)
    (hF0 : intervalFace C 0 ≫ F = a) (hF1 : intervalFace C 1 ≫ F = f ≫ b)
    (hG0 : intervalFace D 0 ≫ G = b) (hG1 : intervalFace D 1 ≫ G = g ≫ c)
    (hF : ∀ x, IsCocartesianEdge p (intervalEdge x ≫ F))
    (hG : ∀ x, IsCocartesianEdge p (intervalEdge x ≫ G)) :
    ∃ H : C ⊗ (Δ[1] : SSet.{u}) ⟶ X,
      H ≫ p = snd C Δ[1] ≫ stdSimplex.δ (1 : Fin 3) ≫ σ ∧
      intervalFace C 0 ≫ H = a ∧ intervalFace C 1 ≫ H = (f ≫ g) ≫ c ∧
      ∀ x, IsCocartesianEdge p (intervalEdge x ≫ H) := by
  let G' := (f ▷ Δ[1]) ≫ G
  have faceWhisker (i : Fin 2) : intervalFace C i ≫ (f ▷ Δ[1]) = f ≫ intervalFace D i := by
    rw [intervalFace, intervalFace, lift_whiskerRight, comp_lift,
      Category.id_comp, Category.comp_id, SSet.comp_const]
  have hJoin : intervalFace C 1 ≫ F = intervalFace C 0 ≫ G' := by
    dsimp only [G']
    rw [hF1, ← Category.assoc, faceWhisker, Category.assoc, hG0]
  have hG'p : G' ≫ p = snd C Δ[1] ≫ stdSimplex.δ (0 : Fin 3) ≫ σ := by
    dsimp only [G']
    rw [Category.assoc, hGp, whiskerRight_snd_assoc]
  have hG' (x : C _⦋0⦌) : IsCocartesianEdge p (intervalEdge x ≫ G') := by
    dsimp only [G']
    rw [← Category.assoc, intervalEdge, lift_whiskerRight, SSet.const_comp]
    exact hG (f.app _ x)
  obtain ⟨H, hHp, hH0, hH1, hH⟩ := exists_cocartesianCylinder_comp p σ F G' hJoin hFp hG'p hF hG'
  refine ⟨H, hHp, hH0.trans hF0, ?_, hH⟩
  rw [hH1]
  dsimp only [G']
  rw [← Category.assoc, faceWhisker, Category.assoc, hG1, Category.assoc]

end

end HigherToposTheory.IntervalCorrespondence
