module

public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
import HigherToposTheory.Chapter2.SimplicialCorrespondences
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import all HigherToposTheory.Chapter2.MinimalModels

/-!
# Composition of associated interval functors

HTT Proposition 5.2.1.5 (April 2017, printed pp. 339–340,
[PDF pp. 357–358](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=357)).
Given a Cartesian fibration over a simplicial base, pull it back over the
three edges of a triangle. The short-edge cylinders glue over the inner
horn, with the rightmost fiber as parameter. The long edge of a lift gives
a cylinder for the composite, and Cartesian triangle cancellation checks
its components. All three correspondences use the specified categorical
equivalences with the original vertex fibers.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.IntervalCorrespondence

noncomputable section

variable {X S : SSet.{u}}

/-- The vertex of a displayed 2-simplex as a map from the standard point. -/
abbrev triangleVertex (σ : (Δ[2] : SSet.{u}) ⟶ S) (i : Fin 3) : (Δ[0] : SSet.{u}) ⟶ S :=
  stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ i) ≫ σ

private abbrev intervalVertex (j : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1] :=
  SSet.const (stdSimplex.obj₀Equiv.symm j)

/-- The endpoints of a face are its two vertices in the original triangle. -/
theorem triangleVertex_face (σ : (Δ[2] : SSet.{u}) ⟶ S) (i : Fin 3) (j : Fin 2) :
    SSet.const (stdSimplex.obj₀Equiv.symm j) ≫ stdSimplex.δ i ≫ σ = triangleVertex σ (i.succAbove j) := by
  change intervalVertex j ≫ stdSimplex.δ i ≫ σ = _
  rw [← Category.assoc, show intervalVertex j = stdSimplex.δ j.rev from (stdSimplex_δ_rev j).symm]
  change (stdSimplex.map (SimplexCategory.δ j.rev) ≫ stdSimplex.map (SimplexCategory.δ i)) ≫ σ = _
  rw [← Functor.map_comp]
  congr 2
  apply SimplexCategory.Hom.ext _ _
  apply OrderHom.ext
  funext k
  fin_cases k
  fin_cases i <;> fin_cases j <;> decide

/-- The endpoint fiber after pulling back along an edge of the triangle,
identified with the corresponding original vertex fiber. -/
def triangleEdgeFiberIso (p : X ⟶ S) (σ : (Δ[2] : SSet.{u}) ⟶ S) (i : Fin 3) (j : Fin 2) :
    correspondenceFiber (pullback.snd p (stdSimplex.δ i ≫ σ)) j ≅
      pullback p (triangleVertex σ (i.succAbove j)) :=
  pullbackLeftPullbackSndIso p (stdSimplex.δ i ≫ σ) _ ≪≫
    pullback.congrHom rfl (triangleVertex_face σ i j)

private theorem triangleEdgeFiberIso_hom_fst (p : X ⟶ S) (σ : (Δ[2] : SSet.{u}) ⟶ S)
    (i : Fin 3) (j : Fin 2) :
    (triangleEdgeFiberIso p σ i j).hom ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ pullback.fst p (stdSimplex.δ i ≫ σ) := by
  simp [triangleEdgeFiberIso]

variable (p : X ⟶ S) (σ : (Δ[2] : SSet.{u}) ⟶ S) (V : Fin 3 → SSet.{u})
  (a : ∀ i, V i ⟶ pullback p (triangleVertex σ i))
  (ha : ∀ i, categoricalEquivalences (a i))

/-- The correspondence of a face of the triangle uses the actual edge pullback
and the specified presentations of the original endpoint fibers. -/
@[expose] def triangleEdge (i : Fin 3) : IntervalCorrespondence (V (i.succAbove 0)) (V (i.succAbove 1)) where
  total := pullback p (stdSimplex.δ i ≫ σ)
  projection := pullback.snd p (stdSimplex.δ i ≫ σ)
  source := a _ ≫ (triangleEdgeFiberIso p σ i 0).inv
  target := a _ ≫ (triangleEdgeFiberIso p σ i 1).inv
  sourceEquivalence := categoricalEquivalences.comp_mem _ _ (ha _) (MorphismProperty.of_isIso _ _)
  targetEquivalence := categoricalEquivalences.comp_mem _ _ (ha _) (MorphismProperty.of_isIso _ _)

private theorem triangleEdge_source_fst (i : Fin 3) :
    (triangleEdge p σ V a ha i).sourceInclusion ≫ pullback.fst p (stdSimplex.δ i ≫ σ) =
      a (i.succAbove 0) ≫ pullback.fst _ _ := by
  change (a _ ≫ (triangleEdgeFiberIso p σ i 0).inv ≫ pullback.fst _ _) ≫ _ = _
  rw [Category.assoc, Category.assoc, ← triangleEdgeFiberIso_hom_fst, Iso.inv_hom_id_assoc]

private theorem triangleEdge_target_fst (i : Fin 3) :
    (triangleEdge p σ V a ha i).targetInclusion ≫ pullback.fst p (stdSimplex.δ i ≫ σ) =
      a (i.succAbove 1) ≫ pullback.fst _ _ := by
  change (a _ ≫ (triangleEdgeFiberIso p σ i 1).inv ≫ pullback.fst _ _) ≫ _ = _
  rw [Category.assoc, Category.assoc, ← triangleEdgeFiberIso_hom_fst, Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The associated-functor condition for an edge pullback can be checked
on the cylinder in the original total space. -/
theorem isAssociatedRight_triangleEdge_iff (hp : IsCartesianFibration p) (i : Fin 3)
    (f : V (i.succAbove 1) ⟶ V (i.succAbove 0)) :
    (triangleEdge p σ V a ha i).IsAssociatedRight f ↔
      ∃ F : V (i.succAbove 1) ⊗ Δ[1] ⟶ X,
        F ≫ p = snd _ _ ≫ stdSimplex.δ i ≫ σ ∧
        intervalFace _ 0 ≫ F = f ≫ a (i.succAbove 0) ≫ pullback.fst _ _ ∧
        intervalFace _ 1 ≫ F = a (i.succAbove 1) ≫ pullback.fst _ _ ∧
        ∀ y, IsCartesianEdge p (intervalEdge y ≫ F) := by
  let e : (Δ[1] : SSet.{u}) ⟶ S := stdSimplex.δ i ≫ σ
  let M := triangleEdge p σ V a ha i
  have pb := IsPullback.of_hasPullback p e
  constructor
  · rintro ⟨G, hG⟩
    refine ⟨G.hom ≫ pullback.fst p e, ?_, ?_, ?_, fun y ↦ ?_⟩
    · have hOver : G.hom ≫ pullback.snd p e = snd _ _ := G.over
      rw [Category.assoc, pullback.condition, ← Category.assoc, hOver]
    · rw [← Category.assoc, G.atSource, Category.assoc, triangleEdge_source_fst]
    · rw [← Category.assoc, G.atTarget, triangleEdge_target_fst]
    · rw [← Category.assoc]
      exact hp.isCartesianEdge_of_isLocallyCartesianEdge
        ((isLocallyCartesianEdge_iff_of_isPullback pb _).1 (hG y).isLocallyCartesianEdge)
  · rintro ⟨F, hFp, hF0, hF1, hF⟩
    let G := pullback.lift F (snd _ _) hFp
    refine ⟨⟨G, pullback.lift_snd _ _ _, ?_, ?_⟩, fun y ↦ ?_⟩
    · apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, hF0, Category.assoc, triangleEdge_source_fst]
      · change (intervalFace _ 0 ≫ G) ≫ pullback.snd p e =
          (f ≫ M.source ≫ pullback.fst _ _) ≫ pullback.snd p e
        have hSource :
            (M.source ≫ pullback.fst M.projection (intervalVertex 0)) ≫ pullback.snd p e =
              SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
          change (M.source ≫ pullback.fst (pullback.snd p e) (intervalVertex 0)) ≫
            pullback.snd p e = _
          rw [Category.assoc, pullback.condition, ← Category.assoc]
          exact SSet.comp_const _ _
        dsimp only [G]
        rw [Category.assoc, pullback.lift_snd, intervalFace, lift_snd,
          Category.assoc f, hSource, SSet.comp_const]
    · apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, hF1, triangleEdge_target_fst]
      · change (intervalFace _ 1 ≫ G) ≫ pullback.snd p e =
          (M.target ≫ pullback.fst M.projection (intervalVertex 1)) ≫ pullback.snd p e
        have hTarget :
            (M.target ≫ pullback.fst M.projection (intervalVertex 1)) ≫ pullback.snd p e =
              SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
          change (M.target ≫ pullback.fst (pullback.snd p e) (intervalVertex 1)) ≫
            pullback.snd p e = _
          rw [Category.assoc, pullback.condition, ← Category.assoc]
          exact SSet.comp_const _ _
        dsimp only [G]
        rw [Category.assoc, pullback.lift_snd, intervalFace, lift_snd, hTarget]
    · apply isCartesianEdge_of_isPullback pb
      rw [Category.assoc, pullback.lift_fst]
      exact hF y

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Proposition 5.2.1.5.** The composite of the functors associated
to the two consecutive edges of a Cartesian triangle is associated to its
long edge, with the original presentations of the vertex fibers. -/
theorem isAssociatedRight_triangleEdge_comp (hp : IsCartesianFibration p)
    {f : V 1 ⟶ V 0} {g : V 2 ⟶ V 1}
    (hf : (triangleEdge p σ V a ha 2).IsAssociatedRight f)
    (hg : (triangleEdge p σ V a ha 0).IsAssociatedRight g) :
    (triangleEdge p σ V a ha 1).IsAssociatedRight (g ≫ f) := by
  obtain ⟨F, hFp, hF0, hF1, hF⟩ := (isAssociatedRight_triangleEdge_iff p σ V a ha hp 2 f).1 hf
  obtain ⟨G, hGp, hG0, hG1, hG⟩ := (isAssociatedRight_triangleEdge_iff p σ V a ha hp 0 g).1 hg
  change F ≫ p = snd (V 1) Δ[1] ≫ stdSimplex.δ 2 ≫ σ at hFp
  change G ≫ p = snd (V 2) Δ[1] ≫ stdSimplex.δ 0 ≫ σ at hGp
  change intervalFace (V 1) 0 ≫ F = f ≫ a 0 ≫ pullback.fst _ _ at hF0
  change intervalFace (V 1) 1 ≫ F = a 1 ≫ pullback.fst _ _ at hF1
  change intervalFace (V 2) 0 ≫ G = g ≫ a 1 ≫ pullback.fst _ _ at hG0
  change intervalFace (V 2) 1 ≫ G = a 2 ≫ pullback.fst _ _ at hG1
  let L := (g ▷ Δ[1]) ≫ F
  have faceWhisker (j : Fin 2) : intervalFace (V 2) j ≫ (g ▷ Δ[1]) =
      g ≫ intervalFace (V 1) j := by
    rw [intervalFace, intervalFace, lift_whiskerRight, comp_lift,
      Category.id_comp, Category.comp_id, SSet.comp_const]
  have hJoin : (ι₁ : V 2 ⟶ V 2 ⊗ Δ[1]) ≫ L = ι₀ ≫ G := by
    change intervalFace (V 2) 1 ≫ ((g ▷ Δ[1]) ≫ F) = intervalFace (V 2) 0 ≫ G
    rw [← Category.assoc, faceWhisker, Category.assoc, hF1, hG0]
  let H := innerHornGlue L G hJoin
  let i := V 2 ◁ (horn.{u} 2 1).ι
  let b := snd (V 2) (Δ[2] : SSet.{u}) ≫ σ
  have hδ2 : horn₂₁.ι₀₁.{u} ≫ (horn 2 1).ι = stdSimplex.δ (2 : Fin 3) := by simp
  have hδ0 : horn₂₁.ι₁₂.{u} ≫ (horn 2 1).ι = stdSimplex.δ (0 : Fin 3) := by simp
  have sq : CommSq H i p b := ⟨by
    apply (horn₂₁.isPushout.map (tensorLeft (V 2))).hom_ext
    · change (V 2 ◁ horn₂₁.ι₀₁) ≫ H ≫ p = (V 2 ◁ horn₂₁.ι₀₁) ≫ i ≫ b
      dsimp only [H, i, b]
      rw [← Category.assoc, whiskerLeft_ι₀₁_innerHornGlue]
      dsimp only [L]
      rw [Category.assoc, hFp, whiskerRight_snd_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
        hδ2, whiskerLeft_snd_assoc]
    · change (V 2 ◁ horn₂₁.ι₁₂) ≫ H ≫ p = (V 2 ◁ horn₂₁.ι₁₂) ≫ i ≫ b
      dsimp only [H, i, b]
      rw [← Category.assoc, whiskerLeft_ι₁₂_innerHornGlue, hGp,
        ← MonoidalCategory.whiskerLeft_comp_assoc, hδ0, whiskerLeft_snd_assoc]⟩
  let : InnerFibration p := hp.innerFibration
  have hi : innerAnodyneExtensions i :=
    (innerAnodyneExtensions.horn_ι (n := 2) (i := 1) (by decide) (by decide)).whiskerLeft (V 2)
  obtain ⟨T⟩ := ((hi _ (mem_innerFibrations p)).sq_hasLift sq).exists_lift
  have hT0 : (V 2 ◁ stdSimplex.δ (0 : Fin 3)) ≫ T.l = G := by
    rw [← hδ0, MonoidalCategory.whiskerLeft_comp, Category.assoc, T.fac_left]
    exact whiskerLeft_ι₁₂_innerHornGlue L G hJoin
  have hT2 : (V 2 ◁ stdSimplex.δ (2 : Fin 3)) ≫ T.l = L := by
    rw [← hδ2, MonoidalCategory.whiskerLeft_comp, Category.assoc, T.fac_left]
    exact whiskerLeft_ι₀₁_innerHornGlue L G hJoin
  apply (isAssociatedRight_triangleEdge_iff p σ V a ha hp 1 (g ≫ f)).2
  refine ⟨(V 2 ◁ stdSimplex.δ (1 : Fin 3)) ≫ T.l, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, T.fac_right]
    exact whiskerLeft_snd_assoc _ _ _
  · change (ι₀ : V 2 ⟶ V 2 ⊗ Δ[1]) ≫ _ = _
    rw [← Category.assoc, ι₀_whiskerLeft_δ₁, Category.assoc, hT2]
    change intervalFace (V 2) 0 ≫ ((g ▷ Δ[1]) ≫ F) = _
    rw [← Category.assoc, faceWhisker, Category.assoc, hF0, Category.assoc]
    rfl
  · change intervalFace (V 2) 1 ≫ (V 2 ◁ stdSimplex.δ (1 : Fin 3)) ≫ T.l =
      a 2 ≫ pullback.fst _ _
    have hend : intervalFace (V 2) 1 ≫ (V 2 ◁ stdSimplex.δ (1 : Fin 3)) =
        intervalFace (V 2) 1 ≫ (V 2 ◁ stdSimplex.δ (0 : Fin 3)) := by
      rw [intervalFace, lift_whiskerLeft, lift_whiskerLeft]
      congr 1
    rw [← Category.assoc, hend, Category.assoc, hT0]
    exact hG1
  · intro y
    let τ : (Δ[2] : SSet.{u}) ⟶ X := lift (SSet.const y) (𝟙 _) ≫ T.l
    have face (k : Fin 3) :
        stdSimplex.δ k ≫ τ = intervalEdge y ≫ (V 2 ◁ stdSimplex.δ k) ≫ T.l := by
      calc
        stdSimplex.δ k ≫ τ = lift (SSet.const y) (stdSimplex.δ k) ≫ T.l := by
          dsimp only [τ]
          rw [← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id]
        _ = _ := by
          rw [intervalEdge, ← Category.assoc]
          congr 1
    have hLast : IsCartesianEdge p (stdSimplex.δ 0 ≫ τ) := by
      rw [face, hT0]
      exact hG y
    have hFirst : IsCartesianEdge p (stdSimplex.δ 2 ≫ τ) := by
      rw [face, hT2]
      change IsCartesianEdge p (intervalEdge y ≫ (g ▷ Δ[1]) ≫ F)
      rw [← Category.assoc, intervalEdge, lift_whiskerRight, SSet.const_comp]
      exact hF (g.app _ y)
    rw [← face]
    exact (hp.isCartesianEdge_first_iff_long τ hLast).1 hFirst

end

end HigherToposTheory.IntervalCorrespondence
