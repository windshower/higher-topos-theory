module

public import HigherToposTheory.Chapter3.MarkedDiagramProjectiveModel
public import HigherToposTheory.Chapter3.MarkedStraighteningAnodyne
public import HigherToposTheory.Chapter3.MarkedStraighteningCofibrations
public import HigherToposTheory.Chapter3.MarkedCartesianModel
public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
import HigherToposTheory.Chapter3.SharpSimplicialCartesianModel
import HigherToposTheory.Chapter3.MarkedSmallObject
import HigherToposTheory.Chapter3.CartesianStrongInverse
import HigherToposTheory.Chapter3.MarkedPushoutProducts
import HigherToposTheory.Chapter3.SharpRightAnodyne
import HigherToposTheory.Chapter2.UndercategoryFibers
import HigherToposTheory.Chapter2.OneSidedFibrationDuality

/-!
# Marked straightening is a left Quillen functor

[HTT Corollary 3.2.1.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=197)
(April 9, 2017, printed p. 179). Marked straightening preserves all Cartesian
equivalences and therefore forms a Quillen adjunction between the Cartesian
model category `MarkedSSetOver S` and the projective model category
`MarkedSimplicialPresheafDiagram B`.

We factor any Cartesian equivalence through marked-anodyne fibrant replacements
to reduce to a map between naturally marked Cartesian fibrations, which admits a
strong homotopy inverse (`exists_strongInverse_of_isCartesianEquivalence`).
Each strong homotopy extends across `coherentIso♭ ⟶ coherentIso♯`, giving a
sharp interval homotopy whose `1`-endpoint is marked anodyne, hence sent to a
projective trivial cofibration by HTT Proposition 3.2.1.11. Thus marked
straightening sends strongly homotopic maps to equal morphisms in the projective
localization, and sends Cartesian equivalences to projective weak equivalences.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory CategoryTheory.MorphismProperty
  HomotopicalAlgebra SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {S : SSet.{u}} {B : SmallSimplicialCategory.{u}}
  (φ : coherentRealization.obj S ⟶ B)

private theorem projectiveTrivialCofibrations_le_diagramWeakEquivalences
    [ModelCategory (MarkedSimplicialPresheafDiagram B)]
    (hW : weakEquivalences (MarkedSimplicialPresheafDiagram B) =
      MarkedSimplicialPresheafDiagram.diagramWeakEquivalences B)
    (hF : fibrations (MarkedSimplicialPresheafDiagram B) =
      MarkedSimplicialPresheafDiagram.projectiveFibrations B) :
    MarkedSimplicialPresheafDiagram.projectiveTrivialCofibrations B ≤
      MarkedSimplicialPresheafDiagram.diagramWeakEquivalences B := by
  intro X Y f hf
  rw [← hW]
  have htf : trivialCofibrations (MarkedSimplicialPresheafDiagram B) f := by
    rw [← fibrations_llp, hF]
    exact hf
  exact (weakEquivalence_iff f).1 ((mem_trivialCofibrations_iff f).1 htf).2

private theorem exists_markedAnodyne_fibrantReplacement (X : MarkedSSetOver S) :
    ∃ (X' : MarkedSSetOver S) (i : X ⟶ X'),
      MarkedSSet.markedAnodyne i.left ∧ MarkedSSet.markedAnodyne.rlp X'.hom := by
  let fac := MorphismProperty.factorizationData MarkedSSet.markedAnodyne
    MarkedSSet.markedAnodyne.rlp X.hom
  refine ⟨Over.mk fac.p, Over.homMk fac.i fac.fac, fac.hi, fac.hp⟩

private theorem rightAnodyne_stdSimplex_delta_zero :
    LeanFormalizations.Quasicategories.rightAnodyneExtensions
      (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  rw [stdSimplex.δ_zero_eq_const]
  exact (HigherToposTheory.isRightAnodyne_iff_rightAnodyneExtensions _).1
    (HigherToposTheory.isRightAnodyne_const_stdSimplex_last 1)

private theorem localization_map_eq_of_stronglyHomotopic
    [ModelCategory (MarkedSimplicialPresheafDiagram B)]
    (hW : weakEquivalences (MarkedSimplicialPresheafDiagram B) =
      MarkedSimplicialPresheafDiagram.diagramWeakEquivalences B)
    (hF : fibrations (MarkedSimplicialPresheafDiagram B) =
      MarkedSimplicialPresheafDiagram.projectiveFibrations B)
    {X Y : MarkedSSetOver S} (hY : MarkedSSet.markedAnodyne.rlp Y.hom)
    {u v : X ⟶ Y} (huv : MarkedSSet.StronglyHomotopic u v) :
    (weakEquivalences (MarkedSimplicialPresheafDiagram B)).Q.map
        ((coherentMarkedStraighteningFunctor φ).map u) =
      (weakEquivalences (MarkedSimplicialPresheafDiagram B)).Q.map
        ((coherentMarkedStraighteningFunctor φ).map v) := by
  let Q := (weakEquivalences (MarkedSimplicialPresheafDiagram B)).Q
  let St := coherentMarkedStraighteningFunctor φ
  obtain ⟨k, hk₀, hk₁⟩ := (MarkedSSet.stronglyHomotopic_iff_coherentIso u v).1 huv
  let H₀ := MarkedSSet.flatMapOverEquiv coherentIso.{u} X Y k
  have hKan : coherentIso.{u}.KanComplex := (SSet.modelCategoryQuillen.fibration_iff _).2
    (fun _ _ j hj ↦ coherentIso.rlp_terminal_from j (SSet.modelCategoryQuillen.J_le_monomorphisms _ hj))
  have hflatSharp : MarkedSSet.markedAnodyne (MarkedSSet.flatToSharp.app coherentIso.{u}) :=
    MarkedSSet.markedAnodyne_flatToSharp coherentIso.{u}
  have hwh : MarkedSSet.markedAnodyne (MarkedSSet.flatToSharp.app coherentIso.{u} ▷ X.left) :=
    MarkedSSet.markedAnodyne_whiskerRight hflatSharp X.left
  have hsq : CommSq H₀.1 (MarkedSSet.flatToSharp.app coherentIso.{u} ▷ X.left) Y.hom
      (snd (MarkedSSet.sharp.obj coherentIso.{u}) X.left ≫ X.hom) :=
    ⟨H₀.2.trans (by rw [whiskerRight_snd_assoc])⟩
  have : HasLiftingProperty (MarkedSSet.flatToSharp.app coherentIso.{u} ▷ X.left) Y.hom :=
    hY _ hwh
  let H' : MarkedSSet.sharp.obj coherentIso.{u} ⊗ X.left ⟶ Y.left := hsq.lift
  let edgeMap : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} := SSet.yonedaEquiv.symm coherentIso.hom.edge
  let H : MarkedSSet.sharpTensor (Δ[1] : SSet.{u}) X ⟶ Y :=
    Over.homMk ((MarkedSSet.sharp.map edgeMap ▷ X.left) ≫ H') (by
      rw [Category.assoc, hsq.fac_right, whiskerRight_snd_assoc]
      apply MarkedSSet.hom_ext
      exact (MarkedSSet.sharpTensor_obj_hom Δ[1] X).symm)
  let s₀ : MarkedSSet.sharpTensor (Δ[0] : SSet.{u}) X ⟶ MarkedSSet.sharpTensor (Δ[1] : SSet.{u}) X :=
    ((MarkedSSet.sharpTensorBifunctor S).map (stdSimplex.δ (0 : Fin 2))).app X
  let s₁ : MarkedSSet.sharpTensor (Δ[0] : SSet.{u}) X ⟶ MarkedSSet.sharpTensor (Δ[1] : SSet.{u}) X :=
    ((MarkedSSet.sharpTensorBifunctor S).map (stdSimplex.δ (1 : Fin 2))).app X
  let π : MarkedSSet.sharpTensor (Δ[1] : SSet.{u}) X ⟶ MarkedSSet.sharpTensor (Δ[0] : SSet.{u}) X :=
    ((MarkedSSet.sharpTensorBifunctor S).map (stdSimplex.isTerminalObj₀.from Δ[1])).app X
  have hs₀π : s₀ ≫ π = 𝟙 _ := by
    change (((MarkedSSet.sharpTensorBifunctor S).map (stdSimplex.δ (0 : Fin 2))).app X) ≫
      (((MarkedSSet.sharpTensorBifunctor S).map (stdSimplex.isTerminalObj₀.from Δ[1])).app X) = _
    rw [← NatTrans.comp_app, ← CategoryTheory.Functor.map_comp,
      stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 _), CategoryTheory.Functor.map_id, NatTrans.id_app]
  have hs₁π : s₁ ≫ π = 𝟙 _ := by
    change (((MarkedSSet.sharpTensorBifunctor S).map (stdSimplex.δ (1 : Fin 2))).app X) ≫
      (((MarkedSSet.sharpTensorBifunctor S).map (stdSimplex.isTerminalObj₀.from Δ[1])).app X) = _
    rw [← NatTrans.comp_app, ← CategoryTheory.Functor.map_comp,
      stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 _), CategoryTheory.Functor.map_id, NatTrans.id_app]
  have hs₀_ma : MarkedSSet.markedAnodyne s₀.left :=
    MarkedSSet.markedAnodyne_whiskerRight
      (MarkedSSet.markedAnodyne_sharp_map_of_rightAnodyne rightAnodyne_stdSimplex_delta_zero) X.left
  have hs₀_we : weakEquivalences (MarkedSimplicialPresheafDiagram B) (St.map s₀) := by
    rw [hW]
    exact projectiveTrivialCofibrations_le_diagramWeakEquivalences hW hF _
      (coherentMarkedStraightening_map_projectiveTrivialCofibration φ s₀ hs₀_ma)
  have : IsIso (Q.map (St.map s₀)) := Localization.inverts Q _ _ hs₀_we
  have hQπ_left : Q.map (St.map s₀) ≫ Q.map (St.map π) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hs₀π,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  have hQπ : Q.map (St.map π) = inv (Q.map (St.map s₀)) :=
    IsIso.eq_inv_of_hom_inv_id hQπ_left
  have hQeq : Q.map (St.map s₁) = Q.map (St.map s₀) := by
    have h1 : Q.map (St.map s₁) ≫ Q.map (St.map π) = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hs₁π,
        CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    rw [hQπ] at h1
    exact ((IsIso.comp_inv_eq _).1 h1).trans (Category.id_comp _)
  let ptIso : MarkedSSet.sharpTensor (Δ[0] : SSet.{u}) X ≅ X :=
    Over.isoMk
      { hom := ⟨snd (Δ[0] : SSet.{u}) X.left.obj, fun he ↦ he.2⟩
        inv := ⟨lift (stdSimplex.isTerminalObj₀.from X.left.obj) (𝟙 X.left.obj),
          fun he ↦ ⟨trivial, by simpa using he⟩⟩
        hom_inv_id := MarkedSSet.hom_ext (by
          change snd (Δ[0] : SSet.{u}) X.left.obj ≫
              lift (stdSimplex.isTerminalObj₀.from X.left.obj) (𝟙 X.left.obj) =
            𝟙 ((Δ[0] : SSet.{u}) ⊗ X.left.obj)
          apply CartesianMonoidalCategory.hom_ext
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
          · simp)
        inv_hom_id := MarkedSSet.hom_ext (by
          change lift (stdSimplex.isTerminalObj₀.from X.left.obj) (𝟙 X.left.obj) ≫
              snd (Δ[0] : SSet.{u}) X.left.obj = 𝟙 X.left.obj
          simp) }
      (MarkedSSet.hom_ext (by
        rw [MarkedSSet.comp_hom, MarkedSSet.sharpTensor_obj_hom]))
  have hpoint_eq (p : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))
      (c : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u}) (hpc : p ≫ edgeMap = c)
      (f : X ⟶ Y) (hck : c ≫ k = MarkedSSet.flatMapOverVertexEquiv X Y f) :
      ((MarkedSSet.sharpTensorBifunctor S).map p).app X ≫ H = ptIso.hom ≫ f := by
    apply Over.OverMorphism.ext
    apply MarkedSSet.hom_ext
    have hf1 : (MarkedSSet.flatMapOverEquiv (Δ[0] : SSet.{u}) X Y (c ≫ k)).1 =
        snd (MarkedSSet.flat.obj Δ[0]) X.left ≫ f.left := by
      rw [hck, MarkedSSet.flatMapOverEquiv_vertex]
    rw [MarkedSSet.flatMapOverEquiv_comp_parameter] at hf1
    have hfac : H'.hom = H₀.1.hom := by
      have h1 := congrArg MarkedSSet.Hom.hom hsq.fac_left
      have h2 : (MarkedSSet.flatToSharp.app coherentIso.{u} ▷ X.left).hom =
          𝟙 (coherentIso.{u} ⊗ X.left.obj) := by
        change (𝟙 coherentIso.{u} ▷ X.left.obj) = 𝟙 (coherentIso.{u} ⊗ X.left.obj)
        exact MonoidalCategory.id_whiskerRight _ _
      rw [MarkedSSet.comp_hom, h2] at h1
      exact (Category.id_comp _).symm.trans h1
    have hLHS : (((MarkedSSet.sharpTensorBifunctor S).map p).app X ≫ H).left.hom =
        (c ▷ X.left.obj) ≫ H₀.1.hom := by
      change (p ▷ X.left.obj) ≫ (edgeMap ▷ X.left.obj) ≫ H'.hom = _
      rw [← Category.assoc, ← comp_whiskerRight, hpc, hfac]
    rw [hLHS]
    exact congrArg MarkedSSet.Hom.hom hf1
  have hs₁H : s₁ ≫ H = ptIso.hom ≫ u :=
    hpoint_eq (stdSimplex.δ (1 : Fin 2)) (SSet.const coherentIso.x₀) (by
      change stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm coherentIso.hom.edge = _
      rw [coherentIso.hom.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]) u hk₀
  have hs₀H : s₀ ≫ H = ptIso.hom ≫ v :=
    hpoint_eq (stdSimplex.δ (0 : Fin 2)) (SSet.const coherentIso.x₁) (by
      change stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm coherentIso.hom.edge = _
      rw [coherentIso.hom.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]) v hk₁
  have hIso : Q.map (St.map ptIso.hom) ≫ Q.map (St.map u) =
      Q.map (St.map ptIso.hom) ≫ Q.map (St.map v) := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
      ← hs₁H, ← hs₀H, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, hQeq]
  exact (cancel_epi (Q.map (St.map ptIso.hom))).1 hIso

private theorem coherentMarkedStraightening_map_weakEquivalence_of_fibrant
    [ModelCategory (MarkedSimplicialPresheafDiagram B)]
    (hW : weakEquivalences (MarkedSimplicialPresheafDiagram B) =
      MarkedSimplicialPresheafDiagram.diagramWeakEquivalences B)
    (hF : fibrations (MarkedSimplicialPresheafDiagram B) =
      MarkedSimplicialPresheafDiagram.projectiveFibrations B)
    {X Y : MarkedSSetOver S} (hX : MarkedSSet.markedAnodyne.rlp X.hom)
    (hY : MarkedSSet.markedAnodyne.rlp Y.hom) {f : X ⟶ Y}
    (hf : MarkedSSet.IsCartesianEquivalence f) :
    MarkedSimplicialPresheafDiagram.diagramWeakEquivalences B
      ((coherentMarkedStraighteningFunctor φ).map f) := by
  obtain ⟨hp, hmX⟩ := (MarkedSSet.rlp_markedAnodyne_toSharp_iff_eq_natural X.left X.hom.hom).1 hX
  obtain ⟨hq, hmY⟩ := (MarkedSSet.rlp_markedAnodyne_toSharp_iff_eq_natural Y.left Y.hom.hom).1 hY
  let natIso (Z : MarkedSSetOver S) (h : IsCartesianFibration Z.hom.hom)
      (hm : Z.left = MarkedSSet.natural Z.hom.hom h) :
      Z ≅ MarkedSSetOver.mk (MarkedSSet.natural Z.hom.hom h) Z.hom.hom :=
    Over.isoMk (eqToIso hm) (by
      apply MarkedSSet.hom_ext
      have hu : (eqToHom hm).hom = 𝟙 Z.left.obj := by
        change MarkedSSet.forget.map (eqToHom hm) = _
        rw [eqToHom_map]; rfl
      change (eqToHom hm).hom ≫ Z.hom.hom = Z.hom.hom
      rw [hu, Category.id_comp])
  let eX := natIso X hp hmX
  let eY := natIso Y hq hmY
  let f' := eX.inv ≫ f ≫ eY.hom
  have hf' : MarkedSSet.IsCartesianEquivalence f' :=
    (MarkedSSet.cartesianEquivalences S).comp_mem _ _
      (MarkedSSet.isCartesianEquivalence_of_isIso eX.inv)
      ((MarkedSSet.cartesianEquivalences S).comp_mem _ _ hf
        (MarkedSSet.isCartesianEquivalence_of_isIso eY.hom))
  obtain ⟨r', hfr', hrf'⟩ := MarkedSSet.exists_strongInverse_of_isCartesianEquivalence hp hq hf'
  let X' := MarkedSSetOver.mk (MarkedSSet.natural X.hom.hom hp) X.hom.hom
  let Y' := MarkedSSetOver.mk (MarkedSSet.natural Y.hom.hom hq) Y.hom.hom
  have hX'_rlp : MarkedSSet.markedAnodyne.rlp X'.hom :=
    (MarkedSSet.rlp_markedAnodyne_toSharp_iff_eq_natural X'.left X'.hom.hom).2 ⟨hp, rfl⟩
  have hY'_rlp : MarkedSSet.markedAnodyne.rlp Y'.hom :=
    (MarkedSSet.rlp_markedAnodyne_toSharp_iff_eq_natural Y'.left Y'.hom.hom).2 ⟨hq, rfl⟩
  let Q := (weakEquivalences (MarkedSimplicialPresheafDiagram B)).Q
  let St := coherentMarkedStraighteningFunctor φ
  have h1 : Q.map (St.map f') ≫ Q.map (St.map r') = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
      localization_map_eq_of_stronglyHomotopic φ hW hF hX'_rlp hfr',
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  have h2 : Q.map (St.map r') ≫ Q.map (St.map f') = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
      localization_map_eq_of_stronglyHomotopic φ hW hF hY'_rlp hrf',
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  have : IsIso (Q.map (St.map f')) := ⟨⟨Q.map (St.map r'), h1, h2⟩⟩
  have hSt_f' : weakEquivalences (MarkedSimplicialPresheafDiagram B) (St.map f') :=
    (weakEquivalence_iff _).1 ((weakEquivalence_iff_localization_isIso (St.map f')).2 inferInstance)
  have hSt_eq : St.map f' = St.map eX.inv ≫ St.map f ≫ St.map eY.hom := by
    simp only [f', Functor.map_comp]
  rw [hSt_eq] at hSt_f'
  rw [← hW]
  exact (weakEquivalences _).of_postcomp _ _
    ((weakEquivalences _).of_isIso (St.map eY.hom))
    ((weakEquivalences _).of_precomp _ _
      ((weakEquivalences _).of_isIso (St.map eX.inv)) hSt_f')

/-- **HTT Corollary 3.2.1.16.** Marked straightening preserves all Cartesian equivalences. -/
theorem coherentMarkedStraightening_map_weakEquivalence
    {X Y : MarkedSSetOver S} (f : X ⟶ Y) (hf : MarkedSSet.IsCartesianEquivalence f) :
    MarkedSimplicialPresheafDiagram.diagramWeakEquivalences B
      ((coherentMarkedStraighteningFunctor φ).map f) := by
  obtain ⟨M, _, hW, hF⟩ := MarkedSimplicialPresheafDiagram.exists_projectiveModelCategory B
  let := M
  obtain ⟨X', iX, hiX, hX'⟩ := exists_markedAnodyne_fibrantReplacement X
  obtain ⟨Y', iY, hiY, hY'⟩ := exists_markedAnodyne_fibrantReplacement Y
  have : HasLiftingProperty iX.left Y'.hom := hY' _ hiX
  have hsq : CommSq (f.left ≫ iY.left) iX.left Y'.hom X'.hom :=
    ⟨by rw [Category.assoc, Over.w iY, Over.w f, ← Over.w iX]⟩
  let f' : X' ⟶ Y' := Over.homMk hsq.lift hsq.fac_right
  have hcomm : iX ≫ f' = f ≫ iY := Over.OverMorphism.ext hsq.fac_left
  have hiX_ce : MarkedSSet.IsCartesianEquivalence iX :=
    MarkedSSet.isCartesianEquivalence_of_markedAnodyne iX hiX
  have hiY_ce : MarkedSSet.IsCartesianEquivalence iY :=
    MarkedSSet.isCartesianEquivalence_of_markedAnodyne iY hiY
  have hf' : MarkedSSet.IsCartesianEquivalence f' :=
    (MarkedSSet.cartesianEquivalences S).of_precomp iX f' hiX_ce
      (hcomm ▸ (MarkedSSet.cartesianEquivalences S).comp_mem f iY hf hiY_ce)
  have hSt_f' := coherentMarkedStraightening_map_weakEquivalence_of_fibrant φ hW hF hX' hY' hf'
  have hSt_iX := projectiveTrivialCofibrations_le_diagramWeakEquivalences hW hF _
    (coherentMarkedStraightening_map_projectiveTrivialCofibration φ iX hiX)
  have hSt_iY := projectiveTrivialCofibrations_le_diagramWeakEquivalences hW hF _
    (coherentMarkedStraightening_map_projectiveTrivialCofibration φ iY hiY)
  have hSt_comm : (coherentMarkedStraighteningFunctor φ).map iX ≫
        (coherentMarkedStraighteningFunctor φ).map f' =
      (coherentMarkedStraighteningFunctor φ).map f ≫
        (coherentMarkedStraighteningFunctor φ).map iY := by
    rw [← Functor.map_comp, ← Functor.map_comp, hcomm]
  rw [← hW] at hSt_f' hSt_iX hSt_iY ⊢
  exact (weakEquivalences _).of_postcomp _ _ hSt_iY
    (hSt_comm ▸ (weakEquivalences _).comp_mem _ _ hSt_iX hSt_f')

/-- Marked straightening and unstraightening form a Quillen adjunction between the
Cartesian model structure on `MarkedSSetOver S` and the projective model structure
on `MarkedSimplicialPresheafDiagram B` (HTT Proposition 3.2.1.7 and Corollary 3.2.1.16). -/
theorem isQuillenAdjunction_coherentMarkedStraightening
    [ModelCategory (MarkedSSetOver S)]
    [ModelCategory (MarkedSimplicialPresheafDiagram B)]
    (hCS : HomotopicalAlgebra.cofibrations (MarkedSSetOver S) = MarkedSSet.cofibrationsOver S)
    (hWS : weakEquivalences (MarkedSSetOver S) = MarkedSSet.cartesianEquivalences S)
    (hCB : HomotopicalAlgebra.cofibrations (MarkedSimplicialPresheafDiagram B) =
      MarkedSimplicialPresheafDiagram.projectiveCofibrations B)
    (hWB : weakEquivalences (MarkedSimplicialPresheafDiagram B) =
      MarkedSimplicialPresheafDiagram.diagramWeakEquivalences B) :
    IsQuillenAdjunction (coherentMarkedStraighteningAdjunction φ) where
  map_cofibration {X Y} f hf := by
    rw [hCS] at hf
    rw [hCB]
    exact coherentMarkedStraightening_map_projectiveCofibration φ f hf
  map_trivialCofibration {X Y} f hf := by
    rw [mem_trivialCofibrations_iff] at hf ⊢
    refine ⟨(cofibration_iff _).2 ?_, (weakEquivalence_iff _).2 ?_⟩
    · rw [hCB]
      exact coherentMarkedStraightening_map_projectiveCofibration φ f
        (hCS ▸ (cofibration_iff f).1 hf.1)
    · rw [hWB]
      refine coherentMarkedStraightening_map_weakEquivalence φ f ?_
      change MarkedSSet.cartesianEquivalences S f
      rw [← hWS]
      exact (weakEquivalence_iff f).1 hf.2

end

end HigherToposTheory
