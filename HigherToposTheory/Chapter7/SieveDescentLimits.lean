module

public import HigherToposTheory.Chapter4.StrictKanLimitCones
public import HigherToposTheory.Chapter7.SieveDescentSections

import all HigherToposTheory.Chapter4.StrictKanLimitCones
import all HigherToposTheory.Chapter4.NativeClassifiedLeftFibrationLimits
import HigherToposTheory.Chapter1.GeometricKanLifting
import HigherToposTheory.Chapter2.InitialFinalObjects
import LeanFormalizations.Quasicategories.InitialVertexLeftAnodyne

/-!
# Descent along a sieve as a limit in spaces

An objectwise Kan simplicial presheaf `F` on a preorder defines a diagram in the
infinity-category `spaces`. We show that `F` is local at a sieve `S` below `U` exactly when its
values on `S`, together with the value at `U` and the restriction maps, form a limit cone in
`spaces`. So the strict condition of
[HTT §7.1.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=715), stated with cofibrant
replacements, is the condition that `F(U)` is the limit of `F(V)` over `V ∈ S`. The legs of the
cone are the restriction maps `F(U) ⟶ F(V)` (`sieveCone_edge`).
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories HigherToposTheory.RelativeNerve
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {B : Type u} [Preorder B]

/-- The cone of restriction arrows from `U` to the elements of a set below `U`. -/
@[expose] def restrictionCone {U : B} {S : Set B} (hU : ∀ V ∈ S, V ≤ U) :
    Cone (Subtype.mono_coe (· ∈ S)).functor.op where
  pt := op U
  π :=
    { app V := (homOfLE (hU V.unop.1 V.unop.2)).op
      naturality _ _ _ := Subsingleton.elim _ _ }

/-- The cone in `spaces` with apex `F(U)`, over the values of `F` on the elements of `S`. -/
def sieveCone (F : Bᵒᵖ ⥤ SSet.{u}) (hF : ∀ V, (F.obj V).KanComplex) {U : B} {S : Set B}
    (hU : ∀ V ∈ S, V ≤ U) :
    simplicialLeftCone ((SSet.uliftFunctor.{u + 1, u}).obj (nerve (S : Type u)ᵒᵖ)) ⟶ spaces.{u} :=
  strictKanCone (nerveLeftCone (restrictionCone hU)) F hF

/-- The diagram of the cone is the restriction to `S` of the diagram of `F` in `spaces`. -/
theorem simplicialLeftConeDiagram_sieveCone (F : Bᵒᵖ ⥤ SSet.{u})
    (hF : ∀ V, (F.obj V).KanComplex) {U : B} {S : Set B} (hU : ∀ V ∈ S, V ≤ U) :
    simplicialLeftConeDiagram.app _ ≫ sieveCone F hF hU =
      (SSet.uliftFunctor.{u + 1, u}).map (nerveOfSet S).hom ≫ strictKanDiagramNerve F hF := by
  rw [sieveCone, simplicialLeftConeDiagram_strictKanCone, simplicialLeftConeDiagram_nerveLeftCone]
  rfl

/-- The apex of the cone is the Kan complex `F(U)`. -/
theorem sieveCone_vertex (F : Bᵒᵖ ⥤ SSet.{u})
    (hF : ∀ V, (F.obj V).KanComplex) {U : B} {S : Set B} (hU : ∀ V ∈ S, V ≤ U) :
    (sieveCone F hF hU).app (op ⦋0⦌) (simplicialLeftConeVertex _) =
      spaces.ofKan ((strictKanDiagram F hF).obj (op U)) := by
  rw [simplicialLeftConeVertex, ← SSet.yonedaEquiv_comp, sieveCone,
    simplicialLeftConePoint_strictKanCone, simplicialLeftConePoint_nerveLeftCone,
    SSet.yonedaEquiv_comp, NatTrans.comp_app, comp_apply]
  refine Eq.trans (congrArg _ ?_) (strictKanDiagramNerve_vertex F hF (op U))
  apply congrArg ULift.up
  have h : (SSet.yonedaEquiv (uliftStdIso.{u, u + 1} ⦋0⦌).inv).down =
      SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) :=
    stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
  refine (congrArg ((nervePoint (op U)).app (op ⦋0⦌)) h).trans ?_
  exact ((SSet.yonedaEquiv_comp (𝟙 _) (nervePoint (op U))).symm.trans
    (congrArg SSet.yonedaEquiv (Category.id_comp _))).trans (Equiv.apply_symm_apply _ _)

/-- The cone of indices under `sieveCone`: its apex is `U` and its diagram is the inclusion
of `S`. -/
def sieveIndexCone {U : B} {S : Set B} (hU : ∀ V ∈ S, V ≤ U) :
    simplicialLeftCone ((SSet.uliftFunctor.{u + 1, u}).obj (nerve (S : Type u)ᵒᵖ)) ⟶
      (SSet.uliftFunctor.{u + 1, u}).obj (nerve Bᵒᵖ) :=
  (liftLeftConeIso.{u, u + 1} _).inv ≫
    (SSet.uliftFunctor.{u + 1, u}).map (nerveLeftCone (restrictionCone hU))

/-- The cone in `spaces` is the diagram of `F` applied to the cone of indices. -/
theorem sieveIndexCone_comp (F : Bᵒᵖ ⥤ SSet.{u}) (hF : ∀ V, (F.obj V).KanComplex) {U : B}
    {S : Set B} (hU : ∀ V ∈ S, V ≤ U) :
    sieveIndexCone hU ≫ strictKanDiagramNerve F hF = sieveCone F hF hU :=
  Category.assoc _ _ _

/-- The apex of the cone of indices is `U`. -/
theorem simplicialLeftConePoint_sieveIndexCone {U : B} {S : Set B} (hU : ∀ V ∈ S, V ≤ U) :
    simplicialLeftConePoint.app _ ≫ sieveIndexCone hU =
      SSet.yonedaEquiv.symm (ULift.up (nerveEquiv.symm (op U))) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let N := nerve (S : Type u)ᵒᵖ
  have h : L.map (simplicialLeftConePoint.app N) ≫ (liftLeftConeIso.{u, u + 1} N).hom =
      (uliftStdIso.{u, u + 1} ⦋0⦌).hom ≫ simplicialLeftConePoint.app (L.obj N) :=
    uliftStdJoinIso_inl.{u, u + 1} ⦋0⦌ _
  have h' : simplicialLeftConePoint.app (L.obj N) ≫ (liftLeftConeIso.{u, u + 1} N).inv =
      (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫ L.map (simplicialLeftConePoint.app N) := by
    rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]
  rw [sieveIndexCone, ← Category.assoc, h', Category.assoc, ← Functor.map_comp,
    simplicialLeftConePoint_nerveLeftCone]
  apply SSet.yonedaEquiv.injective
  refine Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm
  exact congrArg ULift.up (ComposableArrows.ext₀ rfl)

/-- The diagram of the cone of indices is the inclusion of `S`. -/
theorem simplicialLeftConeDiagram_sieveIndexCone {U : B} {S : Set B} (hU : ∀ V ∈ S, V ≤ U) :
    simplicialLeftConeDiagram.app _ ≫ sieveIndexCone hU =
      (SSet.uliftFunctor.{u + 1, u}).map (nerveOfSet S).hom := by
  rw [sieveIndexCone, ← liftLeftConeIso_inclusion.{u, u + 1}, Category.assoc,
    Iso.hom_inv_id_assoc, ← Functor.map_comp, simplicialLeftConeDiagram_nerveLeftCone]
  rfl

/-- The legs of the cone are the restriction maps: an edge from the cone point to `V ∈ S` is sent
to the edge of `spaces` which the diagram of `F` assigns to `V ≤ U`. By
`strictKanDiagramNerve_edge` that edge is the map `F(U) ⟶ F(V)`. -/
theorem sieveCone_edge (F : Bᵒᵖ ⥤ SSet.{u}) (hF : ∀ V, (F.obj V).KanComplex) {U : B} {S : Set B}
    (hU : ∀ V ∈ S, V ≤ U) (V : S)
    (e : (simplicialLeftCone ((SSet.uliftFunctor.{u + 1, u}).obj (nerve (S : Type u)ᵒᵖ))) _⦋1⦌)
    (h₀ : (simplicialLeftCone _).δ 1 e = simplicialLeftConeVertex _)
    (h₁ : (simplicialLeftCone _).δ 0 e =
      (simplicialLeftConeDiagram.app ((SSet.uliftFunctor.{u + 1, u}).obj
        (nerve (S : Type u)ᵒᵖ))).app (op ⦋0⦌) (ULift.up (nerveEquiv.symm (op V)))) :
    (sieveCone F hF hU).app (op ⦋1⦌) e = (strictKanDiagramNerve F hF).app (op ⦋1⦌)
      (ULift.up (ComposableArrows.mk₁ (homOfLE (hU V.1 V.2)).op)) := by
  rw [← sieveIndexCone_comp, NatTrans.comp_app, comp_apply]
  refine congrArg ((strictKanDiagramNerve F hF).app (op ⦋1⦌)) ?_
  have k₀ := ((sieveIndexCone hU).naturality_apply (SimplexCategory.δ 1).op e).symm.trans
    ((congrArg ((sieveIndexCone hU).app (op ⦋0⦌)) h₀).trans
      ((SSet.yonedaEquiv_comp _ _).symm.trans
        ((congrArg SSet.yonedaEquiv (simplicialLeftConePoint_sieveIndexCone hU)).trans
          (Equiv.apply_symm_apply _ _))))
  have k₁ := ((sieveIndexCone hU).naturality_apply (SimplexCategory.δ 0).op e).symm.trans
    ((congrArg ((sieveIndexCone hU).app (op ⦋0⦌)) h₁).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        (simplicialLeftConeDiagram_sieveIndexCone hU) (op ⦋0⦌)) _))
  exact congrArg ULift.up (ComposableArrows.ext₁
    (congrArg (fun z : ULift.{u + 1} (ComposableArrows Bᵒᵖ 0) ↦ z.down.obj 0) k₀)
    (congrArg (fun z : ULift.{u + 1} (ComposableArrows Bᵒᵖ 0) ↦ z.down.obj 0) k₁)
    (Subsingleton.elim _ _))

/-- Every `V ∈ S` has a leg: an edge of the cone from the cone point to `V`. -/
theorem exists_sieveCone_edge {S : Set B} (V : S) :
    ∃ e : (simplicialLeftCone
        ((SSet.uliftFunctor.{u + 1, u}).obj (nerve (S : Type u)ᵒᵖ))) _⦋1⦌,
      (simplicialLeftCone _).δ 1 e = simplicialLeftConeVertex _ ∧
      (simplicialLeftCone _).δ 0 e =
        (simplicialLeftConeDiagram.app ((SSet.uliftFunctor.{u + 1, u}).obj
          (nerve (S : Type u)ᵒᵖ))).app (op ⦋0⦌) (ULift.up (nerveEquiv.symm (op V))) := by
  let N := (SSet.uliftFunctor.{u + 1, u}).obj (nerve (S : Type u)ᵒᵖ)
  let v : (Δ[0] : SSet.{u + 1}) ⟶ N := SSet.yonedaEquiv.symm (ULift.up (nerveEquiv.symm (op V)))
  let E : Δ[1] ⟶ simplicialLeftCone N :=
    (HigherToposTheory.simplicialJoinStdIso 0 0).inv ≫ simplicialLeftConeFunctor.map v
  have a : AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ 1 := by
    ext i; fin_cases i; rfl
  have b : AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ 0 := by
    ext i; fin_cases i; rfl
  have h₀ : stdSimplex.map (SimplexCategory.δ 1) ≫ E = simplicialLeftConePoint.app _ := by
    rw [← a]
    refine (congrArg (· ≫ _) (HigherToposTheory.simplicialJoinStdIso_inl.{u + 1} 0 0).symm).trans ?_
    refine (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc _ _)).trans ?_)
    exact (simplicialLeftConePoint.naturality v).symm.trans (Category.id_comp _)
  have h₁ : stdSimplex.map (SimplexCategory.δ 0) ≫ E = v ≫ simplicialLeftConeDiagram.app _ := by
    rw [← b]
    refine (congrArg (· ≫ _) (HigherToposTheory.simplicialJoinStdIso_inr.{u + 1} 0 0).symm).trans ?_
    refine (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc _ _)).trans ?_)
    exact (simplicialLeftConeDiagram.naturality v).symm
  refine ⟨SSet.yonedaEquiv E, ?_, ?_⟩
  · exact (SSet.yonedaEquiv_naturality (SimplexCategory.δ 1) E).trans (congrArg SSet.yonedaEquiv h₀)
  · refine (SSet.yonedaEquiv_naturality (SimplexCategory.δ 0) E).trans
      ((congrArg SSet.yonedaEquiv h₁).trans ((SSet.yonedaEquiv_comp _ _).trans ?_))
    exact congrArg _ (Equiv.apply_symm_apply _ _)

private theorem nerveLeftCone_restrictionCone {U : B} {S : Set B} (hU : ∀ V ∈ S, V ≤ U) :
    ∃ c : simplicialLeftCone (nerve (S : Type u)ᵒᵖ) ⟶ nerve (Set.Iic U : Type u)ᵒᵖ,
      simplicialLeftConeDiagram.app _ ≫ c = nerveOfSetMap (T := Set.Iic U) hU ∧
      leftAnodyneExtensions (simplicialLeftConePoint.app _ ≫ c) ∧
      c ≫ (nerveOfSet (Set.Iic U)).hom = nerveLeftCone (restrictionCone hU) := by
  let G : (S : Type u)ᵒᵖ ⥤ (Set.Iic U : Type u)ᵒᵖ :=
    (Monotone.functor (f := Set.inclusion (t := Set.Iic U) hU) fun _ _ hab ↦ hab).op
  let t : Cone G :=
    { pt := op ⟨U, le_refl U⟩
      π :=
        { app V := (homOfLE (show (G.obj V).unop ≤ ⟨U, le_refl U⟩ from hU V.unop.1 V.unop.2)).op
          naturality _ _ _ := Subsingleton.elim _ _ } }
  have ht : CategoryTheory.Limits.IsInitial t.pt :=
    IsInitial.ofUniqueHom (fun V ↦ (homOfLE (show V.unop ≤ ⟨U, le_refl U⟩ from V.unop.2)).op)
      fun _ _ ↦ Subsingleton.elim _ _
  refine ⟨nerveLeftCone t, simplicialLeftConeDiagram_nerveLeftCone t, ?_, ?_⟩
  · rw [simplicialLeftConePoint_nerveLeftCone]
    exact ((isInitial_nerve_iff_nonempty_isInitial _).2 ⟨ht⟩).leftAnodyneExtensions_point
  · exact nerveLeftCone_nerveMap _ t

private theorem weakEquivalence_restriction_iff_homotopyInverse {K L X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : leftFibrations p) (i : K ⟶ L) (g : L ⟶ Y) :
    simplicialGeometricWeakEquivalences (sectionSpaceRestriction i p g) ↔
      HasSimplicialHomotopyInverse (sectionSpaceRestriction i p g) := by
  let : (sectionSpace p g).KanComplex := kanComplex_sectionSpace_left hp _
  let : (sectionSpace p (i ≫ g)).KanComplex := kanComplex_sectionSpace_left hp _
  exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).trans
    (isIso_toKanHomotopyCategory_map_iff_of_kan _)

/-- An objectwise Kan simplicial presheaf `F` is local at a sieve `S` below `U` exactly when
`F(U)` is the limit in `spaces` of the values of `F` on `S`. -/
theorem isLocalAtCoveringSieve_iff_isLimitDiagram (F : Bᵒᵖ ⥤ SSet.{u})
    (hF : ∀ V, (F.obj V).KanComplex) {U : B} {S : Set B} (hS : IsLowerSet S)
    (hU : ∀ V ∈ S, V ≤ U) :
    IsLocalAtCoveringSieve F hS hU ↔ IsLimitDiagram (sieveCone F hF hU) := by
  obtain ⟨c, hc, hv, hcone⟩ := nerveLeftCone_restrictionCone hU
  have h := isLimitDiagram_strictKanCone_comp_iff c hv (nerveOfSet (Set.Iic U)).hom F hF
  rw [hcone, hc] at h
  refine (isLocalAtCoveringSieve_iff_sectionSpaceRestriction F hF hS hU).trans (Iff.trans ?_ h.symm)
  exact weakEquivalence_restriction_iff_homotopyInverse
    (leftFibrations_relativeNerveProjection F hF) _ _

/-- The projective sheaf condition for a prescribed coverage says that `F(U)` is the limit in
`spaces` of the values of `F` on each covering sieve of `U`. -/
theorem isSimplicialPresheafSheaf_iff_isLimitDiagram (covers : B → Set B → Prop)
    (F : Bᵒᵖ ⥤ SSet.{u}) (hF : ∀ V, (F.obj V).KanComplex) :
    IsSimplicialPresheafSheaf covers F ↔
      ∀ (U : B) (S : Set B) (_ : IsLowerSet S) (hU : ∀ V ∈ S, V ≤ U), covers U S →
        IsLimitDiagram (sieveCone F hF hU) :=
  forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun hS ↦ forall_congr' fun hU ↦
    imp_congr_right fun _ ↦ isLocalAtCoveringSieve_iff_isLimitDiagram F hF hS hU

end

end HigherToposTheory
