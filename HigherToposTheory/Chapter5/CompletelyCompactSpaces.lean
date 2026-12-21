module

public import HigherToposTheory.Chapter5.CompletelyCompactPresheaves
public import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter2.JoyalBergnerComparison
import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import all HigherToposTheory.Chapter5.FullyFaithfulPresheafFunctors
import all HigherToposTheory.Chapter5.Presheaves

/-!
# Completely compact spaces

HTT Example 5.1.6.9 identifies the completely compact spaces with the
objects equivalent to the one-point space. The comparison with presheaves
on the point uses evaluation at the original vertex.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe s u

namespace HigherToposTheory

noncomputable section

private abbrev basePoint : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

/-- The value of the literal point representable at the original vertex. -/
abbrev printedPointYonedaValue : spaces.{u} _⦋0⦌ :=
  presheaves.pointIso.hom.app (op ⦋0⦌)
    (printedYonedaVertex (stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 1)))

set_option backward.isDefEq.respectTransparency false in
private def pointValueIsTerminal : IsTerminal (spaces.vertexEquiv printedPointYonedaValue.{u}).obj := by
  rw [show printedPointYonedaValue.{u} =
    presheaves.pointVertexEquiv (printedYonedaVertex basePoint.{u}) from
      presheaves.pointIso_hom_app _]
  have hv : presheaves.vertexEquiv (Δ[0] : SSet.{u}) (printedYonedaVertex basePoint.{u}) =
      printedYonedaPresheaf basePoint.{u} := by
    apply (presheaves.vertexEquiv (Δ[0] : SSet.{u})).symm.injective
    erw [Equiv.symm_apply_apply, presheaves.vertexEquiv,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv, ← printedYonedaPresheaf_asVertex]
  change IsTerminal (spaces.vertexEquiv (SSet.yonedaEquiv
    ((isTerminalUliftOpPoint.{u+1,u}.uniqueUpToIso stdSimplex.isTerminalObj₀).homCongr
      (Iso.refl spaces.{u}) (presheaves.vertexEquiv _ (printedYonedaVertex basePoint.{u}))))).obj
  erw [hv, Iso.homCongr_apply, Iso.refl_hom, Category.comp_id]
  rw [show (isTerminalUliftOpPoint.{u+1,u}.uniqueUpToIso stdSimplex.isTerminalObj₀).inv =
    SSet.const (printedYonedaEvaluationVertex basePoint.{u}) from
      isTerminalUliftOpPoint.hom_ext _ _,
    SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, printedYonedaPresheaf_vertex]
  let z : coherentRealization.obj (Δ[0] : SSet.{u}) := printedYonedaObject basePoint.{u}
  let i := JoyalBergner.realizedPointIsoSingleton.{u}
  haveI := EndpointChain.homMap_isIso i z z
  have hz : IsTerminal (z ⟶[SSet.{u}] z) :=
    CartesianMonoidalCategory.isTerminalTensorUnit.ofIso (asIso (i.hom.map z z)).symm
  letI := cgGeometricRealization_preservesFiniteProducts.{u}
  letI := cgGeometricRealizationAdjunction.{u}.isRightAdjoint
  exact (hz.isTerminalObj cgGeometricRealization.{u}).isTerminalObj cgSingular.{u}

private def onePointKanTerminal : IsTerminal onePointSpace.{u}.obj :=
  Functor.isTerminalConst _ ((Types.isTerminalEquivUnique PUnit.{u + 1}).symm inferInstance)

private def spacesIsoOfKanIso {X Y : KanCat.{u}} (e : X ≅ Y) :
    HomotopyCategory.mk (spaces.ofKan X) ≅
      HomotopyCategory.mk (spaces.ofKan Y) := by
  let F := ordinaryToSimplicialNerve KanCat.{u}
  let f := nerve.edgeMk e.hom
  let g := nerve.edgeMk e.inv
  let hfg := Classical.choice ((nerve.nonempty_compStruct_iff e.hom e.inv (𝟙 X)).2 e.hom_inv_id)
  let hgf := Classical.choice ((nerve.nonempty_compStruct_iff e.inv e.hom (𝟙 Y)).2 e.inv_hom_id)
  have h (A : KanCat.{u}) : F.app (op ⦋0⦌) (nerveEquiv.symm A) = spaces.ofKan A := by
    apply spaces.vertexEquiv.injective
    rw [spaces.vertexEquiv_ofKan]
    rfl
  let i : HomotopyCategory.mk (X := nerve KanCat.{u}) (nerveEquiv.symm X) ≅
      HomotopyCategory.mk (X := nerve KanCat.{u}) (nerveEquiv.symm Y) := by
    refine ⟨HomotopyCategory.homMk (X := nerve KanCat.{u}) f,
      HomotopyCategory.homMk (X := nerve KanCat.{u}) g, ?_, ?_⟩
    · rw [HomotopyCategory.homMk_comp_homMk hfg, nerve.edgeMk_id]
      exact HomotopyCategory.homMk_id (X := nerve KanCat.{u}) (nerveEquiv.symm X)
    · rw [HomotopyCategory.homMk_comp_homMk hgf, nerve.edgeMk_id]
      exact HomotopyCategory.homMk_id (X := nerve KanCat.{u}) (nerveEquiv.symm Y)
  exact eqToIso (congrArg HomotopyCategory.mk (h X).symm) ≪≫
    (mapHomotopyCategory F).mapIso i ≪≫ eqToIso (congrArg HomotopyCategory.mk (h Y))

/-- Point evaluation sends the original point representable to an object
equivalent to the original one-point space. -/
def printedPointYonedaIsoOnePoint :
    HomotopyCategory.mk printedPointYonedaValue.{u} ≅
      HomotopyCategory.mk (spaces.ofKan onePointSpace.{u}) := by
  let e : spaces.vertexEquiv printedPointYonedaValue.{u} ≅ onePointSpace.{u} :=
    ObjectProperty.isoMk _ (pointValueIsTerminal.uniqueUpToIso onePointKanTerminal)
  rw [← spaces.ofKan_vertexEquiv printedPointYonedaValue.{u}]
  exact spacesIsoOfKanIso e

private theorem isIso_fixedSourceMap {B C : SSet.{u}} (e : B ≅ C) (x : B _⦋0⦌) :
    IsIso (fixedSourceMap e.hom x) := by
  let y := e.hom.app (op ⦋0⦌) x
  let v : fixedSourceArrows y ⟶ fixedSourceArrows x :=
    (fixedSourceArrowsHomEquiv x).symm
      ⟨(fixedSourceArrowsHomEquiv y (𝟙 _)).val ≫ e.inv, by
        rw [← Category.assoc, (fixedSourceArrowsHomEquiv y (𝟙 _)).property,
          SSet.const_comp, Iso.hom_inv_id_app_apply]⟩
  have hv {T : SSet.{u}} (a : T ⟶ fixedSourceArrows y) :
      (fixedSourceArrowsHomEquiv x (a ≫ v)).val =
        (fixedSourceArrowsHomEquiv y a).val ≫ e.inv := by
    rw [fixedSourceArrowsHomEquiv_naturality]
    dsimp only [v]
    rw [Equiv.apply_symm_apply, ← Category.assoc,
      ← fixedSourceArrowsHomEquiv_naturality, Category.comp_id]
  refine ⟨⟨v, ?_, ?_⟩⟩
  · apply (fixedSourceArrowsHomEquiv x).injective
    apply Subtype.ext
    rw [hv, ← Category.id_comp (fixedSourceMap e.hom x), fixedSourceMap_cylinder,
      Category.assoc, e.hom_inv_id, Category.comp_id]
  · apply (fixedSourceArrowsHomEquiv y).injective
    apply Subtype.ext
    rw [fixedSourceMap_cylinder, ← Category.id_comp v, hv,
      Category.assoc, e.inv_hom_id, Category.comp_id]

private theorem completelyCompact_gap_iff {B C K : SSet.{u}}
    (e : B ≅ C) (x : B _⦋0⦌) (c : simplicialRightCone K ⟶ B) :
    simplicialGeometricWeakEquivalences
        (pullback.fst (pullback.snd (fixedSourceArrowsTarget x) c) (simplicialRightConeDiagram.app K)) ↔
      simplicialGeometricWeakEquivalences
        (pullback.fst (pullback.snd (fixedSourceArrowsTarget (e.hom.app (op ⦋0⦌) x)) (c ≫ e.hom))
          (simplicialRightConeDiagram.app K)) := by
  let p := fixedSourceArrowsTarget x
  let p' := fixedSourceArrowsTarget (e.hom.app (op ⦋0⦌) x)
  let j := simplicialRightConeDiagram.app K
  let := isIso_fixedSourceMap e x
  let a := pullback.map p c p' (c ≫ e.hom) (fixedSourceMap e.hom x) (𝟙 _) e.hom
    (fixedSourceMap_target e.hom x).symm (by simp)
  have : IsIso a := by dsimp [a]; infer_instance
  let b := pullback.map (pullback.snd p c) j (pullback.snd p' (c ≫ e.hom)) j a (𝟙 _) (𝟙 _)
    (by simp [a]) (by simp)
  have : IsIso b := by dsimp only [b]; infer_instance
  apply geometric_iff_of_square (a := b) (b := a) _
    (simplicialGeometricWeakEquivalences.of_isIso _) (simplicialGeometricWeakEquivalences.of_isIso _)
  change pullback.fst (pullback.snd p c) j ≫ a =
    b ≫ pullback.fst (pullback.snd p' (c ≫ e.hom)) j
  dsimp only [b]
  rw [pullback.lift_fst]

private theorem IsCompletelyCompact.map_iso {B C : SSet.{u}} [B.Quasicategory] [C.Quasicategory]
    {x : B _⦋0⦌} (h : IsCompletelyCompact.{s,u} x) (e : B ≅ C) :
    IsCompletelyCompact.{s,u} (e.hom.app (op ⦋0⦌) x) := by
  intro K _ c hc
  have hc' : IsColimitDiagram (c ≫ e.inv) :=
    (isColimitDiagram_comp_iff_of_categoricalEquivalences (categoricalEquivalences.of_isIso _) c).2 hc
  have hcEq : (c ≫ e.inv) ≫ e.hom = c := by simp
  have hw := (completelyCompact_gap_iff e x (c ≫ e.inv)).1 (h _ hc')
  exact hcEq ▸ hw

set_option maxHeartbeats 400000 in
/-- A simplicial isomorphism carries the same complete compactness test to
the original image vertex, with its size bound unchanged. -/
theorem isCompletelyCompact_iff_of_simplicialIso {B C : SSet.{u}}
    [B.Quasicategory] [C.Quasicategory] (e : B ≅ C) (x : B _⦋0⦌) :
    IsCompletelyCompact.{s,u} (e.hom.app (op ⦋0⦌) x) ↔ IsCompletelyCompact.{s,u} x :=
  ⟨fun h ↦ by
      have h' : IsCompletelyCompact.{s,u} (e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) x)) :=
        IsCompletelyCompact.map_iso (B := C) (C := B) (x := e.hom.app (op ⦋0⦌) x) h e.symm
      rwa [e.hom_inv_id_app_apply] at h',
    fun h ↦ h.map_iso e⟩

/-- HTT Example 5.1.6.9. A space is completely compact exactly when it is
equivalent to the original one-point space. -/
theorem isCompletelyCompact_spaces_iff (x : spaces.{u} _⦋0⦌) :
    IsCompletelyCompact.{u,u+1} x ↔
      Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk (spaces.ofKan onePointSpace.{u})) := by
  let e := presheaves.pointIso.{u}
  have hp : IsCompletelyCompact.{u,u+1} printedPointYonedaValue.{u} :=
    (isCompletelyCompact_iff_of_simplicialIso e _).2
      (isCompletelyCompact_printedYonedaVertex basePoint.{u})
  constructor
  · intro h
    let y := e.inv.app (op ⦋0⦌) x
    have hx : e.hom.app (op ⦋0⦌) y = x := Iso.inv_hom_id_app_apply e _ _
    have hy : IsCompletelyCompact.{u,u+1} y :=
      (isCompletelyCompact_iff_of_simplicialIso e y).1 (hx.symm ▸ h)
    obtain ⟨a, ⟨r⟩⟩ := (isCompletelyCompact_iff_printedYoneda_retract _ y).1 hy
    have ha : a = basePoint.{u} := by
      apply stdSimplex.obj₀Equiv.injective
      change stdSimplex.obj₀Equiv a = 0
      exact Fin.eq_zero _
    subst a
    let F := mapHomotopyCategory e.hom
    let i := F.map r.i
    let q := F.map r.r
    have hiq : i ≫ q = 𝟙 _ := by
      change F.map r.i ≫ F.map r.r = 𝟙 _
      exact (F.map_comp r.i r.r).symm.trans
        ((congrArg (fun m ↦ F.map m) r.retract).trans (F.map_id _))
    obtain ⟨ht⟩ := SimplicialMap.IsHFinal.isTerminal_homotopyCategory
      (SimplicialMap.isHFinal_of_isFinal isFinal_onePointSpace.{u})
    let hs := ht.ofIso printedPointYonedaIsoOnePoint.{u}.symm
    let j : HomotopyCategory.mk (e.hom.app (op ⦋0⦌) y) ≅
        HomotopyCategory.mk printedPointYonedaValue.{u} :=
      ⟨i, q, hiq, hs.hom_ext _ _⟩
    exact ⟨eqToIso (congrArg HomotopyCategory.mk hx.symm) ≪≫
      j ≪≫ printedPointYonedaIsoOnePoint.{u}⟩
  · rintro ⟨i⟩
    exact (isCompletelyCompact_iff_of_iso (i ≪≫ printedPointYonedaIsoOnePoint.{u}.symm)).2 hp

end

end HigherToposTheory
