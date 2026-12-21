module

public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter3.MarkedProjectiveRelativeNerve
public import HigherToposTheory.Chapter5.FilteredCofinalPoset.StageCompatibleMap
public import HigherToposTheory.Chapter3.MarkedLimits
import HigherToposTheory.Chapter3.FiniteMarkedPresentability
import HigherToposTheory.Chapter3.MarkedCofibrationGenerators
import HigherToposTheory.Chapter5.FilteredStageUnion
import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.CofinalityColimitCharacterization
import HigherToposTheory.Chapter4.PointedSpacesSmallPullback
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer
import LeanFormalizations.Quasicategories.SimplicialCardinalPresentability
import LeanFormalizations.Quasicategories.FilteredColimitFiniteCotensor
import LeanFormalizations.Quasicategories.EquivalenceCore
import HigherToposTheory.Chapter1.FunctorSimplicialSets

public section

open CategoryTheory Limits MonoidalClosed MorphismProperty HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory

/-- The cofinal filtered poset can be kept in the original value universe
when the given simplicial index is degreewise small there. The right-cone
restriction is still made on the original, larger-ambient cocone. -/
theorem exists_smallFilteredPoset_colimitRestriction
    {K C : SSet.{u+1}} [FunctorToTypes.Small.{u} K] [C.Quasicategory]
    (hK : IsKappaFiltered K Cardinal.aleph0.{u})
    (c : simplicialRightCone K ⟶ C) (hc : IsColimitDiagram c) :
    ∃ (P : Type u) (_ : PartialOrder P),
      ∃ v : (SSet.uliftFunctor.{u+1,u}).obj (nerve P) ⟶ K,
        CategoryTheory.IsFiltered P ∧ IsCofinal v ∧
          IsColimitDiagram (simplicialJoinBifunctor.map (v ×ₘ (𝟙 (Δ[0] : SSet.{u+1}))) ≫ c) := by
  let K₀ := FunctorToTypes.shrink.{u} K
  let e := simplicialShrinkLiftIso K
  have hK₀ : IsKappaFiltered K₀ Cardinal.aleph0.{u} := by
    apply (isKappaFiltered_iff_shared K₀ _).2
    apply (isKappaFiltered_ulift_iff.{u,u+1,u} K₀ _).1
    exact (isKappaFiltered_iff_shared _ _).1 ((isKappaFiltered_iff_of_iso e _).2 hK)
  obtain ⟨P, hP, f, hFilt, hf⟩ :=
    exists_cofinal_filteredPoset_of_cardinal_le (D := ULift.{u} ℕ) hK₀ (by simp)
  let : PartialOrder P := hP
  let v := (SSet.uliftFunctor.{u+1,u}).map f ≫ e.hom
  have hv : IsCofinal v := IsCofinal.comp ((isCofinal_cofinalLift_iff.{u,u+1} f).2 hf) (isCofinal_of_isIso e.hom)
  exact ⟨P, hP, v, isFiltered_poset_of_isKappaFiltered_nerve hFilt, hv,
    (isColimitDiagram_restrict_iff hv c).1 hc⟩

set_option backward.isDefEq.respectTransparency false in
private theorem exists_stage_inverse {J : Type u} [SmallCategory J] [CategoryTheory.IsFiltered J]
    {D : J ⥤ SSet.{u}} {c : Cocone D} (hc : IsColimit c)
    (a : (Δ[1] : SSet.{u}) ⟶ c.pt) (ha : Nonempty (Edge.mk' (yonedaEquiv a)).InvStruct) :
    ∃ (j : J) (b : (Δ[1] : SSet.{u}) ⟶ D.obj j),
      Nonempty (Edge.mk' (yonedaEquiv b)).InvStruct ∧ b ≫ c.ι.app j = a := by
  obtain ⟨I⟩ := ha
  let e := Edge.mk' (yonedaEquiv a)
  let A := Subcomplex.ofSimplex I.homInvId.simplex ⊔ Subcomplex.ofSimplex I.invHomId.simplex
  have h₁ : I.homInvId.simplex ∈ A.obj (op ⦋2⦌) := by
    apply (show Subcomplex.ofSimplex I.homInvId.simplex ≤ A from le_sup_left)
    exact Subcomplex.mem_ofSimplex_obj _
  have h₂ : I.invHomId.simplex ∈ A.obj (op ⦋2⦌) := by
    apply (show Subcomplex.ofSimplex I.invHomId.simplex ≤ A from le_sup_right)
    exact Subcomplex.mem_ofSimplex_obj _
  have he : e.edge ∈ A.obj (op ⦋1⦌) := by
    change (Edge.mk' (yonedaEquiv a)).edge ∈ _
    rw [← I.homInvId.d₂]
    exact A.map _ h₁
  have hi : I.inv.edge ∈ A.obj (op ⦋1⦌) := by
    rw [← I.homInvId.d₀]
    exact A.map _ h₁
  let e' := e.toSubcomplex A he
  let I' : e'.InvStruct :=
    { inv := I.inv.toSubcomplex A hi
      homInvId := (I.homInvId.toSubcomplex A h₁).ofEq rfl rfl rfl
      invHomId := (I.invHomId.toSubcomplex A h₂).ofEq rfl rfl rfl }
  let : A.toSSet.Finite := by
    dsimp only [A]
    rw [sup_eq_iSup, SSet.finite_iSup_iff]
    intro b
    cases b with
    | false => exact inferInstanceAs (SSet.Finite (Subcomplex.ofSimplex I.invHomId.simplex))
    | true => exact inferInstanceAs (SSet.Finite (Subcomplex.ofSimplex I.homInvId.simplex))
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let : IsCardinalFiltered J Cardinal.aleph0.{u} := (isCardinalFiltered_aleph0_iff.{u} J).2 inferInstance
  obtain ⟨j, f, hf⟩ := exists_factor_of_isKappaSmall hc
    ((isKappaSmall_aleph0_iff (A : SSet.{u})).2 inferInstance) A.ι
  refine ⟨j, yonedaEquiv.symm (e'.map f).edge, ⟨(I'.map f).ofEq ?_⟩, ?_⟩
  · rw [Equiv.apply_symm_apply]
    rfl
  · rw [yonedaEquiv_symm_comp]
    have h : (e'.map f).edge = f.app (op ⦋1⦌) e'.edge := rfl
    rw [h, ← types_comp_apply, ← NatTrans.comp_app, hf]
    exact Equiv.symm_apply_apply _ _

/-- A filtered colimit of naturally marked quasicategories is naturally marked.
The reverse implication factors a pair of actual inverse triangles. -/
theorem quasicategory_and_marked_iff_of_filtered_isColimit
    {J : Type u} [SmallCategory J] [CategoryTheory.IsFiltered J]
    {D : J ⥤ MarkedSSet.{u}} {c : Cocone D} (hc : IsColimit c)
    (hQ : ∀ j, (D.obj j).obj.Quasicategory)
    (hM : ∀ j (e : (Δ[1] : SSet.{u}) ⟶ (D.obj j).obj),
      e ∈ (D.obj j).marked ↔ Nonempty (Edge.mk' (yonedaEquiv e)).InvStruct) :
    c.pt.obj.Quasicategory ∧
      ∀ e : (Δ[1] : SSet.{u}) ⟶ c.pt.obj,
        e ∈ c.pt.marked ↔ Nonempty (Edge.mk' (yonedaEquiv e)).InvStruct := by
  have hc' := isColimitOfPreserves MarkedSSet.forget hc
  refine ⟨quasicategory_of_filtered_isColimit hc' hQ, fun e ↦ ⟨?_, ?_⟩⟩
  · intro hm
    rcases (MarkedSSet.mem_marked_iff_of_isColimit D hc e).1 hm with
      ⟨j, b, hb, rfl⟩ | ⟨x, rfl⟩
    · obtain ⟨I⟩ := (hM j b).1 hb
      refine ⟨(I.map (c.ι.app j).hom).ofEq ?_⟩
      rw [yonedaEquiv_comp]
      rfl
    · refine ⟨(Edge.InvStruct.invStructId x).ofEq ?_⟩
      have h : (stdSimplex.σ (0 : Fin 1) ≫ SSet.const x) =
          (SSet.const x : (Δ[1] : SSet.{u}) ⟶ c.pt.obj) := rfl
      change c.pt.obj.σ 0 x = yonedaEquiv (SSet.const x : (Δ[1] : SSet.{u}) ⟶ c.pt.obj)
      rw [← h, stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
  · intro he
    obtain ⟨j, b, hb, rfl⟩ := exists_stage_inverse hc' e he
    exact (c.ι.app j).map_mem ((hM j b).2 hb)

end HigherToposTheory
