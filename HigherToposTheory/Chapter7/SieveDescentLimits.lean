module

public import HigherToposTheory.Chapter4.StrictKanLimitCones
public import HigherToposTheory.Chapter7.SieveDescentSections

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
replacements, is the condition that `F(U)` is the limit of `F(V)` over `V ∈ S`.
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
