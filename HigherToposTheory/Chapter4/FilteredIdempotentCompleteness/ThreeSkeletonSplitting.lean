module

public import HigherToposTheory.Chapter4.EffectiveIdempotentRestriction
public import LeanFormalizations.Quasicategories.FilteredQuasicategoryColimits
import HigherToposTheory.Chapter4.IdempotentCoherence
import HigherToposTheory.Chapter4.IdemCofinalApproximation
import HigherToposTheory.Chapter4.CofinalUndercategoryEquivalence
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.InfinityColimitComparison
import LeanFormalizations.Quasicategories.SimplicialCardinalPresentability
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import HigherToposTheory.Chapter4.EffectiveIdempotents
import LeanFormalizations.Quasicategories.PrescribedEquivalenceExtension

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (Idem exists_coherentCylinder_extension_of_mono)
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory

noncomputable section

private def idemSimplex (n : ℕ) : (Δ[n] : SSet.{u}) ⟶ Idem.{u} :=
  SSet.yonedaEquiv.symm (idemChainE n)

set_option backward.isDefEq.respectTransparency false in
private theorem idemSimplex_face (n : ℕ) (i : Fin (n + 2)) :
    stdSimplex.δ i ≫ idemSimplex.{u} (n + 1) = idemSimplex n := by
  unfold idemSimplex
  rw [stdSimplex.δ_comp_yonedaEquiv_symm]
  congr 1
  exact (idem_mem_nonDegenerate_iff _).1
    (idem_δ_mem_nonDegenerate i ((idem_mem_nonDegenerate_iff _).2 rfl))

/-- The finite shape which detects effectivity in the proof of HTT 4.4.5.21. -/
abbrev filteredIdempotentThreeSkeleton := (Idem : SSet.{u}).skeleton 4

set_option backward.isDefEq.respectTransparency false in
private theorem filteredIdempotentThreeSkeleton_eq_range :
    filteredIdempotentThreeSkeleton.{u} = Subcomplex.range (idemSimplex.{u} 3) := by
  have hRange (n : ℕ) :
      Subcomplex.range (idemSimplex.{u} n) = Subcomplex.ofSimplex (idemChainE n) := by
    unfold idemSimplex
    rw [Subcomplex.range_eq_ofSimplex, Equiv.apply_symm_apply]
  have hMono : Monotone (fun n ↦ Subcomplex.range (idemSimplex.{u} n)) := by
    apply monotone_nat_of_le_succ
    rintro n d _ ⟨a, rfl⟩
    exact ⟨(stdSimplex.δ 0).app d a, congrArg (fun f : (Δ[n] : SSet.{u}) ⟶ Idem ↦
      f.app d a) (idemSimplex_face n 0)⟩
  apply le_antisymm
  · change (⨆ (i : Fin 4) (x : (Idem : SSet.{u}).nonDegenerate i),
      Subcomplex.ofSimplex x.val) ≤ _
    refine iSup_le fun i ↦ iSup_le fun x ↦ ?_
    have hx := (idem_mem_nonDegenerate_iff x.val).1 x.property
    rw [hx, ← hRange]
    exact hMono (Nat.le_of_lt_succ i.isLt)
  · rw [hRange]
    exact SSet.ofSimplex_le_skeleton _ _ (by decide)

instance : (filteredIdempotentThreeSkeleton : SSet.{u}).Finite := by
  rw [filteredIdempotentThreeSkeleton_eq_range]
  infer_instance

private def idemThreeSimplex : (Δ[3] : SSet.{u}) ⟶ (filteredIdempotentThreeSkeleton.{u} : SSet.{u}) :=
  Subcomplex.lift (idemSimplex.{u} 3) (le_of_eq filteredIdempotentThreeSkeleton_eq_range.symm)

private def idemTwoSimplex : (Δ[2] : SSet.{u}) ⟶ (filteredIdempotentThreeSkeleton.{u} : SSet.{u}) :=
  stdSimplex.δ 0 ≫ idemThreeSimplex

private def idemOneSimplex : (Δ[1] : SSet.{u}) ⟶ (filteredIdempotentThreeSkeleton.{u} : SSet.{u}) :=
  stdSimplex.δ 0 ≫ idemTwoSimplex

private def idemZeroSimplex : (Δ[0] : SSet.{u}) ⟶ (filteredIdempotentThreeSkeleton.{u} : SSet.{u}) :=
  stdSimplex.δ 0 ≫ idemOneSimplex

@[local simp, reassoc]
private theorem idemThreeSimplex_ι :
    idemThreeSimplex.{u} ≫ filteredIdempotentThreeSkeleton.ι = idemSimplex 3 :=
  Subcomplex.lift_ι _ _

@[local simp, reassoc]
private theorem idemTwoSimplex_ι :
    idemTwoSimplex.{u} ≫ filteredIdempotentThreeSkeleton.ι = idemSimplex 2 := by
  rw [idemTwoSimplex, Category.assoc, idemThreeSimplex_ι, idemSimplex_face]

@[local simp, reassoc]
private theorem idemOneSimplex_ι :
    idemOneSimplex.{u} ≫ filteredIdempotentThreeSkeleton.ι = idemSimplex 1 := by
  rw [idemOneSimplex, Category.assoc, idemTwoSimplex_ι, idemSimplex_face]

@[local simp, reassoc]
private theorem idemZeroSimplex_ι :
    idemZeroSimplex.{u} ≫ filteredIdempotentThreeSkeleton.ι = idemSimplex 0 := by
  rw [idemZeroSimplex, Category.assoc, idemOneSimplex_ι, idemSimplex_face]

private theorem idemThreeSimplex_face (i : Fin 4) :
    stdSimplex.δ i ≫ idemThreeSimplex.{u} = idemTwoSimplex := by
  apply (cancel_mono filteredIdempotentThreeSkeleton.ι).1
  simp only [Category.assoc, idemThreeSimplex_ι, idemTwoSimplex_ι, idemSimplex_face]

private theorem idemTwoSimplex_face (i : Fin 3) :
    stdSimplex.δ i ≫ idemTwoSimplex.{u} = idemOneSimplex := by
  apply (cancel_mono filteredIdempotentThreeSkeleton.ι).1
  simp only [Category.assoc, idemTwoSimplex_ι, idemOneSimplex_ι, idemSimplex_face]

private theorem idemOneSimplex_face (i : Fin 2) :
    stdSimplex.δ i ≫ idemOneSimplex.{u} = idemZeroSimplex := by
  apply (cancel_mono filteredIdempotentThreeSkeleton.ι).1
  simp only [Category.assoc, idemOneSimplex_ι, idemZeroSimplex_ι, idemSimplex_face]

set_option backward.isDefEq.respectTransparency false in
/-- The edge of a map on the finite idempotent tetrahedron extends to a coherent
idempotent in the same quasicategory. -/
private theorem exists_idempotent_of_filteredIdempotentThreeSkeleton {C : SSet.{u}} [C.Quasicategory]
    (g : (filteredIdempotentThreeSkeleton.{u} : SSet.{u}) ⟶ C) :
    ∃ G : Idempotent C, idemSimplex 1 ≫ G = idemOneSimplex ≫ g := by
  let x := SSet.yonedaEquiv (idemZeroSimplex ≫ g)
  let a := SSet.yonedaEquiv (idemOneSimplex ≫ g)
  have h (i : Fin 2) : C.δ i a = x := by
    have hface := congrArg SSet.yonedaEquiv (show
      stdSimplex.δ i ≫ (idemOneSimplex ≫ g) = idemZeroSimplex ≫ g by
        rw [← Category.assoc, idemOneSimplex_face])
    have heq : SSet.yonedaEquiv.symm a = idemOneSimplex ≫ g := Equiv.symm_apply_apply _ _
    rw [← heq, stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply] at hface
    exact hface
  let e : C.Edge x x := ⟨a, h 1, h 0⟩
  have he : SSet.yonedaEquiv.symm e.edge = idemOneSimplex ≫ g :=
    Equiv.symm_apply_apply _ _
  have ht := (hasCoherentIdempotentTriangle_iff_exists_tetrahedron e).2
    ⟨idemTwoSimplex ≫ g, idemThreeSimplex ≫ g,
      fun i ↦ by rw [← Category.assoc, idemTwoSimplex_face, he],
      fun i ↦ by rw [← Category.assoc, idemThreeSimplex_face]⟩
  obtain ⟨G, hG⟩ := (exists_idem_extension_iff_hasCoherentIdempotentTriangle e).2 ht
  exact ⟨G, hG.trans he⟩

private abbrev natSpineToIdem : (natSpine.{u} : SSet.{u}) ⟶ Idem.{u} :=
  natSpine.ι ≫ natToIdemMap

private theorem natSpineToIdem_succ (n : ℕ) :
    natSpineSucc n ≫ natSpineToIdem.{u} = idemSimplex 1 := by
  apply SSet.yonedaEquiv.injective
  rw [← Category.assoc, SSet.yonedaEquiv_comp]
  change natToIdemMap.app (op ⦋1⦌) (natSuccEdge n) = _
  exact (natToIdemMap_comp_app_edge (𝟙 Idem.{u})
    (show ULift.up n < ULift.up (n + 1) from Nat.lt_succ_self n))

private theorem isCofinal_natSpineToIdem : IsCofinal natSpineToIdem.{u} :=
  isCofinal_natSpine_ι.comp isCofinal_natToIdemMap

/-- Coherent idempotents with the same literally specified edge have the same
restriction to the cofinal sequential spine. -/
private theorem natSpineToIdem_comp_eq {C : SSet.{u}} {F G : Idempotent C}
    (h : idemSimplex 1 ≫ F = idemSimplex 1 ≫ G) :
    natSpineToIdem ≫ F = natSpineToIdem ≫ G := by
  apply natSpine_hom_ext
  intro n
  simp only [← Category.assoc (natSpineSucc n) natSpineToIdem, natSpineToIdem_succ]
  exact h

set_option backward.isDefEq.respectTransparency false in
private theorem exists_colimitDiagram_of_cofinal_restriction
    {K L C : SSet.{u}} [C.Quasicategory] {v : K ⟶ L} (hv : IsCofinal v) (F : L ⟶ C)
    {c : simplicialRightCone K ⟶ C} (hc : simplicialRightConeDiagram.app K ≫ c = v ≫ F)
    (hcolim : IsColimitDiagram c) :
    ∃ d : simplicialRightCone L ⟶ C, simplicialRightConeDiagram.app L ≫ d = F ∧
      IsColimitDiagram d := by
  let x := (simplicialUndercategoryVertexEquiv (v ≫ F)).symm ⟨c, hc⟩
  have hx : SimplicialMap.IsHInitial x :=
    (isInfinityColimit_iff_isHInitial _ x).1 ((isInfinityColimit_iff_isColimitDiagram _ x).2
      (by simpa only [x, Equiv.apply_symm_apply] using hcolim))
  let r := simplicialUndercategoryChange (r := v ≫ F) F v (𝟙 C) (by simp)
  let G := mapHomotopyCategory r
  let : G.IsEquivalence :=
    (hv.isCategoricalEquivalence_simplicialUndercategoryRestrict F).isEquivalence_mapHomotopyCategory
  let y := HomotopyCategory.objEquiv (G.objPreimage (HomotopyCategory.mk x))
  have hy : HomotopyCategory.mk y = G.objPreimage (HomotopyCategory.mk x) :=
    HomotopyCategory.objEquiv.symm_apply_apply _
  have e : HomotopyCategory.mk (r.app (op ⦋0⦌) y) ≅ HomotopyCategory.mk x :=
    eqToIso (congrArg G.obj hy) ≪≫ G.objObjPreimageIso (HomotopyCategory.mk x)
  have hy' := (hv.isHInitial_simplicialUndercategoryRestrict_iff F y).2
    ((SimplicialMap.isHInitial_iff_of_homotopyCategoryIso e).2 hx)
  exact ⟨_, (simplicialUndercategoryVertexEquiv F y).property,
    (isInfinityColimit_iff_isColimitDiagram F y).1 ((isInfinityColimit_iff_isHInitial F y).2 hy')⟩

/-- An extension of a coherent idempotent gives an extension of any coherent
idempotent with the same literal edge. Cofinality identifies the two colimit
problems on their common sequential spine. -/
private theorem isEffective_of_same_edge {C : SSet.{u}} [C.Quasicategory]
    {F G : Idempotent C} (h : idemSimplex 1 ≫ F = idemSimplex 1 ≫ G)
    (hG : G.IsEffective) : F.IsEffective := by
  obtain ⟨H, hH⟩ := hG
  let c := strongRetractionCone ≫ H
  let d := simplicialJoinBifunctor.map (natSpineToIdem.{u} ×ₘ (𝟙 (Δ[0] : SSet.{u}))) ≫ c
  have hd : simplicialRightConeDiagram.app _ ≫ d = natSpineToIdem ≫ F := by
    change simplicialJoinInl _ _ ≫ _ = _
    dsimp only [d, c]
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
      strongRetractionCone_inl_assoc, hH, natSpineToIdem_comp_eq h]
  have hcolim : IsColimitDiagram d :=
    (isColimitDiagram_restrict_iff isCofinal_natSpineToIdem c).1
      (isColimitDiagram_strongRetractionCone H)
  exact (idempotent_extends_iff_hasColimit F).2
    (exists_colimitDiagram_of_cofinal_restriction isCofinal_natSpineToIdem F hd hcolim)

set_option backward.isDefEq.respectTransparency false in
/-- To split an original coherent idempotent, it suffices to lift its finite
three-skeleton to one idempotent-complete quasicategory up to coherent
isomorphism under the actual leg. The resulting splitting restricts to `F`. -/
theorem isEffective_of_threeSkeleton_factors_up_to_equivalence {A C : SSet.{u}}
    [A.Quasicategory] [C.Quasicategory] (hA : IsIdempotentComplete A) (leg : A ⟶ C)
    (F : Idempotent C) (g : (filteredIdempotentThreeSkeleton : SSet.{u}) ⟶ A)
    (H : (filteredIdempotentThreeSkeleton : SSet.{u}) ⊗ coherentIso.{u} ⟶ C)
    (h₀ : lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ H = g ≫ leg)
    (h₁ : lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ H = filteredIdempotentThreeSkeleton.ι ≫ F) :
    F.IsEffective := by
  obtain ⟨G, hG⟩ := exists_idempotent_of_filteredIdempotentThreeSkeleton g
  obtain ⟨R, hR⟩ := hA G
  let B := Subcomplex.range (idemSimplex.{u} 1)
  let i : (B : SSet.{u}) ⟶ (filteredIdempotentThreeSkeleton : SSet.{u}) := Subcomplex.homOfLE (by
    change Subcomplex.range (idemSimplex 1) ≤ filteredIdempotentThreeSkeleton
    rw [Subcomplex.range_eq_ofSimplex, idemSimplex, Equiv.apply_symm_apply]
    exact SSet.ofSimplex_le_skeleton _ _ (by decide))
  let j : (B : SSet.{u}) ⟶ IdemPlus.{u} := B.ι ≫ idemToIdemPlus
  let a := Subcomplex.toRange (idemSimplex.{u} 1)
  have ha : a ≫ B.ι = idemSimplex 1 := Subcomplex.toRange_ι _
  have hi : i ≫ filteredIdempotentThreeSkeleton.ι = B.ι := Subcomplex.homOfLE_ι _
  have hai : a ≫ i = idemOneSimplex := by
    apply (cancel_mono filteredIdempotentThreeSkeleton.ι).1
    rw [Category.assoc, hi, ha, idemOneSimplex_ι]
  have hG' : i ≫ g = B.ι ≫ G := by
    apply (cancel_epi a).1
    rw [← Category.assoc, ← Category.assoc, hai, ha, hG]
  let K := (i ▷ coherentIso.{u}) ≫ H
  have hK (x : coherentIso.{u} _⦋0⦌) :
      lift (𝟙 _) (SSet.const x) ≫ K = i ≫ lift (𝟙 _) (SSet.const x) ≫ H := by
    dsimp only [K]
    rw [← Category.assoc i, ← Category.assoc]
    congr 1
  have hK₀ : lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ K = j ≫ R ≫ leg := by
    dsimp only [j]
    rw [hK, h₀, ← Category.assoc i, hG']
    simp only [Category.assoc, ← reassoc_of% hR]
  obtain ⟨L, _, hL⟩ := exists_coherentCylinder_extension_of_mono j (R ≫ leg) K hK₀
  let S : StrongRetractionDiagram C := lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ L
  have hS : j ≫ S = B.ι ≫ F := by
    have eq : j ≫ lift (𝟙 _) (SSet.const coherentIso.x₁) =
        lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ (j ▷ coherentIso.{u}) := by
      simp [comp_lift, SSet.comp_const]
    dsimp only [S]
    rw [← Category.assoc, eq, Category.assoc, hL, hK, h₁, ← Category.assoc, hi]
  refine isEffective_of_same_edge (G := idemToIdemPlus ≫ S) ?_ ⟨S, rfl⟩
  rw [← ha, Category.assoc, Category.assoc]
  change a ≫ B.ι ≫ F = a ≫ j ≫ S
  rw [hS]

/-- The ordinary filtered colimit in simplicial sets of idempotent complete
quasicategories is idempotent complete. The extension restricts to the
prescribed coherent idempotent itself. -/
theorem isIdempotentComplete_of_filtered_isColimit
    {J : Type v} [Category.{w} J] [CategoryTheory.IsFiltered J] [EssentiallySmall.{u} J]
    {D : J ⥤ SSet.{u}} {c : Cocone D} (hc : IsColimit c)
    (hQ : ∀ j, (D.obj j).Quasicategory) (hD : ∀ j, IsIdempotentComplete (D.obj j)) :
    IsIdempotentComplete c.pt := by
  let : c.pt.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_of_filtered_isColimit hc hQ
  intro F
  let : Fact (Cardinal.aleph0.{u}).IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  let : IsCardinalFiltered J Cardinal.aleph0.{u} := (isCardinalFiltered_aleph0_iff.{u} J).2 inferInstance
  obtain ⟨j, g, hg⟩ := LeanFormalizations.Quasicategories.exists_factor_of_isKappaSmall hc
    ((LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff (filteredIdempotentThreeSkeleton : SSet.{u})).2
      inferInstance) (filteredIdempotentThreeSkeleton.ι ≫ F)
  let : (D.obj j).Quasicategory := hQ j
  obtain ⟨G, hG⟩ := exists_idempotent_of_filteredIdempotentThreeSkeleton g
  obtain ⟨H, hH⟩ := hD j G
  refine isEffective_of_same_edge (C := c.pt) (F := F) (G := G ≫ c.ι.app j) ?_ ?_
  · rw [← Category.assoc, hG, Category.assoc, hg, idemOneSimplex_ι_assoc]
  · exact ⟨H ≫ c.ι.app j, by rw [← Category.assoc, hH]⟩

end

end HigherToposTheory
