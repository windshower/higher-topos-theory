module

import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness
import HigherToposTheory.Chapter2.CoherentNerveEdge
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.PointwiseKanExtensionIncludedVertexComma
import HigherToposTheory.Chapter5.FilteredStageUnion
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import LeanFormalizations.Quasicategories.CoherentIntervalSimplices

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (Idem WalkingIdempotent WalkingIdempotentEnd)
open scoped Simplicial

/-!
# Nonconstant filtered colimit of idempotent-complete quasicategories

The diagram uses the product of the walking retract with the increasing full
subcategories of the natural-number nerve. The walking-retract completeness
calculation comes from the mounted Book's `Examples/IdempotentCompleteSlices.lean`.
-/

namespace HigherToposTheory.Examples

noncomputable section

open WalkingRetract PointwiseKanExtension

private abbrev star : WalkingIdempotent.{0} := SingleObj.star _
private abbrev ε : star ⟶ star := ULift.up WalkingIdempotentEnd.idempotent

private theorem idemFunctor_ext {F G : WalkingIdempotent.{0} ⥤ WalkingRetract}
    (h : F.obj star = G.obj star)
    (he : F.map ε = eqToHom h ≫ G.map ε ≫ eqToHom h.symm) : F = G := by
  refine CategoryTheory.Functor.ext (fun a ↦ by cases a; exact h) ?_
  rintro ⟨⟩ ⟨⟩ ⟨_ | _⟩
  · change F.map (𝟙 star) = eqToHom h ≫ G.map (𝟙 star) ≫ eqToHom h.symm
    simp
  · exact he

private theorem idemPlus_complete : IsIdempotentComplete IdemPlus.{0} := by
  intro F
  let f := (nerveFunctor.preimage
    (X := Cat.of WalkingIdempotent.{0}) (Y := Cat.of WalkingRetract) F).toFunctor
  have hf : nerveMap f = F := nerveFunctor.map_preimage
    (X := Cat.of WalkingIdempotent.{0}) (Y := Cat.of WalkingRetract) F
  suffices h : ∃ g : WalkingRetract ⥤ WalkingRetract, f = idemInclusion.{0} ⋙ g by
    obtain ⟨g, hg⟩ := h
    exact ⟨nerveMap g, (congrArg nerveMap hg).symm.trans hf⟩
  cases hx : f.obj star with
  | X =>
    rcases hom_X_X (eqToHom hx.symm ≫ f.map ε ≫ eqToHom hx) with he | he
    · refine ⟨(CategoryTheory.Functor.const WalkingRetract).obj X, idemFunctor_ext hx ?_⟩
      simpa [Category.assoc] using congrArg (fun a ↦ eqToHom hx ≫ a ≫ eqToHom hx.symm) he
    · refine ⟨𝟭 WalkingRetract, idemFunctor_ext hx ?_⟩
      change f.map ε = eqToHom hx ≫ e ≫ eqToHom hx.symm
      simpa [Category.assoc] using congrArg (fun a ↦ eqToHom hx ≫ a ≫ eqToHom hx.symm) he
  | Y =>
    refine ⟨(CategoryTheory.Functor.const WalkingRetract).obj Y, idemFunctor_ext hx ?_⟩
    have he := hom_Y_Y (eqToHom hx.symm ≫ f.map ε ≫ eqToHom hx)
    simpa [Category.assoc] using congrArg (fun a ↦ eqToHom hx ≫ a ≫ eqToHom hx.symm) he

private def boundedVertices (n : ℕ) : ObjectProperty (nerve ℕ).HomotopyCategory :=
  fun x ↦ nerveEquiv (HomotopyCategory.objEquiv x) ≤ n

private abbrev boundedNerve (n : ℕ) := fullSubcategory (nerve ℕ) (boundedVertices n)

private theorem boundedNerve_mono : Monotone boundedNerve := by
  intro n m h d s hs k
  exact (hs k).trans h

private theorem boundedNerve_union : (⨆ n, boundedNerve n) = ⊤ := by
  refine top_unique ?_
  intro d x _
  apply le_iSup boundedNerve (x.obj (Fin.last d.unop.len)) d
  intro k
  change x.obj (k.toOrderHom 0) ≤ x.obj (Fin.last d.unop.len)
  exact leOfHom (x.map (homOfLE (Fin.le_last _)))

set_option backward.isDefEq.respectTransparency false in
private theorem boundedNerve_complete (n : ℕ) : IsIdempotentComplete (boundedNerve n) := by
  intro F
  let x := F.app (op ⦋0⦌) (idemChainE 0)
  refine ⟨SSet.const x, ?_⟩
  apply (cancel_mono (boundedNerve n).ι).1
  apply nerve_poset_hom_ext
  intro y
  have hy : y = idemChainE 0 := by
    apply ComposableArrows.ext₀
    cases y.obj 0
    rfl
  subst y
  have hl : idemToIdemPlus ≫ (SSet.const x : IdemPlus.{0} ⟶ _) =
      (SSet.const x : (Idem : SSet.{0}) ⟶ _) := rfl
  rw [hl, SSet.const_comp]
  let v : (Idem : SSet.{0}) _⦋0⦌ := idemChainE 0
  let z : (nerve ℕ) _⦋0⦌ := (boundedNerve n).ι.app (op ⦋0⦌) x
  change (SSet.const (X := Idem) z).app (op ⦋0⦌) v = z
  rw [← Equiv.apply_symm_apply SSet.yonedaEquiv v, ← SSet.yonedaEquiv_comp,
    SSet.comp_const, SSet.yonedaEquiv_const]

private theorem idemProduct_complete {A B : SSet.{0}}
    (hA : IsIdempotentComplete A) (hB : IsIdempotentComplete B) :
    IsIdempotentComplete (A ⊗ B) := by
  intro F
  obtain ⟨L, hL⟩ := hA (F ≫ fst A B)
  obtain ⟨R, hR⟩ := hB (F ≫ snd A B)
  refine ⟨CartesianMonoidalCategory.lift L R, ?_⟩
  apply CartesianMonoidalCategory.hom_ext <;> simp only [Category.assoc, lift_fst, lift_snd, hL, hR]

private abbrev stages :=
  (tensorLeft IdemPlus.{0}).mapCocone (subcomplexUnionCocone boundedNerve_mono)

private def actualColimit : IsColimit stages := by
  exact isColimitOfPreserves _ (isColimit_subcomplexUnionCocone boundedNerve_mono boundedNerve_union)

private def atGrade (n : ℕ) : Idempotent stages.pt :=
  CartesianMonoidalCategory.lift idemToIdemPlus (SSet.const (nerveVertex n))

set_option backward.isDefEq.respectTransparency false in
/-- At every stage bound the next grade contains a nonidentity coherent
idempotent that cannot factor through that stage. It has a strict extension
in the actual colimit. -/
example (n : ℕ) :
    (¬ ∃ F : Idempotent (IdemPlus.{0} ⊗ (boundedNerve n : SSet.{0})),
      F ≫ stages.ι.app n = atGrade (n + 1)) ∧
    (∃ F : Idempotent (IdemPlus.{0} ⊗ (boundedNerve (n + 1) : SSet.{0})),
      F ≫ stages.ι.app (n + 1) = atGrade (n + 1)) ∧
    (atGrade (n + 1)).IsEffective ∧
    (atGrade (n + 1) ≫ fst IdemPlus (nerve ℕ)).app (op ⦋1⦌) (ComposableArrows.mk₁ ε) ≠
      ComposableArrows.mk₁ (𝟙 X) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨F, hF⟩
    have hg : (F ≫ snd IdemPlus (boundedNerve n)) ≫ (boundedNerve n).ι =
        SSet.const (nerveVertex (n + 1)) := by
      have hs : (atGrade (n + 1)) ≫ snd IdemPlus.{0} (nerve ℕ) =
          SSet.const (nerveVertex (n + 1)) :=
        lift_snd idemToIdemPlus (SSet.const (nerveVertex (n + 1)))
      rw [← hs, ← hF, Category.assoc, Category.assoc]
      congr 1
    let p := (F ≫ snd IdemPlus (boundedNerve n)).app (op ⦋0⦌) (idemChainE 0)
    have hp : p.val = nerveVertex (n + 1) :=
      congrArg (fun f : (Idem : SSet.{0}) ⟶ nerve ℕ ↦ f.app (op ⦋0⦌) (idemChainE 0)) hg
    have hb : nerveEquiv p.val ≤ n := (mem_fullSubcategory_obj_zero _ _).1 p.property
    rw [hp, nerveEquiv_nerveVertex] at hb
    exact Nat.not_succ_le_self _ hb
  · let x : (boundedNerve (n + 1) : SSet.{0}) _⦋0⦌ :=
      ⟨nerveVertex (n + 1), (mem_fullSubcategory_obj_zero _ _).2 (by
        change nerveEquiv (nerveVertex (n + 1)) ≤ n + 1
        rw [nerveEquiv_nerveVertex])⟩
    refine ⟨CartesianMonoidalCategory.lift idemToIdemPlus (SSet.const x), ?_⟩
    change CartesianMonoidalCategory.lift idemToIdemPlus (SSet.const x) ≫
      (𝟙 IdemPlus.{0} ⊗ₘ (boundedNerve (n + 1)).ι) =
        CartesianMonoidalCategory.lift idemToIdemPlus (SSet.const (nerveVertex (n + 1)))
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, tensorHom_fst, lift_fst, Category.comp_id]
    · rw [Category.assoc, tensorHom_snd, ← Category.assoc, lift_snd, lift_snd, SSet.const_comp]
      rfl
  · apply isIdempotentComplete_of_filtered_isColimit actualColimit
    · intro j
      let : (boundedNerve j : SSet.{0}).Quasicategory := quasicategory_fullSubcategory (boundedVertices j)
      change (IdemPlus.{0} ⊗ (boundedNerve j : SSet.{0})).Quasicategory
      constructor
      intro m i a hi₀ hiₘ
      obtain ⟨b, hb⟩ := Quasicategory.hornFilling hi₀ hiₘ (a ≫ fst _ _)
      obtain ⟨d, hd⟩ := Quasicategory.hornFilling hi₀ hiₘ (a ≫ snd _ _)
      exact ⟨CartesianMonoidalCategory.lift b d,
        CartesianMonoidalCategory.hom_ext _ _ (by simpa only [Category.assoc, lift_fst] using hb)
          (by simpa only [Category.assoc, lift_snd] using hd)⟩
    · exact fun j ↦ idemProduct_complete idemPlus_complete (boundedNerve_complete j)
  · have hs : atGrade (n + 1) ≫ fst IdemPlus.{0} (nerve ℕ) = idemToIdemPlus :=
      lift_fst idemToIdemPlus (SSet.const (nerveVertex (n + 1)))
    rw [hs]
    change (nerveMap idemInclusion.{0}).app (op ⦋1⦌) (ComposableArrows.mk₁ ε) ≠ _
    rw [nerveMap_app_mk₁, idemInclusion_map_idempotent]
    intro h
    have he := CategoryTheory.Functor.congr_hom h (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
    change e = 𝟙 X ≫ 𝟙 X ≫ 𝟙 X at he
    exact e_ne_id (by simpa only [Category.id_comp] using he)

/-- The strict extension is recovered even when the prescribed idempotent
cannot strictly factor through the given leg. Its finite restriction can
move to the other vertex along the nonconstant coherent interval. -/
example :
    let C := IdemPlus.{0} ⊗ SSet.coherentIso.{0}
    let leg : IdemPlus.{0} ⟶ C := CartesianMonoidalCategory.lift (𝟙 _) (SSet.const SSet.coherentIso.x₀)
    let F : Idempotent C := CartesianMonoidalCategory.lift idemToIdemPlus (SSet.const SSet.coherentIso.x₁)
    (¬ ∃ G : Idempotent IdemPlus.{0}, G ≫ leg = F) ∧ F.IsEffective := by
  intro C leg F
  let : C.Quasicategory := by
    change (IdemPlus.{0} ⊗ SSet.coherentIso.{0}).Quasicategory
    constructor
    intro m i a hi₀ hiₘ
    obtain ⟨b, hb⟩ := Quasicategory.hornFilling hi₀ hiₘ (a ≫ fst _ _)
    obtain ⟨d, hd⟩ := Quasicategory.hornFilling hi₀ hiₘ (a ≫ snd _ _)
    exact ⟨CartesianMonoidalCategory.lift b d,
      CartesianMonoidalCategory.hom_ext _ _ (by simpa only [Category.assoc, lift_fst] using hb)
        (by simpa only [Category.assoc, lift_snd] using hd)⟩
  let T := (filteredIdempotentThreeSkeleton : SSet.{0})
  let g : T ⟶ IdemPlus.{0} := filteredIdempotentThreeSkeleton.ι ≫ idemToIdemPlus
  let H : T ⊗ SSet.coherentIso.{0} ⟶ C := g ▷ SSet.coherentIso.{0}
  have h₀ : CartesianMonoidalCategory.lift (𝟙 T) (SSet.const SSet.coherentIso.x₀) ≫ H = g ≫ leg := by
    dsimp only [H, leg]
    rw [lift_whiskerRight, Category.id_comp, comp_lift, Category.comp_id, SSet.comp_const]
  have h₁ : CartesianMonoidalCategory.lift (𝟙 T) (SSet.const SSet.coherentIso.x₁) ≫ H =
      filteredIdempotentThreeSkeleton.ι ≫ F := by
    dsimp only [H, F]
    rw [lift_whiskerRight, Category.id_comp, comp_lift, SSet.comp_const]
  refine ⟨?_, isEffective_of_threeSkeleton_factors_up_to_equivalence idemPlus_complete leg F g H h₀ h₁⟩
  rintro ⟨G, hG⟩
  have h := congrArg (fun f => (f ≫ snd IdemPlus.{0} SSet.coherentIso.{0}).app (op ⦋0⦌) (idemChainE 0)) hG
  change ((G ≫ leg) ≫ snd _ _).app _ _ = (F ≫ snd _ _).app _ _ at h
  simp only [leg, F, Category.assoc, lift_snd, SSet.comp_const] at h
  change SSet.coherentIso.x₀ = SSet.coherentIso.x₁ at h
  exact Bool.noConfusion (congrArg (fun x ↦ SSet.coherentIso.simplexVerticesEquiv 0 x 0) h)

end
end HigherToposTheory.Examples

namespace HigherToposTheory.Examples.CoherentTwoStage

open scoped CategoryTheory.Prod

noncomputable section

private abbrev I : SSet.{1} := Δ[1]
private abbrev J : SSet.{1} := Δ[0]

private abbrev lastVertex : J ⟶ I := SSet.stdSimplex.map (SimplexCategory.δ 0)

private def edgeCocone {C : SSet.{1}} (f : I ⟶ C) : simplicialRightCone I ⟶ C :=
  (HigherToposTheory.simplicialJoinStdIso 1 0).hom ≫ SSet.stdSimplex.map (SimplexCategory.σ 1) ≫ f

private theorem edgeCocone_isColimit {C : SSet.{1}} [C.Quasicategory] (f : I ⟶ C) :
    IsColimitDiagram (edgeCocone f) := by
  have hcof : IsCofinal lastVertex := by
    apply isCofinal_of_isRightAnodyne
    change IsRightAnodyne (SSet.stdSimplex.δ (0 : Fin 2) : J ⟶ I)
    rw [SSet.stdSimplex.δ_zero_eq_const]
    exact isRightAnodyne_const_stdSimplex_last 1
  apply (isColimitDiagram_restrict_iff hcof _).2
  have hfold : simplicialJoinBifunctor.map (lastVertex ×ₘ 𝟙 J) ≫
        (HigherToposTheory.simplicialJoinStdIso 1 0).hom ≫ SSet.stdSimplex.map (SimplexCategory.σ 1) =
      SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
    unfold lastVertex
    rw [← SSet.stdSimplex.map_id ⦋0⦌, ← Category.assoc,
      HigherToposTheory.simplicialJoinStdIso_naturality, Category.assoc, ← Functor.map_comp]
    have he : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌) ≫
        SimplexCategory.σ (1 : Fin 2) =
      SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ (0 : Fin 2) := by
      ext i : 3
      fin_cases i <;> rfl
    change (HigherToposTheory.simplicialJoinStdIso 0 0).hom ≫ SSet.stdSimplex.map
      (AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌) ≫
        SimplexCategory.σ (1 : Fin 2)) = _
    rw [he, Functor.map_comp, ← Category.assoc]
    change _ ≫ SSet.stdSimplex.δ (0 : Fin 2) = _
    rw [SSet.stdSimplex.δ_zero_eq_const, SSet.comp_const]
  change IsColimitDiagram (simplicialJoinBifunctor.map (lastVertex ×ₘ 𝟙 J) ≫ _ ≫ _ ≫ f)
  have hu := congrArg (fun p ↦ p ≫ f) hfold
  simp only [Category.assoc, SSet.const_comp] at hu
  rw [hu]
  exact isColimitDiagram_const_of_isWeaklyContractible (isWeaklyContractible_stdSimplex ⦋0⦌) _


private abbrev smallPoint : SmallQuasicategory.{0} := ⟨Δ[0], inferInstance⟩
private abbrev walkingRetract : SmallQuasicategory.{0} := ⟨IdemPlus, inferInstance⟩

private abbrev pointInclusion : smallPoint.1 ⟶ walkingRetract.1 :=
  SSet.const (nerveVertex WalkingRetract.X)

private def leg : CoherentNerveEdge
    (C := catInfinitySimplicial.{0}) smallPoint walkingRetract :=
  (catInfinity.edgeEquiv smallPoint walkingRetract).symm pointInclusion

private def cocone : simplicialRightCone I ⟶ catInfinity.{0} :=
  edgeCocone leg.val

private theorem coconeColimit : IsColimitDiagram cocone :=
  edgeCocone_isColimit leg.val

private instance : FunctorToTypes.Small.{0} I := fun d ↦
  Small.mk' (((LeanFormalizations.Quasicategories.uliftStdIso.{0,1} ⦋1⦌).app d).symm.toEquiv.trans Equiv.ulift)

private theorem isFilteredInterval : IsKappaFiltered I Cardinal.aleph0.{0} :=
  (isKappaFiltered_iff_shared _ _).2
    (LeanFormalizations.Quasicategories.isKappaFiltered_stdSimplexOne Cardinal.isRegular_aleph0)

private theorem edgeCocone_base {C : SSet.{1}} (f : I ⟶ C) :
    simplicialRightConeDiagram.app I ≫ edgeCocone f = f := by
  change simplicialJoinInl I J ≫ (HigherToposTheory.simplicialJoinStdIso 1 0).hom ≫ _ ≫ f = _
  rw [← Category.assoc, ← Category.assoc, HigherToposTheory.simplicialJoinStdIso_inl,
    ← SSet.stdSimplex.map_comp]
  have h : AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ ≫ SimplexCategory.σ (1 : Fin 2) =
      𝟙 ⦋1⦌ := by
    ext i : 3
    fin_cases i <;> rfl
  rw [h]
  have hm := SSet.stdSimplex.{1}.map_id ⦋1⦌
  exact (congrArg (fun g : I ⟶ I ↦ g ≫ f) hm).trans (Category.id_comp _)

private theorem edgeCocone_tip {C : SSet.{1}} (f : I ⟶ C) :
    simplicialRightConePoint.app I ≫ edgeCocone f = lastVertex ≫ f := by
  change simplicialJoinInr I J ≫ (HigherToposTheory.simplicialJoinStdIso 1 0).hom ≫ _ ≫ f = _
  rw [← Category.assoc, ← Category.assoc, HigherToposTheory.simplicialJoinStdIso_inr,
    ← SSet.stdSimplex.map_comp]
  have h : AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌ ≫ SimplexCategory.σ (1 : Fin 2) =
      SimplexCategory.δ (0 : Fin 2) := by
    ext i : 3
    fin_cases i; rfl
  rw [h]


private theorem completePoint : IsIdempotentComplete smallPoint.1 := by
  intro F
  exact ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩

private theorem leg_source :
    (catInfinity.vertexEquiv (SSet.yonedaEquiv
      (SSet.stdSimplex.δ (1 : Fin 2) ≫ leg.val))).1 = smallPoint.1 :=
  congrArg Subtype.val leg.property.1

private theorem leg_target :
    (catInfinity.vertexEquiv (SSet.yonedaEquiv
      (SSet.stdSimplex.δ (0 : Fin 2) ≫ leg.val))).1 = walkingRetract.1 :=
  congrArg Subtype.val leg.property.2

private theorem stagesComplete (j : I _⦋0⦌) : IsIdempotentComplete
    (catInfinity.vertexEquiv ((simplicialRightConeDiagram.app I ≫ cocone).app _ j)).1 := by
  rw [show simplicialRightConeDiagram.app I ≫ cocone = leg.val from edgeCocone_base leg.val]
  obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective j
  have h₀ : SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2)) =
      SSet.stdSimplex.obj₀Equiv.symm 0 := by
    rw [SSet.stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const]
  have h₁ : SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2)) =
      SSet.stdSimplex.obj₀Equiv.symm 1 := by
    rw [SSet.stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const]
  fin_cases i
  · change IsIdempotentComplete (catInfinity.vertexEquiv (leg.val.app _
      (SSet.stdSimplex.obj₀Equiv.symm 0))).1
    rw [← h₀, ← SSet.yonedaEquiv_comp, leg_source]
    exact completePoint
  · change IsIdempotentComplete (catInfinity.vertexEquiv (leg.val.app _
      (SSet.stdSimplex.obj₀Equiv.symm 1))).1
    rw [← h₁, ← SSet.yonedaEquiv_comp, leg_target]
    exact idemPlus_complete

private theorem apexWalkingRetract :
    (catInfinity.vertexEquiv (SSet.yonedaEquiv (simplicialRightConePoint.app I ≫ cocone))).1 =
      walkingRetract.1 := by
  rw [show simplicialRightConePoint.app I ≫ cocone = lastVertex ≫ leg.val from
    edgeCocone_tip leg.val]
  exact leg_target

/-- The actual Cat∞ cocone of the point inclusion into the walking retract
has the walking retract as colimit. Apply the corollary to split the
coherent idempotent carried by its nonidentity endomorphism. -/
example :
    let F : Idempotent ((catInfinity.vertexEquiv
      (SSet.yonedaEquiv (simplicialRightConePoint.app I ≫ cocone))).1) :=
      idemToIdemPlus ≫ eqToHom apexWalkingRetract.symm
    ∃ G : StrongRetractionDiagram _, idemToIdemPlus ≫ G = F :=
  isIdempotentComplete_of_smallFilteredCatInfinityColimit isFilteredInterval cocone
    coconeColimit stagesComplete _

end

end HigherToposTheory.Examples.CoherentTwoStage
