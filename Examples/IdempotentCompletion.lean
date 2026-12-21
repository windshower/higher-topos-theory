module

import HigherToposTheory.Chapter5.SmallIdempotentCompletion
import HigherToposTheory.Chapter1.GeometricFunctorInvariance
import Mathlib.CategoryTheory.Category.ULift

/-!
The printed Yoneda completion of the walking idempotent contains a new
vertex. The literal inclusion of the walking idempotent into the walking
retract restricts the split diagram to the original Yoneda diagram. Its
nonidentity edge stays nonidentity, and its retract vertex is inequivalent
to every Yoneda vertex. The witness is in the relative universe of the source.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open HigherToposTheory.WalkingRetract
open LeanFormalizations.Quasicategories (Idem WalkingIdempotent WalkingIdempotentEnd)
open scoped Simplicial

universe w v

namespace IdempotentCompletionExample

noncomputable section

attribute [local instance] CategoryTheory.uliftCategory

private def relevel : WalkingIdempotent.{w} ⥤ WalkingIdempotent.{v} where
  obj _ := SingleObj.star _
  map f := ULift.up f.down
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem relevel_comp : relevel.{w,v} ⋙ relevel.{v,w} = 𝟭 WalkingIdempotent.{w} := by
  apply CategoryTheory.Functor.hext (fun _ ↦ Subsingleton.elim _ _)
  intros
  rfl

private abbrev liftedIdem := SSet.uliftFunctor.{w+1,w}.obj (Idem : SSet.{w})

private def liftIso : (Idem : SSet.{w+1}) ≅ liftedIdem.{w} :=
  NatIso.ofComponents (fun d ↦ Equiv.toIso
    { toFun := fun x ↦ ULift.up (x ⋙ relevel)
      invFun := fun x ↦ x.down ⋙ relevel
      left_inv := fun x ↦ by
        let a : ComposableArrows WalkingIdempotent.{w+1} d.unop.len := x
        change (a ⋙ relevel.{w+1,w}) ⋙ relevel.{w,w+1} = a
        rw [CategoryTheory.Functor.assoc, relevel_comp, CategoryTheory.Functor.comp_id]
      right_inv := fun x ↦ by
        apply ULift.ext
        let a : ComposableArrows WalkingIdempotent.{w} d.unop.len := x.down
        change (a ⋙ relevel.{w,w+1}) ⋙ relevel.{w+1,w} = a
        rw [CategoryTheory.Functor.assoc, relevel_comp, CategoryTheory.Functor.comp_id] })
    (by intros; rfl)

private abbrev completion := (idempotentCompletion (Idem : SSet.{w}) : SSet.{w+1})

private abbrev j := printedYonedaToIdempotentCompletion (Idem : SSet.{w})

private def diagram : Idempotent completion.{w} := liftIso.{w}.hom ≫ j.{w}

private def starVertex : (Idem : SSet.{w}) _⦋0⦌ := nerveVertex (SingleObj.star _)

private def ε : (SingleObj.star _ : WalkingIdempotent.{w}) ⟶ SingleObj.star _ :=
  ULift.up WalkingIdempotentEnd.idempotent

private theorem epsilon_image :
    (nerve.edgeMk ε.{w}).map idemToIdemPlus.{w} = nerve.edgeMk e.{w} := by
  apply Edge.ext
  change idemToIdemPlus.app (op ⦋1⦌) (ComposableArrows.mk₁ ε) = ComposableArrows.mk₁ e
  rw [idemToIdemPlus, nerveMap_app_mk₁]
  rfl

private theorem diagram_fullyFaithful :
    SimplicialMap.IsFullyFaithful diagram.{w} :=
  ((SimplicialMap.precomp_geometricEquivalence_iff liftIso.{w}.hom j.{w}
    (SimplicialMap.IsCategoricalEquivalence.of_isIso _)).1).2
    (printedYonedaToIdempotentCompletion_isFullyFaithful _)

private theorem epsilon_nonidentity :
    HomotopyCategory.homMk (nerve.edgeMk ε.{w}) ≠ 𝟙 (HomotopyCategory.mk starVertex.{w}) := by
  intro h
  let F : (Idem : SSet.{w}).HomotopyCategory ⥤ WalkingIdempotent.{w} :=
    Truncated.HomotopyCategory.lift (fun x ↦ nerveEquiv x)
      (fun f ↦ nerve.homEquiv f) (fun _ ↦ nerve.homEquiv_id _) (fun t ↦ nerve.homEquiv_comp t)
  have h' := (congrArg F.map h).trans (F.map_id _)
  have he : F.map (HomotopyCategory.homMk (nerve.edgeMk ε.{w})) = ε.{w} :=
    (Truncated.HomotopyCategory.lift_map_homMk _ _ _ _ _).trans (nerve.homEquiv_edgeMk _)
  exact (by decide : WalkingIdempotentEnd.idempotent ≠ .identity) (congrArg ULift.down (he.symm.trans h'))

private theorem idem_endomorphisms_commute {x : (Idem : SSet.{w}).HomotopyCategory}
    (a b : x ⟶ x) : a ≫ b = b ≫ a := by
  let up : WalkingIdempotent.{w} ⥤ ULift.{w} WalkingIdempotent.{w} := ULift.upFunctor
  let down : ULift.{w} WalkingIdempotent.{w} ⥤ WalkingIdempotent.{w} := ULift.downFunctor
  let upNerve : (Idem : SSet.{w}) ⟶ nerve (ULift.{w} WalkingIdempotent.{w}) :=
    { app := fun _ ↦ TypeCat.ofHom fun s ↦ s ⋙ up
      naturality := by intros; rfl }
  let downNerve : nerve (ULift.{w} WalkingIdempotent.{w}) ⟶ (Idem : SSet.{w}) :=
    { app := fun _ ↦ TypeCat.ofHom fun s ↦ s ⋙ down
      naturality := by intros; rfl }
  let F := mapHomotopyCategory upNerve
  let G := mapHomotopyCategory downNerve
  have hUD : upNerve ≫ downNerve = 𝟙 (Idem : SSet.{w}) := by
    ext d s
    change (s ⋙ up) ⋙ down = s
    exact (CategoryTheory.Functor.assoc _ _ _).trans (CategoryTheory.Functor.comp_id _)
  have hFG : F ⋙ G = 𝟭 _ := congrArg Cat.Hom.toFunctor (show
      hoFunctor.map upNerve ≫ hoFunctor.map downNerve = 𝟙 _ by
    rw [← Functor.map_comp, hUD]
    exact hoFunctor.map_id _)
  let : (F ⋙ G).Faithful := hFG.symm ▸ inferInstanceAs (𝟭 _).Faithful
  let : F.Faithful := Functor.Faithful.of_comp F G
  let E : (nerve (ULift.{w} WalkingIdempotent.{w})).HomotopyCategory ≌
      ULift.{w} WalkingIdempotent.{w} :=
    Cat.equivOfIso (asIso (nerveAdjunction.counit.app
      (Cat.of (ULift.{w} WalkingIdempotent.{w}))))
  apply F.map_injective
  apply E.functor.map_injective
  rw [F.map_comp, F.map_comp, E.functor.map_comp, E.functor.map_comp]
  generalize E.functor.map (F.map a) = a'
  generalize E.functor.map (F.map b) = b'
  rcases a' with ⟨_ | _⟩ <;> rcases b' with ⟨_ | _⟩ <;> rfl

private theorem image_endomorphisms_commute
    (a b : (mapHomotopyCategory diagram.{w}).obj (HomotopyCategory.mk starVertex.{w+1}) ⟶
      (mapHomotopyCategory diagram.{w}).obj (HomotopyCategory.mk starVertex.{w+1})) :
    a ≫ b = b ≫ a := by
  obtain ⟨h⟩ := diagram_fullyFaithful.{w}.ordinary
  have hcomm := idem_endomorphisms_commute (h.preimage a) (h.preimage b)
  simpa only [Functor.map_comp, h.map_preimage] using congrArg (mapHomotopyCategory diagram).map hcomm

private theorem split_vertex_is_new (R : StrongRetractionDiagram completion.{w})
    (hR : idemToIdemPlus ≫ R = diagram.{w}) (z : liftedIdem.{w} _⦋0⦌) :
    ¬ Nonempty (HomotopyCategory.mk (R.app (op ⦋0⦌) (nerveVertex Y)) ≅
      HomotopyCategory.mk (j.{w}.app (op ⦋0⦌) z)) := by
  rintro ⟨iso⟩
  let x := HomotopyCategory.mk (R.app (op ⦋0⦌) (nerveVertex X))
  let y := HomotopyCategory.mk (R.app (op ⦋0⦌) (nerveVertex Y))
  let i₀ : y ⟶ x := HomotopyCategory.homMk ((nerve.edgeMk i).map R)
  let r₀ : x ⟶ y := HomotopyCategory.homMk ((nerve.edgeMk r).map R)
  have hx : R.app (op ⦋0⦌) (nerveVertex X) = diagram.{w}.app (op ⦋0⦌) starVertex.{w+1} :=
    ConcreteCategory.congr_hom (congr_app hR (op ⦋0⦌)) starVertex.{w+1}
  have hz : z = liftIso.{w}.hom.app (op ⦋0⦌) starVertex.{w+1} :=
    ULift.ext (nerveEquiv.injective (Subsingleton.elim _ _))
  let iso' : y ≅ x := iso ≪≫
    eqToIso (congrArg HomotopyCategory.mk ((congrArg (j.app (op ⦋0⦌)) hz).trans hx.symm))
  have hir : i₀ ≫ r₀ = 𝟙 y := by
    obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff i r (𝟙 Y)).2 i_comp_r
    have ht := HomotopyCategory.homMk_comp_homMk (t.map R)
    rw [nerve.edgeMk_id] at ht
    exact ht.trans ((congrArg HomotopyCategory.homMk (Edge.map_id (nerveVertex Y) R)).trans
      (HomotopyCategory.homMk_id _))
  have hri : r₀ ≫ i₀ = HomotopyCategory.homMk ((nerve.edgeMk e).map R) := by
    obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff r i e).2 r_comp_i
    exact HomotopyCategory.homMk_comp_homMk (t.map R)
  let a : x ⟶ x := iso'.inv ≫ i₀
  let b : x ⟶ x := r₀ ≫ iso'.hom
  have hcomm : ∀ a b : x ⟶ x, a ≫ b = b ≫ a := by
    dsimp only [x]
    rw [hx]
    exact image_endomorphisms_commute
  have hba : b ≫ a = r₀ ≫ i₀ :=
    (Category.assoc r₀ iso'.hom (iso'.inv ≫ i₀)).trans
      (congrArg (r₀ ≫ ·) (Iso.hom_inv_id_assoc iso' i₀))
  have hab : a ≫ b = 𝟙 x := by
    calc
      a ≫ b = iso'.inv ≫ (i₀ ≫ r₀) ≫ iso'.hom :=
        ((Category.assoc _ _ _).trans (congrArg (iso'.inv ≫ ·) (Category.assoc _ _ _).symm))
      _ = 𝟙 x := by rw [hir, Category.id_comp, Iso.inv_hom_id]
  have hr : r₀ ≫ i₀ = 𝟙 x := hba.symm.trans ((hcomm a b).symm.trans hab)
  obtain ⟨h⟩ := diagram_fullyFaithful.{w}.ordinary
  have hne : (mapHomotopyCategory diagram.{w}).map
      (HomotopyCategory.homMk (nerve.edgeMk ε.{w+1})) ≠ 𝟙 _ := by
    rw [← (mapHomotopyCategory diagram).map_id]
    exact fun hEq ↦ epsilon_nonidentity (h.map_injective hEq)
  rw [← hR] at hne
  apply hne
  have hm : (nerve.edgeMk ε.{w+1}).map (idemToIdemPlus ≫ R) =
      ((nerve.edgeMk ε.{w+1}).map idemToIdemPlus).map R := by
    apply Edge.ext
    rfl
  exact (mapHomotopyCategory_map_homMk _ _).trans
    ((congrArg HomotopyCategory.homMk hm).trans
      ((congrArg (fun f ↦ HomotopyCategory.homMk (f.map R)) epsilon_image).trans (hri.symm.trans hr)))

/-- The new vertex of the completion is the retract vertex of a splitting
of the original Yoneda diagram. Restriction to `Ret` gives its retraction. -/
example : ∃ R : StrongRetractionDiagram completion.{w},
    idemToIdemPlus ≫ R = diagram.{w} ∧
    idemToIdemPlus ≫ R ≫ (idempotentCompletion (Idem : SSet.{w})).ι =
      liftIso.{w}.hom ≫ printedYonedaEmbedding (Idem : SSet.{w}) ∧
    retractSimplexToRet ≫ (Ret.{w+1}.ι ≫ R) = retractSimplex ≫ R ∧
    Nonempty (Retract (HomotopyCategory.mk (R.app (op ⦋0⦌) (nerveVertex Y)))
      (HomotopyCategory.mk (R.app (op ⦋0⦌) (nerveVertex X)))) ∧
    (∀ z : liftedIdem.{w} _⦋0⦌,
      ¬ Nonempty (HomotopyCategory.mk (R.app (op ⦋0⦌) (nerveVertex Y)) ≅
        HomotopyCategory.mk (j.{w}.app (op ⦋0⦌) z))) ∧
    IsEssentiallySmallSpace.{w} (rightMappingSpace
      (R.app (op ⦋0⦌) (nerveVertex X)) (R.app (op ⦋0⦌) (nerveVertex Y))) ∧
    IsEssentiallySmallQuasicategory.{w} completion.{w} := by
  obtain ⟨R, hR⟩ := (printedYonedaToIdempotentCompletion_isIdempotentCompletion
    (Idem : SSet.{w})).isIdempotentComplete diagram.{w}
  have hSize := (printedYonedaToIdempotentCompletion_isIdempotentCompletion
    (Idem : SSet.{w})).locallySmall_and_essentiallySmall (Idem : SSet.{w})
  refine ⟨R, hR, ?_, ?_, ⟨R.retract⟩, split_vertex_is_new R hR, hSize.1 _ _, hSize.2⟩
  · rw [← Category.assoc, hR, diagram, Category.assoc]
    exact congrArg (liftIso.hom ≫ ·) (printedYonedaToIdempotentCompletion_ι _)
  · exact (Category.assoc _ _ _).symm

end

end IdempotentCompletionExample
