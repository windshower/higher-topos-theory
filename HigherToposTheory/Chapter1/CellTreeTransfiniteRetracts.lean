module

public import HigherToposTheory.Chapter1.CellTreeIdempotents
public import HigherToposTheory.Chapter1.OrdinaryPresentability
public import HigherToposTheory.Chapter1.KappaGoodCellTreeRefinement
import HigherToposTheory.Chapter1.CellTreeBaseChange
import all HigherToposTheory.Chapter1.CellTreeResidual
import HigherToposTheory.Chapter1.LowerCellSubtrees
import Mathlib.CategoryTheory.WithTerminal.FinCategory
import HigherToposTheory.Chapter1.RebasedArrowColimits
import all HigherToposTheory.Chapter1.RelativeCellTree
import HigherToposTheory.Chapter1.RetractsOfCompactPushouts
import HigherToposTheory.Chapter1.RootedSingleCellPresentation
import all HigherToposTheory.Chapter1.SmallObjectPreservation
import Mathlib.CategoryTheory.Presentable.Comma

/-!
# Transfinite composites of compact pushouts

[HTT Proposition A.1.5.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=826),
April 2017, printed pp. 808–809. The split stages use the canonical lower
subtree inclusions and the original retract in the undercategory.

For the compactness step, a κ-small residual tree gives a κ-presentable
object under its root. We use the κ-accessible small-object factorization
to find a compact-root presentation and then take a small lower support
there. This gives the compact pushout needed for the arrow-retract step.
-/

public section

open CategoryTheory Limits MorphismProperty SmallObject

universe w v u

namespace HigherToposTheory

noncomputable section

section Presentable

variable {C : Type u} [Category.{v} C] [HasColimitsOfSize.{w,w} C] [LocallySmall.{w} C]
  (G : MorphismProperty C) [IsSmall.{w} G] (κ : Cardinal.{w}) [Fact κ.IsRegular]

local instance : OrderBot κ.ord.ToType :=
  letI := Cardinal.nonempty_ord_toType (Fact.out : κ.IsRegular).ne_zero
  WellFoundedLT.toOrderBot _

variable (hA : ∀ x : G.toSet, IsCardinalPresentable x.val.left κ)
  (hB : ∀ x : G.toSet, IsCardinalPresentable x.val.right κ)

private structure GoodPresentation {X : C} (Y : Under X) where
  Index : Type w
  [order : PartialOrder Index]
  [wf : WellFoundedLT Index]
  tree : CellTree G X Index
  good : tree.IsKappaGood κ
  iso : colimit (CellTree.restrict tree.diagram Set.univ) ≅ Y

attribute [instance] GoodPresentation.order GoodPresentation.wf

include hA hB in
private def goodPresentation {X Y : C} {f : X ⟶ Y}
    (c : HomotopicalAlgebra.RelativeCellComplex.{w}
      (fun (_ : κ.ord.ToType) ↦ G.homFamily) f) :
    GoodPresentation G κ (Under.mk f) := by
  let T := c.cellTree G (fun a ↦ a.i.property)
  let R := T.kappaGoodRefinement κ (fun a ↦ hA a.i) (fun a ↦ hB a.i)
  let E := (Equiv.Set.univ c.Cells).symm
  let Eord : c.Cells ≃o (Set.univ : Set c.Cells) :=
    { toEquiv := E, map_rel_iff' := Iff.rfl }
  let hc := c.postCellIsColimit.whiskerEquivalence Eord.equivalence.symm
  have hR : colimit (CellTree.restrict R.tree.diagram Set.univ) ≅
      colimit (CellTree.restrict T.diagram Set.univ) := by
    simpa only [Set.preimage_univ] using R.lowerIso (B := Set.univ) isLowerSet_univ
  exact
    { Index := R.Vertex
      order := R.order
      wf := R.wellFounded
      tree := R.tree
      good := R.good
      iso := hR ≪≫ (colimit.isColimit _).coconePointUniqueUpToIso hc }

include hA hB in
private def smallObjectPresentation (a : Arrow C) :
    GoodPresentation G κ ((Under.mk ((smallObjectFactorization G κ hA).i.app a))) := by
  let := isCardinalForSmallObjectArgument G κ hA
  exact goodPresentation G κ hA hB (relativeCellComplexιObj G κ a.hom)

@[implicit_reducible] private def leftFactor : Arrow C ⥤ Arrow C where
  obj a := Arrow.mk ((smallObjectFactorization G κ hA).i.app a)
  map h := Arrow.homMk h.left ((smallObjectFactorization G κ hA).Z.map h)
    ((smallObjectFactorization G κ hA).i.naturality h)
  map_id a := by ext <;> simp
  map_comp f g := by ext <;> simp

include hB in
private theorem preservesColimit_leftFactor {J : Type w} [SmallCategory J]
    [IsCardinalFiltered J κ] (F : J ⥤ Arrow C) :
    PreservesColimit F (leftFactor G κ hA) := by
  let := isCardinalAccessible_smallObjectFactorizationFunctor G κ hA hB
  let := Functor.preservesColimitsOfShape_of_isCardinalAccessible
    (smallObjectFactorizationFunctor G κ hA) κ J
  constructor
  intro c hc
  constructor
  apply Comma.fstSndJointlyReflectColimit
  · change IsColimit (Arrow.leftFunc.mapCocone c)
    exact isColimitOfPreserves Arrow.leftFunc hc
  · change IsColimit ((smallObjectFactorizationFunctor G κ hA ⋙
      (evaluation (Fin 3) C).obj (1 : Fin 3)).mapCocone c)
    exact isColimitOfPreserves (smallObjectFactorizationFunctor G κ hA ⋙
      (evaluation (Fin 3) C).obj (1 : Fin 3)) hc

set_option backward.isDefEq.respectTransparency false in
private theorem compact_under_colimit {J : Type w} [PartialOrder J] {X : C}
    (F : J ⥤ Under X) (hJ : HasCardinalLT J κ)
    (hX : IsCardinalPresentable X κ)
    (hF : ∀ j, IsCardinalPresentable (F.obj j).right κ) :
    IsCardinalPresentable (colimit F).right κ := by
  let : Quiver.IsThin (WithInitial J) := fun a b ↦ by
    cases a with
    | of a =>
      cases b with
      | of b => exact (inferInstance : Subsingleton (a ⟶ b))
      | star => exact (inferInstance : Subsingleton PEmpty)
    | star => cases b <;> infer_instance
  have hsmall : HasCardinalLT (WithInitial J) κ := by
    rw [← hasCardinalLT_iff_of_equiv (WithInitial.optionEquiv (C := J))]
    exact (hasCardinalLT_option_iff _ _ (Fact.out : κ.IsRegular).aleph0_le).2 hJ
  let (j : WithInitial J) : IsCardinalPresentable ((WithInitial.liftFromUnder.obj F).obj j) κ :=
    match j with
    | .star => hX
    | .of j => hF j
  exact isCardinalPresentable_of_isColimit _ (WithInitial.isColimitEquiv.symm
    (colimit.isColimit F)) κ
    ((hasCardinalLT_arrow_iff_of_isThin _ κ (Fact.out : κ.IsRegular).aleph0_le).2 hsmall)

omit [IsSmall.{w} G] in
private theorem compact_tree_colimit {X : C} {I : Type w} [PartialOrder I] [WellFoundedLT I]
    {T : CellTree G X I} (hT : T.IsKappaGood κ) (hX : IsCardinalPresentable X κ)
    {B : Set I} (hB : HasCardinalLT B κ) :
    IsCardinalPresentable (colimit (CellTree.restrict T.diagram B)).right κ := by
  have hObj (a : I) : IsCardinalPresentable (T.diagram.obj a).right κ := by
    induction a using WellFoundedLT.induction with
    | ind a ih =>
      let := hT.cellSource a
      let := hT.cellTarget a
      let := compact_under_colimit κ (CellTree.restrict T.diagram (Set.Iio a))
        (hT.predecessors a) hX (fun b ↦ ih b.val b.property)
      let (k : WalkingSpan) : IsCardinalPresentable ((span (T.cell a) (T.attach a)).obj k) κ :=
        match k with
        | .zero => inferInstanceAs (IsCardinalPresentable (T.cellSource a) κ)
        | .left => inferInstanceAs (IsCardinalPresentable (T.cellTarget a) κ)
        | .right => inferInstanceAs (IsCardinalPresentable (colimit (CellTree.restrict T.diagram (Set.Iio a))).right κ)
      exact isCardinalPresentable_of_isColimit _ (T.isPushout a).isColimit κ (by
        exact hasCardinalLT_of_finite _ _ (Fact.out : κ.IsRegular).aleph0_le)
  exact compact_under_colimit κ _ hB hX (fun j ↦ hObj j.val)

omit [LocallySmall.{w} C] in
include hA hB in
/-- A relatively κ-presentable map in the generated weak saturation is a pushout
of a κ-presentable arrow in that saturation. The factorization is made at κ
and its actual rebased small lower support gives the compact arrow. -/
theorem exists_compact_pushout_of_under_presentable [IsCardinalAccessibleCategory.{w} C κ]
    {X Y : C} {f : X ⟶ Y} (hf : weakSaturation.{w} G f)
    (hp : IsCardinalPresentable (Under.mk f) κ) :
    ∃ (U V : C) (d : U ⟶ V) (a : U ⟶ X) (b : V ⟶ Y),
      IsCardinalPresentable U κ ∧ IsCardinalPresentable V κ ∧
      IsPushout d a b f ∧ weakSaturation.{w} G d := by
  let : HasFiniteColimits C := hasFiniteColimits_of_hasColimitsOfSize.{w,w} C
  let : LocallySmall.{w} (Under X) := locallySmall_of_faithful (Under.forget X)
  let data := smallObjectFactorization G κ hA
  let a := Arrow.mk f
  let sq : CommSq (data.i.app a) f (data.p.app a) (𝟙 Y) :=
    ⟨(data.fac_app (f := a)).trans (Category.comp_id f).symm⟩
  let := weakSaturation_le_llp_rlp G _ hf _ (data.hp a)
  let sec : Under.mk f ⟶ Under.mk (data.i.app a) := Under.homMk sq.lift sq.fac_left
  let ret : Under.mk (data.i.app a) ⟶ Under.mk f := Under.homMk (data.p.app a) (data.fac_app (f := a))
  have hs : sec ≫ ret = 𝟙 _ := Under.UnderMorphism.ext sq.fac_right
  obtain ⟨J, _, _, ⟨p⟩⟩ :=
    (isCardinalFilteredGenerator_isCardinalPresentable (Arrow C) κ).exists_colimitsOfShape a
  let L := leftFactor G κ hA
  let : PreservesColimit p.diag L := preservesColimit_leftFactor G κ hA hB p.diag
  let c := L.mapCocone p.cocone
  let hc := RebasedArrowColimits.isColimit c (isColimitOfPreserves L p.isColimit)
  let : IsCardinalPresentable (Under.mk f) κ := hp
  obtain ⟨j, m, hm⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hc sec
  let root := (p.cocone.ι.app j).left
  let P := smallObjectPresentation G κ hA hB (p.diag.obj j)
  let T := P.tree.baseChange root
  have hT : T.IsKappaGood κ := ⟨P.good.cellSource, P.good.cellTarget, P.good.predecessors⟩
  let iso : colimit (CellTree.restrict T.diagram Set.univ) ≅
      (RebasedArrowColimits.diagram c).obj j :=
    (P.tree.baseChangeColimitIso root Set.univ).symm ≪≫ (Under.pushout root).mapIso P.iso
  let total := CellTree.isColimit_smallLowerSetCocone T.diagram κ hT.predecessors
  let : IsCardinalFiltered (SmallLowerSet P.Index κ) κ := isCardinalFiltered_smallLowerSet
  obtain ⟨B, ℓ, hℓ⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ total (m ≫ iso.inv)
  let V := colimit (CellTree.restrict P.tree.diagram (B.val : Set P.Index))
  let b := colimit (CellTree.restrict T.diagram (B.val : Set P.Index))
  let i := P.tree.baseChangeColimitIso root (B.val : Set P.Index)
  have hi : IsPushout V.hom root (pushout.inl V.hom root ≫ i.hom.right) b.hom := by
    refine (IsPushout.of_hasPushout V.hom root).of_iso
      (Iso.refl _) (Iso.refl _) (Iso.refl _) ((Under.forget X).mapIso i)
      (by simp) (by simp) (by simp) ?_
    exact (Under.w i.hom).trans (Category.id_comp _).symm
  let r : Under.mk f ⟶ b := ℓ
  let l : b ⟶ Under.mk f :=
    CellTree.inclusion T.diagram (Set.subset_univ (B.val : Set P.Index)) ≫
      iso.hom ≫ (RebasedArrowColimits.cocone c).ι.app j ≫ ret
  have hrl : r ≫ l = 𝟙 _ := by
    change ℓ ≫ (CellTree.smallLowerSetCocone T.diagram κ).ι.app B ≫ _ = _
    rw [← Category.assoc, hℓ, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc m,
      hm, hs]
  let R : RetractArrow f b.hom :=
    ⟨Arrow.homMk (𝟙 _) r.right (by simpa using (Under.w r).symm),
      Arrow.homMk (𝟙 _) l.right (by simp),
      Arrow.hom_ext _ _ (by simp) (congrArg Under.Hom.right hrl)⟩
  let : IsCardinalPresentable (p.diag.obj j) κ := p.prop_diag_obj j
  let : IsCardinalPresentable (p.diag.obj j).left κ := inferInstance
  let : IsCardinalPresentable V.right κ :=
    compact_tree_colimit G κ P.good inferInstance B.property
  have hgen : weakSaturation.{w} G V.hom := by
    let : IsIso P.tree.emptyColimitIso.inv.right :=
      (Under.forget _).map_isIso P.tree.emptyColimitIso.inv
    rw [← P.tree.emptyColimitIso_inv_inclusion_right (B.val : Set P.Index)]
    exact ((weakSaturation.{w} G).cancel_left_of_respectsIso P.tree.emptyColimitIso.inv.right _).2
      (P.tree.inclusion_mem_weakSaturation (B := ∅) (E := B.val)
        (by simp [IsLowerSet]) B.val.lower' (Set.empty_subset _))
  obtain ⟨U, W, d, u, v, hU, hW, hd, hG⟩ :=
    exists_compact_pushout_of_retract hi R
      ((isCardinalFilteredGenerator_isCardinalPresentable C κ).exists_colimitsOfShape X)
  exact ⟨U, W, d, u, v, hU, hW, hd,
    weakSaturation_le ((single_le_iff _ _).2 hgen) _ hG⟩

end Presentable

/-- The arrows of the specified weakly saturated class with κ-compact endpoints. -/
@[expose] def compactArrows {C : Type u} [Category.{v} C] (S : MorphismProperty C)
    (κ : Cardinal.{w}) [Fact κ.IsRegular] : MorphismProperty C :=
  fun X Y f ↦ S f ∧ IsCardinalPresentable X κ ∧ IsCardinalPresentable Y κ

section Sequence

variable {C : Type u} [Category.{v} C] [HasColimitsOfSize.{w,w} C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] {S : MorphismProperty C} {X : C}

open CellTree in
/-- The two conclusions of HTT A.1.5.12, with specified colimit cocones.
At every vertex the prefix comparison uses its actual universal map. -/
structure CompactPushoutSequence (S : MorphismProperty C) (κ : Cardinal.{w}) [Fact κ.IsRegular]
    {X : C} (Y : Under X) where
  Index : Type w
  [order : LinearOrder Index]
  [wellFounded : WellFoundedLT Index]
  diagram : Index ⥤ Under X
  terminalLegs : diagram ⟶ (Functor.const Index).obj Y
  terminalIsColimit : IsColimit (Cocone.mk Y terminalLegs)
  prefixCocone (i : Index) : Cocone (earlierStages diagram i)
  prefixIsColimit (i : Index) : IsColimit (prefixCocone i)
  step (i : Index) :
    (compactArrows S κ).pushouts (((prefixIsColimit i).desc
      (diagram.mapCocone (Cocone.mk i { app := fun j ↦ homOfLE j.property.le }))).right)

attribute [instance] CompactPushoutSequence.order CompactPushoutSequence.wellFounded

namespace CellTree

variable [LocallySmall.{w} C]
  {A : Type w} [PartialOrder A] [WellFoundedLT A] {T : CellTree S X A}

/-- The actual inclusion across a κ-small difference is κ-presentable
as an object under its source, even when the source itself is large. -/
theorem IsKappaGood.presentable_inclusion (hT : T.IsKappaGood κ) {B E : Set A}
    (hB : IsLowerSet B) (hE : IsLowerSet E) (hBE : B ⊆ E)
    (hsmall : HasCardinalLT (↥(E \ B)) κ) :
    IsCardinalPresentable (Under.mk (inclusion T.diagram hBE).right) κ := by
  let R : Set ↥(Bᶜ) := {a | a.val ∈ E}
  let T' := T.residual hB
  have hT' : T'.IsKappaGood κ := by
    refine ⟨fun a ↦ hT.cellSource a.val, fun a ↦ hT.cellTarget a.val, fun a ↦ ?_⟩
    exact (hT.predecessors a.val).of_injective
      (fun b ↦ (⟨b.val.val, b.property⟩ : Set.Iio a.val))
      (fun _ _ e ↦ Subtype.ext (Subtype.ext (congrArg (fun (a : Set.Iio a.val) ↦ a.val) e)))
  have hR : HasCardinalLT R κ :=
    hsmall.of_injective (fun (a : R) ↦ (⟨a.val.val, a.property, a.val.property⟩ : ↥(E \ B)))
      (fun _ _ e ↦ Subtype.ext (Subtype.ext (congrArg (fun (a : ↥(E \ B)) ↦ a.val) e)))
  let : IsCardinalPresentable (colimit.cocone (restrict T'.diagram R)).pt κ :=
    hT'.isCardinalPresentable_restrict hR
  exact isCardinalPresentable_of_iso
    ((colimit.isColimit (restrict T'.diagram R)).coconePointUniqueUpToIso
      (isColimit_residualCocone T.diagram hBE hE hB (R := R) (fun _ ↦ Iff.rfl))) κ

end CellTree

open CellTree in
/-- HTT Proposition A.1.5.12. A chosen small generating family with compact
endpoints suffices. The output uses compact arrows in the original class. -/
theorem exists_compactPushoutSequence [IsCardinalAccessibleCategory.{w} C κ]
    (hκ : Cardinal.aleph0 < κ)
    (G : MorphismProperty C) [IsSmall.{w} G] (hG : weakSaturation.{w} G = S)
    (hcompact : G ≤ compactArrows S κ) {Y : C} {f : X ⟶ Y} (hf : S f) :
    Nonempty (CompactPushoutSequence S κ (Under.mk f)) := by
  have hA (a : G.toSet) : IsCardinalPresentable a.val.left κ := (hcompact _ a.property).2.1
  have hB (a : G.toSet) : IsCardinalPresentable a.val.right κ := (hcompact _ a.property).2.2
  rw [← hG] at hf
  let baseRetract := smallObjectUnderRetract G κ hA hf
  let P := smallObjectPresentation G κ hA hB (Arrow.mk f)
  let r : Retract (Under.mk f) (colimit (restrict P.tree.diagram Set.univ)) :=
    { i := baseRetract.i ≫ P.iso.inv
      r := P.iso.hom ≫ baseRetract.r
      retract := by
        rw [Category.assoc, Iso.inv_hom_id_assoc]
        exact baseRetract.retract }
  let e := r.r ≫ r.i
  have he : e ≫ e = e := by
    change (r.r ≫ r.i) ≫ r.r ≫ r.i = _
    rw [Category.assoc, r.retract_assoc]
  let E := IdempotentStage.exhaustion P.good hκ he
  let d := E.splitting
  refine ⟨{
    Index := E.Index
    order := inferInstance
    wellFounded := inferInstance
    diagram := d.diagram
    terminalLegs := (d.splitTotalCocone r).ι
    terminalIsColimit := d.splitTotalIsColimit r rfl
    prefixCocone := d.splitPrefixCocone
    prefixIsColimit := d.splitPrefixIsColimit
    step := fun i ↦ ?_
  }⟩
  let u := inclusion P.tree.diagram (E.before_subset i)
  have hu : weakSaturation.{w} G u.right :=
    P.tree.inclusion_mem_weakSaturation (E.before_lower i) (E.stage i).vertices.lower' (E.before_subset i)
  have hp : IsCardinalPresentable (Under.mk u.right) κ :=
    P.good.presentable_inclusion (E.before_lower i) (E.stage i).vertices.lower' _
      (E.small i)
  obtain ⟨U, V, g, a, b, hU, hV, sq, hg⟩ :=
    exists_compact_pushout_of_under_presentable G κ hA hB hu hp
  let := hU
  let := hV
  obtain ⟨U', V', g', a', b', hU', hV', sq', hg'⟩ := exists_compact_pushout_of_retract sq
    ((d.splitComparisonRetract i).map (Under.forget X))
    ((isCardinalFilteredGenerator_isCardinalPresentable C κ).exists_colimitsOfShape
      (d.splitPrefixCocone i).pt.right)
  have hm : weakSaturation.{w} G g' := weakSaturation_le ((single_le_iff _ _).2 hg) _ hg'
  change (compactArrows S κ).pushouts ((Under.forget X).map (d.splitComparison i))
  exact ⟨U', V', g', a', b', ⟨hG ▸ hm, hU', hV'⟩, sq'.flip⟩

/-- The ordinary presentability formulation, using the Book's poset compactness
for the endpoints of the original generators. -/
theorem exists_compactPushoutSequence_of_ordinaryPresentable
    {C : Type u} [Category.{v} C] (hC : IsOrdinaryPresentable.{w} C)
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalAccessibleCategory.{w} C κ]
    (hκ : Cardinal.aleph0 < κ) (S G : MorphismProperty C) [IsSmall.{w} G]
    (hG : weakSaturation.{w} G = S) (hGS : G ≤ S)
    (hcompact : ∀ {X Y : C} {f : X ⟶ Y}, G f → IsPosetCompact X κ ∧ IsPosetCompact Y κ)
    {X Y : C} {f : X ⟶ Y} (hf : S f) :
    letI := hC.smallColimits
    Nonempty (CompactPushoutSequence S κ (Under.mk f)) := by
  let := hC.smallColimits
  let := hC.smallHoms
  refine exists_compactPushoutSequence hκ G hG (fun X Y f h ↦ ⟨hGS _ h, ?_, ?_⟩) hf
  · exact (isPosetCompact_iff_isCardinalPresentable X κ).1 (hcompact h).1
  · exact (isPosetCompact_iff_isCardinalPresentable Y κ).1 (hcompact h).2

end Sequence

end

end HigherToposTheory
