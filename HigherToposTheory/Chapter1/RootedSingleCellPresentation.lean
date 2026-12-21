module

public import HigherToposTheory.Chapter1.RelativeCellTree
public import HigherToposTheory.Chapter1.SmallObjectPreservation
import all HigherToposTheory.Chapter1.RelativeCellTree
import all HigherToposTheory.Chapter1.SmallObjectPreservation

/-!
# Rooted single-cell presentations

In [HTT Remark A.1.2.8, April 2017, printed p. 792]
(https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=810), a weakly saturated
map is a retract under its source of the colimit of a well-ordered sequence
attaching one original generator at each position. The sequence uses the
actual individual cells of the ordinary small-object left factor.
-/

public section

open CategoryTheory Limits MorphismProperty SmallObject

universe w v u

namespace HigherToposTheory

variable {C : Type u} [Category.{v} C] [HasColimitsOfSize.{w, w} C]

/-- A well-ordered sequence of single-cell pushouts under `X`, together with
the specified total colimit and a retract under the same root. Each pushout
uses the colimit of the actual strict prefix in `Under X`. -/
structure RootedSingleCellPresentation (S : MorphismProperty C) {X : C} (Y : Under X) where
  Index : Type w
  [order : LinearOrder Index]
  [wellFounded : WellFoundedLT Index]
  tree : CellTree S X Index
  terminal : Cocone tree.diagram
  terminalIsColimit : IsColimit terminal
  retract : Retract Y terminal.pt

attribute [instance] RootedSingleCellPresentation.order RootedSingleCellPresentation.wellFounded

section SmallObject

variable [LocallySmall.{w} C] (S : MorphismProperty C) [IsSmall.{w} S]
  (κ : Cardinal.{w}) [Fact κ.IsRegular]
  (hA : ∀ a : S.toSet, IsCardinalPresentable a.1.left κ)
  {X Y : C} {f : X ⟶ Y}

/-- The lifting square for the ordinary small-object factorization gives a
retract under the original source. Its retraction is the original right factor.
This is the same starting retract used in HTT Proposition A.1.5.12. -/
noncomputable def smallObjectUnderRetract (hf : weakSaturation.{w} S f) :
    Retract (Under.mk f) (Under.mk ((smallObjectFactorization S κ hA).i.app (Arrow.mk f))) := by
  let data := smallObjectFactorization S κ hA
  let a := Arrow.mk f
  let sq : CommSq (data.i.app a) f (data.p.app a) (𝟙 Y) :=
    ⟨(data.fac_app (f := a)).trans (Category.comp_id f).symm⟩
  let hl := weakSaturation_le_llp_rlp S _ hf _ (data.hp a)
  let : sq.HasLift := hl.sq_hasLift sq
  exact
    { i := Under.homMk sq.lift sq.fac_left
      r := Under.homMk (data.p.app a) (data.fac_app (f := a))
      retract := Under.UnderMorphism.ext sq.fac_right }

private noncomputable def rootedSingleCellPresentationAt (hf : weakSaturation.{w} S f) :
    RootedSingleCellPresentation S (Under.mk f) := by
  letI : OrderBot κ.ord.ToType :=
    letI := Cardinal.nonempty_ord_toType (Fact.out : κ.IsRegular).ne_zero
    WellFoundedLT.toOrderBot _
  let := isCardinalForSmallObjectArgument S κ hA
  let c := relativeCellComplexιObj S κ f
  exact
    { Index := c.Cells
      tree := c.cellTree S (fun a ↦ a.i.property)
      terminal := c.postCellCocone
      terminalIsColimit := c.postCellIsColimit
      retract := smallObjectUnderRetract S κ hA hf }

end SmallObject

/-- HTT Remark A.1.2.8 for every small original generating class. The
well-ordered diagram and its retract use the actual original source. -/
theorem exists_rootedSingleCellPresentation [IsLocallyPresentable.{w} C]
    (S : MorphismProperty C) [IsSmall.{w} S] {X Y : C} {f : X ⟶ Y}
    (hf : weakSaturation.{w} S f) : Nonempty (RootedSingleCellPresentation S (Under.mk f)) := by
  let sources := ObjectProperty.ofObj (fun a : S.toSet ↦ a.1.left)
  obtain ⟨κ, _, hκ⟩ := sources.le_isCardinalPresentable
  exact ⟨rootedSingleCellPresentationAt S κ (fun a ↦ hκ _ ⟨a⟩) hf⟩

end HigherToposTheory
