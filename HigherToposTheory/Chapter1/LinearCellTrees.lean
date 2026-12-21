module

public import HigherToposTheory.Chapter1.CellTreeSaturation
public import HigherToposTheory.Chapter3.SourceWeakSaturation

/-!
# Rooted pushout sequences as cell trees

The opening step of [HTT Proposition A.1.5.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=826)
(April 2017, printed p. 808) regards a transfinite sequence of pushouts under a root as a
cell tree. The diagram stays fixed, including its strict prefixes and colimit. In the
linear case the comparison maps of the tree are pushouts of generators, as in the
definition of a cell tree used by [Example A.1.5.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=818).
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty

universe w v u

namespace HigherToposTheory.CellTree

variable {C : Type u} [Category.{v} C] [HasColimitsOfSize.{w,w} C]
  {A : Type w} [PartialOrder A] {S : MorphismProperty C} {X : C}

private theorem latchingMap_eq_desc (F : A ⥤ Under X) (a : A) :
    latchingMap F a =
      (colimit.isColimit (earlierStages F a)).desc ((Set.principalSegIio a).cocone F) := by
  apply colimit.hom_ext
  intro b
  simp [Set.principalSegIio]

/-- Pushout membership of the latching map is independent of the chosen prefix colimit. -/
theorem pushouts_latchingMap_iff (F : A ⥤ Under X) (a : A)
    {s : Cocone (earlierStages F a)} (hs : IsColimit s) :
    S.pushouts (latchingMap F a).right ↔
      S.pushouts (hs.desc ((Set.principalSegIio a).cocone F)).right := by
  let e := (colimit.isColimit (earlierStages F a)).coconePointUniqueUpToIso hs
  have he : e.hom ≫ hs.desc ((Set.principalSegIio a).cocone F) = latchingMap F a := by
    rw [latchingMap_eq_desc]
    exact IsColimit.coconePointUniqueUpToIso_hom_desc _ _
  rw [← he]
  exact S.pushouts.cancel_left_of_respectsIso ((Under.forget X).mapIso e).hom _

variable [WellFoundedLT A]

/-- A rooted diagram with pushout comparisons is a cell tree on that same diagram. The
comparison hypothesis can use any chosen colimit cocone on each strict prefix. -/
noncomputable def ofPushoutStages (F : A ⥤ Under X) (s : ∀ a, Cocone (earlierStages F a))
    (hs : ∀ a, IsColimit (s a))
    (h : ∀ a, S.pushouts ((hs a).desc ((Set.principalSegIio a).cocone F)).right) :
    CellTree S X A := by
  classical
  have h' (a : A) := (pushouts_latchingMap_iff F a (hs a)).2 (h a)
  choose B D cell attach cellMap cell_mem square using h'
  exact
    { diagram := F
      cellSource := B
      cellTarget := D
      cell := cell
      cell_mem := cell_mem
      attach := attach
      cellMap := cellMap
      isPushout := fun a ↦ (square a).flip }

@[simp]
theorem ofPushoutStages_diagram (F : A ⥤ Under X) (s : ∀ a, Cocone (earlierStages F a))
    (hs : ∀ a, IsColimit (s a))
    (h : ∀ a, S.pushouts ((hs a).desc ((Set.principalSegIio a).cocone F)).right) :
    (ofPushoutStages F s hs h).diagram = F := rfl

/-- The comparison to a tree vertex from any colimit of its strict prefix is a pushout
of a generator. For a well-order these are the comparisons of the rooted sequence. -/
theorem pushouts_stageDesc (T : CellTree S X A) (a : A)
    {s : Cocone (earlierStages T.diagram a)} (hs : IsColimit s) :
    S.pushouts (hs.desc ((Set.principalSegIio a).cocone T.diagram)).right :=
  (pushouts_latchingMap_iff T.diagram a hs).1
    (S.pushouts_mk (T.isPushout a).flip (T.cell_mem a))

/-- In a pushout-stable generating class, the actual map from a colimit of a
strict prefix to the corresponding vertex belongs to the original class. -/
theorem stageDesc_mem [S.IsStableUnderCobaseChange] (T : CellTree S X A) (a : A)
    {s : Cocone (earlierStages T.diagram a)} (hs : IsColimit s) :
    S (hs.desc ((Set.principalSegIio a).cocone T.diagram)).right :=
  pushouts_le _ (T.pushouts_stageDesc a hs)

/-- Corrected HTT Example A.1.5.4. The actual prefix maps of all linear `S`-trees
belong to `S` exactly when `S` is pushout-stable. Necessity tests a one-vertex
tree for an arbitrary pushout of a generator, under the new base of the pushout. -/
theorem isStableUnderCobaseChange_iff_linearStageDesc_mem (S : MorphismProperty C) :
    S.IsStableUnderCobaseChange ↔
      ∀ (I : Type w) [LinearOrder I] [WellFoundedLT I] {X : C}
        (T : CellTree S X I) (i : I) {s : Cocone (earlierStages T.diagram i)} (hs : IsColimit s),
        S (hs.desc ((Set.principalSegIio i).cocone T.diagram)).right := by
  constructor
  · intro h I _ _ X T i s hs
    exact T.stageDesc_mem i hs
  · intro h
    apply (isStableUnderCobaseChange_iff_pushouts_le (P := S)).2
    intro X Y f hf
    let I := ULift.{w} (Fin 1)
    let F : I ⥤ Under X := (Functor.const I).obj (Under.mk f)
    let (i : I) : IsEmpty (Set.Iio i) :=
      ⟨fun j ↦ ((show j.val < i from j.property).ne (Subsingleton.elim j.val i)).elim⟩
    let s (i : I) : Cocone (earlierStages F i) :=
      { pt := Under.mk (𝟙 X)
        ι.app j := isEmptyElim j
        ι.naturality j := isEmptyElim j }
    let hs (i : I) : IsColimit (s i) :=
      { desc t := Under.mkIdInitial.to t.pt
        fac _ j := isEmptyElim j
        uniq _ _ _ := Under.mkIdInitial.hom_ext _ _ }
    have stageMap (i : I) : ((hs i).desc ((Set.principalSegIio i).cocone F)).right = f := by
      simpa [s, F] using Under.w ((hs i).desc ((Set.principalSegIio i).cocone F))
    let T := ofPushoutStages F s hs (fun i ↦ by rw [stageMap]; exact hf)
    have hm := h I T (ULift.up 0) (hs (ULift.up 0))
    change S ((hs (ULift.up 0)).desc ((Set.principalSegIio (ULift.up 0)).cocone F)).right at hm
    rwa [stageMap] at hm

end HigherToposTheory.CellTree
