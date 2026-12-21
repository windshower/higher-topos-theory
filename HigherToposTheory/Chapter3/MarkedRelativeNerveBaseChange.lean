module

public import HigherToposTheory.Chapter3.MarkedLimits
public import HigherToposTheory.Chapter3.MarkedRelativeNerveAdjunction
public import HigherToposTheory.Chapter3.RelativeNerveBaseChange
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import all HigherToposTheory.Chapter3.MarkedRelativeNerveAdjunction

/-!
# Base change for the marked relative nerve and its left adjoint

[HTT Remarks 3.2.5.13 and 3.2.5.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=217)
(April 2017, printed pp. 199–200).

For 3.2.5.13, the marked relative nerve functor `markedRelativeNerveFunctor`, its left
adjoint `RelativeNerve.markedLeftAdjointFunctor` and the adjunction
`RelativeNerve.markedAdjunction` already exist. Here we record that forgetting the
markings recovers the slice functor `relativeNerveFunctor` of Remark 3.2.5.5, whose
functoriality is Remark 3.2.5.4, on the underlying diagrams
(`markedRelativeNerveFunctor_comp_forgetOver`).

For 3.2.5.14 we first prove the marked form of Remark 3.2.5.7. Reindexing a diagram of
marked simplicial sets along `g : C ⥤ D` corresponds to pullback along the sharply
marked nerve map `N(g)♯`. Both projections of a pullback of marked simplicial sets
must be marked, and every edge of `N(C)♯` is marked. An edge of a relative nerve is
marked exactly when its target value is marked, and reindexing keeps that value.
The isomorphism of left adjoints is then the conjugate (mate) of this isomorphism of
right adjoints, as in `RelativeNerveLeftAdjointBaseChange`. The left Kan extension
`g!` of diagrams of marked simplicial sets exists because these have small colimits.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace HigherToposTheory

variable {C D : Type u} [SmallCategory C] [SmallCategory D]

/-- Forgetting markings turns the marked relative nerve functor into the slice functor of
Remark 3.2.5.5 (whose functoriality is Remark 3.2.5.4) applied to the underlying
diagrams. -/
theorem markedRelativeNerveFunctor_comp_forgetOver :
    markedRelativeNerveFunctor (C := C) ⋙ MarkedSSet.forgetOver (nerve C) =
      (Functor.whiskeringRight C MarkedSSet.{u} SSet.{u}).obj MarkedSSet.forget ⋙
        relativeNerveFunctor :=
  rfl

section Reindex

variable (g : C ⥤ D)

/-- Reindexing along `g` as a map of marked relative nerves. -/
def markedRelativeNerveReindex (F : D ⥤ MarkedSSet.{u}) :
    markedRelativeNerve (g ⋙ F) ⟶ markedRelativeNerve F where
  hom := relativeNerveReindex g (F ⋙ MarkedSSet.forget)
  map_mem he := he

@[simp]
theorem markedRelativeNerveReindex_hom (F : D ⥤ MarkedSSet.{u}) :
    (markedRelativeNerveReindex g F).hom = relativeNerveReindex g (F ⋙ MarkedSSet.forget) :=
  rfl

/-- Reindexing commutes with applying a transformation of marked diagrams. -/
@[reassoc]
theorem markedRelativeNerveReindex_naturality {F G : D ⥤ MarkedSSet.{u}} (η : F ⟶ G) :
    markedRelativeNerveMap (Functor.whiskerLeft g η) ≫ markedRelativeNerveReindex g G =
      markedRelativeNerveReindex g F ≫ markedRelativeNerveMap η :=
  MarkedSSet.hom_ext
    (RelativeNerve.relativeNerveReindex_naturality g (Functor.whiskerRight η MarkedSSet.forget))

/-- The marked relative nerve of a reindexed diagram is the pullback of marked
simplicial sets along `N(g)♯`. -/
theorem isPullback_markedRelativeNerveReindex (F : D ⥤ MarkedSSet.{u}) :
    IsPullback (markedRelativeNerveReindex g F) (markedRelativeNerveProjection (g ⋙ F))
      (markedRelativeNerveProjection F) (MarkedSSet.sharp.map (nerveMap g)) :=
  RelativeNerve.isPullback_of_marked_iff (isPullback_relativeNerveReindex g (F ⋙ MarkedSSet.forget))
    fun _ ↦ (and_iff_left (MarkedSSet.mem_sharp_marked _ _)).symm

end Reindex

namespace RelativeNerve

noncomputable section

variable (g : C ⥤ D)

/-- The marked form of HTT Remark 3.2.5.7: reindexing marked diagrams along `g`
corresponds to pullback along `N(g)♯`, naturally in the diagram. -/
def markedRelativeNerveBaseChangeIso :
    (Functor.whiskeringLeft C D MarkedSSet.{u}).obj g ⋙ markedRelativeNerveFunctor ≅
      markedRelativeNerveFunctor ⋙ Over.pullback (MarkedSSet.sharp.map (nerveMap g)) := by
  let h (F : D ⥤ MarkedSSet.{u}) := isPullback_markedRelativeNerveReindex g F
  refine NatIso.ofComponents (fun F ↦ Over.isoMk (h F).isoPullback (h F).isoPullback_hom_snd) ?_
  intro F G η
  let m : pullback (markedRelativeNerveProjection F) (MarkedSSet.sharp.map (nerveMap g)) ⟶
      pullback (markedRelativeNerveProjection G) (MarkedSSet.sharp.map (nerveMap g)) :=
    ((Over.pullback (MarkedSSet.sharp.map (nerveMap g))).map
      (markedRelativeNerveFunctor.map η)).left
  have hm_fst : m ≫ pullback.fst (markedRelativeNerveProjection G) _ =
      pullback.fst (markedRelativeNerveProjection F) (MarkedSSet.sharp.map (nerveMap g)) ≫
        markedRelativeNerveMap η :=
    pullback.lift_fst _ _ _
  have hm_snd : m ≫ pullback.snd (markedRelativeNerveProjection G) _ =
      pullback.snd (markedRelativeNerveProjection F) (MarkedSSet.sharp.map (nerveMap g)) :=
    pullback.lift_snd _ _ _
  apply Over.OverMorphism.ext
  change markedRelativeNerveMap (Functor.whiskerLeft g η) ≫ (h G).isoPullback.hom =
    (h F).isoPullback.hom ≫ m
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, hm_fst, IsPullback.isoPullback_hom_fst,
      IsPullback.isoPullback_hom_fst_assoc]
    exact markedRelativeNerveReindex_naturality g η
  · rw [Category.assoc, Category.assoc, hm_snd, IsPullback.isoPullback_hom_snd,
      IsPullback.isoPullback_hom_snd]
    exact markedRelativeNerveMap_projection (Functor.whiskerLeft g η)

/-- The projection of the marked comparison to the original total space is reindexing. -/
theorem markedRelativeNerveBaseChangeIso_hom_fst (F : D ⥤ MarkedSSet.{u}) :
    ((markedRelativeNerveBaseChangeIso g).hom.app F).left ≫
        pullback.fst (markedRelativeNerveProjection F) (MarkedSSet.sharp.map (nerveMap g)) =
      markedRelativeNerveReindex g F :=
  (isPullback_markedRelativeNerveReindex g F).isoPullback_hom_fst

/-- The projection of the marked comparison to the new base is the projection of the
reindexed marked relative nerve. -/
theorem markedRelativeNerveBaseChangeIso_hom_snd (F : D ⥤ MarkedSSet.{u}) :
    ((markedRelativeNerveBaseChangeIso g).hom.app F).left ≫
        pullback.snd (markedRelativeNerveProjection F) (MarkedSSet.sharp.map (nerveMap g)) =
      markedRelativeNerveProjection (g ⋙ F) :=
  (isPullback_markedRelativeNerveReindex g F).isoPullback_hom_snd

/-- The composite adjunction `F⁺•(C) ⋙ L ⊣ g^* ⋙ N⁺•(C)` for a left adjoint `L` of
restriction along `g`. -/
abbrev markedLeftAdjointThenExtendAdjunction {L : (C ⥤ MarkedSSet.{u}) ⥤ (D ⥤ MarkedSSet.{u})}
    (adj : L ⊣ (Functor.whiskeringLeft C D MarkedSSet.{u}).obj g) :
    markedLeftAdjointFunctor ⋙ L ⊣
      (Functor.whiskeringLeft C D MarkedSSet.{u}).obj g ⋙ markedRelativeNerveFunctor :=
  markedAdjunction.comp adj

/-- The composite adjunction `N(g)_! ⋙ F⁺•(D) ⊣ N⁺•(D) ⋙ N(g)^*` on marked simplicial sets
over the nerves, with `N(g)♯` in place of `N(g)`. -/
abbrev markedPushforwardThenLeftAdjointAdjunction :
    Over.map (MarkedSSet.sharp.map (nerveMap g)) ⋙ markedLeftAdjointFunctor (C := D) ⊣
      markedRelativeNerveFunctor ⋙ Over.pullback (MarkedSSet.sharp.map (nerveMap g)) :=
  (Over.mapPullbackAdj (MarkedSSet.sharp.map (nerveMap g))).comp markedAdjunction

/-- HTT Remark 3.2.5.14 for an arbitrary left adjoint `L` of restriction along `g`: the
conjugate of the marked base-change isomorphism. -/
def markedLeftAdjointBaseChangeIsoOfAdjunction
    {L : (C ⥤ MarkedSSet.{u}) ⥤ (D ⥤ MarkedSSet.{u})}
    (adj : L ⊣ (Functor.whiskeringLeft C D MarkedSSet.{u}).obj g) :
    Over.map (MarkedSSet.sharp.map (nerveMap g)) ⋙ markedLeftAdjointFunctor (C := D) ≅
      markedLeftAdjointFunctor ⋙ L :=
  (conjugateIsoEquiv (markedLeftAdjointThenExtendAdjunction g adj)
    (markedPushforwardThenLeftAdjointAdjunction g)).symm (markedRelativeNerveBaseChangeIso g)

/-- The isomorphism of marked left adjoints is conjugate to the marked base-change
isomorphism of right adjoints, which determines it. -/
theorem conjugateIsoEquiv_markedLeftAdjointBaseChangeIsoOfAdjunction
    {L : (C ⥤ MarkedSSet.{u}) ⥤ (D ⥤ MarkedSSet.{u})}
    (adj : L ⊣ (Functor.whiskeringLeft C D MarkedSSet.{u}).obj g) :
    conjugateIsoEquiv (markedLeftAdjointThenExtendAdjunction g adj)
        (markedPushforwardThenLeftAdjointAdjunction g)
        (markedLeftAdjointBaseChangeIsoOfAdjunction g adj) =
      markedRelativeNerveBaseChangeIso g :=
  Equiv.apply_symm_apply _ _

/-- The unit description of the marked conjugate. -/
theorem unit_markedLeftAdjointBaseChangeIsoOfAdjunction_hom
    {L : (C ⥤ MarkedSSet.{u}) ⥤ (D ⥤ MarkedSSet.{u})}
    (adj : L ⊣ (Functor.whiskeringLeft C D MarkedSSet.{u}).obj g) (X : MarkedSSetOver (nerve C)) :
    markedAdjunction.unit.app X ≫
        markedRelativeNerveFunctor.map (adj.unit.app (markedLeftAdjointFunctor.obj X)) ≫
          (markedRelativeNerveBaseChangeIso g).hom.app (L.obj (markedLeftAdjointFunctor.obj X)) =
      (Over.mapPullbackAdj (MarkedSSet.sharp.map (nerveMap g))).unit.app X ≫
        (Over.pullback (MarkedSSet.sharp.map (nerveMap g))).map
          (markedAdjunction.unit.app ((Over.map (MarkedSSet.sharp.map (nerveMap g))).obj X)) ≫
          (Over.pullback (MarkedSSet.sharp.map (nerveMap g))).map
            (markedRelativeNerveFunctor.map
              ((markedLeftAdjointBaseChangeIsoOfAdjunction g adj).hom.app X)) := by
  have h := unit_conjugateEquiv_symm (markedLeftAdjointThenExtendAdjunction g adj)
    (markedPushforwardThenLeftAdjointAdjunction g) (markedRelativeNerveBaseChangeIso g).hom X
  rw [Adjunction.comp_unit_app, Adjunction.comp_unit_app, Category.assoc] at h
  exact h.trans (Category.assoc _ _ _)

/-- HTT Remark 3.2.5.14: `F⁺•(D)` after composition with `N(g)` is canonically
isomorphic to left Kan extension `g!` after `F⁺•(C)`. -/
def markedLeftAdjointBaseChangeIso :
    Over.map (MarkedSSet.sharp.map (nerveMap g)) ⋙ markedLeftAdjointFunctor (C := D) ≅
      markedLeftAdjointFunctor ⋙ g.lan :=
  markedLeftAdjointBaseChangeIsoOfAdjunction g (g.lanAdjunction MarkedSSet.{u})

/-- The left Kan extension version is the conjugate of the marked base-change
isomorphism. -/
theorem conjugateIsoEquiv_markedLeftAdjointBaseChangeIso :
    conjugateIsoEquiv (markedLeftAdjointThenExtendAdjunction g (g.lanAdjunction MarkedSSet.{u}))
        (markedPushforwardThenLeftAdjointAdjunction g) (markedLeftAdjointBaseChangeIso g) =
      markedRelativeNerveBaseChangeIso g :=
  conjugateIsoEquiv_markedLeftAdjointBaseChangeIsoOfAdjunction g _

end

end RelativeNerve

end HigherToposTheory
