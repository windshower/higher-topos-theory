module

public import HigherToposTheory.Chapter3.MarkedLimits
public import LeanFormalizations.Quasicategories.FilteredUniverse
public import Mathlib.CategoryTheory.ShrinkYoneda

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSSet

noncomputable section

private abbrev liftS := SSet.uliftFunctor.{u+1,u}
private abbrev liftFF := fullyFaithfulSSetULift.{u,u+1}

private def liftEdgePreimage {X : SSet.{u}}
    (e : (Δ[1] : SSet.{u+1}) ⟶ liftS.obj X) : (Δ[1] : SSet.{u}) ⟶ X :=
  liftFF.preimage ((uliftStdIso.{u,u+1} ⦋1⦌).hom ≫ e)

private theorem liftEdgePreimage_comp {X Y : SSet.{u}}
    (e : (Δ[1] : SSet.{u+1}) ⟶ liftS.obj X) (f : X ⟶ Y) :
    liftEdgePreimage (e ≫ liftS.map f) = liftEdgePreimage e ≫ f := by
  apply liftFF.map_injective
  rw [Functor.map_comp, liftEdgePreimage, liftEdgePreimage, liftFF.map_preimage, liftFF.map_preimage,
    Category.assoc]

private theorem liftEdgePreimage_const {X : SSet.{u}} (x : (liftS.obj X) _⦋0⦌) :
    liftEdgePreimage (SSet.const x : (Δ[1] : SSet.{u+1}) ⟶ liftS.obj X) =
      (SSet.const x.down : (Δ[1] : SSet.{u}) ⟶ X) := by
  apply liftFF.map_injective
  rw [liftEdgePreimage, liftFF.map_preimage]
  rfl

/-- Lift a marked simplicial set, with marking defined by the fully faithful
preimage of each given edge. -/
def markedUniverseLiftValue (X : MarkedSSet.{u}) : MarkedSSet.{u+1} where
  obj := liftS.obj X.obj
  marked := {e | liftEdgePreimage e ∈ X.marked}
  const_mem x := by
    change liftEdgePreimage (SSet.const x : (Δ[1] : SSet.{u+1}) ⟶ liftS.obj X.obj) ∈ X.marked
    rw [liftEdgePreimage_const]
    exact X.const_mem x.down

set_option backward.isDefEq.respectTransparency false in
/-- Universe lifting on marked simplicial sets. -/
def markedUniverseLift : MarkedSSet.{u} ⥤ MarkedSSet.{u+1} where
  obj := markedUniverseLiftValue
  map {X Y} f := ⟨liftS.map f.hom, fun {e} he ↦ by
    change liftEdgePreimage (e ≫ liftS.map f.hom) ∈ Y.marked
    rw [liftEdgePreimage_comp]
    exact f.map_mem he⟩
  map_id _ := MarkedSSet.hom_ext (liftS.map_id _)
  map_comp f g := MarkedSSet.hom_ext (liftS.map_comp f.hom g.hom)

private def shrinkUniverseComparison (X : SSet.{u+1}) [FunctorToTypes.Small.{u} X] :
    liftS.obj (FunctorToTypes.shrink.{u} X) ≅ X :=
  NatIso.ofComponents (fun x ↦ Equiv.toIso (Equiv.ulift.trans (equivShrink.{u} _).symm))
    (by
      intro a b f
      apply ConcreteCategory.hom_ext
      intro x
      change (equivShrink.{u} _).symm ((equivShrink.{u} _)
        (X.map f ((equivShrink.{u} _).symm x.down))) = _
      exact Equiv.symm_apply_apply _ _)

private def liftEdge {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) :
    (Δ[1] : SSet.{u+1}) ⟶ liftS.obj X :=
  (uliftStdIso.{u,u+1} ⦋1⦌).inv ≫ liftS.map e

private theorem liftEdge_preimage {X : SSet.{u}}
    (e : (Δ[1] : SSet.{u+1}) ⟶ liftS.obj X) :
    liftEdge (liftEdgePreimage e) = e := by
  rw [liftEdge, liftEdgePreimage, liftFF.map_preimage, Iso.inv_hom_id_assoc]

private theorem preimage_liftEdge {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) :
    liftEdgePreimage (liftEdge e) = e := by
  apply liftFF.map_injective
  rw [liftEdgePreimage, liftFF.map_preimage, liftEdge, Iso.hom_inv_id_assoc]

/-- Shrink a degreewise small marked simplicial set, preserving the exact
marking under the universe comparison. -/
def shrinkMarked (X : MarkedSSet.{u+1}) [FunctorToTypes.Small.{u} X.obj] : MarkedSSet.{u} where
  obj := FunctorToTypes.shrink.{u} X.obj
  marked := {e | liftEdge e ≫ (shrinkUniverseComparison X.obj).hom ∈ X.marked}
  const_mem x := by
    change liftEdge (SSet.const x) ≫ (shrinkUniverseComparison X.obj).hom ∈ X.marked
    have h : liftEdge (SSet.const x) = (SSet.const (ULift.up x) : (Δ[1] : SSet.{u+1}) ⟶ _) := rfl
    rw [h]
    exact (SSet.const_comp (ULift.up x) (shrinkUniverseComparison X.obj).hom).symm ▸ X.const_mem _

set_option backward.isDefEq.respectTransparency false in
/-- The lifted shrink is isomorphic to the original marked simplicial set.
The isomorphism is the degreewise shrink comparison. -/
def shrinkMarkedIso (X : MarkedSSet.{u+1}) [FunctorToTypes.Small.{u} X.obj] :
    markedUniverseLift.obj (shrinkMarked X) ≅ X := by
  let e := shrinkUniverseComparison X.obj
  refine ⟨⟨e.hom, ?_⟩, ⟨e.inv, ?_⟩, MarkedSSet.hom_ext e.hom_inv_id,
    MarkedSSet.hom_ext e.inv_hom_id⟩
  · intro m hm
    change liftEdge (liftEdgePreimage m) ≫ e.hom ∈ X.marked at hm
    have h := liftEdge_preimage (X := FunctorToTypes.shrink.{u} X.obj) m
    exact h ▸ hm
  · intro m hm
    change liftEdge (liftEdgePreimage (m ≫ e.inv)) ≫ e.hom ∈ X.marked
    rwa [liftEdge_preimage, Category.assoc, e.inv_hom_id, Category.comp_id]

private theorem shrinkUniverseComparison_natural {X Y : SSet.{u+1}}
    [FunctorToTypes.Small.{u} X] [FunctorToTypes.Small.{u} Y] (f : X ⟶ Y) :
    liftS.map (FunctorToTypes.shrinkMap.{u} f) ≫ (shrinkUniverseComparison Y).hom =
      (shrinkUniverseComparison X).hom ≫ f := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  change (equivShrink.{u} _).symm ((equivShrink.{u} _)
      (f.app n ((equivShrink.{u} _).symm x.down))) = _
  exact Equiv.symm_apply_apply _ _

set_option backward.isDefEq.respectTransparency false in
/-- A marked map descends to the chosen degreewise small representatives. -/
def shrinkMarkedMap {X Y : MarkedSSet.{u+1}}
    [FunctorToTypes.Small.{u} X.obj] [FunctorToTypes.Small.{u} Y.obj] (f : X ⟶ Y) :
    shrinkMarked X ⟶ shrinkMarked Y := by
  refine ⟨FunctorToTypes.shrinkMap.{u} f.hom, ?_⟩
  intro e he
  change liftEdge (e ≫ FunctorToTypes.shrinkMap.{u} f.hom) ≫
    (shrinkUniverseComparison Y.obj).hom ∈ Y.marked
  rw [liftEdge, Functor.map_comp]
  simp only [Category.assoc]
  rw [shrinkUniverseComparison_natural, ← Category.assoc (liftS.map e), ← Category.assoc]
  exact f.map_mem he

/-- Shrinking all values of an ordinary marked diagram gives an ordinary
marked diagram of small values. -/
def shrinkMarkedDiagram {J : Type*} [Category J]
    (F : J ⥤ MarkedSSet.{u+1}) [∀ j, FunctorToTypes.Small.{u} (F.obj j).obj] :
    J ⥤ MarkedSSet.{u} where
  obj j := shrinkMarked (F.obj j)
  map f := shrinkMarkedMap (F.map f)
  map_id j := by
    apply MarkedSSet.hom_ext
    rw [CategoryTheory.Functor.map_id F j]
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    exact Equiv.apply_symm_apply _ _
  map_comp f g := by
    apply MarkedSSet.hom_ext
    rw [Functor.map_comp]
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    change (equivShrink.{u} _) ((F.map g).hom.app n
      ((F.map f).hom.app n ((equivShrink.{u} _).symm x))) =
      (equivShrink.{u} _) ((F.map g).hom.app n ((equivShrink.{u} _).symm
        ((equivShrink.{u} _) ((F.map f).hom.app n ((equivShrink.{u} _).symm x)))))
    rw [Equiv.symm_apply_apply]

/-- Lifting the shrunken diagram restores the given marked diagram
through the specified degreewise isomorphisms. -/
def shrinkMarkedDiagramLiftIso {J : Type*} [Category J]
    (F : J ⥤ MarkedSSet.{u+1}) [∀ j, FunctorToTypes.Small.{u} (F.obj j).obj] :
    shrinkMarkedDiagram F ⋙ markedUniverseLift ≅ F :=
  NatIso.ofComponents (fun j ↦ shrinkMarkedIso (F.obj j)) (by
    intro j k f
    apply MarkedSSet.hom_ext
    exact shrinkUniverseComparison_natural (F.map f).hom)

set_option backward.isDefEq.respectTransparency false in
/-- Lifting the marking is fully faithful on the original marked maps. -/
def fullyFaithfulMarkedUniverseLift : markedUniverseLift.{u}.FullyFaithful where
  preimage {X Y} f := by
    let g := liftFF.preimage f.hom
    refine ⟨g, ?_⟩
    intro e he
    have hge : liftEdge (e ≫ g) = liftEdge e ≫ f.hom := by
      rw [liftEdge, Functor.map_comp, ← Category.assoc, liftFF.map_preimage]
      rfl
    have hm : liftEdge e ∈ (markedUniverseLift.obj X).marked := by
      change liftEdgePreimage (liftEdge e) ∈ X.marked
      rwa [preimage_liftEdge]
    have h' := f.map_mem hm
    change liftEdgePreimage (liftEdge e ≫ f.hom) ∈ Y.marked at h'
    rw [← hge, preimage_liftEdge] at h'
    exact h'
  map_preimage f := by
    apply MarkedSSet.hom_ext
    exact liftFF.map_preimage f.hom
  preimage_map f := by
    apply MarkedSSet.hom_ext
    exact liftFF.preimage_map f.hom

set_option backward.isDefEq.respectTransparency false in
/-- Lift the interval parameter in the marked action tensor. -/
def markedUniverseLiftSharp (T : SSet.{u}) :
    markedUniverseLift.obj (sharp.obj T) ≅ sharp.obj ((SSet.uliftFunctor.{u+1,u}).obj T) := by
  refine ⟨⟨𝟙 _, fun _ ↦ Set.mem_univ _⟩, ⟨𝟙 _, ?_⟩, ?_, ?_⟩
  · intro e _
    exact Set.mem_univ _
  all_goals
    apply MarkedSSet.hom_ext
    exact Category.comp_id _

set_option backward.isDefEq.respectTransparency false in
/-- Marked lifting preserves the chosen product. Both directions read the
original two projected markings. -/
def markedUniverseLiftProd (X Y : MarkedSSet.{u}) :
    markedUniverseLift.obj X ⊗ markedUniverseLift.obj Y ≅ markedUniverseLift.obj (X ⊗ Y) := by
  let U := markedUniverseLift.{u}
  let f := lift (U.map (fst X Y)) (U.map (snd X Y))
  let g : U.obj X ⊗ U.obj Y ⟶ U.obj (X ⊗ Y) := by
    refine ⟨(Functor.Monoidal.μIso liftS X.obj Y.obj).hom, ?_⟩
    intro e he
    change liftEdgePreimage (e ≫ (Functor.Monoidal.μIso liftS X.obj Y.obj).hom) ≫ fst _ _ ∈ X.marked ∧
      liftEdgePreimage (e ≫ (Functor.Monoidal.μIso liftS X.obj Y.obj).hom) ≫ snd _ _ ∈ Y.marked
    have h₀ : (Functor.Monoidal.μIso liftS X.obj Y.obj).hom ≫ liftS.map (fst X.obj Y.obj) =
        fst (liftS.obj X.obj) (liftS.obj Y.obj) := Functor.Monoidal.μ_fst _ _ _
    have h₁ : (Functor.Monoidal.μIso liftS X.obj Y.obj).hom ≫ liftS.map (snd X.obj Y.obj) =
        snd (liftS.obj X.obj) (liftS.obj Y.obj) := Functor.Monoidal.μ_snd _ _ _
    have left : liftEdgePreimage (e ≫ fst (liftS.obj X.obj) (liftS.obj Y.obj)) ∈ X.marked := he.1
    have right : liftEdgePreimage (e ≫ snd (liftS.obj X.obj) (liftS.obj Y.obj)) ∈ Y.marked := he.2
    rw [← liftEdgePreimage_comp, ← liftEdgePreimage_comp, Category.assoc, Category.assoc, h₀, h₁]
    exact ⟨left, right⟩
  have hgf : g ≫ f = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst]
      apply MarkedSSet.hom_ext
      exact Functor.Monoidal.μ_fst _ _ _
    · rw [Category.assoc, lift_snd]
      apply MarkedSSet.hom_ext
      exact Functor.Monoidal.μ_snd _ _ _
  refine ⟨g, f, hgf, ?_⟩
  apply MarkedSSet.hom_ext
  let : IsIso g.hom := inferInstanceAs (IsIso (Functor.Monoidal.μIso liftS X.obj Y.obj).hom)
  apply (cancel_epi g.hom).1
  change g.hom ≫ (f.hom ≫ g.hom) = g.hom ≫ 𝟙 _
  have he : g.hom ≫ f.hom = 𝟙 _ := congrArg MarkedSSet.Hom.hom hgf
  rw [← Category.assoc, he, Category.id_comp, Category.comp_id]

end

end HigherToposTheory.MarkedSSet
