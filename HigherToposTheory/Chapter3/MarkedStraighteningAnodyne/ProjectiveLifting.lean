module

public import HigherToposTheory.Chapter3.AbsoluteMarkedEquivalences
public import HigherToposTheory.Chapter3.MarkedCoherentUnstraightening
public import HigherToposTheory.Chapter3.MarkedHornSliceGenerators
public import HigherToposTheory.Chapter3.MarkedStraighteningFormalProperties
public import Mathlib.CategoryTheory.LiftingProperties.Over
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase

/-!
# Projective lifting classes for marked straightening

Objectwise Cartesian fibrations define the projective right class. The marked
change-of-base isomorphisms take the identity-label lifts to arbitrary labels.
-/

public section

section

open CategoryTheory MorphismProperty SSet
open scoped Simplicial

namespace HigherToposTheory

universe u

noncomputable section

namespace MarkedSimplicialPresheafDiagram

/-- Projective fibrations of marked enriched diagrams, tested at each object. -/
@[expose] def projectiveFibrations (B : SmallSimplicialCategory.{u}) :
    MorphismProperty (MarkedSimplicialPresheafDiagram B) :=
  fun _ _ f ↦ ∀ b : B, (MarkedSSet.absoluteCartesianEquivalences ⊓
    MarkedSSet.cofibrations).rlp (MarkedSimplicialPresheafDiagram.component f b)

/-- The left class against the projective fibrations of marked enriched diagrams. -/
abbrev projectiveTrivialCofibrations (B : SmallSimplicialCategory.{u}) :
    MorphismProperty (MarkedSimplicialPresheafDiagram B) :=
  (projectiveFibrations B).llp

end MarkedSimplicialPresheafDiagram

open MarkedSSet MarkedSimplicialPresheafDiagram

set_option backward.isDefEq.respectTransparency false in
/-- Marked enriched left Kan extension preserves the left lifting class. -/
theorem projectiveTrivialCofibrations_extend {B D : SmallSimplicialCategory.{u}}
    (i : B ⟶ D) {F G : MarkedSimplicialPresheafDiagram B} (f : F ⟶ G)
    (hf : projectiveTrivialCofibrations B f) :
    projectiveTrivialCofibrations D ((extend i).map f) := by
  intro P Q p hp
  apply ((extendAdjunction i).hasLiftingProperty_iff f p).2
  apply hf
  intro x
  have e : MarkedSimplicialPresheafDiagram.component ((restrict i).map p) x =
      MarkedSimplicialPresheafDiagram.component p (i.obj x) := by
    apply MarkedSSet.hom_ext
    exact SimplicialPresheafDiagram.restrict_component i p.hom x
  rw [e]
  exact hp (i.obj x)

set_option backward.isDefEq.respectTransparency false in
/-- An identity-base generator computation suffices over every target and base. -/
theorem coherentMarkedStraightening_sliceCell_of_identity
    {S : SSet.{u}} {B : SmallSimplicialCategory.{u}} (φ : coherentRealization.obj S ⟶ B)
    {U V : MarkedSSet.{u}} (j : U ⟶ V) (b : V.obj ⟶ S)
    (hj : projectiveTrivialCofibrations (coherentRealization.obj V.obj)
      ((coherentMarkedStraighteningFunctor (𝟙 _)).map (sliceCell j (𝟙 V.obj)))) :
    projectiveTrivialCofibrations B ((coherentMarkedStraighteningFunctor φ).map (sliceCell j b)) := by
  let i := coherentRealization.map b ≫ φ
  let f := sliceCell j (𝟙 V.obj)
  let T := projectiveTrivialCofibrations B
  have hi := projectiveTrivialCofibrations_extend i _ hj
  have en : coherentMarkedStraighteningFunctor i ≅
      coherentMarkedStraighteningFunctor (𝟙 (coherentRealization.obj V.obj)) ⋙ extend i :=
    (eqToIso (congrArg coherentMarkedStraighteningFunctor (Category.id_comp i).symm)) ≪≫
      coherentMarkedStraighteningTargetChange (𝟙 _) i
  have es := coherentMarkedStraighteningSourceChange b φ
  have h : T ((coherentMarkedStraighteningFunctor i).map f) :=
    (T.arrow_iso_iff (Arrow.isoMk' ((coherentMarkedStraighteningFunctor i).map f)
      ((coherentMarkedStraighteningFunctor (𝟙 _) ⋙ extend i).map f)
      (en.app _) (en.app _) (en.hom.naturality f).symm)).2 hi
  have hh : T ((Over.map (sharp.map b) ⋙ coherentMarkedStraighteningFunctor φ).map f) :=
    (T.arrow_iso_iff (Arrow.isoMk' ((Over.map (sharp.map b) ⋙ coherentMarkedStraighteningFunctor φ).map f)
      ((coherentMarkedStraighteningFunctor i).map f)
      (es.app _) (es.app _) (es.hom.naturality f).symm)).2 h
  have he : (Over.map (sharp.map b)).map f = sliceCell j b := by
    apply Over.OverMorphism.ext
    rfl
  simpa only [Functor.comp_map, he, T] using hh

/-- The actual identity-base left lifting assertion for a single marked map. -/
abbrev identityStraighteningProjectiveLift {A B : MarkedSSet.{u}} (j : A ⟶ B) : Prop :=
  projectiveTrivialCofibrations (coherentRealization.obj B.obj)
    ((coherentMarkedStraighteningFunctor (𝟙 _)).map (sliceCell j (𝟙 B.obj)))

/-- Objectwise projective fibration components lift against every marked anodyne map. -/
theorem projectiveFibrations_component_rlp_markedAnodyne
    {B : SmallSimplicialCategory.{u}} {F G : MarkedSimplicialPresheafDiagram B}
    {p : F ⟶ G} (hp : projectiveFibrations B p) (x : B) :
    markedAnodyne.rlp (MarkedSimplicialPresheafDiagram.component p x) := by
  intro A C j hj
  exact hp x j ⟨absoluteCartesianEquivalences_of_markedAnodyne j hj,
    markedAnodyne_le_cofibrations j hj⟩

end

end HigherToposTheory

end
