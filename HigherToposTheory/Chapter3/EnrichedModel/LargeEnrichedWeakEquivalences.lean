module

public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedWeakEquivalences
public import LeanFormalizations.Quasicategories.EnrichedJoinTransport

/-!
# Enriched weak equivalences in separate object universes

[HTT Remark A.3.1.11, printed p. 855](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=873).
The two original tests apply when the object types of the enriched categories
lie in independent universes. Lifting the object types to a common universe
keeps both the homwise maps and the localized isomorphisms.
-/

@[expose] public section

open CategoryTheory HomotopicalAlgebra MonoidalCategory
open LeanFormalizations.Quasicategories (enrichedFunctorTransport)

universe v v' u u' o o' w w'

namespace HigherToposTheory.EnrichedModel

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
variable {A : Type o} {B : Type o'} [EnrichedCategory V A] [EnrichedCategory V B]

/-- Lift the object type of an enriched category, retaining its Hom objects,
identities and composition. -/
abbrev objectULiftEnrichment (V : Type u) [Category.{v} V] [MonoidalCategory V]
    (A : Type o) [EnrichedCategory V A] : EnrichedCategory V (ULift.{w} A) where
  Hom X Y := X.down ⟶[V] Y.down
  id X := eId V X.down
  comp X Y Z := eComp V X.down Y.down Z.down
  id_comp X Y := EnrichedCategory.id_comp X.down Y.down
  comp_id X Y := EnrichedCategory.comp_id X.down Y.down
  assoc W X Y Z := EnrichedCategory.assoc W.down X.down Y.down Z.down

attribute [local instance] objectULiftEnrichment

/-- The common-universe presentation of the original enriched functor.
It acts by the original map on every Hom. -/
def objectULiftFunctor (F : EnrichedFunctor V A B) :
    EnrichedFunctor V (ULift.{w} A) (ULift.{w'} B) where
  obj x := ⟨F.obj x.down⟩
  map x y := F.map x.down y.down
  map_id x := F.map_id x.down
  map_comp x y z := F.map_comp x.down y.down z.down

section Localization

variable {V' : Type u'} [Category.{v'} V'] [MonoidalCategory V']
  (L : V ⥤ V') [L.LaxMonoidal] (W : MorphismProperty V)

/-- The homwise weak-equivalence and localized essential-surjectivity tests,
with independent object universes and the given localization enrichment. -/
def IsEnrichedWeakEquivalence (F : EnrichedFunctor V A B) : Prop :=
  (∀ x y, W (F.map x y)) ∧ (enrichedFunctorTransport L F).forget.EssSurj

private def localizedObjectULift (B : Type o') [EnrichedCategory V B] :
    ForgetEnrichment V' (TransportEnrichment L B) ⥤
      ForgetEnrichment V' (TransportEnrichment L (ULift.{w} B)) where
  obj y := ForgetEnrichment.of V' (show TransportEnrichment L (ULift.{w} B) from
    ⟨ForgetEnrichment.to V' (C := TransportEnrichment L B) y⟩)
  map f := f

private def localizedObjectDown (B : Type o') [EnrichedCategory V B] :
    ForgetEnrichment V' (TransportEnrichment L (ULift.{w} B)) ⥤
      ForgetEnrichment V' (TransportEnrichment L B) where
  obj y := ForgetEnrichment.of V' (show TransportEnrichment L B from
    (ForgetEnrichment.to V' (C := TransportEnrichment L (ULift.{w} B)) y).down)
  map f := f

/-- The common-universe presentation preserves and reflects the two original
tests. The localized object-coverage witnesses are transported with their
original Hom-unit maps. -/
theorem isEnrichedWeakEquivalence_objectULift_iff (F : EnrichedFunctor V A B) :
    IsEnrichedWeakEquivalence L W
      (show EnrichedFunctor V (ULift.{w} A) (ULift.{w'} B) from objectULiftFunctor F) ↔
      IsEnrichedWeakEquivalence L W F := by
  constructor
  · rintro ⟨hHom, hObj⟩
    refine ⟨fun x y ↦ hHom ⟨x⟩ ⟨y⟩, ⟨?_⟩⟩
    intro y
    let y' := (localizedObjectULift.{v,v',u,u',o',w'} L B).obj y
    obtain ⟨x, ⟨e⟩⟩ := hObj.mem_essImage y'
    exact ⟨ForgetEnrichment.of V' (show TransportEnrichment L A from
      (ForgetEnrichment.to V' (C := TransportEnrichment L (ULift.{w} A)) x).down),
      ⟨(localizedObjectDown.{v,v',u,u',o',w'} L B).mapIso e⟩⟩
  · rintro ⟨hHom, hObj⟩
    refine ⟨fun x y ↦ hHom x.down y.down, ⟨?_⟩⟩
    intro y
    let y' := (localizedObjectDown.{v,v',u,u',o',w'} L B).obj y
    obtain ⟨x, ⟨e⟩⟩ := hObj.mem_essImage y'
    exact ⟨(localizedObjectULift.{v,v',u,u',o,w} L A).obj x,
      ⟨(localizedObjectULift.{v,v',u,u',o',w'} L B).mapIso e⟩⟩

end Localization

section ModelCategory

variable [ModelCategory V] [(weakEquivalences V).IsMonoidal]

/-- The large-object test is exactly the original bundled weak-equivalence
predicate on its common-universe presentation. -/
theorem enrichedWeakEquivalences_objectULift_iff (F : EnrichedFunctor V A B) :
    letI := enrichedCategory.{max o o', v, u} V
    enrichedWeakEquivalences V
      (show EnrichedCat.of V (ULift.{o'} A) ⟶ EnrichedCat.of V (ULift.{o} B) from
        objectULiftFunctor F) ↔
      IsEnrichedWeakEquivalence (homotopyBase V) (weakEquivalences V) F := by
  let := enrichedCategory.{max o o', v, u} V
  rw [← isEnrichedWeakEquivalence_objectULift_iff.{v, _, u, _, o, o', o', o}
    (homotopyBase V) (weakEquivalences V) F]
  constructor
  · rintro ⟨hHom, hObj⟩
    exact ⟨fun x y ↦ (weakEquivalence_iff _).1 (hHom x y), hObj⟩
  · rintro ⟨hHom, hObj⟩
    exact ⟨fun x y ↦ (weakEquivalence_iff _).2 (hHom x y), hObj⟩

end ModelCategory

end HigherToposTheory.EnrichedModel
