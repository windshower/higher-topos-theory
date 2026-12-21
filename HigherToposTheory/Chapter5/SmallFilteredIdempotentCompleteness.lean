module

public import HigherToposTheory.Chapter5.IdempotentCompleteness
public import HigherToposTheory.Chapter5.SmallUndercategoryFilteredColimits

/-!
# Idempotent completeness from small filtered colimits

[HTT Remark 5.3.1.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=401)
applies when the indexing universe lies below the ambient universe.
The small walking idempotent lifts to the original ambient walking
idempotent, and transport along this isomorphism preserves its colimit
and the strict restriction to the given diagram.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial
open LeanFormalizations.Quasicategories (Idem WalkingIdempotent WalkingIdempotentEnd)

namespace HigherToposTheory

universe u v w

private def resizeWalkingIdempotent : WalkingIdempotent.{u} ⥤ WalkingIdempotent.{v} :=
  SingleObj.mapHom _ _ {
    toFun f := ULift.up f.down
    map_one' := rfl
    map_mul' _ _ := rfl }

/-- The lifted small nerve is the ambient walking idempotent, degree by degree.
The comparison transports both endomorphisms by retaining their underlying labels. -/
def liftedIdemIso : (SSet.uliftFunctor.{u, v}).obj Idem.{v} ≅ Idem.{max u v} :=
  NatIso.ofComponents (fun d ↦ Equiv.toIso
    { toFun := fun a ↦ a.down ⋙ resizeWalkingIdempotent.{v, max u v}
      invFun := fun b ↦ ULift.up (b ⋙ resizeWalkingIdempotent.{max u v, v})
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl })
    (by intros; rfl)

/-- On an edge, the comparison retains the original endomorphism of the walking idempotent. -/
theorem liftedIdemIso_hom_app_one (a : Idem.{v} _⦋1⦌) :
    ((liftedIdemIso.{u, v}.hom.app (op ⦋1⦌) (ULift.up a)).map' 0 1 :
      ULift.{max u v} WalkingIdempotentEnd).down =
    (a.map' 0 1 : ULift.{v} WalkingIdempotentEnd).down := by
  unfold liftedIdemIso
  rfl

/-- **HTT Remark 5.3.1.10.** Small filtered colimits suffice to split every
coherent idempotent of the ambient quasicategory. -/
theorem HasKappaFilteredColimitsIn.isIdempotentComplete
    {C : SSet.{max u v}} {κ : Cardinal.{w}} (hC : HasKappaFilteredColimitsIn.{u, v, w} C κ) :
    IsIdempotentComplete C := by
  obtain ⟨hQuasicategory, hRegular, hColimits⟩ := hC
  let : C.Quasicategory := hQuasicategory
  apply ((isIdempotentComplete_tfae (C := C)).out 2 1).1
  intro F
  let e := liftedIdemIso.{u,v}
  obtain ⟨c, hc, hColimit⟩ :=
    hColimits (I := Idem.{v}) (isKappaFiltered_idem hRegular) (e.hom ≫ F)
  refine ⟨simplicialRightConeFunctor.map e.inv ≫ c, ?_,
    ((isCofinal_of_isIso e.inv).isColimitDiagram_reindex_iff c).2 hColimit⟩
  rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Functor.id_map,
    Category.assoc, hc, e.inv_hom_id_assoc]

end HigherToposTheory
