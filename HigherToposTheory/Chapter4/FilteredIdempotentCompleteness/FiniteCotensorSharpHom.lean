module

public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FiniteCotensorCoreComponents
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FiniteCotensorCoreComponents
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.AmbientConeComparison
import HigherToposTheory.Chapter3.CatInfinity
import all HigherToposTheory.Chapter4.PointedMappingFiberComparison
import LeanFormalizations.Quasicategories.FilteredUniverse
import LeanFormalizations.Quasicategories.QuasicategoryReplacement
import LeanFormalizations.Quasicategories.InnerAnodyneRestriction
import HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter4.QuillenTheoremA
import LeanFormalizations.Quasicategories.InternalHomPushout

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- At the Book universe lift, the enriched Hom for maps in the opposite
direction is the core of the lifted function space. -/
def ambientSharpHomCoreIso (a b : ambientOppositeQuasicategories.{u}) :
    (a ⟶[SSet.{u+1}] b) ≅
      (SSet.uliftFunctor.{u+1,u}).obj (catInfinityTestCore
        (show SmallQuasicategory.{u}ᵒᵖ from b).unop.1
        (show SmallQuasicategory.{u}ᵒᵖ from a).unop.1) :=
  catInfinity.homIsoULiftEquivalenceCore (show SmallQuasicategory.{u}ᵒᵖ from b).unop
    (show SmallQuasicategory.{u}ᵒᵖ from a).unop

private theorem functionSpaceVertexEquiv_curry_fst {B C : SSet.{u}} (g : B ⟶ C) :
    functionSpaceVertexEquiv B C g = SSet.yonedaEquiv (curry (fst B Δ[0] ≫ g)) := by
  simp only [functionSpaceVertexEquiv, Equiv.trans_apply, curryHomEquiv'_apply,
    Iso.homCongr_apply, Iso.refl_hom, Category.comp_id, curry',
    ← curry_natural_left, CartesianMonoidalCategory.rightUnitor_hom, whiskerLeft_fst_assoc]

set_option backward.isDefEq.respectTransparency false in
theorem simplicialULiftExpComparison_vertex {X Y : SSet.{u}} (f : X ⟶ Y) :
    (simplicialULiftExpComparison.{u,u+1} X Y).app (op ⦋0⦌)
      (ULift.up (functionSpaceVertexEquiv X Y f)) =
    functionSpaceVertexEquiv _ _ ((SSet.uliftFunctor.{u+1,u}).map f) := by
  let L := SSet.uliftFunctor.{u+1,u}
  let a : (Δ[0] : SSet.{u}) ⟶ (ihom X).obj Y := curry (fst X Δ[0] ≫ f)
  let i := (uliftStdIso.{u,u+1} ⦋0⦌).inv
  have ha : SSet.yonedaEquiv (i ≫ L.map a) = ULift.up (functionSpaceVertexEquiv X Y f) := by
    rw [functionSpaceVertexEquiv_curry_fst]
    rfl
  rw [← ha, ← SSet.yonedaEquiv_comp, functionSpaceVertexEquiv_curry_fst]
  apply congrArg SSet.yonedaEquiv
  apply uncurry_injective
  rw [Category.assoc, uncurry_natural_left, uncurry_map_simplicialULiftExpComparison]
  simp only [a, uncurry_curry, Functor.map_comp, Functor.Monoidal.μ_fst_assoc,
    whiskerLeft_fst_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The comparison reads the same small map as evaluation on the actual
sharp Hom vertex. -/
theorem ambientSharpHomCoreIso_vertex {a b : ambientOppositeQuasicategories.{u}}
    (t : (a ⟶[SSet.{u+1}] b) _⦋0⦌) :
    (((ambientSharpHomCoreIso a b).hom.app (op ⦋0⦌) t).down).val =
      functionSpaceVertexEquiv _ _ (ambientOppositeHomVertexMap t) := by
  let X := (show SmallQuasicategory.{u}ᵒᵖ from b).unop
  let Y := (show SmallQuasicategory.{u}ᵒᵖ from a).unop
  let L := SSet.uliftFunctor.{u+1,u}
  let : (L.obj X.1).Quasicategory := (quasicategory_ulift_iff X.1).2 X.2
  let : (L.obj Y.1).Quasicategory := (quasicategory_ulift_iff Y.1).2 Y.2
  let E := simplicialULiftExpComparison.{u,u+1} X.1 Y.1
  let : IsIso E := isIso_simplicialULiftExpComparison _ _
  let I := ambientSharpHomCoreIso a b
  let inc := (MarkedSSet.sharpMap (ambientMarkedValue b) (ambientMarkedValue a)).ι ≫
    (MarkedSSet.ihomSubcomplex (ambientMarkedValue b) (ambientMarkedValue a)).ι
  have hI : I.hom ≫ L.map (equivalenceCore ((ihom X.1).obj Y.1)).ι ≫ E = inc := by
    exact catInfinity.homIsoULiftEquivalenceCore_hom_comp X Y
  have hV : inc.app (op ⦋0⦌) t =
      functionSpaceVertexEquiv _ _ (L.map (ambientOppositeHomVertexMap t)) := by
    have hf : L.map (ambientOppositeHomVertexMap t) =
        uncurry' ((SSet.unitHomEquiv _).symm t ≫ inc) := by
      unfold ambientOppositeHomVertexMap
      rw [fullyFaithfulSSetULift.map_preimage]
      rfl
    rw [hf]
    change _ = (SSet.unitHomEquiv _) (curry' (uncurry' _))
    rw [curry'_uncurry']
    change _ = inc.app (op ⦋0⦌) ((SSet.unitHomEquiv _) ((SSet.unitHomEquiv _).symm t))
    rw [Equiv.apply_symm_apply]
  have hE := CategoryTheory.injective_of_mono (E.app (op ⦋0⦌))
  apply ULift.up_injective
  apply hE
  have ht := ConcreteCategory.congr_hom (NatTrans.congr_app hI (op ⦋0⦌)) t
  change E.app (op ⦋0⦌) (ULift.up ((I.hom.app (op ⦋0⦌) t).down.val)) = _ at ht
  exact ht.trans (hV.trans (simplicialULiftExpComparison_vertex (ambientOppositeHomVertexMap t)).symm)

/-- A path in the actual ambient sharp Hom gives an equality of
function-space components for the two evaluated small maps. -/
theorem ambientOppositeHomVertexMap_isoClass_eq_of_edge
    {a b : ambientOppositeQuasicategories.{u}} {t s : (a ⟶[SSet.{u+1}] b) _⦋0⦌}
    (e : Edge t s) :
    functionSpaceIsoClass (ambientOppositeHomVertexMap t) =
      functionSpaceIsoClass (ambientOppositeHomVertexMap s) := by
  let X := (show SmallQuasicategory.{u}ᵒᵖ from b).unop
  let Y := (show SmallQuasicategory.{u}ᵒᵖ from a).unop
  let : Y.1.Quasicategory := Y.2
  let I := ambientSharpHomCoreIso a b
  let l := e.map I.hom
  have h₀ : (I.hom.app (op ⦋0⦌) t).down = testCoreVertex (ambientOppositeHomVertexMap t) :=
    Subtype.ext (ambientSharpHomCoreIso_vertex t)
  have h₁ : (I.hom.app (op ⦋0⦌) s).down = testCoreVertex (ambientOppositeHomVertexMap s) :=
    Subtype.ext (ambientSharpHomCoreIso_vertex s)
  let q : Edge (X := catInfinityTestCore X.1 Y.1)
      (testCoreVertex (ambientOppositeHomVertexMap t)) (testCoreVertex (ambientOppositeHomVertexMap s)) :=
    Edge.mk l.edge.down ((congrArg ULift.down l.src_eq).trans h₀)
      ((congrArg ULift.down l.tgt_eq).trans h₁)
  exact (testCoreComponent_eq_iff _ _).1 (π₀.sound q)

end

end HigherToposTheory
