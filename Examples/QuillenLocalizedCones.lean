module

import HigherToposTheory.Chapter1.QuillenLocalizedCones
import HigherToposTheory.Chapter1.TrivialModelStructure
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.Types.Products

/-! The actual right adjoint adds a unit coordinate. The two original legs remain distinct
on Boolean pairs and on Boolean sums after applying that functor. -/

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty HigherToposTheory

namespace HigherToposTheory.Examples

noncomputable section

local instance : ModelCategory (Type 0) := trivialModelStructure _

local instance (X : Type 0) : IsFibrant X :=
  (isFibrant_iff _).2 (trivialModelStructure_fibration _ (terminal.from X))

private def pairWithUnit : Type 0 ⥤ Type 0 where
  obj X := Unit × X
  map f := ↾fun x ↦ (x.1, f x.2)

private def pairWithUnitIso : pairWithUnit ≅ 𝟭 (Type 0) :=
  NatIso.ofComponents (fun X ↦ {
    hom := ↾fun x : Unit × X ↦ x.2
    inv := ↾fun x : X ↦ ((), x)
    hom_inv_id := by
      apply ConcreteCategory.hom_ext
      rintro ⟨⟨⟩, x⟩
      rfl
    inv_hom_id := rfl }) (by
    intro X Y f
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨⟩, x⟩
    rfl)

private def adj : 𝟭 (Type 0) ⊣ pairWithUnit := Adjunction.id.ofNatIsoRight pairWithUnitIso.symm

private theorem quillen : IsQuillenAdjunction adj where
  map_cofibration {_ _} _ h := h
  map_trivialCofibration {_ _} _ h := h

private theorem criterion : quillen.WeakEquivalenceCriterion := by
  intro X Y _ _ f
  rw [trivialModelStructure_weakEquivalence_iff, trivialModelStructure_weakEquivalence_iff]
  change IsIso f ↔ IsIso (((Adjunction.id.ofNatIsoRight pairWithUnitIso.symm).homEquiv X Y).symm f)
  rw [Adjunction.homEquiv_ofNatIsoRight_symm_apply]
  change IsIso f ↔ IsIso (f ≫ pairWithUnitIso.hom.app Y)
  exact (isIso_comp_right_iff _ _).symm

private abbrev W := weakEquivalences (Type 0)

private theorem localizationEquivalence : W.Q.IsEquivalence := by
  let : (𝟭 (Type 0)).IsLocalization W := Functor.IsLocalization.for_id W (by
    intro X Y f hf
    exact (trivialModelStructure_weakEquivalence_iff _ _).1 ((weakEquivalence_iff _).2 hf))
  exact Functor.isEquivalence_of_iso ((Functor.leftUnitor (Localization.uniq (𝟭 _) W.Q W).functor).symm ≪≫
    Localization.compUniqFunctor (𝟭 _) W.Q W)

private abbrev productCone := Types.binaryProductCone Bool Bool
private abbrev coproductCocone : BinaryCofan Bool Bool := Types.binaryCoproductCocone Bool Bool

example : IsLimit ((pairWithUnit ⋙ W.Q).mapCone productCone) := by
  let : W.Q.IsEquivalence := localizationEquivalence
  exact (quillen.rightLocalizedIsLimitEquiv criterion (fun _ ↦ inferInstance) productCone)
    (isLimitOfPreserves W.Q (Types.binaryProductLimit Bool Bool))

example : IsColimit ((pairWithUnit ⋙ W.Q).mapCocone coproductCocone) := by
  let : W.Q.IsEquivalence := localizationEquivalence
  exact (quillen.rightLocalizedIsColimitEquiv criterion (fun _ ↦ inferInstance) coproductCocone)
    (isColimitOfPreserves W.Q (Types.binaryCoproductColimit Bool Bool))

example : pairWithUnit.map productCone.fst ((), (false, true)) = ((), false) ∧
    pairWithUnit.map productCone.snd ((), (false, true)) = ((), true) := ⟨rfl, rfl⟩

example : pairWithUnit.map coproductCocone.inl ((), true) = ((), Sum.inl true) ∧
    pairWithUnit.map coproductCocone.inr ((), true) = ((), Sum.inr true) := ⟨rfl, rfl⟩

example : W.Q.map (pairWithUnit.map productCone.fst) ≫ quillen.rightComparison.app Bool =
    (quillen.rightConeIso (fun _ ↦ inferInstance) productCone).hom.hom ≫
      quillen.rightDerived.map (W.Q.map productCone.fst) :=
  quillen.rightCone_leg productCone ⟨WalkingPair.left⟩

example : W.Q.map (pairWithUnit.map coproductCocone.inr) ≫
    (quillen.rightCoconeIso (fun _ ↦ inferInstance) coproductCocone).hom.hom =
      quillen.rightComparison.app Bool ≫ quillen.rightDerived.map (W.Q.map coproductCocone.inr) :=
  quillen.rightCocone_leg coproductCocone ⟨WalkingPair.right⟩

end
end HigherToposTheory.Examples
