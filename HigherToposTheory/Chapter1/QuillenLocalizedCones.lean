module

public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
public import Mathlib.CategoryTheory.Limits.Preserves.Basic

/-!
# Original localized cones under Quillen equivalences

A right Quillen functor and its right derived functor are compared at each
original fibrant object. For diagrams and apexes of fibrant objects, these
comparisons identify the original localized cones and cocones with their
derived images. Thus a Quillen equivalence preserves and reflects their
universal properties. The product cone in HTT Remark A.3.6.4 is one use.
-/

@[expose] public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty

namespace HigherToposTheory.IsQuillenAdjunction

universe u₁ u₂ v₁ v₂ uⱼ vⱼ

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [ModelCategory C] [ModelCategory D] {F : C ⥤ D} {G : D ⥤ C}
  {adj : F ⊣ G} (h : IsQuillenAdjunction adj)
variable {J : Type uⱼ} [Category.{vⱼ} J] {K : J ⥤ D}

set_option quotPrecheck false

local notation "Q[" M "]" => (weakEquivalences M).Q

/-- The actual derived comparison is an isomorphism on a diagram of fibrant objects. -/
noncomputable def rightDiagramIso (hK : ∀ j, IsFibrant (K.obj j)) :
    K ⋙ (G ⋙ Q[C]) ≅ K ⋙ (Q[D] ⋙ h.rightDerived) := by
  let comp (j : J) : (K ⋙ (G ⋙ Q[C])).obj j ≅ (K ⋙ (Q[D] ⋙ h.rightDerived)).obj j := by
    let : IsFibrant (K.obj j) := hK j
    exact asIso (h.rightComparison.app (K.obj j))
  exact NatIso.ofComponents comp (fun f ↦ h.rightComparison.naturality (K.map f))

@[simp]
theorem rightDiagramIso_hom_app (hK : ∀ j, IsFibrant (K.obj j)) (j : J) :
    (h.rightDiagramIso hK).hom.app j = h.rightComparison.app (K.obj j) := rfl

/-- Naturality compares the literal original localized cone legs, with the right-derived
comparison at the original apex and every original diagram object. -/
@[reassoc]
theorem rightCone_leg (c : Cone K) (j : J) :
    (Q[C]).map (G.map (c.π.app j)) ≫ h.rightComparison.app (K.obj j) =
      h.rightComparison.app c.pt ≫ h.rightDerived.map ((Q[D]).map (c.π.app j)) :=
  h.rightComparison.naturality (c.π.app j)

/-- The dual leg comparison for the literal original localized cocone. -/
@[reassoc]
theorem rightCocone_leg (c : Cocone K) (j : J) :
    (Q[C]).map (G.map (c.ι.app j)) ≫ h.rightComparison.app c.pt =
      h.rightComparison.app (K.obj j) ≫ h.rightDerived.map ((Q[D]).map (c.ι.app j)) :=
  h.rightComparison.naturality (c.ι.app j)

/-- The comparison on the actual images of a cone, after changing its diagram by the
right-derived comparison. -/
noncomputable def rightConeIso (hK : ∀ j, IsFibrant (K.obj j)) (c : Cone K) [IsFibrant c.pt] :
    (Cone.postcompose (h.rightDiagramIso hK).hom).obj ((G ⋙ Q[C]).mapCone c) ≅
      (Q[D] ⋙ h.rightDerived).mapCone c :=
  Cone.ext (asIso (h.rightComparison.app c.pt)) (h.rightCone_leg c)

@[simp]
theorem rightConeIso_hom_hom (hK : ∀ j, IsFibrant (K.obj j)) (c : Cone K) [IsFibrant c.pt] :
    (h.rightConeIso hK c).hom.hom = h.rightComparison.app c.pt := rfl

/-- The comparison on the actual images of a cocone, using the same right-derived
comparison of diagrams. -/
noncomputable def rightCoconeIso (hK : ∀ j, IsFibrant (K.obj j)) (c : Cocone K) [IsFibrant c.pt] :
    (G ⋙ Q[C]).mapCocone c ≅
      (Cocone.precompose (h.rightDiagramIso hK).hom).obj ((Q[D] ⋙ h.rightDerived).mapCocone c) :=
  Cocone.ext (asIso (h.rightComparison.app c.pt)) (h.rightCocone_leg c)

@[simp]
theorem rightCoconeIso_hom_hom (hK : ∀ j, IsFibrant (K.obj j)) (c : Cocone K) [IsFibrant c.pt] :
    (h.rightCoconeIso hK c).hom.hom = h.rightComparison.app c.pt := rfl

/-- Under a Quillen equivalence, the actual right functor preserves and reflects the limiting
property of the original localized cone on fibrant objects. -/
noncomputable def rightLocalizedIsLimitEquiv (hQ : h.WeakEquivalenceCriterion)
    (hK : ∀ j, IsFibrant (K.obj j)) (c : Cone K) [IsFibrant c.pt] :
    IsLimit ((Q[D]).mapCone c) ≃ IsLimit ((G ⋙ Q[C]).mapCone c) := by
  let : h.rightDerived.IsEquivalence := h.right_isEquivalence_iff_criterion.2 hQ
  let compare := IsLimit.equivOfNatIsoOfIso (h.rightDiagramIso hK) _ _ (h.rightConeIso hK c)
  refine {
    toFun := fun p ↦ compare.symm (isLimitOfPreserves h.rightDerived p)
    invFun := fun p ↦ isLimitOfReflects h.rightDerived (compare p)
    left_inv := fun _ ↦ Subsingleton.elim _ _
    right_inv := fun _ ↦ Subsingleton.elim _ _ }

/-- Under a Quillen equivalence, the actual right functor preserves and reflects the colimiting
property of the original localized cocone on fibrant objects. -/
noncomputable def rightLocalizedIsColimitEquiv (hQ : h.WeakEquivalenceCriterion)
    (hK : ∀ j, IsFibrant (K.obj j)) (c : Cocone K) [IsFibrant c.pt] :
    IsColimit ((Q[D]).mapCocone c) ≃ IsColimit ((G ⋙ Q[C]).mapCocone c) := by
  let : h.rightDerived.IsEquivalence := h.right_isEquivalence_iff_criterion.2 hQ
  let compare := (IsColimit.precomposeHomEquiv (h.rightDiagramIso hK) _).symm.trans
    (IsColimit.equivIsoColimit (h.rightCoconeIso hK c).symm)
  refine {
    toFun := fun p ↦ compare (isColimitOfPreserves h.rightDerived p)
    invFun := fun p ↦ isColimitOfReflects h.rightDerived (compare.symm p)
    left_inv := fun _ ↦ Subsingleton.elim _ _
    right_inv := fun _ ↦ Subsingleton.elim _ _ }

end HigherToposTheory.IsQuillenAdjunction
