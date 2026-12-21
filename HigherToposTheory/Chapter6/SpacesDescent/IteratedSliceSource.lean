module

import all LeanFormalizations.Quasicategories.IteratedOvercategory
import LeanFormalizations.Quasicategories.OvercategoryRelativeComparison

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option hygiene false

local notation "P" => (Δ[0] : SSet.{u})

theorem iteratedSliceSource_point {K X : SSet.{u}} (p : K ⟶ X)
    (c : (leftJoinExtensions p) _⦋0⦌) :
    simplicialJoinInl P K ≫ overcategoryConeDiagram p c =
      (SSet.const c : P ⟶ leftJoinExtensions p) ≫ leftJoinExtensionsProjection p := by
  let a : (simplicialJoinUnderRight K).obj P ⟶ Under.mk p :=
    Under.homMk (overcategoryConeDiagram p c) (simplicialJoinInr_overcategoryConeDiagram p c)
  exact (simplicialJoinUnderRight_homEquiv_projection a).symm.trans
    (congrArg (· ≫ leftJoinExtensionsProjection p) (overcategoryConeDiagram_homEquiv p c))

/-- Restriction of an iterated slice to the source vertex of its defining
cone is the map of slices obtained by the actual ambient projection. -/
theorem iteratedSliceSource_projection {K X : SSet.{u}} (p : K ⟶ X)
    (c : (leftJoinExtensions p) _⦋0⦌) :
    let v : P ⟶ leftJoinExtensions p := SSet.const c
    let d := overcategoryConeDiagram p c
    let π := leftJoinExtensionsProjection p
    (iteratedOvercategoryIso p c).hom ≫ leftJoinExtensionsRestrict (simplicialJoinInl P K) d ≫
      eqToHom (congrArg leftJoinExtensions (iteratedSliceSource_point p c)) =
    leftJoinExtensionsPostcomp v π := by
  dsimp only
  let v : P ⟶ leftJoinExtensions p := SSet.const c
  let d := overcategoryConeDiagram p c
  let π := leftJoinExtensionsProjection p
  let T := leftJoinExtensions v
  let i := simplicialJoinInl P K
  have h : i ≫ d = v ≫ π := iteratedSliceSource_point p c
  let adj := simplicialJoinUnderRightAdjunction P
  let a := (adj.homEquiv T (Under.mk v)).symm (𝟙 T)
  let ν := (simplicialJoinUnderRightAdjunction K).homEquiv (simplicialJoin T P) (Under.mk p)
  let r := (ν.symm a.right).right
  let a' := restrictJoinUnderRight i d (overConeUnderEquiv T p c a)
  let a'' : (simplicialJoinUnderRight P).obj T ⟶ Under.mk (v ≫ π) :=
    Under.homMk a'.right ((Under.w a').trans h)
  have hA : a'' = a ≫ Under.homMk (V := Under.mk (v ≫ π)) π rfl := by
    apply Under.UnderMorphism.ext
    change simplicialJoinBifunctor.map (𝟙 T ×ₘ i) ≫
        ((simplicialJoinAssociator T P K).inv ≫ r) = a.right ≫ π
    rw [← simplicialJoinInl_comp_associator, Category.assoc, Iso.hom_inv_id_assoc]
    exact (simplicialJoinUnderRight_homEquiv_projection (ν.symm a.right)).symm.trans
      (congrArg (· ≫ π) (ν.apply_symm_apply a.right))
  change ((simplicialJoinUnderRightAdjunction _).homEquiv T (Under.mk d)
      (overConeUnderEquiv T p c a)) ≫ leftJoinExtensionsRestrict i d ≫
      eqToHom (congrArg leftJoinExtensions h) = _
  rw [← Category.assoc, leftJoinExtensionsRestrict_homEquiv, leftJoinExtensions_homEquiv_transport h]
  change (adj.homEquiv T (Under.mk (v ≫ π))) a'' = _
  rw [hA, ← leftJoinExtensionsPostcomp_homEquiv, Equiv.apply_symm_apply, Category.id_comp]

end
end HigherToposTheory
