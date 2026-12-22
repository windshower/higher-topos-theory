module

import HigherToposTheory.Chapter7.ClosedBaseChange

/-!
The module on base change along closed embeddings alone gives its public names and those of the
restriction of `K`-sheaves. The image of compact subsets unfolds, and the inverse image is a functor
with a right adjoint without further imports.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.KSheafLocality SSet Topology
open HigherToposTheory.FunctorFilteredColimits

universe u v

example : List Lean.Name :=
  [``isLeftAdjointable_of_fullyFaithful, ``isLeftAdjointableSquare_of_areHomotopic,
    ``isColimitDiagram_posetCocone_iff_of_middle, ``isColimitDiagram_posetCocone_imageCompacts,
    ``IsKSheaf.comp_imageCompactsNerve, ``kSheafRestriction_ι_assoc, ``kSheafRestrictionUnit_isUnit,
    ``kSheafDirectImage_kSheafRestriction_baseChange, ``isLeftAdjointableSquare_kSheafDirectImage,
    ``areHomotopic_sheafDirectImage_sheafInverseImage_baseChange,
    ``isLeftAdjointableSquare_sheafDirectImage_restrictPreimage,
    ``areHomotopic_sheafDirectImage_stalk]

variable {Z Y : Type u} [TopologicalSpace Z] [TopologicalSpace Y] [T2Space Z] [T2Space Y]
  [LocallyCompactSpace Z] {i : C(Z, Y)} {C : SSet.{u}} [C.Quasicategory]

-- The value of a restriction of `K`-sheaves, for an arbitrary quasicategory.
example (hi : Function.Injective i) (K : CompactSubsets Z) :
    kSheafRestriction hi C ≫ kSheafEvaluation C K =
      kSheafEvaluation C ⟨i '' K.1, K.2.image i.continuous⟩ :=
  kSheafRestriction_kSheafEvaluation hi C K

-- The inverse image along a closed embedding has a right adjoint.
example [LocallyCompactSpace Y] [Small.{v} Z] [Small.{v} Y] (hi : IsClosedEmbedding i)
    (hC : HasLeftExactFilteredColimits.{u, v} C) (hLim : AdmitsSmallLimits.{u, v} C) :
    ∃ g : (sheavesOfSpace Z C : SSet.{u}) ⟶ (sheavesOfSpace Y C : SSet.{u}),
      IsQuasicategoryLeftAdjoint (sheafInverseImage hC hLim hi.injective) g :=
  ⟨_, sheafInverseImage_isLeftAdjoint hC hLim hi⟩
