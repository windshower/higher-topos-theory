import HigherToposTheory.Chapter1.TopologicalHomotopyCategoryAdjunction

open CategoryTheory HigherToposTheory

namespace TopologicalHomotopyCategoryAdjunctionExamples
noncomputable section

-- The real line is a locally path-connected CG space that is not discrete.
private abbrev realLine : locallyPathConnectedCG.{0}.FullSubcategory :=
  ⟨⟨CompactlyGenerated.of ℝ, isWeakHausdorff_of_t2 ℝ⟩,
    show LocallyPathConnectedSpace ℝ from inferInstance⟩

-- Through the adjunction, a continuous map from the line to a discrete space is the
-- transpose of a function on the single path component of the line, so it is constant.
example (A : Type) (f : realLine ⟶ locallyPathConnectedDiscreteFunctor.obj A) (x y : ℝ) :
    ConcreteCategory.hom f.hom.hom x = ConcreteCategory.hom f.hom.hom y := by
  let e := locallyPathConnectedComponentsAdjunction.homEquiv realLine A
  rw [← e.apply_symm_apply f, locallyPathConnectedComponentsAdjunction_homEquiv_apply,
    locallyPathConnectedComponentsAdjunction_homEquiv_apply]
  exact congrArg (e.symm f) (ZerothHomotopy.sound (PathConnectedSpace.somePath x y))

end
end TopologicalHomotopyCategoryAdjunctionExamples
