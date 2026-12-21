module

import HigherToposTheory.Chapter7.DegreewiseSheafCounterexamples

/-!
# Two ways to regard a presheaf of sets as a simplicial presheaf

For the presheaves of sets behind HTT Warning 7.1.3.1, the constant simplicial presheaf and the
presheaf of tuples give opposite answers to the homotopical sheaf condition.
-/

open CategoryTheory HigherToposTheory Opposite TopologicalSpace

-- Separating functions are a homotopy sheaf when regarded as constant simplicial sets. The
-- presheaf of tuples with the same vertices is not a homotopy sheaf.
example : IsSimplicialPresheafSheaf openSieveCovers
      (constantSimplicialPresheaf separatingFunctions) ∧
    ¬ IsSimplicialPresheafSheaf openSieveCovers (tuplePresheaf separatingFunctions) :=
  ⟨(isSimplicialPresheafSheaf_constant_iff_isSheaf _).2 isSheaf_separatingFunctions,
    not_isSimplicialPresheafSheaf_separatingFunctions⟩

-- For constant functions the answers are exchanged.
example : ¬ IsSimplicialPresheafSheaf openSieveCovers
      (constantSimplicialPresheaf constantFunctions) ∧
    IsSimplicialPresheafSheaf openSieveCovers (tuplePresheaf constantFunctions) :=
  ⟨fun h ↦ not_isSheaf_constantFunctions
      ((isSimplicialPresheafSheaf_constant_iff_isSheaf _).1 h),
    isSimplicialPresheafSheaf_constantFunctions⟩

-- The empty cover forces a homotopy sheaf of sets to have one element over the empty open. The
-- constant presheaf with two elements fails this, even over a point.
example : ¬ IsSimplicialPresheafSheaf (openSieveCovers (X := TopCat.of PUnit))
    (constantSimplicialPresheaf ((Functor.const _).obj Bool)) := by
  intro h
  rw [isSimplicialPresheafSheaf_constant_iff_isSheafFor] at h
  have hs := h ⊥ ∅ (fun _ _ _ hV ↦ hV) (fun _ hV ↦ hV.elim) (fun _ hx ↦ hx.elim)
  obtain ⟨t, _, ht⟩ := hs (fun _ _ hV ↦ hV.elim) fun _ _ _ _ _ _ _ hV ↦ hV.elim
  exact Bool.noConfusion ((ht true fun _ _ hV ↦ hV.elim).trans
    (ht false fun _ _ hV ↦ hV.elim).symm)
