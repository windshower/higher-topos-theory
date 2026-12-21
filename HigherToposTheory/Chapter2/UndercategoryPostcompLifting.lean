module

public import HigherToposTheory.Chapter2.InfinityColimits
public import Mathlib.CategoryTheory.LiftingProperties.Basic

/-!
# Lifting against postcomposition on undercategories

A map `A ⟶ X_{f/}` is a map `K ⋆ A ⟶ X` that restricts to `f` on `K` (HTT Remark 1.2.9.5).
Postcomposition `X_{f/} ⟶ Y_{pf/}` with `p : X ⟶ Y` acts by postcomposing these extensions with
`p`. Hence a lifting problem for `j : A ⟶ B` against the undercategory map is a lifting problem
for `K ⋆ j` against `p` whose top map restricts to `f`, and a filler of the latter gives one of
the former. HTT Lemma 5.4.5.3 uses this with `j` a monomorphism and a categorical equivalence.
-/

public section

open CategoryTheory
open scoped CategoryTheory.Prod

universe u

namespace HigherToposTheory

/-- If `K ⋆ j` lifts against `p`, then `j` lifts against postcomposition `X_{f/} ⟶ Y_{pf/}`. A
square for `j` corresponds to a square for `K ⋆ j` whose top map restricts to `f` on `K`. A
diagonal filler of the latter restricts to `f` again, so it defines the required filler. -/
theorem hasLiftingProperty_simplicialUndercategoryPostcomp {A B K X Y : SSet.{u}} (j : A ⟶ B)
    (f : K ⟶ X) (p : X ⟶ Y) (h : HasLiftingProperty (simplicialJoinBifunctor.map (𝟙 K ×ₘ j)) p) :
    HasLiftingProperty j (simplicialUndercategoryPostcomp f p) := by
  refine ⟨fun {a b} sq ↦ ?_⟩
  let i := simplicialJoinBifunctor.map (𝟙 K ×ₘ j)
  let a' := simplicialUndercategoryHomEquiv f A a
  let b' := simplicialUndercategoryHomEquiv (f ≫ p) B b
  have w : a'.val ≫ p = i ≫ b'.val := by
    have hw := congrArg (fun g ↦ (simplicialUndercategoryHomEquiv (f ≫ p) A g).val) sq.w
    rw [simplicialUndercategoryHomEquiv_postcomp, simplicialUndercategoryHomEquiv_naturality] at hw
    exact hw
  obtain ⟨l⟩ := (h.sq_hasLift ⟨w⟩).exists_lift
  have hl : simplicialJoinInl K B ≫ l.l = f := by
    have hi : simplicialJoinInl K A ≫ i = simplicialJoinInl K B := by
      simpa only [Category.id_comp] using simplicialJoinInl_naturality (𝟙 K) j
    calc
      simplicialJoinInl K B ≫ l.l = (simplicialJoinInl K A ≫ i) ≫ l.l := by rw [hi]
      _ = f := by rw [Category.assoc, l.fac_left]; exact a'.property
  let m := (simplicialUndercategoryHomEquiv f B).symm ⟨l.l, hl⟩
  have hm : (simplicialUndercategoryHomEquiv f B m).val = l.l := by
    simp only [m, Equiv.apply_symm_apply]
  refine CommSq.HasLift.mk' ⟨m, ?_, ?_⟩
  · apply (simplicialUndercategoryHomEquiv f A).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality, hm]
    exact l.fac_left
  · apply (simplicialUndercategoryHomEquiv (f ≫ p) B).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_postcomp, hm]
    exact l.fac_right

end HigherToposTheory
