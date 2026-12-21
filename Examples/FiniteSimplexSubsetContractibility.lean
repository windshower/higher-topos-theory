module

import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter5.FiniteSimplexSubsetContractibility

/-!
# A family of simplex subsets with a moving required member

Over each simplex of the walking arrow, the admissible finite sets are
those containing its image under the forward edge of the walking equivalence.
-/

open CategoryTheory MonoidalCategory Opposite SSet HigherToposTheory
open HigherToposTheory.FiniteSimplexSubsets (IsUpperClosed projection)
open scoped Classical Simplicial

namespace FiniteSimplexSubsetContractibilityExamples

private abbrev walk : SSet.{0} := coherentIso
private abbrev interval : SSet.{0} := Δ[1]
private abbrev forward : interval ⟶ walk := SSet.yonedaEquiv.symm coherentIso.hom.edge

private noncomputable def family : (finiteSimplexSubsets walk ⊗ interval).Subcomplex where
  obj d := {a | forward.app d a.2 ∈ a.1.val}
  map a := by
    intro x hx
    change forward.app _ (interval.map a x.2) ∈ x.1.val.image (walk.map a)
    exact Finset.mem_image.2
      ⟨forward.app _ x.2, hx,
        (congrArg (fun f : interval.obj _ ⟶ walk.obj _ ↦ f x.2)
          (forward.naturality a)).symm⟩

private theorem family_upperClosed : IsUpperClosed family :=
  fun _ _ _ _ hsub hmem ↦ hsub hmem

private theorem family_surjective (d : SimplexCategoryᵒᵖ) :
    Function.Surjective ((projection family).app d) := by
  intro z
  exact ⟨⟨(⟨{forward.app d z}, Finset.singleton_nonempty _⟩, z), Finset.mem_singleton_self _⟩, rfl⟩

private abbrev leftVertex : interval _⦋0⦌ :=
  SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2))

private abbrev rightVertex : interval _⦋0⦌ :=
  SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2))

private theorem forward_left : forward.app (op ⦋0⦌) leftVertex = coherentIso.x₀ := by
  rw [← SSet.yonedaEquiv_comp]
  simp only [forward, stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.src_eq,
    SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_const]

private theorem forward_right : forward.app (op ⦋0⦌) rightVertex = coherentIso.x₁ := by
  rw [← SSet.yonedaEquiv_comp]
  simp only [forward, stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.tgt_eq,
    SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_const]

private noncomputable def leftSingleton : (finiteSimplexSubsets walk) _⦋0⦌ :=
  ⟨{coherentIso.x₀}, Finset.singleton_nonempty _⟩

example :
    (leftSingleton, leftVertex) ∈ family.obj (op ⦋0⦌) ∧
      (leftSingleton, rightVertex) ∉ family.obj (op ⦋0⦌) := by
  change forward.app _ leftVertex ∈ ({coherentIso.x₀} : Finset (walk _⦋0⦌)) ∧
    forward.app _ rightVertex ∉ ({coherentIso.x₀} : Finset (walk _⦋0⦌))
  rw [forward_left, forward_right]
  exact ⟨Finset.mem_singleton_self _, fun h ↦ coherentIso_x₀_ne_x₁ (Finset.mem_singleton.1 h).symm⟩

private noncomputable def movingEdge : interval ⟶ family.toSSet :=
  SSet.yonedaEquiv.symm
    ⟨(⟨{coherentIso.hom.edge}, Finset.singleton_nonempty _⟩, SSet.yonedaEquiv (𝟙 interval)), by
      change forward.app _ (SSet.yonedaEquiv (𝟙 interval)) ∈ ({coherentIso.hom.edge} : Finset _)
      rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
      exact Finset.mem_singleton_self _⟩

example : movingEdge ≫ projection family = 𝟙 interval := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  dsimp only [movingEdge]
  rw [Equiv.apply_symm_apply]
  rfl

example : IsWeaklyContractible family.toSSet := by
  let : walk.KanComplex := coherentIso_kanComplex
  exact FiniteSimplexSubsets.isWeaklyContractible coherentIso_isWeaklyContractible
    family family_upperClosed family_surjective

end FiniteSimplexSubsetContractibilityExamples
