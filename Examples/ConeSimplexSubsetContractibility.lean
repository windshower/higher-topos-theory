module

import HigherToposTheory.Chapter5.ConeSimplexSubsetContractibility

/-!
The required member of an upper-closed family moves along the original edge
of the right cone on a point.
-/

open CategoryTheory MonoidalCategory Opposite SSet HigherToposTheory
open HigherToposTheory.FiniteSimplexSubsets
open LeanFormalizations.Quasicategories
open scoped Classical Simplicial

namespace HigherToposTheory.Examples.ConeSimplexSubsetContractibility

noncomputable section

private abbrev interval : SSet.{0} := Δ[1]
private abbrev cone : SSet.{0} := simplicialRightCone (Δ[0] : SSet.{0})
private abbrev coneIso : cone ≅ interval := simplicialJoinStdIso 0 0
private abbrev movingMember : interval ⟶ cone := coneIso.inv

private def family : (finiteSimplexSubsets cone ⊗ interval).Subcomplex where
  obj d := {pair | movingMember.app d pair.2 ∈ pair.1.val}
  map a := by
    intro x hx
    change movingMember.app _ (interval.map a x.2) ∈ x.1.val.image (cone.map a)
    exact Finset.mem_image.2
      ⟨movingMember.app _ x.2, hx, (NatTrans.naturality_apply movingMember a x.2).symm⟩

private theorem family_upperClosed : IsUpperClosed family :=
  fun _ _ _ _ enlargement member ↦ enlargement member

private def singletonLift (d : SimplexCategoryᵒᵖ) (z : interval.obj d) : family.toSSet.obj d :=
  ⟨(⟨{movingMember.app d z}, Finset.singleton_nonempty _⟩, z), Finset.mem_singleton_self _⟩

private theorem family_surjective (d : SimplexCategoryᵒᵖ) :
    Function.Surjective ((projection family).app d) :=
  fun z ↦ ⟨singletonLift d z, rfl⟩

private def movingEdge : interval ⟶ family.toSSet :=
  SSet.yonedaEquiv.symm (singletonLift (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 interval)))

example : movingEdge ≫ projection family = 𝟙 interval := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  dsimp only [movingEdge]
  rw [Equiv.apply_symm_apply]
  rfl

private abbrev sourceVertex : interval _⦋0⦌ :=
  SSet.stdSimplex.obj₀Equiv.symm 0

private abbrev targetVertex : interval _⦋0⦌ :=
  SSet.stdSimplex.obj₀Equiv.symm 1

private def sourceFamily : (finiteSimplexSubsets cone) _⦋0⦌ :=
  (singletonLift (op ⦋0⦌) sourceVertex).val.1

example :
    (sourceFamily, sourceVertex) ∈ family.obj (op ⦋0⦌) ∧
      (sourceFamily, targetVertex) ∉ family.obj (op ⦋0⦌) := by
  refine ⟨Finset.mem_singleton_self _, ?_⟩
  intro h
  have hh := Finset.mem_singleton.1 h
  have back (z : interval _⦋0⦌) : coneIso.hom.app (op ⦋0⦌) (movingMember.app _ z) = z :=
    congrArg (fun k : interval ⟶ interval ↦ k.app (op ⦋0⦌) z) coneIso.inv_hom_id
  have he := congrArg (fun z : cone _⦋0⦌ ↦ coneIso.hom.app (op ⦋0⦌) z) hh
  rw [back, back] at he
  exact (by decide : (1 : Fin 2) ≠ 0) (SSet.stdSimplex.obj₀Equiv.symm.injective he)

example : IsWeaklyContractible family.toSSet :=
  isWeaklyContractible_rightCone family family_upperClosed family_surjective

end

end HigherToposTheory.Examples.ConeSimplexSubsetContractibility
