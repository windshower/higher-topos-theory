module

public import HigherToposTheory.Chapter7.WielandLoopNonEquivalence
import all HigherToposTheory.Chapter7.WielandLoopNonEquivalence
public import HigherToposTheory.Chapter7.PresheafToposProducts
import HigherToposTheory.Chapter6.LocalicSheafEquivalence

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal)
open HigherToposTheory HigherToposTheory.WielandProfiniteSite HigherToposTheory.PresheafToposProducts
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace WielandDimensionTest

@[expose] public section

variable (p : ℕ) [Fact p.Prime]

abbrev orbitZero : (nerve (WielandObj p)) _⦋0⦌ := nerveEquiv.symm (⟨0⟩ : WielandObj p)

/-- Every orbit maps uniquely to the singleton quotient. -/
theorem isFinal_orbitZero : IsFinal (nerve (WielandObj p)) (orbitZero p) := by
  apply (isFinal_nerve_iff_nonempty_isTerminal _).2
  refine ⟨IsTerminal.ofUniqueHom (fun a ↦ proj (p := p) (Nat.zero_le a.level)) ?_⟩
  intro a f
  apply hom_ext_zero
  have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
  exact Subsingleton.elim _ _

/-- Direct image to spaces given by evaluating the underlying presheaf at level zero. -/
noncomputable abbrev zeroSections : (wielandInfinitySheaves p : SSet.{1}) ⟶ spaces.{0} :=
  (wielandInfinitySheaves p).ι ≫ evalAtFinal (nerve (WielandObj p)) (orbitZero p) spaces

theorem geometric_zeroSections : IsGeometricPushforward (zeroSections p) :=
  (isGeometricPushforward_sheavesOnSite_ι (wielandInfinityTopology p)).comp
    (isGeometricPushforward_evalAtFinal _ (isFinal_orbitZero p) isInfinityTopos_spaces.{0}.admitsFiniteColimits_op)

/-- The level-zero global-sections component is the original comparison of #2204. -/
theorem zeroSections_iso_iff (K : CompactlyGeneratedWeakHausdorff.{0})
    {F G : (wielandInfinitySheaves p : SSet.{1}) _⦋0⦌} (f : Edge F G)
    (hf : f.edge.val = (circleLoopConstantEdge p (cgForgetToTop.obj K)).edge) :
    IsIso (homMk (f.map (zeroSections p))) ↔ IsHomotopyTruncated 0 (TopCat.toSSet.obj (cgForgetToTop.obj K)) := by
  let a := circleLoopConstantEdge p (cgForgetToTop.obj K)
  let ev := evalAtFinal (nerve (WielandObj p)) (orbitZero p) spaces.{0}
  have he : (f.map (zeroSections p)).edge = (a.map ev).edge :=
    congrArg (fun z ↦ ev.app (op ⦋1⦌) z) hf
  exact (show IsIso (homMk (f.map (zeroSections p))) ↔ IsIso (homMk (a.map ev)) from
    ⟨isIso_homMk_of_edge_eq _ _ he, isIso_homMk_of_edge_eq _ _ he.symm⟩).trans
      (isIso_constant_component_iff p K (opLiftVertex (orbitZero p)))

end
end WielandDimensionTest
