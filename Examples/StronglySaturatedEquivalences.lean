import HigherToposTheory.Chapter2.NCategories
import HigherToposTheory.Chapter5.FactorizationLocalization
import HigherToposTheory.Chapter5.StronglySaturatedEquivalences
import HigherToposTheory.Chapter6.ZeroTopoiLocales

/-!
# Equivalences in strongly saturated classes

* In the nerve of `Bool` the equivalences form the smallest strongly saturated class, and that
  class omits the arrow `false → true`.
* In the category with two isomorphic objects, the arrow between them is not an identity. Every
  strongly saturated class contains it, and therefore contains every arrow.
* In a discrete category with two objects, the empty class is strongly saturated.
-/

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory.LocalEquivalences LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.StronglySaturatedEquivalences

noncomputable section

private abbrev I := (Δ[1] : SSet.{0})

private def step : (false : Bool) ⟶ true := homOfLE (by decide)

private theorem step_not_equivalence : ¬ IsEquivalenceEdge (nerveEdge step) := by
  intro h
  have hl := hasLiftingProperty_of_isOrthogonal_nerve
    (isOrthogonal_of_isEquivalenceEdge_left (g := nerveEdge step) h)
  have sq : CommSq (𝟙 false) step step (𝟙 true) := ⟨Subsingleton.elim _ _⟩
  obtain ⟨⟨l⟩⟩ := hl.sq_hasLift sq
  exact absurd (leOfHom l.l) (by decide)

/-- The smallest strongly saturated class on `nerve Bool` omits the nonidentity arrow. -/
example : IsLeast {S | IsStronglySaturated.{0, 0} (C := nerve Bool) S} {f | IsEquivalenceEdge f} ∧
    ¬ IsEquivalenceEdge (nerveEdge step) :=
  ⟨isLeast_isStronglySaturated_equivalences fun d ↦
    hasSmallColimits_nerve_iff.2 (fun s ↦ ⟨sSup s, isLUB_sSup s⟩) _ d, step_not_equivalence⟩

/-! ### Two isomorphic objects -/

section Isomorphic

private abbrev J := Codiscrete Bool

private theorem nonempty_invStruct {x y : (nerve J) _⦋0⦌} (e : (nerve J).Edge x y) :
    Nonempty e.InvStruct := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  let g := (Codiscrete.iso y x).hom
  refine ⟨⟨nerve.edgeMk g, ?_, ?_⟩⟩
  · rw [← nerve.edgeMk_id]
    exact ((nerve.nonempty_compStruct_iff f g (𝟙 x)).2 (Subsingleton.elim _ _)).some
  · rw [← nerve.edgeMk_id]
    exact ((nerve.nonempty_compStruct_iff g f (𝟙 y)).2 (Subsingleton.elim _ _)).some

private theorem isEquivalenceEdge_codiscrete (f : I ⟶ nerve J) : IsEquivalenceEdge f :=
  (isIso_homMk_iff_nonempty_invStruct _).2 (nonempty_invStruct _)

/-- The arrow `false → true` between distinct objects belongs to every strongly saturated
class, and so does every other arrow. -/
example (S : Set (I ⟶ nerve J)) (hS : IsStronglySaturated.{0, 0} S) :
    nerveEdge (Codiscrete.iso (⟨false⟩ : J) ⟨true⟩).hom ∈ S ∧ S = Set.univ := by
  have hC : HasInitialObject (nerve J) :=
    ⟨nerveEquiv.symm ⟨false⟩, (isInitial_nerve_iff_nonempty_isInitial _).2
      ⟨IsInitial.ofUniqueHom (fun _ ↦ (Codiscrete.iso _ _).hom) (fun _ _ ↦ Subsingleton.elim _ _)⟩⟩
  have h (f : I ⟶ nerve J) : f ∈ S :=
    hS.mem_of_isEquivalenceEdge hC (isEquivalenceEdge_codiscrete f)
  exact ⟨h _, Set.eq_univ_of_forall h⟩

end Isomorphic

/-! ### The empty class in a discrete category -/

section Discrete

private abbrev D : SSet.{0} := nerve (Discrete Bool)

private theorem not_hasInitialObject_arrows (x : ((ihom I).obj D) _⦋0⦌) :
    ¬ LeanFormalizations.Quasicategories.IsInitial ((ihom I).obj D) x := by
  intro h
  let v (y : ((ihom I).obj D) _⦋0⦌) : Bool :=
    (((arrowEndpoint D 0).app (op ⦋0⦌) y).obj 0).as
  let c : D _⦋0⦌ := nerveEquiv.symm ⟨!v x⟩
  let w : ((ihom I).obj D) _⦋0⦌ := arrowVertex (SSet.const c)
  have hw : v w = !v x := by
    have hp : (arrowEndpoint D 0).app (op ⦋0⦌) w = c := by
      dsimp only [w]
      rw [arrowVertex, ← SSet.yonedaEquiv_comp, curry_arrowEndpoint, SSet.comp_const,
        SSet.comp_const, SSet.yonedaEquiv_const]
    dsimp only [v]
    rw [hp]
    rfl
  obtain ⟨e, hs, ht⟩ := h.exists_hom w
  let e' : D _⦋1⦌ := (arrowEndpoint D 0).app (op ⦋1⦌) e
  have hs' : (e'.obj 0).as = v x := by
    rw [← hs]
    dsimp only [v]
    rw [SSet.δ_naturality_apply]
    rfl
  have ht' : (e'.obj 1).as = v w := by
    rw [← ht]
    dsimp only [v]
    rw [SSet.δ_naturality_apply]
    rfl
  have := Discrete.eq_of_hom (e'.map' 0 1)
  have hne : v x = !v x := hs'.symm.trans (this.trans (ht'.trans hw))
  exact Bool.not_ne_self _ hne.symm

/-- The empty class satisfies all conditions of strong saturation in a category with two
objects and only identity arrows, and it misses the equivalences. So the initial object in
Remark 5.5.4.6 cannot be dropped. -/
example : IsStronglySaturated.{0, 0} (∅ : Set (I ⟶ D)) ∧
    ∃ f : I ⟶ D, IsEquivalenceEdge f ∧ f ∉ (∅ : Set (I ⟶ D)) := by
  refine ⟨⟨fun _ h ↦ h, fun {K q} _ hq hBase ↦ ?_,
      fun _ ↦ ⟨fun h ↦ h.elim, fun h ↦ h.elim, fun h ↦ h.elim⟩⟩,
    _, isEquivalenceEdge_const (nerveEquiv.symm ⟨true⟩), Set.notMem_empty _⟩
  have hK : IsEmpty (K _⦋0⦌) := ⟨fun x ↦ hBase x⟩
  obtain ⟨hInit⟩ := nonempty_isInitial_iff_isEmpty.2 hK
  exact not_hasInitialObject_arrows _ ((isColimitDiagram_iff_isInitial_of_isInitial hInit q).1 hq)

end Discrete

end

end HigherToposTheory.Examples.StronglySaturatedEquivalences
