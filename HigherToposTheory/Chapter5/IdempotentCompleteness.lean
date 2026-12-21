module

public import HigherToposTheory.Chapter4.EffectiveIdempotentRestriction
public import HigherToposTheory.Chapter4.EffectiveIdempotents
public import HigherToposTheory.Chapter5.KappaContinuity
import Mathlib.Tactic.TFAE

/-!
# Idempotent completeness

[HTT Corollary 4.4.5.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=326)
characterizes idempotent completeness by limits or colimits of every diagram
indexed by `Idem`. The existence clauses retain the original `Idem` diagram
as the strict restriction of the supplied cone. Since `Idem` is `κ`-filtered
for every regular `κ`, the criterion also gives Remark 5.3.1.10 in the
common simplicial universe of `HasKappaFilteredColimits`.
-/

public section

open CategoryTheory SSet
open scoped Simplicial
open LeanFormalizations.Quasicategories (Idem)

universe u v

namespace HigherToposTheory

/-- **HTT Corollary 4.4.5.15.** Coherent idempotent completeness is
equivalent to existence of colimits and to existence of limits of every
original `Idem` diagram. -/
theorem isIdempotentComplete_tfae {C : SSet.{u}} [C.Quasicategory] :
    List.TFAE [
      IsIdempotentComplete C,
      ∀ F : Idempotent C, ∃ c : simplicialRightCone Idem.{u} ⟶ C,
        simplicialRightConeDiagram.app _ ≫ c = F ∧ IsColimitDiagram c,
      ∀ F : Idempotent C, ∃ c : simplicialJoin (Δ[0] : SSet.{u}) Idem.{u} ⟶ C,
        simplicialJoinInr _ _ ≫ c = F ∧ IsLimitDiagram c] := by
  tfae_have 1 ↔ 2 := forall_congr' fun F : Idempotent C ↦ idempotent_extends_iff_hasColimit F
  tfae_have 1 ↔ 3 := forall_congr' fun F : Idempotent C ↦ idempotent_extends_iff_hasLimit F
  tfae_finish

/-- Small `κ`-filtered colimits provide strict splittings for all coherent
idempotents, using the same `Idem` diagram as the colimit input. -/
theorem HasKappaFilteredColimits.isIdempotentComplete {C : SSet.{u}} {κ : Cardinal.{v}}
    (hC : HasKappaFilteredColimits C κ) : IsIdempotentComplete C := by
  let : C.Quasicategory := hC.quasicategory
  exact ((isIdempotentComplete_tfae (C := C)).out 2 1).1
    (fun F ↦ hC.exists_colimit (isKappaFiltered_idem hC.isRegular) F)

end HigherToposTheory
