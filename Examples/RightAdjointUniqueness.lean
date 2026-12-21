module

import HigherToposTheory.Chapter5.RightAdjointUniqueness
import HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction

/-! Two different right adjoints of one functor. The free-living isomorphism
`coherentIso` is a contractible Kan complex, so its map `p` to the point is a
trivial Kan fibration. Each of its two endpoints is a section of `p` and hence a
right adjoint of `p`. The two right adjoints are different maps but are
homotopic. The space of right adjoints with unit data has two different
vertices, one for each endpoint, and it is still contractible. -/

open CategoryTheory Limits SSet
open HigherToposTheory HigherToposTheory.AdjointFunctorCategories
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.RightAdjointUniqueness

private abbrev J : SSet.{u} := SSet.coherentIso.{u}

private abbrev p : J.{u} ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from J

private abbrev s (x : J.{u} _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ J := SSet.const x

private instance : J.{u}.KanComplex := coherentIso_kanComplex

private theorem trivialKanFibrations_p : trivialKanFibrations p.{u} := by
  exact (trivialKanFibrations_terminal_iff_isWeaklyContractible_of_kanComplex J).2
    coherentIso_isWeaklyContractible

private theorem s_adjoint (x : J.{u} _⦋0⦌) : IsQuasicategoryLeftAdjoint p (s x) :=
  isQuasicategoryLeftAdjoint_trivial_section trivialKanFibrations_p _
    (stdSimplex.isTerminalObj₀.hom_ext _ _)

private theorem s_ne : s.{u} SSet.coherentIso.x₀ ≠ s SSet.coherentIso.x₁ := by
  intro h
  apply coherentIso_x₀_ne_x₁
  have := congrArg SSet.yonedaEquiv h
  rwa [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at this

/-- The two endpoints of the free-living isomorphism are different right adjoints
of its map to the point, and they are homotopic. -/
example : s.{u} SSet.coherentIso.x₀ ≠ s SSet.coherentIso.x₁ ∧
    AreHomotopic (s.{u} SSet.coherentIso.x₀) (s SSet.coherentIso.x₁) :=
  ⟨s_ne, (s_adjoint _).areHomotopic_rightAdjoint (s_adjoint _)⟩

/-- The space of right adjoints of `p` with unit data has two different vertices.
It is nevertheless a weakly contractible Kan complex. -/
example : ∃ v w : (RightAdjointSpace p.{u} ⟨_, s_adjoint SSet.coherentIso.x₀⟩) _⦋0⦌,
    v ≠ w ∧ RightAdjointSpace.functor v = s SSet.coherentIso.x₀ ∧
      RightAdjointSpace.functor w = s SSet.coherentIso.x₁ ∧
      IsWeaklyContractible (RightAdjointSpace p.{u} ⟨_, s_adjoint SSet.coherentIso.x₀⟩) := by
  let hf : ∃ g, IsQuasicategoryLeftAdjoint p.{u} g := ⟨_, s_adjoint SSet.coherentIso.x₀⟩
  obtain ⟨v, hv⟩ := (RightAdjointSpace.exists_functor_eq_iff hf _).2
    (s_adjoint SSet.coherentIso.x₀)
  obtain ⟨w, hw⟩ := (RightAdjointSpace.exists_functor_eq_iff hf _).2
    (s_adjoint SSet.coherentIso.x₁)
  refine ⟨v, w, ?_, hv, hw, isWeaklyContractible_rightAdjointSpace hf⟩
  rintro rfl
  exact s_ne (hv.symm.trans hw)

end HigherToposTheory.Examples.RightAdjointUniqueness
