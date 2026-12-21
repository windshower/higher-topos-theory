module

import HigherToposTheory

/-! The two distinct subterminal vertices of the actual ordered nerve of `Bool`
induce a strict inclusion of the original closed-complement arrow classes. -/

open CategoryTheory HigherToposTheory Opposite SSet
open HigherToposTheory.ClosedComplementLocality
open scoped Simplicial

private abbrev C := nerve Bool

private abbrev vertex (b : Bool) : C _⦋0⦌ := nerveEquiv.symm b

private theorem subterminal (b : Bool) : IsTruncatedObject (-1) (vertex b) := by
  intro Z
  let := rightMappingSpace_kanComplex Z (vertex b)
  apply (isHomotopyTruncated_iff_exists_simplex_extension (-1)).2
  intro m hm
  exact (isNCategory_zero_nerve Bool).rightMappingSpace_boundary_surjective _ _ m (by omega)

private def subterminalAt (b : Bool) : SubterminalVertices C := ⟨vertex b, subterminal b⟩

private theorem initialVertex : LeanFormalizations.Quasicategories.IsInitial C (vertex false) :=
  (isInitial_nerve_iff_nonempty_isInitial false).2
    ⟨Limits.IsInitial.ofUniqueHom (fun x ↦ homOfLE (bot_le (a := x)))
      (fun _ _ ↦ Subsingleton.elim _ _)⟩

example : awayClass.{0,0} (vertex false) (vertex false) ⊂
    awayClass.{0,0} (vertex false) (vertex true) := by
  have hC : HasSmallColimits C :=
    hasSmallColimits_nerve_iff.2 (fun s ↦ ⟨sSup s, isLUB_sSup s⟩)
  have h (b b' : Bool) := awayClass_subset_iff_subterminalClass_le
    (fun K _ p ↦ hC K p) initialVertex (subterminalAt b) (subterminalAt b')
  have hArrow : C.Edge (vertex false) (vertex true) :=
    nerve.edgeMk (homOfLE (by decide : false ≤ true))
  have hBack : IsEmpty (C.Edge (vertex true) (vertex false)) :=
    ⟨fun f ↦ (by decide : ¬ true ≤ false) (by
      simpa only [vertex, Equiv.apply_symm_apply] using leOfHom (nerve.homEquiv f))⟩
  refine ⟨(h false true).2 ((subterminalClass_le_iff _ _).2 ⟨HomotopyCategory.homMk hArrow⟩), ?_⟩
  intro hge
  have h' := (subterminalClass_le_iff _ _).1 ((h true false).1 hge)
  obtain ⟨e⟩ := (nonempty_homotopyHom_iff_nonempty_edge (vertex true) (vertex false)).1 h'
  exact hBack.false e
