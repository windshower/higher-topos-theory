import HigherToposTheory.Chapter4.FatUndercategoryFibres

/-!
Examples for HTT Corollaries 4.2.1.7 and 4.2.1.8 (hub issue #2026).

* Components. Composing with the fibre comparison of Corollary 4.2.1.7 is a bijection on
  homotopy classes of vertices: the fibres of `C_{p/}` and `C^{p/}` over a vertex have the same
  components.
* The vertex case `K = Δ⁰`, which the printed proof of Corollary 4.2.1.8 uses: `Hom^L_C(a, b)` is
  homotopy equivalent to the fibre of `C^{a/}` over `b`, through the Book identification of
  `Hom^L_C(a, b)` with the fibre of `C_{a/}`.

The consequence for Remark 1.2.2.5, that `Hom^R_C(x, y)` and `Hom^L_C(x, y)` are homotopy
equivalent through `Hom_C(x, y)`, is the theorem
`HigherToposTheory.exists_hasSimplicialHomotopyInverse_rightMappingSpace_leftMappingSpace` in
`HigherToposTheory.Chapter1.MappingSpaces`.
-/

open CategoryTheory Limits SSet HigherToposTheory
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse KanHomotopyCategory
  leftMappingSpace leftMappingSpace_kanComplex kanComplex_standardPoint
  isIso_kanHomotopyClass_of_isIso)
open LeanFormalizations.Quasicategories.KanHomotopyCategory (classOf classOf_comp
  isIso_classOf_iff_hasSimplicialHomotopyInverse)
open scoped Simplicial

universe u

namespace FatUndercategoryFibresTests

-- Components agree: composing with the fibre comparison is a bijection from homotopy classes of
-- vertices of `C_{p/} ×_C {x}` to those of `C^{p/} ×_C {x}`.
example {K C : SSet.{u}} [C.Quasicategory] (p : K ⟶ C) (x : (Δ[0] : SSet.{u}) ⟶ C) :
    let P : KanHomotopyCategory.{u} := ⟨Δ[0], kanComplex_standardPoint⟩
    let A : KanHomotopyCategory.{u} := ⟨_, kanComplex_simplicialUndercategoryFiber p x⟩
    let B : KanHomotopyCategory.{u} := ⟨_, kanComplex_fatUndercategoryFiber p x⟩
    Function.Bijective
      (fun a : P ⟶ A ↦ a ≫ classOf (X := A) (Y := B) (fatUndercategoryFiberComparison p x)) := by
  intro P A B
  let c := classOf (X := A) (Y := B) (fatUndercategoryFiberComparison p x)
  have : IsIso c := (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
    (hasSimplicialHomotopyInverse_fatUndercategoryFiberComparison p x)
  exact ⟨fun a b h ↦ (cancel_mono c).1 h, fun b ↦ ⟨b ≫ inv c, by simp⟩⟩

-- The vertex case `K = Δ⁰`: `Hom^L_C(a, b)` is homotopy equivalent to the fibre of `C^{a/}`
-- over `b`.
example {C : SSet.{u}} [C.Quasicategory] (a b : C _⦋0⦌) :
    ∃ f : leftMappingSpace a b ⟶
        fatUndercategoryFiber (SSet.const a : (Δ[0] : SSet.{u}) ⟶ C) (SSet.const b),
      HasSimplicialHomotopyInverse f := by
  let a' : (Δ[0] : SSet.{u}) ⟶ C := SSet.const a
  let b' : (Δ[0] : SSet.{u}) ⟶ C := SSet.const b
  let e := simplicialUndercategoryPointFiberIsoLeftMappingSpace a b
  let L : KanHomotopyCategory.{u} := ⟨_, leftMappingSpace_kanComplex a b⟩
  let A : KanHomotopyCategory.{u} := ⟨_, kanComplex_simplicialUndercategoryFiber a' b'⟩
  let B : KanHomotopyCategory.{u} := ⟨_, kanComplex_fatUndercategoryFiber a' b'⟩
  have : IsIso (classOf (X := L) (Y := A) e.inv) := isIso_kanHomotopyClass_of_isIso _
  have : IsIso (classOf (X := A) (Y := B) (fatUndercategoryFiberComparison a' b')) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
      (hasSimplicialHomotopyInverse_fatUndercategoryFiberComparison a' b')
  refine ⟨e.inv ≫ fatUndercategoryFiberComparison a' b',
    (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := L) (Y := B) _).1 ?_⟩
  rw [classOf_comp (Y := A)]
  infer_instance

end FatUndercategoryFibresTests
