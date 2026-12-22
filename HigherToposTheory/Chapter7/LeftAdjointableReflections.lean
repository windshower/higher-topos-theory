module

public import HigherToposTheory.Chapter5.AdjunctionEquivalences
public import HigherToposTheory.Chapter7.LeftAdjointableSquares
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# Left adjointable squares with fully faithful right adjoints

Consider a square of categories
```
  C' --q'--> D'
  |p'        |p
  C  --q-->  D
```
that commutes up to a natural isomorphism `η`, and suppose that `q` and `q'` have left adjoints `qᴸ`
and `q'ᴸ`. The square is left adjointable if the canonical transformation `qᴸ p ⟶ p' q'ᴸ`, the
mate of `η`, is an isomorphism
([HTT Definition 7.3.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=768)). We show
that if `q` and `q'` are fully faithful, then it is enough to find any isomorphism between
`qᴸ p` and `p' q'ᴸ`. It does not have to be compatible with `η`.

The mate at `x` is the composite of the maps
```
  qᴸ p x ⟶ qᴸ p q' q'ᴸ x ≅ qᴸ q p' q'ᴸ x ⟶ p' q'ᴸ x.
```
The last map is a component of the counit of `qᴸ ⊣ q`, which is invertible because `q` is fully
faithful. The first map is the image of the unit `u : x ⟶ q' q'ᴸ x` under `qᴸ p ≅ p' q'ᴸ`, and
`q'ᴸ u` is invertible because `q'` is fully faithful.

## Main results

- `isLeftAdjointable_of_fullyFaithful`: the statement for categories.
- `strictSquareIso`: the isomorphism of functors on homotopy categories given by a strictly
  commutative square of simplicial sets.
- `isLeftAdjointableSquare_of_areHomotopic`: the statement for ∞-categories. Here `q` and `q'` are
  fully faithful in the sense that `q ≫ qᴸ` and `q' ≫ q'ᴸ` are homotopic to the identity.
-/

public section

open CategoryTheory SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- **Left adjointable squares with fully faithful right adjoints.** Let `η` be a square of
categories in which `q` and `q'` are fully faithful and have left adjoints `qL` and `q'L`. If
the functors `p ⋙ qL` and `q'L ⋙ p'` are isomorphic, then the square is left adjointable: the
canonical transformation between these functors is an isomorphism. -/
theorem isLeftAdjointable_of_fullyFaithful {C' D' C D : Type*} [Category* C'] [Category* D']
    [Category* C] [Category* D] {p' : C' ⥤ C} {q' : C' ⥤ D'} {p : D' ⥤ D} {q : C ⥤ D}
    [q.Full] [q.Faithful] [q'.Full] [q'.Faithful] {qL : D ⥤ C} {q'L : D' ⥤ C'}
    (adj : qL ⊣ q) (adj' : q'L ⊣ q') (θ : p ⋙ qL ≅ q'L ⋙ p') (η : q' ⋙ p ≅ p' ⋙ q) :
    IsLeftAdjointable η := by
  rw [isLeftAdjointable_iff_isIso_pushPullTransform adj adj', NatTrans.isIso_iff_isIso_app]
  intro x
  have h : IsIso (q'L.map (adj'.unit.app x)) :=
    inferInstanceAs (IsIso ((Functor.whiskerRight adj'.unit q'L).app x))
  have : IsIso (qL.map (p.map (adj'.unit.app x))) :=
    (NatIso.isIso_map_iff θ (adj'.unit.app x)).2 (inferInstanceAs (IsIso (p'.map (q'L.map _))))
  rw [pushPullTransform_app]
  infer_instance

variable {C' D' C D : SSet.{u}}

/-- The isomorphism of functors on homotopy categories that is given by a strictly commutative
square of simplicial sets. -/
noncomputable def strictSquareIso {p' : C' ⟶ C} {q' : C' ⟶ D'} {p : D' ⟶ D} {q : C ⟶ D}
    (h : q' ≫ p = p' ≫ q) :
    mapHomotopyCategory q' ⋙ mapHomotopyCategory p ≅
      mapHomotopyCategory p' ⋙ mapHomotopyCategory q :=
  eqToIso (((congrArg Cat.Hom.toFunctor (hoFunctor.map_comp q' p)).symm.trans
    (congrArg mapHomotopyCategory h)).trans (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp p' q)))

/-- Homotopic functors induce isomorphic functors on homotopy categories. -/
theorem AreHomotopic.nonempty_mapHomotopyCategory_iso [D.Quasicategory] {f g : C ⟶ D}
    (h : AreHomotopic f g) : Nonempty (mapHomotopyCategory f ≅ mapHomotopyCategory g) := by
  obtain ⟨β, hβ⟩ := h.exists_homotopy
  exact ⟨homotopyNatIsoOfHomotopy β hβ⟩

/-- **Left adjointable squares of ∞-categories with fully faithful right adjoints.** Consider a
square of ∞-categories in which `q` and `q'` have left adjoints `qL` and `q'L`, and suppose that
`q ≫ qL` and `q' ≫ q'L` are homotopic to the identity. If `p ≫ qL` and `q'L ≫ p'` are homotopic,
then the square is left adjointable: the canonical transformation from `p ≫ qL` to `q'L ≫ p'` is an
isomorphism. -/
theorem isLeftAdjointableSquare_of_areHomotopic [C'.Quasicategory] [D'.Quasicategory]
    [C.Quasicategory] [D.Quasicategory] {p' : C' ⟶ C} {q' : C' ⟶ D'} {p : D' ⟶ D} {q : C ⟶ D}
    {qL : D ⟶ C} {q'L : D' ⟶ C'} (adj : IsQuasicategoryLeftAdjoint qL q)
    (adj' : IsQuasicategoryLeftAdjoint q'L q') (hq : AreHomotopic (q ≫ qL) (𝟙 C))
    (hq' : AreHomotopic (q' ≫ q'L) (𝟙 C')) (hθ : AreHomotopic (p ≫ qL) (q'L ≫ p'))
    (η : mapHomotopyCategory q' ⋙ mapHomotopyCategory p ≅
      mapHomotopyCategory p' ⋙ mapHomotopyCategory q) :
    IsLeftAdjointableSquare η := by
  have hcomp {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
      mapHomotopyCategory f ⋙ mapHomotopyCategory g = mapHomotopyCategory (f ≫ g) :=
    (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp f g)).symm
  have hid (X : SSet.{u}) : mapHomotopyCategory (𝟙 X) = 𝟭 _ :=
    congrArg Cat.Hom.toFunctor (hoFunctor.map_id X)
  obtain ⟨a⟩ := adj.nonempty_adjunction
  obtain ⟨a'⟩ := adj'.nonempty_adjunction
  obtain ⟨e⟩ := hq.nonempty_mapHomotopyCategory_iso
  obtain ⟨e'⟩ := hq'.nonempty_mapHomotopyCategory_iso
  obtain ⟨θ⟩ := hθ.nonempty_mapHomotopyCategory_iso
  let ff := a.fullyFaithfulROfCompIsoId (eqToIso (hcomp q qL) ≪≫ e ≪≫ eqToIso (hid C))
  let ff' := a'.fullyFaithfulROfCompIsoId (eqToIso (hcomp q' q'L) ≪≫ e' ≪≫ eqToIso (hid C'))
  have := ff.full
  have := ff.faithful
  have := ff'.full
  have := ff'.faithful
  exact isLeftAdjointable_of_fullyFaithful a a'
    (eqToIso (hcomp p qL) ≪≫ θ ≪≫ eqToIso (hcomp q'L p').symm) η

end HigherToposTheory
