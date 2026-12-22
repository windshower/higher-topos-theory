module

public import HigherToposTheory.Chapter1.ReedyCategory
public import HigherToposTheory.Chapter4.NerveHomotopyTheorems
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.SetTheory.Ordinal.Basic
import HigherToposTheory.Chapter5.FilteredContractible

/-!
# Factorizations through earlier Reedy objects

In [HTT Lemma A.2.9.17](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=856),
the relevant category is the full restriction of an ordinary iterated slice to earlier
middle objects. Its nerve is weakly contractible whenever that restriction is nonempty.
The proof uses a zigzag of natural transformations induced by orthogonality on the original maps.
The source assumes that the canonical left–right factorization of a nonidentity endomorphism
has an earlier middle object. The strict step in Definition A.2.9.1 only compares distinct
objects, so a distinguished class can contain nonidentity endomorphisms. The final theorem
recovers the source conclusion when both classes contain only identity endomorphisms at the
adjoined object.
-/

public section

namespace HigherToposTheory
namespace ReedyCategory

open CategoryTheory
open scoped Simplicial

universe u v
variable {J : Type u} [Category.{v} J] {R : ReedyCategory J}

/-- A good filtration (HTT Notation A.2.9.11), encoded by the ordinal at which each object is
adjoined. The full subcategories at and before a stage are recovered by `≤` and `<`. -/
structure GoodFiltration (R : ReedyCategory J) where
  length : Ordinal.{u}
  stage : J ≃ Set.Iio length
  strictMono : ∀ ⦃X Y⦄, Relation.TransGen (reedyStep R.left R.right) X Y →
    (stage X).val < (stage Y).val

namespace GoodFiltration

variable (F : GoodFiltration R)

/-- The object adjoined at stage `β`. -/
abbrev adjoined (β : Set.Iio F.length) : J := F.stage.symm β

/-- The full subcategory before stage `β` has this object property. -/
abbrev earlier (β : Set.Iio F.length) : ObjectProperty J := fun X ↦ (F.stage X).val < β.val

/-- The full subcategory at stage `β` has this object property. -/
abbrev atStage (β : Set.Iio F.length) : ObjectProperty J := fun X ↦ (F.stage X).val ≤ β.val

theorem atStage_iff (β : Set.Iio F.length) (X : J) :
    F.atStage β X ↔ F.earlier β X ∨ X = F.adjoined β := by
  rw [atStage, earlier, le_iff_lt_or_eq]
  exact or_congr_right
    ⟨fun h ↦ F.stage.injective ((Subtype.ext h).trans (F.stage.apply_symm_apply β).symm),
      fun h ↦ congrArg Subtype.val ((congrArg F.stage h).trans (F.stage.apply_symm_apply β))⟩

theorem earlier_of_strictLower (β : Set.Iio F.length) {X : J}
    (h : Relation.TransGen (reedyStep R.left R.right) X (F.adjoined β)) : F.earlier β X := by
  simpa only [Equiv.apply_symm_apply] using F.strictMono h

private theorem stage_le_of_left {X Y : J} {g : X ⟶ Y} (hg : R.left g) :
    (F.stage Y).val ≤ (F.stage X).val := by
  by_cases h : Y = X
  · simp [h]
  · exact (F.strictMono (.single (reedyStep_iff.mpr ⟨h, Or.inr ⟨g, hg⟩⟩))).le

private theorem stage_le_of_right {X Y : J} {g : X ⟶ Y} (hg : R.right g) :
    (F.stage X).val ≤ (F.stage Y).val := by
  by_cases h : X = Y
  · simp [h]
  · exact (F.strictMono (.single (reedyStep_iff.mpr ⟨h, Or.inl ⟨g, hg⟩⟩))).le

/-- The ordinary factorizations of `f` whose actual middle object is in the earlier full
subcategory. This is the full restriction of `(J_{A/})_{/f}` along the middle-object functor. -/
abbrev EarlierFactorization (β : Set.Iio F.length) {A B : J} (f : A ⟶ B) :=
  ObjectProperty.FullSubcategory (fun T : Over (Under.mk f) ↦ F.earlier β T.left.right)

namespace EarlierFactorization

variable {F} {β : Set.Iio F.length} {A B : J} {f : A ⟶ B}

/-- The actual middle object of a factorization. -/
abbrev mid (T : F.EarlierFactorization β f) : J := T.obj.left.right

/-- The leg from the domain of the original map. -/
abbrev leftLeg (T : F.EarlierFactorization β f) : A ⟶ T.mid := T.obj.left.hom

/-- The leg to the codomain of the original map. -/
abbrev rightLeg (T : F.EarlierFactorization β f) : T.mid ⟶ B := T.obj.hom.right

theorem fac (T : F.EarlierFactorization β f) : T.leftLeg ≫ T.rightLeg = f :=
  Under.w T.obj.hom

/-- Include a factorization with earlier middle object in the restricted slice. -/
abbrev mk {M : J} (a : A ⟶ M) (b : M ⟶ B) (hab : a ≫ b = f) (hM : F.earlier β M) :
    F.EarlierFactorization β f :=
  ⟨Over.mk (Under.homMk (U := Under.mk a) b hab), hM⟩

/-- A map of factorizations is determined by its map between the middle objects. -/
abbrev midMap {S T : F.EarlierFactorization β f} (k : S ⟶ T) : S.mid ⟶ T.mid :=
  k.hom.left.right

theorem left_triangle {S T : F.EarlierFactorization β f} (k : S ⟶ T) :
    S.leftLeg ≫ midMap k = T.leftLeg :=
  Under.w k.hom.left

theorem right_triangle {S T : F.EarlierFactorization β f} (k : S ⟶ T) :
    midMap k ≫ T.rightLeg = S.rightLeg :=
  congrArg Under.Hom.right (Over.w k.hom)

/-- The morphism of factorizations induced by a map commuting with the two legs. -/
abbrev homMk {S T : F.EarlierFactorization β f} (k : S.mid ⟶ T.mid)
    (hl : S.leftLeg ≫ k = T.leftLeg) (hr : k ≫ T.rightLeg = S.rightLeg) : S ⟶ T :=
  ObjectProperty.homMk (Over.homMk (Under.homMk k hl) (Under.UnderMorphism.ext hr))

@[ext]
theorem hom_ext {S T : F.EarlierFactorization β f} {k l : S ⟶ T}
    (h : midMap k = midMap l) : k = l :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Under.UnderMorphism.ext h))

end EarlierFactorization

private theorem existsUnique_diagonal {A M N B : J} {i : A ⟶ M} {p : N ⟶ B}
    (hi : R.left i) (hp : R.right p) {a : A ⟶ N} {b : M ⟶ B}
    (h : a ≫ p = i ≫ b) : ∃! k : M ⟶ N, i ≫ k = a ∧ k ≫ p = b :=
  hasUniqueLiftingProperty_iff.mp ((R.factorizationSystem.left_iff i).mp hi p hp) ⟨h⟩

private theorem right_comp {M N B : J} {p : M ⟶ N} {q : N ⟶ B}
    (hp : R.right p) (hq : R.right q) : R.right (p ≫ q) := by
  refine (R.factorizationSystem.right_iff _).2 fun A X i hi ↦
    hasUniqueLiftingProperty_iff.mpr fun {a b} sq ↦ ?_
  obtain ⟨l, hl, hul⟩ := existsUnique_diagonal hi hq (a := a ≫ p) (by
    rw [Category.assoc, sq.w])
  obtain ⟨k, hk, huk⟩ := existsUnique_diagonal hi hp hl.1.symm
  refine ⟨k, ⟨hk.1, by rw [← Category.assoc, hk.2, hl.2]⟩, fun d hd ↦ ?_⟩
  have hd' : d ≫ p = l := hul _ ⟨by rw [← Category.assoc, hd.1], by simpa only [Category.assoc] using hd.2⟩
  exact huk _ ⟨hd.1, hd'⟩

noncomputable section

private def chooseFactorization {A B : J} (f : A ⟶ B) :
    R.left.MapFactorizationData R.right f :=
  R.factorizationSystem.hasFactorization.nonempty_mapFactorizationData f |>.some

variable {F} {β : Set.Iio F.length} {A B : J} {f : A ⟶ B}

private def rightData (T : F.EarlierFactorization β f) :=
  chooseFactorization (R := R) T.rightLeg

/-- Factor the outgoing leg as left then right. The new middle object is still earlier since
the first factor goes down in the filtration or has equal endpoints. -/
private abbrev normalizeRightObj (T : F.EarlierFactorization β f) : F.EarlierFactorization β f :=
  EarlierFactorization.mk (T.leftLeg ≫ (rightData T).i) (rightData T).p
    (by rw [Category.assoc, (rightData T).fac, T.fac])
    ((F.stage_le_of_left (rightData T).hi).trans_lt T.property)

private theorem existsUnique_normalizeRightMap {S T : F.EarlierFactorization β f}
    (k : S ⟶ T) : ∃! d : (normalizeRightObj S).mid ⟶ (normalizeRightObj T).mid,
      (rightData S).i ≫ d = EarlierFactorization.midMap k ≫ (rightData T).i ∧
      d ≫ (rightData T).p = (rightData S).p :=
  existsUnique_diagonal (rightData S).hi (rightData T).hp (by
    rw [Category.assoc, (rightData T).fac, (rightData S).fac, EarlierFactorization.right_triangle])

private def normalizeRightMap {S T : F.EarlierFactorization β f} (k : S ⟶ T) :
    normalizeRightObj S ⟶ normalizeRightObj T :=
  let d := existsUnique_normalizeRightMap k |>.exists.choose
  have hd := (existsUnique_normalizeRightMap k).exists.choose_spec
  EarlierFactorization.homMk d (by
    change (S.leftLeg ≫ (rightData S).i) ≫ d = T.leftLeg ≫ (rightData T).i
    rw [Category.assoc, hd.1, ← Category.assoc, EarlierFactorization.left_triangle]) hd.2

private theorem normalizeRightMap_left {S T : F.EarlierFactorization β f} (k : S ⟶ T) :
    (rightData S).i ≫ EarlierFactorization.midMap (normalizeRightMap k) =
      EarlierFactorization.midMap k ≫ (rightData T).i :=
  (existsUnique_normalizeRightMap k).exists.choose_spec.1

private theorem normalizeRightMap_unique {S T : F.EarlierFactorization β f} (k : S ⟶ T)
    (d : normalizeRightObj S ⟶ normalizeRightObj T)
    (hd : (rightData S).i ≫ EarlierFactorization.midMap d =
      EarlierFactorization.midMap k ≫ (rightData T).i) : d = normalizeRightMap k := by
  apply EarlierFactorization.hom_ext
  obtain ⟨_, _, unique⟩ := existsUnique_normalizeRightMap k
  exact (unique _ ⟨hd, EarlierFactorization.right_triangle d⟩).trans
    (unique _ (existsUnique_normalizeRightMap k).exists.choose_spec).symm

/-- Normalize the right leg functorially. The map of new middle objects is the unique diagonal
from the chosen left factor of the source's right leg to the chosen right factor of the
target's right leg. -/
def normalizeRight : F.EarlierFactorization β f ⥤ F.EarlierFactorization β f where
  obj := normalizeRightObj
  map := normalizeRightMap
  map_id S := (normalizeRightMap_unique (𝟙 S) (𝟙 _) (by
    change (rightData S).i ≫ 𝟙 _ = 𝟙 _ ≫ (rightData S).i
    simp)).symm
  map_comp k l := (normalizeRightMap_unique (k ≫ l) (normalizeRightMap k ≫ normalizeRightMap l)
    (by
      change (rightData _).i ≫
        (EarlierFactorization.midMap (normalizeRightMap k) ≫
          EarlierFactorization.midMap (normalizeRightMap l)) =
        (EarlierFactorization.midMap k ≫ EarlierFactorization.midMap l) ≫ (rightData _).i
      rw [← Category.assoc, normalizeRightMap_left, Category.assoc, normalizeRightMap_left,
        ← Category.assoc])).symm

theorem normalizeRight_right (T : F.EarlierFactorization β f) :
    R.right ((normalizeRight.obj T).rightLeg) :=
  (rightData T).hp

private def toNormalizeRightApp (T : F.EarlierFactorization β f) : T ⟶ normalizeRightObj T :=
  EarlierFactorization.homMk (rightData T).i rfl (rightData T).fac

/-- The chosen left factor of the original outgoing leg gives the map into the normalization. -/
def toNormalizeRight :
    𝟭 (F.EarlierFactorization β f) ⟶ normalizeRight where
  app := toNormalizeRightApp
  naturality _ _ k := by
    apply EarlierFactorization.hom_ext
    exact (normalizeRightMap_left k).symm

private theorem existsUnique_toNormalized (C : F.EarlierFactorization β f)
    (hC : R.left C.leftLeg) (T : F.EarlierFactorization β f) :
    ∃! k : C.mid ⟶ (normalizeRightObj T).mid,
      C.leftLeg ≫ k = (normalizeRightObj T).leftLeg ∧
      k ≫ (normalizeRightObj T).rightLeg = C.rightLeg :=
  existsUnique_diagonal hC (rightData T).hp ((normalizeRightObj T).fac.trans C.fac.symm)

private def fromLeftApp (C : F.EarlierFactorization β f) (hC : R.left C.leftLeg)
    (T : F.EarlierFactorization β f) : C ⟶ normalizeRightObj T :=
  let h := (existsUnique_toNormalized C hC T).exists
  EarlierFactorization.homMk h.choose h.choose_spec.1 h.choose_spec.2

/-- Any earlier factorization with left leg in the left class maps naturally into the
right-leg normalization. Its components are the unique diagonals for the two legs. -/
def fromLeftToNormalizeRight (C : F.EarlierFactorization β f) (hC : R.left C.leftLeg) :
    (Functor.const _).obj C ⟶ normalizeRight where
  app := fromLeftApp C hC
  naturality S T k := by
    apply EarlierFactorization.hom_ext
    obtain ⟨_, _, unique⟩ := existsUnique_toNormalized C hC T
    exact (unique _ ⟨EarlierFactorization.left_triangle _, EarlierFactorization.right_triangle _⟩).trans
      (unique _ ⟨EarlierFactorization.left_triangle _, EarlierFactorization.right_triangle _⟩).symm

/-- An earlier factorization gives an earlier factorization in the two distinguished classes.
Factor the incoming leg after normalizing the outgoing leg. Its right factor still has an
earlier domain, and composes with the normalized outgoing leg. -/
theorem exists_left_right_of_nonempty (h : Nonempty (F.EarlierFactorization β f)) :
    ∃ C : F.EarlierFactorization β f, R.left C.leftLeg ∧ R.right C.rightLeg := by
  obtain ⟨T⟩ := h
  let S := normalizeRightObj T
  let d := chooseFactorization (R := R) S.leftLeg
  exact ⟨EarlierFactorization.mk d.i (d.p ≫ S.rightLeg)
    (by rw [← Category.assoc, d.fac, S.fac])
    ((F.stage_le_of_right d.hp).trans_lt S.property), d.hi, right_comp d.hp (rightData T).hp⟩

end

section Small

variable {J : Type u} [Category.{u} J] {R : ReedyCategory J} {F : GoodFiltration R}
  {β : Set.Iio F.length} {A B : J} {f : A ⟶ B}

/-- The original factorization nerve is weakly contractible exactly when a lower
factorization exists. The contraction is `id ⟶ normalizeRight ← const C`. -/
theorem isWeaklyContractible_earlierFactorization_iff :
    IsWeaklyContractible (nerve (F.EarlierFactorization β f)) ↔
      Nonempty (F.EarlierFactorization β f) := by
  constructor
  · intro h
    exact h.nonempty.map nerveEquiv
  · intro h
    obtain ⟨C, hC, _⟩ := exists_left_right_of_nonempty h
    exact isWeaklyContractible_nerve_of_zigzag_const C
      ((Zigzag.of_hom toNormalizeRight).trans (Zigzag.of_inv (fromLeftToNormalizeRight C hC)))

/-- The source conclusion under the additional condition that left and right endomorphisms
at the adjoined object are identities. When the chosen middle object equals the adjoined
object, these identities are compared after substituting the object equality. -/
theorem isWeaklyContractible_earlierFactorization_of_endo_eq_id
    (f : F.adjoined β ⟶ F.adjoined β) (hf : f ≠ 𝟙 _)
    (hId : ∀ g : F.adjoined β ⟶ F.adjoined β, R.left g ∨ R.right g → g = 𝟙 _) :
    IsWeaklyContractible (nerve (F.EarlierFactorization β f)) := by
  let d := chooseFactorization (R := R) f
  have hne : d.Z ≠ F.adjoined β := by
    intro e
    obtain ⟨M, i, p, fac, hi, hp⟩ := d
    change M = F.adjoined β at e
    subst M
    exact hf (fac.symm.trans (by rw [hId i (Or.inl hi), hId p (Or.inr hp), Category.id_comp]))
  have hlower := F.earlier_of_strictLower β (.single (reedyStep_iff.mpr ⟨hne, Or.inl ⟨d.p, d.hp⟩⟩))
  exact isWeaklyContractible_earlierFactorization_iff.mpr
    ⟨EarlierFactorization.mk d.i d.p d.fac hlower⟩

end Small

end GoodFiltration
end ReedyCategory
end HigherToposTheory
