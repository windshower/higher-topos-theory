module

public import HigherToposTheory.Chapter3.RelativeNerve
import all HigherToposTheory.Chapter3.RelativeNerve

/-!
# The relative nerve with data on every nonempty subset

[HTT Definition 3.2.5.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=213)
describes a simplex of the relative nerve over a chain `σ : [n] ⥤ C` by a map
from the face spanned by each nonempty subset `S ⊆ [n]` into the value of the
diagram at `σ (max S)`. These maps must be compatible along every inclusion of
nonempty subsets. The Book's `relativeNerve` keeps only the maps on the initial
segments `{0, …, j}`.

Here `SubsetSimplex` records the data for all nonempty subsets. The face is the
subcomplex `stdSimplex.face S` of `Δ[n]`. A simplicial operator `a : [m] ⟶ [n]`
acts on this data as follows. It precomposes the chain with `a`. For a subset
`S` of `[m]` it restricts the map on the face of the image `a(S)` along the map
of faces induced by `a`. The maximum of `a(S)` is `a (max S)`. With this action
the data form the simplicial set `subsetRelativeNerve F`.

The initial-segment data determine the data on every nonempty subset `S`: restrict
the map on `{0, …, max S}` to the face of `S`. Conversely the data on the initial
segments are part of the subset data. `subsetSimplexEquiv` shows that these
constructions are inverse. `relativeNerveSubsetIso` shows that they commute
with the simplicial operators and preserve the underlying chain.
-/

@[expose] public section

open CategoryTheory Opposite Limits SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

namespace RelativeNerve

section Faces

variable {n : ℕ}

/-- The initial segment of `Fin (n + 1)` ending at `j` is order isomorphic to
`Fin (j + 1)`. -/
def prefixOrderIso (j : Fin (n + 1)) : Fin (j.val + 1) ≃o ↥(Finset.Iic j) where
  toFun i := ⟨Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt)) i, by
    rw [Finset.mem_Iic, Fin.le_def]
    exact Nat.le_of_lt_succ i.isLt⟩
  invFun k := ⟨k.1.val, Nat.lt_succ_of_le (Fin.le_def.1 (Finset.mem_Iic.1 k.2))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- The face of `Δ[n]` spanned by an initial segment is the standard simplex
of that segment. -/
def prefixFaceIso (j : Fin (n + 1)) :
    (Δ[j.val] : SSet.{u}) ≅ (stdSimplex.face (Finset.Iic j) : SSet.{u}) :=
  stdSimplex.isoOfRepresentableBy (stdSimplex.faceRepresentableBy _ _ (prefixOrderIso j))

@[reassoc]
theorem prefixFaceIso_hom_ι (j : Fin (n + 1)) :
    (prefixFaceIso.{u} j).hom ≫ (stdSimplex.face (Finset.Iic j)).ι =
      stdSimplex.map (prefixInclusion (Nat.le_of_lt_succ j.isLt)) := by
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  intro f
  rfl

private theorem face_mono {S T : Finset (Fin (n + 1))} (h : S ⊆ T) :
    stdSimplex.face.{u} S ≤ stdSimplex.face T :=
  (stdSimplex.face_le_face_iff S T).2 h

private theorem subset_Iic_max' {S : Finset (Fin (n + 1))} (hS : S.Nonempty) :
    S ⊆ Finset.Iic (S.max' hS) :=
  fun i hi ↦ Finset.mem_Iic.2 (S.le_max' i hi)

private theorem max'_Iic (j : Fin (n + 1)) : (Finset.Iic j).max' Finset.nonempty_Iic = j :=
  le_antisymm (Finset.max'_le _ _ _ fun _ hi ↦ Finset.mem_Iic.1 hi)
    (Finset.le_max' _ _ (Finset.mem_Iic.2 le_rfl))

private theorem prefixFaceIso_hom_homOfLE {i j : Fin (n + 1)} (h : i ≤ j) :
    (prefixFaceIso.{u} i).hom ≫ Subcomplex.homOfLE (face_mono (Finset.Iic_subset_Iic.2 h)) =
      stdSimplex.map (prefixInclusion (show i.val ≤ j.val from h)) ≫ (prefixFaceIso j).hom := by
  rw [← cancel_mono (stdSimplex.face (Finset.Iic j)).ι, Category.assoc, Subcomplex.homOfLE_ι,
    prefixFaceIso_hom_ι, Category.assoc, prefixFaceIso_hom_ι, ← Functor.map_comp,
    prefixInclusion_comp]

@[reassoc]
private theorem homOfLE_prefixFaceIso_inv {i j : Fin (n + 1)} (h : i ≤ j) :
    Subcomplex.homOfLE (face_mono (Finset.Iic_subset_Iic.2 h)) ≫ (prefixFaceIso.{u} j).inv =
      (prefixFaceIso i).inv ≫ stdSimplex.map (prefixInclusion (show i.val ≤ j.val from h)) := by
  rw [Iso.eq_inv_comp, ← Category.assoc, prefixFaceIso_hom_homOfLE h, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- A simplicial operator `a` maps the face spanned by `S` to the face spanned
by the image of `S`. -/
def faceImageMap {d e : SimplexCategory} (a : d ⟶ e) (S : Finset (Fin (d.len + 1))) :
    (stdSimplex.face.{u} S : SSet.{u}) ⟶ (stdSimplex.face (S.image a.toOrderHom) : SSet.{u}) :=
  Subcomplex.lift ((stdSimplex.face S).ι ≫ stdSimplex.map a) (by
    rintro k _ ⟨x, rfl⟩
    rw [stdSimplex.mem_face_iff]
    intro i
    exact Finset.mem_image_of_mem _ ((stdSimplex.mem_face_iff S x.1).1 x.2 i))

@[reassoc (attr := simp)]
theorem faceImageMap_ι {d e : SimplexCategory} (a : d ⟶ e) (S : Finset (Fin (d.len + 1))) :
    faceImageMap.{u} a S ≫ (stdSimplex.face (S.image a.toOrderHom)).ι =
      (stdSimplex.face S).ι ≫ stdSimplex.map a :=
  rfl

private theorem homOfLE_faceImageMap {d e : SimplexCategory} (a : d ⟶ e)
    {S T : Finset (Fin (d.len + 1))} (h : S ⊆ T) :
    Subcomplex.homOfLE (face_mono.{u} h) ≫ faceImageMap a T =
      faceImageMap a S ≫ Subcomplex.homOfLE (face_mono (Finset.image_subset_image h)) := by
  rw [← cancel_mono (stdSimplex.face (T.image a.toOrderHom)).ι]
  rfl

end Faces

variable {C : Type u} [SmallCategory C]

private theorem map_map_comp_eq (F : C ⥤ SSet.{u}) {n : ℕ} (σ : ComposableArrows C n)
    {a b c d : Fin (n + 1)} (f : a ⟶ b) (g : b ⟶ d) (f' : a ⟶ c) (g' : c ⟶ d) :
    F.map (σ.map f) ≫ F.map (σ.map g) = F.map (σ.map f') ≫ F.map (σ.map g') := by
  rw [← F.map_comp, ← F.map_comp, ← σ.map_comp, ← σ.map_comp]
  exact congrArg (fun k ↦ F.map (σ.map k)) (Subsingleton.elim _ _)

private theorem map_map_comp_eq_id (F : C ⥤ SSet.{u}) {n : ℕ} (σ : ComposableArrows C n)
    {a b : Fin (n + 1)} (f : a ⟶ b) (g : b ⟶ a) :
    F.map (σ.map f) ≫ F.map (σ.map g) = 𝟙 _ := by
  rw [← F.map_comp, ← σ.map_comp, Subsingleton.elim (f ≫ g) (𝟙 a), σ.map_id, F.map_id]

/-- The data of HTT Definition 3.2.5.2 for the ordinal `[n]`. Each nonempty
subset `S` has a map from its face of `Δ[n]` to the value at the image of
`max S`. Restricting the map on a larger subset `T` to the face of `S` agrees
with the map on `S` followed by the image of `max S ≤ max T`. -/
structure SubsetSimplex (F : C ⥤ SSet.{u}) (n : ℕ) where
  base : ComposableArrows C n
  value (S : Finset (Fin (n + 1))) (hS : S.Nonempty) :
    (stdSimplex.face.{u} S : SSet.{u}) ⟶ F.obj (base.obj (S.max' hS))
  compatible {S T : Finset (Fin (n + 1))} (hS : S.Nonempty) (hST : S ⊆ T) :
    Subcomplex.homOfLE ((stdSimplex.face_le_face_iff S T).2 hST) ≫ value T (hS.mono hST) =
      value S hS ≫ F.map (base.map (homOfLE (Finset.max'_subset hS hST)))

variable {F : C ⥤ SSet.{u}}

private theorem SubsetSimplex.ext_value {n : ℕ} {y z : SubsetSimplex F n} (h : y.base = z.base)
    (hv : ∀ S hS, HEq (y.value S hS) (z.value S hS)) : y = z := by
  cases y
  cases z
  cases h
  congr
  funext S hS
  exact eq_of_heq (hv S hS)

/-- The map on the face of a nonempty subset `S` determined by the
initial-segment data: restrict the map on `{0, …, max S}`. -/
def Simplex.subsetValue {n : ℕ} (x : Simplex F n) (S : Finset (Fin (n + 1)))
    (hS : S.Nonempty) : (stdSimplex.face.{u} S : SSet.{u}) ⟶ F.obj (x.base.obj (S.max' hS)) :=
  Subcomplex.homOfLE ((stdSimplex.face_le_face_iff _ _).2 fun i hi ↦
      Finset.mem_Iic.2 (S.le_max' i hi)) ≫
    (prefixFaceIso (S.max' hS)).inv ≫ x.value (S.max' hS)

/-- The maps on faces determined by initial-segment data satisfy the
compatibility of HTT Definition 3.2.5.2 for every inclusion of nonempty subsets. -/
theorem Simplex.subsetValue_compatible {n : ℕ} (x : Simplex F n)
    {S T : Finset (Fin (n + 1))} (hS : S.Nonempty) (hST : S ⊆ T) :
    Subcomplex.homOfLE ((stdSimplex.face_le_face_iff S T).2 hST) ≫
        x.subsetValue T (hS.mono hST) =
      x.subsetValue S hS ≫ F.map (x.base.map (homOfLE (Finset.max'_subset hS hST))) := by
  have h := Finset.max'_subset hS hST
  dsimp only [Simplex.subsetValue]
  rw [Subcomplex.homOfLE_comp_assoc,
    ← Subcomplex.homOfLE_comp (face_mono (subset_Iic_max' hS))
      (face_mono (Finset.Iic_subset_Iic.2 h)),
    Category.assoc, homOfLE_prefixFaceIso_inv_assoc h, x.compatible h]
  simp only [Category.assoc]

/-- Extend initial-segment data to all nonempty subsets. -/
def Simplex.toSubsetSimplex {n : ℕ} (x : Simplex F n) : SubsetSimplex F n where
  base := x.base
  value := x.subsetValue
  compatible := x.subsetValue_compatible

/-- The map on an initial segment, read off from data on all nonempty subsets. -/
def SubsetSimplex.prefixValue {n : ℕ} (y : SubsetSimplex F n) (j : Fin (n + 1)) :
    (Δ[j.val] : SSet.{u}) ⟶ F.obj (y.base.obj j) :=
  (prefixFaceIso j).hom ≫ y.value (Finset.Iic j) Finset.nonempty_Iic ≫
    F.map (y.base.map (homOfLE (Finset.max'_le _ _ _ fun _ hi ↦ Finset.mem_Iic.1 hi)))

/-- Initial-segment data read off from subset data satisfy the compatibility of
`RelativeNerve.Simplex`. -/
theorem SubsetSimplex.prefixValue_compatible {n : ℕ} (y : SubsetSimplex F n)
    {i j : Fin (n + 1)} (h : i ≤ j) :
    SSet.stdSimplex.map (prefixInclusion (show i.val ≤ j.val from h)) ≫ y.prefixValue j =
      y.prefixValue i ≫ F.map (y.base.map (homOfLE h)) := by
  dsimp only [SubsetSimplex.prefixValue]
  rw [← Category.assoc, ← prefixFaceIso_hom_homOfLE h, Category.assoc,
    ← Category.assoc (Subcomplex.homOfLE _),
    y.compatible Finset.nonempty_Iic (Finset.Iic_subset_Iic.2 h),
    Category.assoc, Category.assoc, Category.assoc, map_map_comp_eq]

/-- Restrict data on all nonempty subsets to the initial segments. -/
def SubsetSimplex.toSimplex {n : ℕ} (y : SubsetSimplex F n) : Simplex F n where
  base := y.base
  value := y.prefixValue
  compatible := y.prefixValue_compatible

private theorem prefixValue_subsetValue_aux {n : ℕ} (x : Simplex F n) (j k : Fin (n + 1))
    (hk : k = j) (hle : stdSimplex.face.{u} (Finset.Iic j) ≤ stdSimplex.face (Finset.Iic k))
    (g : k ⟶ j) :
    (prefixFaceIso j).hom ≫ Subcomplex.homOfLE hle ≫ (prefixFaceIso k).inv ≫ x.value k ≫
      F.map (x.base.map g) = x.value j := by
  subst hk
  rw [show Subcomplex.homOfLE hle = 𝟙 _ from rfl, Category.id_comp, Iso.hom_inv_id_assoc,
    Subsingleton.elim g (𝟙 k), x.base.map_id, F.map_id, Category.comp_id]

theorem toSimplex_toSubsetSimplex {n : ℕ} (x : Simplex F n) :
    x.toSubsetSimplex.toSimplex = x :=
  Simplex.ext_value rfl fun j ↦ heq_of_eq <| by
    change (prefixFaceIso j).hom ≫ (Subcomplex.homOfLE _ ≫ (prefixFaceIso _).inv ≫
      x.value _) ≫ F.map (x.base.map _) = x.value j
    simp only [Category.assoc]
    exact prefixValue_subsetValue_aux x j _ (max'_Iic j) _ _

theorem toSubsetSimplex_toSimplex {n : ℕ} (y : SubsetSimplex F n) :
    y.toSimplex.toSubsetSimplex = y :=
  SubsetSimplex.ext_value rfl fun S hS ↦ heq_of_eq <| by
    change Subcomplex.homOfLE _ ≫ (prefixFaceIso _).inv ≫ (prefixFaceIso _).hom ≫
      y.value _ _ ≫ F.map (y.base.map _) = y.value S hS
    rw [Iso.inv_hom_id_assoc, ← Category.assoc, y.compatible hS (subset_Iic_max' hS),
      Category.assoc, map_map_comp_eq_id, Category.comp_id]

/-- HTT Definition 3.2.5.2 versus the Book encoding: data on the initial
segments correspond bijectively to compatible data on all nonempty subsets,
with the same chain in `C`. -/
def subsetSimplexEquiv (F : C ⥤ SSet.{u}) (n : ℕ) : Simplex F n ≃ SubsetSimplex F n where
  toFun := Simplex.toSubsetSimplex
  invFun := SubsetSimplex.toSimplex
  left_inv := toSimplex_toSubsetSimplex
  right_inv := toSubsetSimplex_toSimplex

@[simp]
theorem subsetSimplexEquiv_apply_base (n : ℕ) (x : Simplex F n) :
    (subsetSimplexEquiv F n x).base = x.base :=
  rfl

@[simp]
theorem subsetSimplexEquiv_symm_apply_base (n : ℕ) (y : SubsetSimplex F n) :
    ((subsetSimplexEquiv F n).symm y).base = y.base :=
  rfl

/-- The simplicial operator `a` acts on data over all nonempty subsets. For a
subset `S` it restricts the map on the face of the image of `S`. -/
def SubsetSimplex.restrict {d e : SimplexCategory} (a : d ⟶ e) (y : SubsetSimplex F e.len) :
    SubsetSimplex F d.len where
  base := (nerve C).map a.op y.base
  value S hS := faceImageMap a S ≫ y.value (S.image a.toOrderHom) (hS.image _) ≫
    F.map (y.base.map (homOfLE (Finset.max'_image a.toOrderHom.monotone S _).le))
  compatible {S T} hS hST := by
    change Subcomplex.homOfLE _ ≫ faceImageMap a T ≫ y.value _ _ ≫ F.map (y.base.map _) =
      (faceImageMap a S ≫ y.value _ _ ≫ F.map (y.base.map _)) ≫
        F.map (y.base.map (homOfLE (a.toOrderHom.monotone (Finset.max'_subset hS hST))))
    rw [← Category.assoc, homOfLE_faceImageMap a hST, Category.assoc,
      ← Category.assoc (Subcomplex.homOfLE _),
      y.compatible (hS.image _) (Finset.image_subset_image hST)]
    simp only [Category.assoc]
    exact congrArg (faceImageMap a S ≫ ·) (congrArg (y.value _ _ ≫ ·)
      (map_map_comp_eq F y.base _ _ _ _))

private theorem prefixRestriction_faceImageMap_aux {d e : SimplexCategory} (a : d ⟶ e)
    (S : Finset (Fin (d.len + 1))) (hS : S.Nonempty) :
    Subcomplex.homOfLE (face_mono.{u} (subset_Iic_max' hS)) ≫ (prefixFaceIso (S.max' hS)).inv ≫
        stdSimplex.map (prefixRestriction a (S.max' hS)) =
      faceImageMap a S ≫
        Subcomplex.homOfLE (face_mono (Finset.image_subset_iff.2 fun i hi ↦
          Finset.mem_Iic.2 (a.toOrderHom.monotone (S.le_max' i hi)))) ≫
        (prefixFaceIso (a.toOrderHom (S.max' hS))).inv := by
  rw [← cancel_mono ((prefixFaceIso (a.toOrderHom (S.max' hS))).hom ≫
    (stdSimplex.face (Finset.Iic (a.toOrderHom (S.max' hS)))).ι)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Subcomplex.homOfLE_ι, faceImageMap_ι]
  rw [prefixFaceIso_hom_ι, ← Functor.map_comp, prefixRestriction_comp_inclusion,
    Functor.map_comp, ← prefixFaceIso_hom_ι_assoc, Iso.inv_hom_id_assoc,
    Subcomplex.homOfLE_ι_assoc]

private theorem subsetValue_restrict_aux {d e : SimplexCategory} (a : d ⟶ e)
    (x : Simplex F e.len) (S : Finset (Fin (d.len + 1))) (hS : S.Nonempty)
    (K : Fin (e.len + 1)) (hK : K = a.toOrderHom (S.max' hS))
    (hle : stdSimplex.face.{u} (S.image a.toOrderHom) ≤ stdSimplex.face (Finset.Iic K))
    (g : K ⟶ a.toOrderHom (S.max' hS)) :
    faceImageMap a S ≫ (Subcomplex.homOfLE hle ≫ (prefixFaceIso K).inv ≫ x.value K) ≫
        F.map (x.base.map g) =
      Subcomplex.homOfLE (face_mono.{u} (subset_Iic_max' hS)) ≫
        (prefixFaceIso (S.max' hS)).inv ≫
          stdSimplex.map (prefixRestriction a (S.max' hS)) ≫
            x.value (a.toOrderHom (S.max' hS)) := by
  subst hK
  rw [Subsingleton.elim g (𝟙 _), x.base.map_id, F.map_id, Category.comp_id, ← Category.assoc,
    ← Category.assoc, ← Category.assoc, Category.assoc (faceImageMap a S),
    ← prefixRestriction_faceImageMap_aux]
  simp only [Category.assoc]

/-- Extending initial-segment data to all nonempty subsets commutes with the
simplicial operators. -/
theorem toSubsetSimplex_restrict {d e : SimplexCategory} (a : d ⟶ e) (x : Simplex F e.len) :
    (x.restrict a).toSubsetSimplex = x.toSubsetSimplex.restrict a :=
  SubsetSimplex.ext_value rfl fun S hS ↦ heq_of_eq <| by
    change Subcomplex.homOfLE _ ≫ (prefixFaceIso _).inv ≫
        (SSet.stdSimplex.map (prefixRestriction a (S.max' hS)) ≫
          x.value (a.toOrderHom (S.max' hS))) =
      faceImageMap a S ≫ (Subcomplex.homOfLE _ ≫ (prefixFaceIso _).inv ≫ x.value _) ≫
        F.map (x.base.map _)
    exact (subsetValue_restrict_aux a x S hS _
      (Finset.max'_image a.toOrderHom.monotone S _) _ _).symm

/-- Restriction of subset data along the identity is the identity. -/
theorem SubsetSimplex.restrict_id (d : SimplexCategory) (y : SubsetSimplex F d.len) :
    y.restrict (𝟙 d) = y := by
  obtain ⟨x, rfl⟩ := (subsetSimplexEquiv F d.len).surjective y
  change x.toSubsetSimplex.restrict (𝟙 d) = x.toSubsetSimplex
  rw [← toSubsetSimplex_restrict, Simplex.restrict_id]

/-- Restriction of subset data along a composite is successive restriction. -/
theorem SubsetSimplex.restrict_comp {d e r : SimplexCategory} (a : d ⟶ e) (b : e ⟶ r)
    (y : SubsetSimplex F r.len) : y.restrict (a ≫ b) = (y.restrict b).restrict a := by
  obtain ⟨x, rfl⟩ := (subsetSimplexEquiv F r.len).surjective y
  change x.toSubsetSimplex.restrict (a ≫ b) = (x.toSubsetSimplex.restrict b).restrict a
  rw [← toSubsetSimplex_restrict, ← toSubsetSimplex_restrict, ← toSubsetSimplex_restrict,
    Simplex.restrict_comp]

end RelativeNerve

open RelativeNerve

variable {C : Type u} [SmallCategory C]

/-- The relative nerve built from data on all nonempty subsets, as printed in
HTT Definition 3.2.5.2. -/
def subsetRelativeNerve (F : C ⥤ SSet.{u}) : SSet.{u} where
  obj d := SubsetSimplex F d.unop.len
  map a := ↾fun y ↦ y.restrict a.unop
  map_id d := ConcreteCategory.hom_ext _ _ fun y ↦ SubsetSimplex.restrict_id d.unop y
  map_comp a b := ConcreteCategory.hom_ext _ _ fun y ↦ SubsetSimplex.restrict_comp b.unop a.unop y

/-- The projection of the subset-data relative nerve to the ordinary nerve. -/
def subsetRelativeNerveProjection (F : C ⥤ SSet.{u}) : subsetRelativeNerve F ⟶ nerve C where
  app _ := ↾fun y ↦ y.base
  naturality _ _ _ := rfl

/-- The Book's initial-segment relative nerve is isomorphic to the relative
nerve of HTT Definition 3.2.5.2 built from all nonempty subsets. -/
def relativeNerveSubsetIso (F : C ⥤ SSet.{u}) : relativeNerve F ≅ subsetRelativeNerve F :=
  NatIso.ofComponents (fun d ↦ (subsetSimplexEquiv F d.unop.len).toIso) fun {d e} a ↦ by
    apply ConcreteCategory.hom_ext
    intro x
    exact toSubsetSimplex_restrict a.unop x

@[reassoc (attr := simp)]
theorem relativeNerveSubsetIso_hom_projection (F : C ⥤ SSet.{u}) :
    (relativeNerveSubsetIso F).hom ≫ subsetRelativeNerveProjection F = relativeNerveProjection F :=
  rfl

end

end HigherToposTheory
