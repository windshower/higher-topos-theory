module

public import HigherToposTheory.Chapter3.RelativeNerve
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Elements

/-!
# The left adjoint to the relative nerve

We construct the adjunction of [HTT Remark 3.2.5.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=214)
on the slice over the
ordinary nerve. In degree `n` the value of the left adjoint at `c` is the type
of pairs of a simplex of `X` and an arrow from its last indexing vertex to
`c`. We keep the base chain as an explicit representative to make restriction
and the maps over the base act without transports.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

namespace RelativeNerve

variable {C : Type u} [SmallCategory C]

/-- The arrow of last vertices induced by a map of indexing simplices. -/
def lastVertexHom {d e : SimplexCategory} (a : d ⟶ e)
    {σ : ComposableArrows C d.len} (τ : ComposableArrows C e.len)
    (h : (nerve C).map a.op τ = σ) :
    σ.obj (Fin.last _) ⟶ τ.obj (Fin.last _) :=
  eqToHom (congrArg (fun σ : ComposableArrows C d.len ↦ σ.obj (Fin.last _)) h.symm) ≫
    τ.map (homOfLE (Fin.le_last (a.toOrderHom (Fin.last _))))

private theorem lastVertexHom_comp {d e r : SimplexCategory} (a : d ⟶ e) (b : e ⟶ r)
    {ρ : ComposableArrows C d.len} {σ : ComposableArrows C e.len}
    (τ : ComposableArrows C r.len) (ha : (nerve C).map a.op σ = ρ)
    (hb : (nerve C).map b.op τ = σ) :
    lastVertexHom (a ≫ b) τ (show (nerve C).map (a ≫ b).op τ = ρ from
      (congrArg (fun s ↦ (nerve C).map a.op s) hb).trans ha) =
        lastVertexHom a σ ha ≫ lastVertexHom b τ hb := by
  subst ρ
  subst σ
  change 𝟙 _ ≫ τ.map (homOfLE _) =
    (𝟙 _ ≫ τ.map (homOfLE _)) ≫ (𝟙 _ ≫ τ.map (homOfLE _))
  rw [Category.id_comp, Category.id_comp, Category.id_comp]
  exact τ.map_comp _ _

/-- The last vertex functor on the category of simplices of the ordinary nerve. -/
def lastVertex : (nerve C).Elementsᵒᵖ ⥤ C where
  obj s := s.unop.val.obj (Fin.last s.unop.obj.unop.len)
  map f := lastVertexHom f.unop.hom.unop _ f.unop.map_val
  map_id s := (Category.id_comp _).trans (s.unop.val.map_id _)
  map_comp f g := by exact lastVertexHom_comp _ _ _ f.unop.map_val g.unop.map_val

/-- A simplex of the free diagram at `c`. The chain `base` is fixed by
`over`, which identifies it with the image of `simplex` in the ordinary nerve. -/
structure LeftAdjointSimplex (X : Over (nerve C)) (c : C) (d : SimplexCategoryᵒᵖ) where
  simplex : X.left.obj d
  base : ComposableArrows C d.unop.len
  over : X.hom.app d simplex = base
  hom : base.obj (Fin.last d.unop.len) ⟶ c

namespace LeftAdjointSimplex

variable {X Y : Over (nerve C)} {c c' : C} {d e : SimplexCategoryᵒᵖ}

private theorem ext_data {s t : LeftAdjointSimplex X c d} (h : s.simplex = t.simplex)
    (hb : s.base = t.base) (hh : HEq s.hom t.hom) : s = t := by
  cases s
  cases t
  cases h
  cases hb
  cases hh
  rfl

/-- The degreewise representation by a simplex and an arrow out of its last vertex. -/
def equiv :
    LeftAdjointSimplex X c d ≃
      Σ x : X.left.obj d, (X.hom.app d x).obj (Fin.last d.unop.len) ⟶ c where
  toFun s := ⟨s.simplex, eqToHom (congrArg (fun σ : (nerve C).obj d ↦
    σ.obj (Fin.last _)) s.over) ≫ s.hom⟩
  invFun s := ⟨s.1, X.hom.app d s.1, rfl, s.2⟩
  left_inv := by
    rintro ⟨x, σ, h, f⟩
    subst σ
    simp
  right_inv := by
    rintro ⟨x, f⟩
    simp

/-- The arrow of last vertices induced by a simplicial operator on a base chain. -/
def lastMap (a : d ⟶ e) (σ : (nerve C).obj d) :
    ((nerve C).map a σ).obj (Fin.last e.unop.len) ⟶ σ.obj (Fin.last d.unop.len) :=
  (lastVertex (C := C)).map
    (show (nerve C).elementsMk d σ ⟶ (nerve C).elementsMk e ((nerve C).map a σ)
      from ⟨a, rfl⟩).op

theorem lastMap_eq (a : d ⟶ e) (σ : (nerve C).obj d) :
    lastMap a σ = σ.map (homOfLE (Fin.le_last (a.unop.toOrderHom (Fin.last _)))) :=
  Category.id_comp _

private theorem lastMap_id (σ : (nerve C).obj d) : lastMap (𝟙 d) σ = 𝟙 _ :=
  (lastVertex (C := C)).map_id (op ((nerve C).elementsMk d σ))

private theorem lastMap_comp {k : SimplexCategoryᵒᵖ} (a : d ⟶ e) (b : e ⟶ k)
    (σ : (nerve C).obj d) :
    lastMap (a ≫ b) σ = lastMap b ((nerve C).map a σ) ≫ lastMap a σ :=
  (lastVertex (C := C)).map_comp
    (show (nerve C).elementsMk e ((nerve C).map a σ) ⟶
      (nerve C).elementsMk k ((nerve C).map b ((nerve C).map a σ)) from ⟨b, rfl⟩).op
    (show (nerve C).elementsMk d σ ⟶ (nerve C).elementsMk e ((nerve C).map a σ)
      from ⟨a, rfl⟩).op

/-- Simplicial restriction precomposes the arrow with the arrow of last vertices. -/
def restrict (a : d ⟶ e) (s : LeftAdjointSimplex X c d) :
    LeftAdjointSimplex X c e where
  simplex := X.left.map a s.simplex
  base := (nerve C).map a s.base
  over := (X.hom.naturality_apply a s.simplex).trans
    (congrArg (fun σ ↦ (nerve C).map a σ) s.over)
  hom := lastMap a s.base ≫ s.hom

/-- In the pair representation, restriction transports along the last-vertex arrow
of the simplex map over the base. -/
theorem equiv_restrict (a : d ⟶ e) (x : X.left.obj d)
    (f : (X.hom.app d x).obj (Fin.last d.unop.len) ⟶ c) :
    equiv ((equiv.symm ⟨x, f⟩).restrict a) =
      ⟨X.left.map a x, lastVertexHom a.unop (X.hom.app d x)
        (X.hom.naturality_apply a x).symm ≫ f⟩ := by
  dsimp only [equiv, Equiv.coe_fn_mk, Equiv.symm_mk, restrict, lastVertexHom]
  rw [lastMap_eq]
  erw [Category.assoc]
  rfl

/-- The indexing category acts by postcomposition. -/
def postcomp (f : c ⟶ c') (s : LeftAdjointSimplex X c d) : LeftAdjointSimplex X c' d :=
  { s with hom := s.hom ≫ f }

/-- A slice morphism acts on the input simplex and preserves the base chain. -/
def map (f : X ⟶ Y) (s : LeftAdjointSimplex X c d) : LeftAdjointSimplex Y c d where
  simplex := f.left.app d s.simplex
  base := s.base
  over := (congrArg (fun g : X.left ⟶ nerve C ↦ g.app d s.simplex) (Over.w f)).trans s.over
  hom := s.hom

end LeftAdjointSimplex

open LeftAdjointSimplex in
/-- The free simplicial diagram on a simplicial set over `nerve C`. -/
def leftAdjointObj (X : Over (nerve C)) : C ⥤ SSet.{u} where
  obj c :=
    { obj d := LeftAdjointSimplex X c d
      map a := ↾restrict a
      map_id d := by
        apply ConcreteCategory.hom_ext
        intro s
        refine ext_data ?_ rfl (heq_of_eq ?_)
        · change X.left.map (𝟙 d) s.simplex = s.simplex
          simp
        · change lastMap (𝟙 d) s.base ≫ s.hom = _
          exact (congrArg (· ≫ s.hom) (lastMap_id s.base)).trans (Category.id_comp _)
      map_comp a b := by
        apply ConcreteCategory.hom_ext
        intro s
        refine ext_data ?_ rfl (heq_of_eq ?_)
        · change X.left.map (a ≫ b) s.simplex = X.left.map b (X.left.map a s.simplex)
          simp
        · change lastMap (a ≫ b) s.base ≫ s.hom =
            lastMap b ((nerve C).map a s.base) ≫ lastMap a s.base ≫ s.hom
          exact (congrArg (· ≫ s.hom) (lastMap_comp a b s.base)).trans (Category.assoc _ _ _) }
  map f :=
    { app _ := ↾postcomp f
      naturality a b g := by
        apply ConcreteCategory.hom_ext
        intro s
        exact ext_data rfl rfl (heq_of_eq (Category.assoc _ _ _)) }
  map_id c := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro s
    exact ext_data rfl rfl (heq_of_eq (Category.comp_id _))
  map_comp f g := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro s
    exact ext_data rfl rfl (heq_of_eq (Category.assoc _ _ _).symm)

open LeftAdjointSimplex in
/-- The left adjoint functor on the literal slice over the ordinary nerve. -/
def leftAdjointFunctor : Over (nerve C) ⥤ (C ⥤ SSet.{u}) where
  obj := leftAdjointObj
  map f :=
    { app c :=
        { app _ := ↾LeftAdjointSimplex.map f
          naturality a b g := by
            apply ConcreteCategory.hom_ext
            intro s
            refine ext_data ?_ rfl HEq.rfl
            exact f.left.naturality_apply g s.simplex }
      naturality _ _ _ := rfl }
  map_id X := rfl
  map_comp f g := rfl

section Unit

variable (X : Over (nerve C)) {d e : SimplexCategory}

/-- The generator associated to a prefix, with the identity arrow out of its last vertex. -/
def prefixGenerator (x : X.left.obj (op d)) (σ : ComposableArrows C d.len)
    (hx : X.hom.app (op d) x = σ) (j : Fin (d.len + 1)) :
    LeftAdjointSimplex X (σ.obj j) (op ⦋j.val⦌) where
  simplex := X.left.map (prefixInclusion (Nat.le_of_lt_succ j.isLt)).op x
  base := (nerve C).map (prefixInclusion (Nat.le_of_lt_succ j.isLt)).op σ
  over := (X.hom.naturality_apply _ x).trans (congrArg (fun t ↦ (nerve C).map _ t) hx)
  hom := 𝟙 _

private theorem prefixInclusion_self (n : ℕ) : prefixInclusion (le_refl n) = 𝟙 ⦋n⦌ := by
  ext l : 3
  rfl

private theorem prefixRestriction_last (a : d ⟶ e) :
    prefixRestriction a (Fin.last d.len) ≫
      prefixInclusion (Nat.le_of_lt_succ (a.toOrderHom (Fin.last d.len)).isLt) = a := by
  rw [prefixRestriction_comp_inclusion, prefixInclusion_self, Category.id_comp]

private theorem prefixRestriction_prefix_last {n : ℕ} (j : Fin (n + 1)) :
    prefixRestriction (prefixInclusion (Nat.le_of_lt_succ j.isLt)) (Fin.last j.val) =
      𝟙 ⦋j.val⦌ := by
  ext l : 3
  rfl

private theorem prefixGenerator_compatible (x : X.left.obj (op d))
    (σ : ComposableArrows C d.len) (hx : X.hom.app (op d) x = σ)
    {i j : Fin (d.len + 1)} (h : i ≤ j) :
    (prefixGenerator X x σ hx j).restrict (prefixInclusion h).op =
      (prefixGenerator X x σ hx i).postcomp (σ.map (homOfLE h)) := by
  refine LeftAdjointSimplex.ext_data ?_ rfl ?_
  · change X.left.map (prefixInclusion h).op (X.left.map (prefixInclusion _).op x) =
      X.left.map (prefixInclusion _).op x
    rw [← comp_apply, ← Functor.map_comp, ← op_comp, prefixInclusion_comp]
  · apply heq_of_eq
    change LeftAdjointSimplex.lastMap (prefixInclusion h).op
      ((nerve C).map (prefixInclusion (Nat.le_of_lt_succ j.isLt)).op σ) ≫ 𝟙 _ =
        𝟙 _ ≫ σ.map (homOfLE h)
    rw [LeftAdjointSimplex.lastMap_eq]
    change σ.map (homOfLE h) ≫ 𝟙 _ = 𝟙 _ ≫ σ.map (homOfLE h)
    rw [Category.comp_id, Category.id_comp]

/-- The relative simplex giving the unit on a simplex of the input. -/
def unitSimplex (x : X.left.obj (op d)) (σ : ComposableArrows C d.len)
    (hx : X.hom.app (op d) x = σ) : Simplex (leftAdjointObj X) d.len where
  base := σ
  value j := SSet.yonedaEquiv.symm (prefixGenerator X x σ hx j)
  compatible {i j} h := by
    erw [SSet.yonedaEquiv_symm_naturality_left, SSet.yonedaEquiv_symm_comp]
    exact congrArg SSet.yonedaEquiv.symm (prefixGenerator_compatible X x σ hx h)

private theorem unitSimplex_restrict (a : d ⟶ e) (x : X.left.obj (op e))
    (σ : ComposableArrows C e.len) (hx : X.hom.app (op e) x = σ) :
    unitSimplex X (X.left.map a.op x) ((nerve C).map a.op σ)
        ((X.hom.naturality_apply a.op x).trans (congrArg (fun t ↦ (nerve C).map a.op t) hx)) =
      (unitSimplex X x σ hx).restrict a := by
  refine Simplex.ext_value rfl fun j ↦ heq_of_eq ?_
  change SSet.yonedaEquiv.symm _ = SSet.stdSimplex.map (prefixRestriction a j) ≫
    SSet.yonedaEquiv.symm _
  erw [SSet.yonedaEquiv_symm_naturality_left]
  congr 1
  refine LeftAdjointSimplex.ext_data ?_ rfl ?_
  · change X.left.map (prefixInclusion _).op (X.left.map a.op x) =
      X.left.map (prefixRestriction a j).op (X.left.map (prefixInclusion _).op x)
    simp only [← comp_apply, ← Functor.map_comp, ← op_comp,
      prefixRestriction_comp_inclusion]
  · apply heq_of_eq
    change 𝟙 _ = LeftAdjointSimplex.lastMap (prefixRestriction a j).op
      ((nerve C).map (prefixInclusion (Nat.le_of_lt_succ (a.toOrderHom j).isLt)).op σ) ≫ 𝟙 _
    rw [LeftAdjointSimplex.lastMap_eq]
    change 𝟙 _ = σ.map (𝟙 (a.toOrderHom j)) ≫ 𝟙 _
    rw [Category.comp_id, σ.map_id]

private theorem unitSimplex_congr (x : X.left.obj (op d)) {σ τ : ComposableArrows C d.len}
    (hx : X.hom.app (op d) x = σ) (hy : X.hom.app (op d) x = τ) (h : σ = τ) :
    unitSimplex X x σ hx = unitSimplex X x τ hy := by
  cases h
  rfl

/-- The underlying simplicial map of the unit into the original relative nerve. -/
def unitMap : X.left ⟶ relativeNerve (leftAdjointObj X) where
  app d := ↾fun x ↦ unitSimplex X x (X.hom.app d x) rfl
  naturality {d e} a := by
    apply ConcreteCategory.hom_ext
    intro x
    change unitSimplex X (X.left.map a x) _ rfl = (unitSimplex X x _ rfl).restrict a.unop
    exact (unitSimplex_congr X _ rfl _ (X.hom.naturality_apply a x)).trans
      (unitSimplex_restrict X a.unop x _ rfl)

@[reassoc (attr := simp)]
theorem unitMap_projection :
    unitMap X ≫ relativeNerveProjection (leftAdjointObj X) = X.hom := rfl

/-- The natural unit on the literal slice. -/
def leftAdjointUnit :
    𝟭 (Over (nerve C)) ⟶ leftAdjointFunctor ⋙ relativeNerveFunctor where
  app X := Over.homMk (unitMap X) (unitMap_projection X)
  naturality {X Y} f := by
    apply Over.OverMorphism.ext
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro x
    change unitSimplex Y (f.left.app d x) _ rfl =
      (relativeNerveMap (leftAdjointFunctor.map f)).app d (unitSimplex X x _ rfl)
    have h := congrArg (fun g : X.left ⟶ nerve C ↦ g.app d x) (Over.w f)
    change Y.hom.app d (f.left.app d x) = X.hom.app d x at h
    refine (unitSimplex_congr Y _ rfl h h).trans ?_
    refine Simplex.ext_value rfl fun j ↦ heq_of_eq ?_
    change SSet.yonedaEquiv.symm _ = SSet.yonedaEquiv.symm _ ≫
      (leftAdjointFunctor.map f).app _
    erw [SSet.yonedaEquiv_symm_comp]
    congr 1
    refine LeftAdjointSimplex.ext_data ?_ rfl HEq.rfl
    exact (f.left.naturality_apply _ x).symm

end Unit

section Counit

variable {F G : C ⥤ SSet.{u}} {c : C} {d e : SimplexCategory}

/-- The counit evaluates the last value and transports it along the given arrow. -/
def counitValue
    (s : LeftAdjointSimplex (relativeNerveFunctor.obj F) c (op d)) :
    (F.obj c).obj (op d) :=
  (F.map (eqToHom (congrArg (fun σ : ComposableArrows C d.len ↦
    σ.obj (Fin.last _)) s.over) ≫ s.hom)).app _
    (SSet.yonedaEquiv (s.simplex.value (Fin.last _)))

theorem counitValue_mk (s : Simplex F d.len) (f : s.base.obj (Fin.last _) ⟶ c) :
    counitValue (⟨s, s.base, rfl, f⟩ :
      LeftAdjointSimplex (relativeNerveFunctor.obj F) c (op d)) =
    (F.map f).app _ (SSet.yonedaEquiv (s.value (Fin.last _))) := by
  change (F.map (𝟙 _ ≫ f)).app _ _ = _
  rw [Category.id_comp]
  rfl

private theorem lastValue_restrict (a : d ⟶ e) (s : Simplex F e.len) :
    (F.obj (s.base.obj (Fin.last e.len))).map a.op
        (SSet.yonedaEquiv (s.value (Fin.last e.len))) =
      (F.map (s.base.map (homOfLE (Fin.le_last (a.toOrderHom (Fin.last d.len)))))).app _
        (SSet.yonedaEquiv ((s.restrict a).value (Fin.last d.len))) := by
  rw [SSet.yonedaEquiv_naturality]
  erw [← SSet.yonedaEquiv_comp]
  apply congrArg SSet.yonedaEquiv
  change SSet.stdSimplex.map a ≫ s.value (Fin.last e.len) =
    (SSet.stdSimplex.map (prefixRestriction a (Fin.last d.len)) ≫
      s.value (a.toOrderHom (Fin.last d.len))) ≫ F.map _
  rw [Category.assoc, ← s.compatible (Fin.le_last (a.toOrderHom (Fin.last d.len))),
    ← Category.assoc, ← Functor.map_comp, prefixRestriction_last]

/-- The counit on a diagram evaluated using the original relative nerve. -/
def counitMap (F : C ⥤ SSet.{u}) :
    leftAdjointObj (relativeNerveFunctor.obj F) ⟶ F where
  app c :=
    { app d := ↾counitValue
      naturality {d e} a := by
        apply ConcreteCategory.hom_ext
        rintro ⟨s, σ, hs, f⟩
        change s.base = σ at hs
        subst σ
        change counitValue (LeftAdjointSimplex.restrict a ⟨s, s.base, rfl, f⟩) =
          (F.obj c).map a (counitValue ⟨s, s.base, rfl, f⟩)
        change counitValue ⟨s.restrict a.unop, (s.restrict a.unop).base, rfl,
          LeftAdjointSimplex.lastMap a s.base ≫ f⟩ = _
        erw [counitValue_mk, counitValue_mk, LeftAdjointSimplex.lastMap_eq]
        erw [Functor.map_comp, NatTrans.comp_app, comp_apply,
          ← (F.map f).naturality_apply, lastValue_restrict]
        rfl }
  naturality {c c'} g := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨s, σ, hs, f⟩
    change s.base = σ at hs
    subst σ
    change counitValue ⟨s, s.base, rfl, f ≫ g⟩ =
      (F.map g).app d (counitValue ⟨s, s.base, rfl, f⟩)
    erw [counitValue_mk, counitValue_mk, Functor.map_comp, NatTrans.comp_app, comp_apply]

/-- The natural counit for the original action on diagram morphisms. -/
def leftAdjointCounit :
    relativeNerveFunctor (C := C) ⋙ leftAdjointFunctor ⟶ 𝟭 (C ⥤ SSet.{u}) where
  app F := counitMap F
  naturality {F G} η := by
    apply NatTrans.ext
    funext c
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨s, σ, hs, f⟩
    change s.base = σ at hs
    subst σ
    change counitValue ⟨(relativeNerveMap η).app d s, s.base, rfl, f⟩ =
      (η.app c).app d (counitValue ⟨s, s.base, rfl, f⟩)
    erw [counitValue_mk, counitValue_mk]
    change (G.map f).app d (SSet.yonedaEquiv (s.value (Fin.last d.unop.len) ≫ η.app _)) = _
    erw [SSet.yonedaEquiv_comp, ← comp_apply, ← NatTrans.comp_app, ← η.naturality,
      NatTrans.comp_app, comp_apply]

end Counit

private theorem prefixGenerator_last (X : Over (nerve C)) {d : SimplexCategory}
    (x : X.left.obj (op d)) (σ : ComposableArrows C d.len) (hx : X.hom.app (op d) x = σ) :
    prefixGenerator X x σ hx (Fin.last d.len) =
      (⟨x, σ, hx, 𝟙 _⟩ : LeftAdjointSimplex X (σ.obj (Fin.last d.len)) (op d)) := by
  refine LeftAdjointSimplex.ext_data ?_ rfl HEq.rfl
  change X.left.map (prefixInclusion (le_refl d.len)).op x = x
  simp [prefixInclusion_self]

private theorem counitValue_prefixGenerator {F : C ⥤ SSet.{u}} {d : SimplexCategory}
    (s : Simplex F d.len) (j : Fin (d.len + 1)) :
    counitValue (prefixGenerator (relativeNerveFunctor.obj F) s s.base rfl j) =
      SSet.yonedaEquiv (s.value j) := by
  let a := prefixInclusion (Nat.le_of_lt_succ j.isLt)
  change counitValue ⟨s.restrict a, (s.restrict a).base, rfl, 𝟙 _⟩ = _
  erw [counitValue_mk, F.map_id]
  change SSet.yonedaEquiv (SSet.stdSimplex.map (prefixRestriction a (Fin.last j.val)) ≫
    s.value j) = _
  rw [prefixRestriction_prefix_last]
  erw [SSet.stdSimplex.map_id, Category.id_comp]

/-- The adjunction of HTT Remark 3.2.5.5 with the original relative nerve functor. -/
def adjunction : leftAdjointFunctor (C := C) ⊣ relativeNerveFunctor where
  unit := leftAdjointUnit
  counit := leftAdjointCounit
  left_triangle_components X := by
    apply NatTrans.ext
    funext c
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨x, σ, hx, f⟩
    subst σ
    let s := unitSimplex X x (X.hom.app d x) rfl
    change counitValue (⟨s, s.base, rfl, f⟩ :
      LeftAdjointSimplex (relativeNerveFunctor.obj (leftAdjointObj X)) c d) = _
    erw [counitValue_mk]
    change LeftAdjointSimplex.postcomp f (SSet.yonedaEquiv
      (X := (leftAdjointObj X).obj (s.base.obj (Fin.last d.unop.len)))
      (SSet.yonedaEquiv.symm (prefixGenerator X x (X.hom.app d x) rfl (Fin.last d.unop.len)))) = _
    erw [Equiv.apply_symm_apply, prefixGenerator_last]
    exact LeftAdjointSimplex.ext_data rfl rfl (heq_of_eq (Category.id_comp _))
  right_triangle_components F := by
    apply Over.OverMorphism.ext
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro s
    refine Simplex.ext_value rfl fun j ↦ heq_of_eq ?_
    change SSet.yonedaEquiv.symm
        (prefixGenerator (relativeNerveFunctor.obj F) s s.base rfl j) ≫ (counitMap F).app _ =
      s.value j
    erw [SSet.yonedaEquiv_symm_comp]
    change SSet.yonedaEquiv.symm (counitValue _) = _
    erw [counitValue_prefixGenerator, Equiv.symm_apply_apply]

end RelativeNerve

end

end HigherToposTheory
