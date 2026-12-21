module

public import HigherToposTheory.Chapter7.CoveringNerveSheafCriterion
public import HigherToposTheory.Chapter7.RealizedCoveringNerve
public import HigherToposTheory.Chapter1.RealizedKanComparison

import all HigherToposTheory.Chapter7.RealizedCoveringNerve
import all HigherToposTheory.Chapter7.CoveringNerveSheafCriterion
import all HigherToposTheory.Chapter7.CoveringNervePresheaf
import all HigherToposTheory.Chapter7.RelativeSingularPresheaf
import HigherToposTheory.Chapter1.RealizedStandardProducts
import Mathlib.Topology.CompactOpen

/-!
# The sheaf of relative singular sections

[HTT Proposition 7.1.3.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=715),
April 2017, p. 697.
-/

public section

open CategoryTheory Convexity HomotopicalAlgebra MonoidalCategory Opposite
  Set SSet TopologicalSpace Topology
open scoped Simplicial unitInterval SSet.modelCategoryQuillen

set_option backward.isDefEq.respectTransparency false
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse simplicialHomotopyOfCylinder)

universe u

namespace HigherToposTheory

noncomputable section

variable {X : TopCat.{u}} {B : Set (Opens X)}

local notation "Simplex" n:arg => StdSimplex ℝ (Fin (SimplexCategory.len n + 1))

/-- Relative singular sections restricted to the chosen opens. -/
abbrev relativeSingularBasisPresheaf (B : Set (Opens X)) (p : Over X) :=
  (RelativeRealization.inclusion B).op ⋙ relativeSingularPresheaf p

open CartesianMonoidalCategory (fst)
attribute [local instance] kanQuillenModelCategory projectiveKanQuillenModelCategory

private def evaluateRealization {K : SSet.{u}} {p : Over X} {U : Opens X}
    (α : K ⟶ relativeSingularSet p U) (z : U × |K|) : p.left :=
  ((sSetTopAdj.homEquiv K p.left).symm (α ≫ relativeSingularEvaluate p U z.1)) z.2

private theorem evaluateRealization_point {K : SSet.{u}} {p : Over X} {U : Opens X}
    (α : K ⟶ relativeSingularSet p U) (x : U) {d : ℕ} (b : K _⦋d⦌)
    (t : Simplex ⦋d⦌) :
    evaluateRealization α (x, realizationPoint b t) = (α.app (op ⦋d⦌) b).val (x, t) := by
  unfold evaluateRealization
  rw [realizationPoint_homEquiv_apply, Equiv.apply_symm_apply]
  change (p.left.toSSetObjEquiv _) ((p.left.toSSetObjEquiv _).symm _) t = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- The finite simplex charts give joint continuity with an arbitrary open parameter. -/
private theorem continuous_evaluateRealization {K : SSet.{u}} [K.Finite] [T2Space |K|]
    {p : Over X} {U : Opens X} (α : K ⟶ relativeSingularSet p U) :
    Continuous (evaluateRealization α) := by
  let leg (b : K.N) := realizationPoint b.simplex
  let q : (Σ b : K.N, Simplex ⦋b.dim⦌) → |K| := fun z ↦ leg z.1 z.2
  have hq : Continuous q := continuous_sigma fun b ↦ continuous_realizationPoint b.simplex
  have hsurj : Function.Surjective q := by
    intro z
    obtain ⟨b, t, h⟩ := exists_nonDegenerate_realizationPoint z
    exact ⟨⟨b, t⟩, h⟩
  have hp : IsProperMap q := isProperMap_iff_isClosedMap_and_compact_fibers.2
    ⟨hq, hq.isClosedMap, fun _ ↦ (isClosed_singleton.preimage hq).isCompact⟩
  have hprod : IsQuotientMap (Prod.map (id : U → U) q) :=
    (isProperMap_id.prodMap hp).isClosedMap.isQuotientMap
      (continuous_id.prodMap hq) (Function.Surjective.prodMap Function.surjective_id hsurj)
  rw [hprod.continuous_iff]
  let e : (Σ b : K.N, Simplex ⦋b.dim⦌ × U) ≃ₜ U × (Σ b : K.N, Simplex ⦋b.dim⦌) :=
    Homeomorph.sigmaProdDistrib.symm.trans (Homeomorph.prodComm _ _)
  apply e.comp_continuous_iff'.1
  change Continuous fun z : (Σ b : K.N, Simplex ⦋b.dim⦌ × U) ↦
    evaluateRealization α (z.2.2, realizationPoint z.1.simplex z.2.1)
  apply continuous_sigma
  intro b
  exact ((α.app (op ⦋b.dim⦌) b.simplex).val.continuous.comp continuous_swap).congr
    (fun z ↦ (evaluateRealization_point α z.2 b.simplex z.1).symm)

private theorem stdSimplex_objEquiv_map {d m n : SimplexCategory} (k : m ⟶ n)
    (a : (stdSimplex.{u}.obj m).obj (op d)) :
    stdSimplex.objEquiv ((stdSimplex.map k).app (op d) a) = stdSimplex.objEquiv a ≫ k :=
  rfl

namespace RelativeRealization

variable (F : Bᵒᵖ ⥤ SSet.{u})

private abbrev tensor (n : SimplexCategory) := presheafTensor F (stdSimplex.obj n)

private theorem quotient_continuous {T : Type*} [TopologicalSpace T] {f : Space F → T}
    (h : ∀ V n a, Continuous (f ∘ ι F V n a)) : Continuous f :=
  isQuotientMap_quot_mk.continuous_iff.mpr (continuous_sigma fun j ↦ h j.1 j.2.1 j.2.2)

private theorem quotient_ext {T : Type*} {f g : Space F → T}
    (h : ∀ V n a z, f (ι F V n a z) = g (ι F V n a z)) (y : Space F) : f y = g y := by
  induction y using Quot.ind with
  | _ y => exact h y.1.1 y.1.2.1 y.1.2.2 y.2

private def tensorCoordinates (n : SimplexCategory) : C(Space (tensor F n), Space F × Simplex n) := by
  let g (z : Cells (tensor F n)) : Space F × Simplex n :=
    (ι F z.1.1 z.1.2.1 z.1.2.2.1 z.2,
      z.2.2.map (stdSimplex.objEquiv z.1.2.2.2).toOrderHom)
  let f : Space (tensor F n) → Space F × Simplex n := Quot.lift g (by
    rintro _ _ (⟨k, m, a, x, t⟩ | ⟨V, k, a, x, t⟩)
    · exact Prod.ext (ι_restrict F k m a.1 x t) rfl
    · refine Prod.ext (ι_simplex F V k a.1 x t) ?_
      dsimp only [g, cell, presheafTensor]
      rw [StdSimplex.map_map]
      rfl)
  refine ⟨f, quotient_continuous _ ?_⟩
  intro V m a
  exact (ι F V m a.1).continuous.prodMk
    ((StdSimplex.continuous_map ℝ (stdSimplex.objEquiv a.2).toOrderHom).comp continuous_snd)

@[simp] private theorem tensorCoordinates_ι (n : SimplexCategory) (V : B) (m : SimplexCategory)
    (a : (F.obj (op V)).obj (op m)) (b : (stdSimplex.{u}.obj n).obj (op m))
    (z : V.1 × Simplex m) :
    tensorCoordinates F n (ι (tensor F n) V m (a, b) z) =
      (ι F V m a z, z.2.map (stdSimplex.objEquiv b).toOrderHom) := rfl

private def standardProduct (m n : SimplexCategory) :
    |(stdSimplex.{u}.obj m ⊗ stdSimplex.{u}.obj n)| ≃ₜ Simplex m × Simplex n :=
  (realizedStandardProductHomeo m.len n.len).trans (m.toTopHomeo.prodCongr n.toTopHomeo)

private theorem standardProduct_point (m n : SimplexCategory) {d : ℕ}
    (b : (stdSimplex.{u}.obj m ⊗ stdSimplex.{u}.obj n) _⦋d⦌) (t : Simplex ⦋d⦌) :
    standardProduct m n (realizationPoint b t) =
      (t.map (stdSimplex.objEquiv b.1).toOrderHom, t.map (stdSimplex.objEquiv b.2).toOrderHom) :=
  by
    unfold standardProduct
    rw [Homeomorph.trans_apply, realizedStandardProductHomeo_apply]
    exact prodComparison_realizationPoint b t

private def tensorChart (n : SimplexCategory) (V : B) (m : SimplexCategory)
    (a : (F.obj (op V)).obj (op m)) :
    C(V.1 × |(stdSimplex.{u}.obj m ⊗ stdSimplex.{u}.obj n)|, Space (tensor F n)) := by
  let α : (stdSimplex.{u}.obj m ⊗ stdSimplex.{u}.obj n) ⟶
      relativeSingularSet (obj (tensor F n)) V.1 :=
    (SSet.yonedaEquiv.symm a ▷ stdSimplex.obj n) ≫
      (homEquiv _ _ (𝟙 (obj (tensor F n)))).app (op V)
  let : T2Space (Simplex m) := (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  let : T2Space (Simplex n) := (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  let : T2Space |(stdSimplex.{u}.obj m ⊗ stdSimplex.{u}.obj n)| :=
    (standardProduct m n).symm.t2Space
  exact ⟨evaluateRealization α, continuous_evaluateRealization α⟩

private theorem tensorChart_point (n : SimplexCategory) (V : B) (m : SimplexCategory)
    (a : (F.obj (op V)).obj (op m)) (x : V.1) {d : ℕ}
    (b : (stdSimplex.{u}.obj m ⊗ stdSimplex.{u}.obj n) _⦋d⦌) (t : Simplex ⦋d⦌) :
    tensorChart F n V m a (x, realizationPoint b t) =
      ι (tensor F n) V ⦋d⦌ ((F.obj (op V)).map (stdSimplex.objEquiv b.1).op a, b.2) (x, t) := by
  change evaluateRealization _ _ = _
  rw [evaluateRealization_point]
  change (((homEquiv _ _ (𝟙 (obj (tensor F n)))).app (op V)).app (op ⦋d⦌)
    ((SSet.yonedaEquiv.symm a).app (op ⦋d⦌) b.1, b.2)).val (x, t) = _
  rw [homEquiv_apply]
  change ι (tensor F n) V ⦋d⦌ (((SSet.yonedaEquiv.symm a).app (op ⦋d⦌) b.1), b.2) (x, t) = _
  rw [SSet.yonedaEquiv_symm_app]

private def tensorLift (n : SimplexCategory) (r : Simplex n) :
    Space F → Space (tensor F n) :=
  Quot.lift (fun z ↦ tensorChart F n z.1.1 z.1.2.1 z.1.2.2
    (z.2.1, (standardProduct z.1.2.1 n).symm (z.2.2, r))) (by
      rintro _ _ (⟨k, m, a, x, t⟩ | ⟨V, k, a, x, t⟩)
      · obtain ⟨d, b, w, hw⟩ := exists_realizationPoint ((standardProduct m n).symm (t, r))
        dsimp only [cell]
        rw [← hw, tensorChart_point, tensorChart_point]
        rw [show (F.obj _).map _ ((F.map k.op).app _ a) =
            (F.map k.op).app _ ((F.obj _).map _ a) from
          ((F.map k.op).naturality_apply _ a).symm]
        exact ι_restrict (tensor F n) k ⦋d⦌
          ((F.obj _).map (stdSimplex.objEquiv b.1).op a, b.2) x w
      · rename_i m l
        obtain ⟨d, b, w, hw⟩ := exists_realizationPoint ((standardProduct m n).symm (t, r))
        let b' : (stdSimplex.{u}.obj l ⊗ stdSimplex.{u}.obj n) _⦋d⦌ :=
          ((stdSimplex.map k).app _ b.1, b.2)
        have hc := standardProduct_point m n b w
        rw [hw, Homeomorph.apply_symm_apply] at hc
        have h' : realizationPoint b' w = (standardProduct l n).symm (t.map k.toOrderHom, r) := by
          apply (standardProduct l n).injective
          rw [Homeomorph.apply_symm_apply, standardProduct_point]
          refine Prod.ext ?_ (congrArg Prod.snd hc).symm
          change w.map (stdSimplex.objEquiv ((stdSimplex.map k).app _ b.1)).toOrderHom =
            t.map k.toOrderHom
          rw [stdSimplex_objEquiv_map, SimplexCategory.comp_toOrderHom]
          have ht : t = w.map (stdSimplex.objEquiv b.1).toOrderHom := congrArg Prod.fst hc
          rw [ht, StdSimplex.map_map]
          rfl
        dsimp only [cell]
        rw [← hw, ← h', tensorChart_point, tensorChart_point]
        apply congrArg (fun b ↦ ι (tensor F n) V ⦋d⦌ b (x, w))
        apply Prod.ext
        · change (F.obj (op V)).map _ ((F.obj (op V)).map k.op a) =
            (F.obj (op V)).map (stdSimplex.objEquiv ((stdSimplex.map k).app _ b.1)).op a
          rw [stdSimplex_objEquiv_map, op_comp, Functor.map_comp]
          rfl
        · rfl)

private theorem tensorLift_ι (n : SimplexCategory) (r : Simplex n) (V : B)
    (m : SimplexCategory) (a : (F.obj (op V)).obj (op m)) (x : V.1) (t : Simplex m) :
    tensorLift F n r (ι F V m a (x, t)) =
      tensorChart F n V m a (x, (standardProduct m n).symm (t, r)) := rfl

private theorem continuous_tensorLift (n : SimplexCategory) :
    Continuous (fun z : Space F × Simplex n ↦ tensorLift F n z.2 z.1) := by
  let : T2Space (Simplex n) := (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  apply (isQuotientMap_quot_mk (r := Relation F)).continuous_lift_prod_left
  apply Homeomorph.sigmaProdDistrib.symm.comp_continuous_iff'.1
  apply continuous_sigma
  intro j
  exact (tensorChart F n j.1 j.2.1 j.2.2).continuous.comp
    (continuous_fst.fst.prodMk
      ((standardProduct j.2.1 n).symm.continuous.comp (continuous_fst.snd.prodMk continuous_snd)))

/-- Realizing the presheaf tensor with a standard simplex adds its ordinary
topological simplex as a parameter. Both projections are computed on the original cells. -/
def tensorHomeomorph (n : SimplexCategory) :
    Space (presheafTensor F (stdSimplex.obj n)) ≃ₜ Space F × Simplex n where
  toFun := tensorCoordinates F n
  invFun z := tensorLift F n z.2 z.1
  left_inv := by
    apply quotient_ext
    intro V m a z
    obtain ⟨a, b⟩ := a
    rcases z with ⟨x, t⟩
    rw [tensorCoordinates_ι]
    change tensorLift F n (t.map (stdSimplex.objEquiv b).toOrderHom) (ι F V m a (x, t)) = _
    rw [tensorLift_ι]
    let b' : (stdSimplex.{u}.obj m ⊗ stdSimplex.{u}.obj n).obj (op m) :=
      (stdSimplex.objEquiv.symm (𝟙 m), b)
    have h : (standardProduct m n).symm
        (t, t.map (stdSimplex.objEquiv b).toOrderHom) = realizationPoint b' t := by
      apply (standardProduct m n).injective
      rw [Homeomorph.apply_symm_apply, standardProduct_point]
      simp [b', StdSimplex.map_id]
    rw [h, tensorChart_point]
    simp [b']
  right_inv := by
    rintro ⟨y, r⟩
    refine quotient_ext F (f := fun y ↦ tensorCoordinates F n (tensorLift F n r y))
      (g := fun y ↦ (y, r)) ?_ y
    intro V m a z
    rcases z with ⟨x, t⟩
    obtain ⟨d, b, w, hw⟩ := exists_realizationPoint ((standardProduct m n).symm (t, r))
    have hc := standardProduct_point m n b w
    rw [hw, Homeomorph.apply_symm_apply] at hc
    rw [tensorLift_ι, ← hw, tensorChart_point, tensorCoordinates_ι, ι_simplex]
    exact Prod.ext (congrArg (fun t' ↦ ι F V m a (x, t')) (congrArg Prod.fst hc).symm)
      (congrArg Prod.snd hc).symm
  continuous_toFun := (tensorCoordinates F n).continuous
  continuous_invFun := continuous_tensorLift F n

end RelativeRealization

/-- A simplex of the mapping space of two objects of the topological slice. -/
abbrev SliceMappingSimplex (A p : Over X) (n : SimplexCategory) :=
  { f : C(A.left × Simplex n, p.left) // ∀ z, p.hom (f z) = A.hom z.1 }

/-- The mapping space in the topological slice, with ordinary simplex parameters. -/
@[expose] def sliceMappingSpace (A p : Over X) : SSet.{u} where
  obj n := SliceMappingSimplex A p n.unop
  map k := ↾fun a ↦ ⟨a.val.comp ((ContinuousMap.id _).prodMap
    ⟨_, StdSimplex.continuous_map ℝ k.unop⟩), fun z ↦ a.property (z.1, z.2.map k.unop)⟩
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro a
    apply Subtype.ext
    ext z
    change a.val (z.1, z.2.map id) = a.val z
    rw [StdSimplex.map_id]
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro a
    apply Subtype.ext
    ext z
    change a.val (z.1, z.2.map (g.unop ≫ f.unop)) =
      a.val (z.1, (z.2.map g.unop).map f.unop)
    rw [StdSimplex.map_map]
    rfl

/-- Precomposition in the original topological slice. -/
@[expose] def sliceMappingPrecomp (p : Over X) {A D : Over X} (f : A ⟶ D) :
    sliceMappingSpace D p ⟶ sliceMappingSpace A p where
  app n := ↾fun a ↦ ⟨a.val.comp (f.left.hom.prodMap (ContinuousMap.id _)), fun z ↦
    (a.property (f.left z.1, z.2)).trans (ConcreteCategory.congr_hom (Over.w f) z.1)⟩
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro a
    apply Subtype.ext
    ext z
    rfl

private theorem sliceMappingPrecomp_comp (p : Over X) {A D E : Over X}
    (f : A ⟶ D) (g : D ⟶ E) :
    sliceMappingPrecomp p (f ≫ g) = sliceMappingPrecomp p g ≫ sliceMappingPrecomp p f := by
  ext n a
  apply Subtype.ext
  ext z
  rfl

private theorem sliceMappingPrecomp_id (p A : Over X) :
    sliceMappingPrecomp p (𝟙 A) = 𝟙 (sliceMappingSpace A p) := by
  ext n a
  apply Subtype.ext
  ext z
  rfl

namespace RelativeRealization

variable {F : Bᵒᵖ ⥤ SSet.{u}} (p : Over X)

private theorem base_tensorHomeomorph (n : SimplexCategory) (y : Space (tensor F n)) :
    base F ((tensorHomeomorph F n y).1) = base (tensor F n) y := by
  refine quotient_ext (tensor F n) (f := fun y ↦ base F ((tensorHomeomorph F n y).1))
    (g := base (tensor F n)) ?_ y
  intro V m a z
  rcases a with ⟨a, b⟩
  change base F (tensorCoordinates F n (ι (tensor F n) V m (a, b) z)).1 = _
  simp

/-- The degreewise enriched form of the relative realization adjunction. -/
private def mappingEquiv (n : SimplexCategory) :
    SliceMappingSimplex (obj F) p n ≃ ((tensor F n) ⟶ relativeSingularBasisPresheaf B p) :=
  let product := tensorHomeomorph F n
  let e : SliceMappingSimplex (obj F) p n ≃ (obj (tensor F n) ⟶ p) :=
    { toFun := fun a ↦ Over.homMk
        (TopCat.ofHom (a.val.comp ⟨product, product.continuous⟩)) (by
          ext z
          exact (a.property (tensorHomeomorph F n z)).trans (base_tensorHomeomorph n z))
      invFun := fun f ↦ ⟨f.left.hom.comp ⟨product.symm, product.symm.continuous⟩,
        fun z ↦ (ConcreteCategory.congr_hom (Over.w f) ((tensorHomeomorph F n).symm z)).trans (by
          change base (tensor F n) ((tensorHomeomorph F n).symm z) = base F z.1
          rw [← base_tensorHomeomorph n, Homeomorph.apply_symm_apply])⟩
      left_inv := by
        intro a
        apply Subtype.ext
        ext z
        exact congrArg a.val ((tensorHomeomorph F n).apply_symm_apply z)
      right_inv := by
        intro f
        apply Over.OverMorphism.ext
        ext y
        exact congrArg f.left ((tensorHomeomorph F n).symm_apply_apply y) }
  e.trans (homEquiv _ _)

private theorem mappingEquiv_apply (n : SimplexCategory) (a : SliceMappingSimplex (obj F) p n)
    (V : B) (m : SimplexCategory) (b : (F.obj (op V)).obj (op m))
    (c : (stdSimplex.{u}.obj n).obj (op m)) (z : V.1 × Simplex m) :
    (((mappingEquiv p n a).app (op V)).app (op m) (b, c)).val z =
      a.val (ι F V m b z, z.2.map (stdSimplex.objEquiv c).toOrderHom) := by
  change (((homEquiv _ _ _).app _).app _ _).val z = _
  rw [homEquiv_apply]
  rfl

/-- The actual simplicial mapping complex out of the realized presheaf agrees
with presheaf mapping into the relative singular sections. -/
def mappingSpaceIso (F : Bᵒᵖ ⥤ SSet.{u}) :
    sliceMappingSpace (obj F) p ≅ simplicialPresheafMappingSpace F (relativeSingularBasisPresheaf B p) := by
  refine NatIso.ofComponents (fun n ↦ (mappingEquiv p n.unop).toIso) ?_
  intro m n k
  apply ConcreteCategory.hom_ext
  intro a
  apply NatTrans.ext
  funext V
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨b,c⟩
  apply Subtype.ext
  ext z
  change (((mappingEquiv p n.unop ((sliceMappingSpace (obj F) p).map k a)).app V).app d
    (b, c)).val z =
    (((mappingEquiv p m.unop a).app V).app d (b, (stdSimplex.map k.unop).app d c)).val z
  rw [mappingEquiv_apply, mappingEquiv_apply, stdSimplex_objEquiv_map]
  change a.val (ι F V.unop d.unop b z, (z.2.map (stdSimplex.objEquiv c).toOrderHom).map
    k.unop.toOrderHom) = _
  rw [StdSimplex.map_map]
  rfl

end RelativeRealization

/-- The order on the basis has binary infima given by intersection. -/
@[expose, instance_reducible] def basisOpensSemilatticeInf
    (hInter : ∀ S : Finset B, RealizedCoveringNerve.intersection (id : B → B) S ∈ B) :
    SemilatticeInf B := by
  classical
  refine Subtype.semilatticeInf (fun V W hV hW ↦ ?_)
  convert hInter {⟨V, hV⟩,⟨W, hW⟩} using 1
  ext x
  simp [RealizedCoveringNerve.mem_intersection]

/-- The presheaf of sections is projectively fibrant on the original basis. -/
theorem relativeSingularPresheaf_isProjectivelyFibrant
    (hInter : ∀ S : Finset B, RealizedCoveringNerve.intersection (id : B → B) S ∈ B)
    (p : Over X) : IsFibrant (relativeSingularBasisPresheaf B p) := by
  let := basisOpensSemilatticeInf hInter
  exact (isProjectivelyFibrant_iff_kanValues (relativeSingularBasisPresheaf B p)).2
    fun V ↦ relativeSingularSet_kanComplex p V.unop.1

variable {J : Type u} [LinearOrder J] (s : J → B) {U : B}
  (hs : ∀ j, s j ≤ U) (p : Over X)

/-- The cover evaluation is identified with the mapping space on the actual relative realization. -/
def coveringNerveSliceMappingIso :
    sliceMappingSpace (RelativeRealization.obj (coveringNervePresheaf s)) p ≅
      coveringNerveEval (relativeSingularBasisPresheaf B p) s :=
  RelativeRealization.mappingSpaceIso p _

/-- On every simplex of the covering nerve the original restriction just
includes the open coordinate and evaluates the section at the simplex parameter. -/
theorem relativeSingular_coveringNerveRestriction_apply (V : B) (m n : SimplexCategory)
    (a : RelativeSingularSimplex p U.1 n)
    (b : ((coveringNervePresheaf s).obj (op V)).obj (op m))
    (c : (stdSimplex.{u}.obj n).obj (op m)) (z : V.1 × Simplex m) :
    ((((coveringNerveRestriction (relativeSingularBasisPresheaf B p) hs).app (op n) a).app (op V)).app
      (op m) (b, c)).val z =
      a.val (⟨z.1, hs _ ((orderedSimplexEquiv m b 0).2 z.1.2)⟩,
        z.2.map (stdSimplex.objEquiv c).toOrderHom) := by
  unfold coveringNerveRestriction
  change ((relativeSingularRestrict p _).app _ ((SSet.yonedaEquiv.symm a).app _ c)).val z = _
  rw [SSet.yonedaEquiv_symm_app]
  rfl

/-- In the relative singular adjunction the literal covering-nerve
restriction is precomposition with the original topological projection. -/
theorem relativeSingular_coveringNerveRestriction_eq :
    coveringNerveRestriction (relativeSingularBasisPresheaf B p) hs =
      sliceMappingPrecomp p (RealizedCoveringNerve.π s hs) ≫
        (coveringNerveSliceMappingIso s p).hom := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro a
  apply NatTrans.ext
  funext V
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  rintro ⟨b,c⟩
  apply Subtype.ext
  ext z
  rw [relativeSingular_coveringNerveRestriction_apply s hs p]
  change _ = (((RelativeRealization.mappingEquiv p n.unop
    ((sliceMappingPrecomp p (RealizedCoveringNerve.π s hs)).app n a)).app V).app m (b, c)).val z
  rw [RelativeRealization.mappingEquiv_apply]
  exact congrArg (fun x : U.1 ↦ a.val (x, _))
    (Subtype.ext (RealizedCoveringNerve.projection_ι s hs _ _ b z).symm)

private def parameter {n : SimplexCategory} (c : (Δ[1] : SSet.{u}).obj (op n)) :
    C(Simplex n, I) :=
  (⟨StdSimplex.homeomorphI, StdSimplex.homeomorphI.continuous⟩ :
    C(StdSimplex ℝ (Fin 2), I)).comp
    ⟨_, StdSimplex.continuous_map ℝ (stdSimplex.objEquiv c).toOrderHom⟩

private theorem parameter_map {m n : SimplexCategory} (f : m ⟶ n)
    (c : (Δ[1] : SSet.{u}).obj (op n)) (z : Simplex m) :
    parameter ((Δ[1] : SSet.{u}).map f.op c) z =
      parameter c (z.map f.toOrderHom) := by
  change StdSimplex.homeomorphI _ = StdSimplex.homeomorphI _
  apply congrArg StdSimplex.homeomorphI
  change z.map (stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map f.op c)).toOrderHom =
    (z.map f.toOrderHom).map (stdSimplex.objEquiv c).toOrderHom
  rw [StdSimplex.map_map]
  rfl

private theorem parameter_zero {K : SSet.{u}} {n : SimplexCategory}
    (a : K.obj (op n)) (z : Simplex n) : parameter (SSet.ι₀.app (op n) a).2 z = 0 := by
  have h : ⇑(stdSimplex.objEquiv (SSet.ι₀.app (op n) a).2).toOrderHom =
      (fun _ ↦ (0 : Fin 2)) := by
    funext j
    exact SSet.ι₀_app_snd_apply a j
  change ULift.down (TopCat.stdSimplexHomeomorphI.{u} (z.map _)) = _
  rw [h, StdSimplex.map_const, TopCat.stdSimplexHomeomorphI_vertex_zero]
  rfl

private theorem parameter_one {K : SSet.{u}} {n : SimplexCategory}
    (a : K.obj (op n)) (z : Simplex n) : parameter (SSet.ι₁.app (op n) a).2 z = 1 := by
  have h : ⇑(stdSimplex.objEquiv (SSet.ι₁.app (op n) a).2).toOrderHom =
      (fun _ ↦ (1 : Fin 2)) := by
    funext j
    exact SSet.ι₁_app_snd_apply a j
  change ULift.down (TopCat.stdSimplexHomeomorphI.{u} (z.map _)) = _
  rw [h, StdSimplex.map_const, TopCat.stdSimplexHomeomorphI_vertex_one]
  rfl

/-- Precomposition carries a slice homotopy to a homotopy of mapping complexes.
Reverse the interval since the contraction is given from the identity. -/
private def sliceMappingHomotopy {A : Over X}
    (H : RealizedCoveringNerve.cylinder A ⟶ A) :
    sliceMappingSpace A p ⊗ Δ[1] ⟶ sliceMappingSpace A p where
  app n := ↾fun (a, c) ↦
    let reverseTime : C(I, I) := ⟨unitInterval.symm, unitInterval.symmHomeomorph.continuous⟩
    let time := (reverseTime.comp (parameter c)).comp ContinuousMap.snd
    let onSource := H.left.hom.comp (ContinuousMap.fst.prodMk time)
    ⟨a.val.comp (onSource.prodMk ContinuousMap.snd), fun z ↦
      (a.property _).trans (ConcreteCategory.congr_hom (Over.w H) (z.1, time z))⟩
  naturality m n f := by
    apply ConcreteCategory.hom_ext
    rintro ⟨a,c⟩
    apply Subtype.ext
    ext z
    change a.val (H.left (z.1, unitInterval.symm (parameter ((Δ[1] : SSet.{u}).map f c) z.2)),
      z.2.map f.unop) =
      a.val (H.left (z.1, unitInterval.symm (parameter c (z.2.map f.unop))), z.2.map f.unop)
    have h := parameter_map f.unop c z.2
    rw [Quiver.Hom.op_unop] at h
    rw [h]
    rfl

/-- The inverse to precomposition by the projection is precomposition by
the section of the original realization, with the actual slice homotopy on the other composite. -/
theorem sliceMappingPrecomp_projection_hasSimplicialHomotopyInverse
    (h : RealizedCoveringNerve.HasFiberwiseContraction s hs) :
    HasSimplicialHomotopyInverse (sliceMappingPrecomp p (RealizedCoveringNerve.π s hs)) := by
  let q := sliceMappingPrecomp p (RealizedCoveringNerve.π s hs)
  let r := sliceMappingPrecomp p h.sectionHom
  have hqr : q ≫ r = 𝟙 _ := by
    rw [← sliceMappingPrecomp_comp, h.section_comp, sliceMappingPrecomp_id]
  refine ⟨r, ⟨simplicialHomotopyOfCylinder (fst _ Δ[1]) (by rw [SSet.ι₀_fst]; exact hqr.symm) (by simp)⟩,
    ⟨simplicialHomotopyOfCylinder (sliceMappingHomotopy p h.homotopyHom) ?_ ?_⟩⟩
  · ext n a
    apply Subtype.ext
    ext z
    change a.val (h.homotopyHom.left
      (z.1, unitInterval.symm (parameter (SSet.ι₀.app n a).2 z.2)), z.2) = _
    rw [parameter_zero, unitInterval.symm_zero, h.at_one]
    rfl
  · ext n a
    apply Subtype.ext
    ext z
    change a.val (h.homotopyHom.left
      (z.1, unitInterval.symm (parameter (SSet.ι₁.app n a).2 z.2)), z.2) = _
    rw [parameter_one, unitInterval.symm_one, h.at_zero]
    rfl

/-- The original restriction is a simplicial homotopy equivalence. Its inverse
uses the section of the original projection. -/
theorem relativeSingular_coveringNerveRestriction_hasSimplicialHomotopyInverse
    (h : RealizedCoveringNerve.HasFiberwiseContraction s hs) :
    HasSimplicialHomotopyInverse (coveringNerveRestriction (relativeSingularBasisPresheaf B p) hs) := by
  rw [relativeSingular_coveringNerveRestriction_eq s hs p]
  let e := coveringNerveSliceMappingIso s p
  change HasSimplicialHomotopyInverse (sliceMappingPrecomp p (RealizedCoveringNerve.π s hs) ≫ e.hom)
  obtain ⟨r, ⟨H⟩, ⟨K⟩⟩ := sliceMappingPrecomp_projection_hasSimplicialHomotopyInverse s hs p h
  refine ⟨e.inv ≫ r, ?_, ?_⟩
  · simpa only [Category.assoc, Iso.hom_inv_id_assoc] using Nonempty.intro H
  · obtain ⟨K'⟩ := LeanFormalizations.Quasicategories.KanHomotopyCategory.homotopy_postcomp K e.hom
    obtain ⟨L⟩ := LeanFormalizations.Quasicategories.KanHomotopyCategory.homotopy_precomp e.inv K'
    simpa only [Category.assoc, Category.id_comp, Iso.inv_hom_id] using Nonempty.intro L

/-- A sieve on the basis covers an open when its members cover that open. -/
def basisOpensCover (U : B) (S : Set B) : Prop :=
  ∀ x : U.1, ∃ V ∈ S, (x : X) ∈ V.1

/-- **HTT Proposition 7.1.3.14.** The relative singular presheaf of
sections of any continuous map is a sheaf on a finite-intersection basis
of paracompact opens. Paracompactness uses the Hausdorff convention of §7.1.1. -/
theorem isSimplicialPresheafSheaf_relativeSingular [T2Space X]
    (_hBasis : IsTopologicalBasis (Set.range fun V : B ↦ (V.1 : Set X)))
    (hInter : ∀ S : Finset B, RealizedCoveringNerve.intersection (id : B → B) S ∈ B)
    (hParacompact : ∀ V : B, ParacompactSpace V.1) (p : Over X) :
    let := basisOpensSemilatticeInf hInter
    IsSimplicialPresheafSheaf (basisOpensCover (B := B)) (relativeSingularBasisPresheaf B p) := by
  classical
  let := basisOpensSemilatticeInf hInter
  apply (isSimplicialPresheafSheaf_iff_coveringNerveRestriction _ _
    (relativeSingularPresheaf_isProjectivelyFibrant hInter p)).2
  intro U S hS hU hCover
  let : LinearOrder S := linearOrderOfSTO WellOrderingRel
  let s : S → B := Subtype.val
  have hGen : GeneratesCoveringSieve s S := fun V ↦
    ⟨fun hV ↦ ⟨⟨V, hV⟩, le_rfl⟩, fun ⟨i, hi⟩ ↦ hS hi i.property⟩
  let hs (i : S) : s i ≤ U := hU (s i) i.property
  have hc (x : U.1) : ∃ i : S, (x : X) ∈ (s i).1 := by
    obtain ⟨V, hV, hx⟩ := hCover x
    exact ⟨⟨V, hV⟩, hx⟩
  have hB : RealizedCoveringNerve.HasIntersections s := by
    intro T hT
    let e : S ↪ B := ⟨Subtype.val, Subtype.val_injective⟩
    convert hInter (T.map e) using 1
    ext x
    simp [RealizedCoveringNerve.mem_intersection, e, s]
  let : ParacompactSpace U.1 := hParacompact U
  obtain ⟨h⟩ := RealizedCoveringNerve.projection_homotopyEquivalence s hB hs hc
  exact ⟨S, inferInstance, s, hGen, simplicialGeometricWeakEquivalences_of_homotopyInverse
    (relativeSingular_coveringNerveRestriction_hasSimplicialHomotopyInverse s hs p h)⟩

end
end HigherToposTheory
