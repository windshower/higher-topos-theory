module

public import HigherToposTheory.Chapter5.AdjointFunctorCategories
public import HigherToposTheory.Chapter2.HomotopicMorphisms
import all HigherToposTheory.Chapter5.AdjointFunctorCategories.PairedUnits
import all HigherToposTheory.Chapter5.AdjointFunctorCategories.PointPairs

/-!
# Uniqueness of right adjoints

[HTT Remark 5.2.2.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=358)
(April 9, 2017, printed p. 340).

Fix ∞-categories `C` and `D` and a functor `f : C ⟶ D` with a right adjoint.

* Any two right adjoints `g` and `g'` of `f` are homotopic, that is, equivalent
  as objects of `Fun(D, C)`
  (`IsQuasicategoryLeftAdjoint.areHomotopic_rightAdjoint`).
* The choice is unique up to a contractible space. We read this as a statement
  about right adjoints together with unit data. `RightAdjointSpace f hf` is the
  fibre over `f` of the left endpoint projection of the simplicial set of
  paired adjunctions. A vertex consists of a functor `g : D ⟶ C` and a
  universal unit `id ⟹ g ∘ f`. Higher simplices are families of such
  pairs with coherent units. Exactly the right adjoints of `f` occur as right
  endpoints of vertices (`RightAdjointSpace.exists_functor_eq_iff`). The fibre
  is a contractible Kan complex (`trivialKanFibrations_rightAdjointSpace`,
  `kanComplex_rightAdjointSpace`, `isWeaklyContractible_rightAdjointSpace`).

The unit data cannot be dropped. Without it, the space of right adjoints would
be the core of the full subcategory of `Fun(D, C)` on the right adjoints of
`f`, and its spaces of self-equivalences need not be contractible. For example,
the identity of the nerve of the group `ℤ` is its own right adjoint, and every
element of the centre `ℤ` gives a self-equivalence of it (compare
`Examples/AdjointFunctorCategories.lean`). This remark is not formalized.

The book derives the first clause from HTT 5.2.1.3 and 5.2.1.4 and
defers the second. Here both clauses come from the simplicial set of paired
adjunctions built for HTT Proposition 5.2.6.2. Its left endpoint projection has
the right lifting property against every monomorphism
(`TwistedAttachment.endpointFibrations`), so its fibre over `f` is a
contractible Kan complex. The strict fibre is also a homotopy fibre: it is a
pullback of a fibration between fibrant objects, since the left endpoint
projection is a trivial fibration onto the quasicategory `FunLeft C D`. Two
right adjoints give two vertices of that fibre.
A map out of the free-living isomorphism joins them, and the right endpoint
projection carries that map to an equivalence in `Fun(D, C)`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open CartesianMonoidalCategory (lift)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.AdjointFunctorCategories

noncomputable section

variable {C D : SSet.{u}}

/-- The point of the quasicategory of left adjoints at a functor that has a right
adjoint. -/
def leftAdjointPoint {f : C ⟶ D} (hf : ∃ g, IsQuasicategoryLeftAdjoint f g) :
    (Δ[0] : SSet.{u}) ⟶ (FunLeft C D : SSet) :=
  SSet.yonedaEquiv.symm ⟨(functorSimplicialSetVertexEquiv C D).symm f,
    (mem_fullSubcategory_obj_zero _ _).2 (by
      obtain ⟨g, h⟩ := hf
      refine ⟨g, ?_⟩
      change IsQuasicategoryLeftAdjoint
        (functorSimplicialSetVertexEquiv C D ((functorSimplicialSetVertexEquiv C D).symm f)) g
      rwa [Equiv.apply_symm_apply])⟩

/-- The point `leftAdjointPoint hf` is the functor `f`. -/
theorem leftAdjointPoint_functor {f : C ⟶ D} (hf : ∃ g, IsQuasicategoryLeftAdjoint f g) :
    functorSimplicialSetVertexEquiv C D
      (SSet.yonedaEquiv (leftAdjointPoint hf ≫ (FunLeft C D).ι)) = f := by
  rw [SSet.yonedaEquiv_comp, leftAdjointPoint, Equiv.apply_symm_apply]
  exact Equiv.apply_symm_apply _ _

/-- The space of right adjoints of `f` with unit data (HTT Remark 5.2.2.2). It is
the fibre over `f` of the left endpoint projection of the paired adjunctions.
A vertex is a functor `g : D ⟶ C` with a universal unit `id ⟹ g ∘ f`. -/
abbrev RightAdjointSpace [C.Quasicategory] (f : C ⟶ D)
    (hf : ∃ g, IsQuasicategoryLeftAdjoint f g) : SSet.{u} :=
  pullback (leftEndpoint C D) (leftAdjointPoint hf)

/-- The projection of the space of right adjoints to the opposite of the
quasicategory of right adjoints: the right endpoint of the paired adjunction. -/
abbrev RightAdjointSpace.rightProjection [C.Quasicategory] (f : C ⟶ D)
    (hf : ∃ g, IsQuasicategoryLeftAdjoint f g) :
    RightAdjointSpace f hf ⟶ (FunRight D C : SSet).op :=
  pullback.fst (leftEndpoint C D) (leftAdjointPoint hf) ≫ rightEndpoint C D

/-- The right adjoint at a vertex of the space of right adjoints: the functor at
the right endpoint of the paired adjunction. -/
def RightAdjointSpace.functor [C.Quasicategory] {f : C ⟶ D}
    {hf : ∃ g, IsQuasicategoryLeftAdjoint f g} (v : (RightAdjointSpace f hf) _⦋0⦌) :
    D ⟶ C :=
  functorSimplicialSetVertexEquiv D C
    (SSet.opObjEquiv ((RightAdjointSpace.rightProjection f hf).app _ v)).val

private theorem leftAt_id (l : Pt ⟶ (FunLeft C D : SSet)) :
    leftAt l (𝟙 Pt) = functorSimplicialSetVertexEquiv C D (SSet.yonedaEquiv l).val :=
  (vert_decode (l ≫ (FunLeft C D).ι)).symm

set_option backward.isDefEq.respectTransparency false in
private theorem rightAt_id (r : Pt ⟶ (FunRight D C : SSet).op) :
    rightAt r (𝟙 Pt) =
      functorSimplicialSetVertexEquiv D C (SSet.opObjEquiv (SSet.yonedaEquiv r)).val := by
  let τ : Pt.op ⟶ functorSimplicialSet D C :=
    opFunctor.map r ≫ opFunctorCompOpFunctorIso.hom.app _ ≫ (FunRight D C).ι
  have hρ : SSet.yonedaEquiv (opPoint ≫ τ) = (SSet.opObjEquiv (SSet.yonedaEquiv r)).val := by
    have hp : SSet.opObjEquiv (SSet.yonedaEquiv opPoint.{u}) =
        SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) := by
      apply SSet.yonedaEquiv.symm.injective
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
    change (SSet.opObjEquiv (r.app _ (SSet.opObjEquiv (SSet.yonedaEquiv opPoint)))).val = _
    rw [hp]
    rfl
  have hr : rightAt r (𝟙 Pt) = δ₀ D ≫ uncurry (opPoint ≫ τ) := by
    have h1 : opPoint ≫ opFunctor.map (𝟙 Pt) = 𝟙 Pt ≫ opPoint := by
      rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
    change atPoint D (opPoint ≫ opFunctor.map (𝟙 Pt)) ≫ uncurry τ = _
    rw [h1, ← atPoint_whisker, Category.assoc, uncurry_natural_left]
    rfl
  rw [hr, ← vert_decode, hρ]

private theorem functor_eq_rightAt [C.Quasicategory] {f : C ⟶ D}
    {hf : ∃ g, IsQuasicategoryLeftAdjoint f g} (v : (RightAdjointSpace f hf) _⦋0⦌) :
    RightAdjointSpace.functor v =
      rightAt ((pullback.fst (leftEndpoint C D) (leftAdjointPoint hf)).app _ v).val.right
        (𝟙 Pt) := by
  rw [rightAt_id]
  rfl

private theorem leftAt_eq [C.Quasicategory] {f : C ⟶ D}
    {hf : ∃ g, IsQuasicategoryLeftAdjoint f g} (v : (RightAdjointSpace f hf) _⦋0⦌) :
    leftAt ((pullback.fst (leftEndpoint C D) (leftAdjointPoint hf)).app _ v).val.left
      (𝟙 Pt) = f := by
  rw [leftAt_id]
  have hv := congrArg (fun φ ↦ φ.app (op ⦋0⦌) v)
    (pullback.condition (f := leftEndpoint C D) (g := leftAdjointPoint hf))
  have hs : (pullback.snd (leftEndpoint C D) (leftAdjointPoint hf)).app (op ⦋0⦌) v =
      SSet.yonedaEquiv (𝟙 _) :=
    SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)
  change (leftEndpoint C D).app _
      ((pullback.fst (leftEndpoint C D) (leftAdjointPoint hf)).app _ v) =
    (leftAdjointPoint hf).app _
      ((pullback.snd (leftEndpoint C D) (leftAdjointPoint hf)).app _ v) at hv
  rw [hs] at hv
  change SSet.yonedaEquiv _ = SSet.yonedaEquiv (𝟙 _ ≫ leftAdjointPoint hf) at hv
  rw [hv, Category.id_comp, leftAdjointPoint, Equiv.apply_symm_apply]
  exact Equiv.apply_symm_apply _ _

/-- Every vertex of the space of right adjoints carries a right adjoint of `f`. -/
theorem RightAdjointSpace.isQuasicategoryLeftAdjoint_functor [C.Quasicategory]
    [D.Quasicategory] {f : C ⟶ D} {hf : ∃ g, IsQuasicategoryLeftAdjoint f g}
    (v : (RightAdjointSpace f hf) _⦋0⦌) :
    IsQuasicategoryLeftAdjoint f (RightAdjointSpace.functor v) := by
  have h := Families.adjoint_at
    ((pullback.fst (leftEndpoint C D) (leftAdjointPoint hf)).app _ v).property (𝟙 Pt)
  rwa [leftAt_eq, ← functor_eq_rightAt] at h

private theorem vertex_of_lift [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D} {g : D ⟶ C}
    (h : IsQuasicategoryLeftAdjoint f g) (hf : ∃ g, IsQuasicategoryLeftAdjoint f g) :
    ∃ v : (RightAdjointSpace f hf) _⦋0⦌, RightAdjointSpace.functor v = g := by
  obtain ⟨p, hpl, hpr⟩ := lift_adjoint_pair h
  have hp : SSet.yonedaEquiv.symm p ≫ leftEndpoint C D = 𝟙 _ ≫ leftAdjointPoint hf := by
    rw [Category.id_comp]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, leftAdjointPoint,
      Equiv.apply_symm_apply]
    apply Subtype.ext
    change (SSet.yonedaEquiv p.val.left).val = (functorSimplicialSetVertexEquiv C D).symm f
    rw [Equiv.eq_symm_apply]
    calc
      _ = functorSimplicialSetVertexEquiv C D
          (SSet.yonedaEquiv (p.val.left ≫ (FunLeft C D).ι)) := rfl
      _ = f := by rw [hpl, vert_embed]
  refine ⟨SSet.yonedaEquiv (pullback.lift _ _ hp), ?_⟩
  have hfst : (pullback.fst (leftEndpoint C D) (leftAdjointPoint hf)).app _
      (SSet.yonedaEquiv (pullback.lift _ _ hp)) = p := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  change functorSimplicialSetVertexEquiv D C (SSet.opObjEquiv ((rightEndpoint C D).app _
    ((pullback.fst (leftEndpoint C D) (leftAdjointPoint hf)).app _
      (SSet.yonedaEquiv (pullback.lift _ _ hp))))).val = g
  rw [hfst]
  change functorSimplicialSetVertexEquiv D C
    (SSet.opObjEquiv (SSet.yonedaEquiv p.val.right)).val = g
  rw [hpr, rightPoint_vertex]
  calc
    _ = functorSimplicialSetVertexEquiv D C
        (SSet.yonedaEquiv (rightPointUnop h ≫ (FunRight D C).ι)) := rfl
    _ = g := by rw [rightPointUnop_inclusion, vert_embed]

/-- The right adjoints of `f` are exactly the right endpoints of the vertices of
the space of right adjoints. -/
theorem RightAdjointSpace.exists_functor_eq_iff [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} (hf : ∃ g, IsQuasicategoryLeftAdjoint f g) (g : D ⟶ C) :
    (∃ v : (RightAdjointSpace f hf) _⦋0⦌, RightAdjointSpace.functor v = g) ↔
      IsQuasicategoryLeftAdjoint f g := by
  constructor
  · rintro ⟨v, rfl⟩
    exact RightAdjointSpace.isQuasicategoryLeftAdjoint_functor v
  · intro h
    exact vertex_of_lift h hf

/-- HTT Remark 5.2.2.2, contractibility. The space of right adjoints of `f` with
unit data is a contractible Kan complex: its map to the point is a trivial Kan
fibration. -/
theorem trivialKanFibrations_rightAdjointSpace [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} (hf : ∃ g, IsQuasicategoryLeftAdjoint f g) :
    trivialKanFibrations (stdSimplex.isTerminalObj₀.from (RightAdjointSpace f hf)) := by
  have hp : trivialKanFibrations (leftEndpoint C D) := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    exact TwistedAttachment.endpointFibrations.1
  rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from _)
    (pullback.snd (leftEndpoint C D) (leftAdjointPoint hf))]
  exact trivialKanFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hp

/-- The space of right adjoints with unit data is a Kan complex. -/
theorem kanComplex_rightAdjointSpace [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} (hf : ∃ g, IsQuasicategoryLeftAdjoint f g) :
    (RightAdjointSpace f hf).KanComplex := by
  have := LeanFormalizations.Quasicategories.kanComplex_standardPoint.{u}
  have := fibration_of_trivialKanFibrations (trivialKanFibrations_rightAdjointSpace hf)
  exact HomotopicalAlgebra.isFibrant_of_fibration (stdSimplex.isTerminalObj₀.from _)

/-- The space of right adjoints with unit data is weakly contractible. -/
theorem isWeaklyContractible_rightAdjointSpace [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} (hf : ∃ g, IsQuasicategoryLeftAdjoint f g) :
    IsWeaklyContractible (RightAdjointSpace f hf) := by
  have := kanComplex_rightAdjointSpace hf
  exact (trivialKanFibrations_terminal_iff_isWeaklyContractible_of_kanComplex _).1
    (trivialKanFibrations_rightAdjointSpace hf)

/-- Two vertices of a simplicial set whose map to the point is a trivial Kan
fibration are joined by a map from the opposite of the free-living isomorphism. -/
private theorem exists_coherentIso_op_map {X : SSet.{u}}
    (hX : trivialKanFibrations (stdSimplex.isTerminalObj₀.from X)) (v w : X _⦋0⦌) :
    ∃ k : SSet.coherentIso.{u}.op ⟶ X,
      k.app _ (SSet.opObjEquiv.symm SSet.coherentIso.x₀) = v ∧
        k.app _ (SSet.opObjEquiv.symm SSet.coherentIso.x₁) = w := by
  let a₀ : SSet.coherentIso.{u}.op _⦋0⦌ := SSet.opObjEquiv.symm SSet.coherentIso.x₀
  let a₁ : SSet.coherentIso.{u}.op _⦋0⦌ := SSet.opObjEquiv.symm SSet.coherentIso.x₁
  have hne : a₀ ≠ a₁ := fun e ↦ coherentIso_x₀_ne_x₁ (SSet.opObjEquiv.symm.injective e)
  let i : (Δ[0] : SSet.{u}) ⨿ Δ[0] ⟶ SSet.coherentIso.{u}.op :=
    coprod.desc (SSet.const a₀) (SSet.const a₁)
  have hi : Mono i := by
    have hj := mono_coprod_desc_const_endpoints (Δ[0] : SSet.{u}) _ hne
    have hfac : i ≫ lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) =
        coprod.desc (lift (𝟙 (Δ[0] : SSet.{u})) (SSet.const a₀))
          (lift (𝟙 (Δ[0] : SSet.{u})) (SSet.const a₁)) := by
      apply coprod.hom_ext
      · rw [coprod.inl_desc_assoc, coprod.inl_desc]
        exact CartesianMonoidalCategory.hom_ext _ _
          (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
      · rw [coprod.inr_desc_assoc, coprod.inr_desc]
        exact CartesianMonoidalCategory.hom_ext _ _
          (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
    rw [← hfac] at hj
    exact mono_of_mono i (lift (stdSimplex.isTerminalObj₀.from SSet.coherentIso.{u}.op) (𝟙 _))
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hX
  have := hX i hi
  have sq : CommSq (coprod.desc (SSet.const v) (SSet.const w)) i
      (stdSimplex.isTerminalObj₀.from X) (stdSimplex.isTerminalObj₀.from _) :=
    ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  refine ⟨sq.lift, ?_, ?_⟩
  · have h := congrArg (coprod.inl ≫ ·) sq.fac_left
    simp only [i, coprod.inl_desc_assoc, coprod.inl_desc] at h
    have h' := congrArg SSet.yonedaEquiv h
    rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h'
  · have h := congrArg (coprod.inr ≫ ·) sq.fac_left
    simp only [i, coprod.inr_desc_assoc, coprod.inr_desc] at h
    have h' := congrArg SSet.yonedaEquiv h
    rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h'

end

end HigherToposTheory.AdjointFunctorCategories

namespace HigherToposTheory

open AdjointFunctorCategories

variable {C D : SSet.{u}}

/-- HTT Remark 5.2.2.2. Any two right adjoints of the same functor are homotopic,
i.e. equivalent as objects of `Fun(D, C)`. -/
theorem IsQuasicategoryLeftAdjoint.areHomotopic_rightAdjoint [C.Quasicategory]
    [D.Quasicategory] {f : C ⟶ D} {g g' : D ⟶ C} (h : IsQuasicategoryLeftAdjoint f g)
    (h' : IsQuasicategoryLeftAdjoint f g') : AreHomotopic g g' := by
  let hf : ∃ g, IsQuasicategoryLeftAdjoint f g := ⟨g, h⟩
  obtain ⟨v, hv⟩ := (RightAdjointSpace.exists_functor_eq_iff hf g).2 h
  obtain ⟨v', hv'⟩ := (RightAdjointSpace.exists_functor_eq_iff hf g').2 h'
  obtain ⟨k, hk₀, hk₁⟩ :=
    exists_coherentIso_op_map (trivialKanFibrations_rightAdjointSpace hf) v v'
  let H : SSet.coherentIso.{u} ⟶ functorSimplicialSet D C :=
    (opFunctorCompOpFunctorIso.app SSet.coherentIso).inv ≫
      opFunctor.map (k ≫ RightAdjointSpace.rightProjection f hf) ≫
        (opFunctorCompOpFunctorIso.app _).hom ≫ (FunRight D C).ι
  have := coherentIso_kanComplex.{u}
  refine (areHomotopic_iff_exists_contractibleKan_hom coherentIso_isWeaklyContractible
    coherentIso_x₀_ne_x₁ g g').2 ⟨H, ?_, ?_⟩
  · rw [Equiv.eq_symm_apply, ← hv, RightAdjointSpace.functor, ← hk₀]
    rfl
  · rw [Equiv.eq_symm_apply, ← hv', RightAdjointSpace.functor, ← hk₁]
    rfl

end HigherToposTheory
