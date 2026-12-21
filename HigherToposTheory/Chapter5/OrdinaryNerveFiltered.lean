module

public import HigherToposTheory.Chapter5.Filtered
import HigherToposTheory.Chapter4.CoequalizerCoproductColimits
import HigherToposTheory.Chapter4.KappaSmallColimitPreservation
import HigherToposTheory.Chapter4.OrdinaryNerveCocones
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.Filtered.Basic

/-!
# Filtered ordinary categories and their nerves

[HTT Definition 5.3.1.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=400),
April 2017, printed p. 382. A filtered ordinary category has a filtered nerve.
For an arbitrary finite simplicial indexing shape, the ordinary filteredness
axioms give compatible cocone legs on its vertices and edges. The homotopy
category functor then extends these legs to the actual simplicial right cone.
The converse uses the original discrete and parallel-pair test diagrams.
-/

public section

open CategoryTheory Limits Opposite SSet
open SimplexCategory.Truncated SimplicialObject.Truncated
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

namespace OrdinaryNerveFiltered

private abbrev transposed {C : Type u} [SmallCategory C] {K : SSet.{u}}
    (p : K ⟶ nerve C) : K.HomotopyCategory ⥤ C :=
  ((nerveAdjunction.homEquiv K (Cat.of C)).symm p).toFunctor

private theorem unit_transposed {C : Type u} [SmallCategory C] {K : SSet.{u}}
    (p : K ⟶ nerve C) :
    nerveAdjunction.unit.app K ≫ nerveMap (transposed p) = p :=
  (nerveAdjunction.homEquiv K (Cat.of C)).apply_symm_apply p

private theorem nonempty_finiteShapeCocone {C : Type u} [SmallCategory C] [CategoryTheory.IsFiltered C]
    {K : SSet.{u}} [K.Finite] (F : K.HomotopyCategory ⥤ C) : Nonempty (Cocone F) := by
  classical
  let obj (x : K _⦋0⦌) := F.obj (HomotopyCategory.mk x)
  let : Fintype (K _⦋0⦌) := Fintype.ofFinite _
  let : Fintype (K _⦋1⦌) := Fintype.ofFinite _
  let O := Finset.univ.image obj
  have hv (x : K _⦋0⦌) : obj x ∈ O := Finset.mem_image_of_mem obj (Finset.mem_univ x)
  let edge : (K _⦋1⦌) → Σ' (X Y : C) (_ : X ∈ O) (_ : Y ∈ O), X ⟶ Y :=
    fun s ↦ ⟨obj (K.δ 1 s), obj (K.δ 0 s), hv _, hv _,
      F.map (HomotopyCategory.homMk (SSet.Edge.mk' s))⟩
  obtain ⟨z, l, hl⟩ := CategoryTheory.IsFiltered.sup_exists O (Finset.univ.image edge)
  refine ⟨⟨z, Truncated.HomotopyCategory.mkNatTrans (fun x ↦ l (hv x)) ?_⟩⟩
  rintro _ _ ⟨s, rfl, rfl⟩
  change F.map (HomotopyCategory.homMk (SSet.Edge.mk' s)) ≫
    l (hv (K.δ 0 s)) = l (hv (K.δ 1 s)) ≫ 𝟙 z
  rw [Category.comp_id]
  have hm : edge (show K _⦋1⦌ from s) ∈ (Finset.univ : Finset (K _⦋1⦌)).image edge :=
    Finset.mem_image_of_mem edge (Finset.mem_univ (show K _⦋1⦌ from s))
  exact hl _ _ hm

private theorem exists_cocone_of_nerveCone {I C : Type u} [SmallCategory I] [SmallCategory C]
    (F : I ⥤ C) (q : simplicialRightCone (nerve I) ⟶ nerve C)
    (hq : simplicialRightConeDiagram.app (nerve I) ≫ q = nerveMap F) :
    ∃ c : Cocone F, nerveCoconeDiagram c = q := by
  let x := (simplicialUndercategoryVertexEquiv (nerveMap F)).symm ⟨q, hq⟩
  obtain ⟨c, hc⟩ := (nerveEquiv.symm.trans
    (Equiv.ofBijective _ (ConcreteCategory.bijective_of_isIso
      ((nerveCoconeIso F).hom.app (op ⦋0⦌))))).surjective x
  refine ⟨c, ?_⟩
  rw [nerveCoconeDiagram_eq_vertexEquiv]
  have hc' : ((nerveCoconeIso F).hom.app (op ⦋0⦌)) (nerveEquiv.symm c) = x := hc
  rw [hc']
  dsimp only [x]
  rw [Equiv.apply_symm_apply]

private theorem exists_ordinary_cocone {I C : Type u} [SmallCategory I] [SmallCategory C]
    (hC : HigherToposTheory.IsFiltered (nerve C)) (F : I ⥤ C)
    (hI : HasCardinalLT (nerve I).N Cardinal.aleph0.{u}) :
    Nonempty (Cocone F) := by
  obtain ⟨q, hq⟩ := hC.2.2 hI (nerveMap F)
  obtain ⟨c, _⟩ := exists_cocone_of_nerveCone F q hq
  exact ⟨c⟩

end OrdinaryNerveFiltered

open OrdinaryNerveFiltered

/-- Every diagram of finite simplicial shape in the nerve of a filtered
ordinary category extends along the actual inclusion into its right cone. -/
theorem exists_rightCone_nerve_of_isFiltered {C : Type u} [SmallCategory C]
    [CategoryTheory.IsFiltered C] {K : SSet.{u}} (hK : K.Finite) (p : K ⟶ nerve C) :
    ∃ q : simplicialRightCone K ⟶ nerve C, simplicialRightConeDiagram.app K ≫ q = p := by
  obtain ⟨c⟩ := nonempty_finiteShapeCocone (transposed p)
  let a : K ⟶ nerve K.HomotopyCategory := nerveAdjunction.unit.app K
  refine ⟨simplicialRightConeFunctor.map a ≫ nerveCoconeDiagram c, ?_⟩
  calc
    _ = (simplicialRightConeDiagram.app K ≫ simplicialRightConeFunctor.map a) ≫
        nerveCoconeDiagram c := (Category.assoc _ _ _).symm
    _ = (a ≫ simplicialRightConeDiagram.app (nerve K.HomotopyCategory)) ≫
        nerveCoconeDiagram c :=
      congrArg (· ≫ nerveCoconeDiagram c) (simplicialRightConeDiagram.naturality a).symm
    _ = a ≫ nerveMap (transposed p) :=
      (Category.assoc _ _ _).trans (congrArg (a ≫ ·) (nerveCoconeDiagram_inl c))
    _ = p := unit_transposed p

/-- The ordinary nerve of a small category is filtered precisely when the
original ordinary category is filtered. -/
theorem isFiltered_nerve_iff_ordinary {C : Type u} [SmallCategory C] :
    HigherToposTheory.IsFiltered (nerve C) ↔ CategoryTheory.IsFiltered C := by
  constructor
  · intro hC
    have hc {I : Type u} [Finite I] (a : I → C) : Nonempty (Cocone (Discrete.functor a)) :=
      exists_ordinary_cocone hC (Discrete.functor a)
        (hasCardinalLT_discreteNerve_nonDegenerate ((hasCardinalLT_aleph0_iff _).2 inferInstance))
    have ⟨empty⟩ := hc (I := ULift.{u} (Fin 0)) (fun i ↦ Fin.elim0 i.down)
    refine { nonempty := ⟨empty.pt⟩, cocone_objs := ?_, cocone_maps := ?_ }
    · intro X Y
      let a (i : ULift.{u} Bool) := if i.down then X else Y
      obtain ⟨c⟩ := hc a
      exact ⟨c.pt, c.ι.app ⟨⟨true⟩⟩, c.ι.app ⟨⟨false⟩⟩, trivial⟩
    · intro X Y f g
      let F : AsSmall.{u} WalkingParallelPair ⥤ C := AsSmall.down ⋙ parallelPair f g
      have : coequalizerShape.{u}.Finite := finite_coequalizerShape
      obtain ⟨c⟩ := exists_ordinary_cocone hC F ((hasCardinalLT_aleph0_iff _).2 inferInstance)
      let u := (AsSmall.up (C := WalkingParallelPair)).obj WalkingParallelPair.one
      refine ⟨c.pt, c.ι.app u, ?_⟩
      have hf := c.w ((AsSmall.up (C := WalkingParallelPair)).map WalkingParallelPairHom.left)
      have hg := c.w ((AsSmall.up (C := WalkingParallelPair)).map WalkingParallelPairHom.right)
      exact hf.trans hg.symm
  · intro hC
    exact (isFiltered_iff _).2 ⟨inferInstance,
      fun {_} hK p ↦ exists_rightCone_nerve_of_isFiltered hK p⟩

end

end HigherToposTheory
