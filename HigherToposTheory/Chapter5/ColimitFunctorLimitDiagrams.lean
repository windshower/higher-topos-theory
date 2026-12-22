module

public import HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
public import HigherToposTheory.Chapter5.ColimitDiagramRestriction
public import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.UniversalColimits
import all HigherToposTheory.Chapter5.ColimitDiagramRestriction
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter5.PrintedYonedaLimits

/-!
# Pointwise colimits of functors that preserve a limit diagram

Let `C` be a quasicategory with a colimit functor `Fun(K, C) ⟶ C`, given as in
[HTT §5.3.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=411) by a section of the
restriction from colimit diagrams to their bases. Suppose that this functor preserves the limit
diagrams of shape `L`. If the functors `F_k : A ⟶ C` in a diagram indexed by `K` all send a cone
`c : Lᐊ ⟶ A` to a limit diagram, then so does their pointwise colimit.

* `isLimitDiagram_comp_of_colimitFunctorFromSection` is this statement.
* `colimitFunctor_eq_apex` says that the colimit functor is the value of the chosen colimit
  diagrams at the cone point.

By restriction along `c` we may take `A = Lᐊ`. The colimit functor applied to the transposed
diagram `Lᐊ ⟶ Fun(K, C)` is then the cone point of a second pointwise colimit diagram with the
same base, so it is equivalent to the given pointwise colimit.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

namespace FunctorFilteredColimits

/-- The cone restriction is precomposition by the original base inclusion. -/
theorem colimitDiagramRestriction_eq {I C : SSet.{u}} :
    colimitDiagramRestriction I C =
      (colimitDiagrams I C).ι ≫ (pre (simplicialJoinInl I (Δ[0] : SSet.{u}))).app C := by
  unfold colimitDiagramRestriction
  rfl

/-- The original last vertex of the joined colimit shape. -/
abbrev coneApex (I : SSet.{u}) : (simplicialRightCone I) _⦋0⦌ :=
  (simplicialJoinInr I (Δ[0] : SSet.{u})).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)

set_option backward.isDefEq.respectTransparency false in
/-- The colimit functor evaluates its coherent choice of cones at the original apex. -/
theorem colimitFunctor_eq_apex {I C : SSet.{u}}
    (s : functorSimplicialSet I C ⟶ (colimitDiagrams I C : SSet.{u})) :
    colimitFunctorFromSection s = s ≫ (colimitDiagrams I C).ι ≫ evalAtVertex (coneApex I) C := by
  change s ≫ (colimitDiagrams I C).ι ≫
    (colimitDiagramApexInclusion I ((ihom (simplicialRightCone I)).obj C) ≫
      (ihom.ev (simplicialRightCone I)).app C) =
    s ≫ (colimitDiagrams I C).ι ≫ evalAtVertex (coneApex I) C
  have hConst : (stdSimplex.isTerminalObj₀.from ((ihom (simplicialRightCone I)).obj C)) =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have h : evalAtVertex (coneApex I) C = lift (SSet.const (coneApex I)) (𝟙 _) ≫
      (ihom.ev (simplicialRightCone I)).app C := by
    rw [← Category.id_comp (evalAtVertex (coneApex I) C), comp_evalAtVertex, uncurry_id_eq_ev]
  rw [h]
  change _ ≫ _ ≫ lift (_ ≫ _) _ ≫ _ = _
  rw [hConst, SSet.const_comp]

end FunctorFilteredColimits

open FunctorFilteredColimits

variable {A K L C : SSet.{u}}

/-- The cone point of a diagram is its value at the last vertex. -/
theorem colimitConeApex_eq_app_coneApex (q : simplicialRightCone K ⟶ C) :
    colimitConeApex q = q.app (op ⦋0⦌) (coneApex K) := by
  have h : SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u})) = coneApex K := by
    rw [← Category.id_comp (simplicialJoinInr K (Δ[0] : SSet.{u})), SSet.yonedaEquiv_comp]
    exact congrArg _ (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
  exact (SSet.yonedaEquiv_comp (simplicialJoinInr K (Δ[0] : SSet.{u})) q).trans
    (congrArg _ h)

set_option backward.isDefEq.respectTransparency false in
/-- Let `q : K▹ ⟶ Fun(T, C)` be a pointwise colimit diagram. The functor at its cone point is
equivalent to the composite of the colimit functor of `K` with the transpose `T ⟶ Fun(K, C)` of
the base of `q`. -/
private theorem areHomotopic_apex_transpose [C.Quasicategory] {T : SSet.{u}}
    {s : functorSimplicialSet K C ⟶ (colimitDiagrams K C : SSet.{u})}
    (hs : s ≫ colimitDiagramRestriction K C = 𝟙 _)
    (q : simplicialRightCone K ⟶ (ihom T).obj C)
    (hq : ∀ x : T _⦋0⦌, IsColimitDiagram (q ≫ evalAtVertex x C)) :
    AreHomotopic ((functionSpaceVertexEquiv T C).symm (colimitConeApex q))
      (transposeFamily (simplicialRightConeDiagram.app K ≫ q) ≫ colimitFunctorFromSection s) := by
  let p := simplicialRightConeDiagram.app K ≫ q
  let t : T ⟶ (ihom K).obj C := transposeFamily p
  let g : T ⟶ (ihom (simplicialRightCone K)).obj C := t ≫ s ≫ (colimitDiagrams K C).ι
  let r : simplicialRightCone K ⟶ (ihom T).obj C := transposeFamily g
  let : ((ihom T).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hr : IsColimitDiagram r := by
    refine colimitDiagram_of_pointwise fun x ↦ ?_
    dsimp only [r]
    rw [transposeFamily_apply, ← diagramVertexEquiv_eq]
    exact (mem_colimitDiagrams_vertex _).1 ((t ≫ s).app (op ⦋0⦌) x).property
  have hb : simplicialRightConeDiagram.app K ≫ q = simplicialRightConeDiagram.app K ≫ r := by
    have hg : g ≫ (pre (simplicialRightConeDiagram.app K)).app C = t := by
      dsimp only [g]
      rw [Category.assoc, Category.assoc]
      change t ≫ s ≫ (colimitDiagrams K C).ι ≫
        (pre (simplicialJoinInl K (Δ[0] : SSet.{u}))).app C = t
      rw [← colimitDiagramRestriction_eq, hs]
      exact Category.comp_id t
    have h := transposeFamily_pre (simplicialRightConeDiagram.app K) r
    dsimp only [r] at h ⊢
    rw [transposeFamily_twice, hg] at h
    have h' := congrArg (fun f ↦ transposeFamily f) h
    dsimp only [t] at h'
    rw [transposeFamily_twice, transposeFamily_twice] at h'
    exact h'.symm
  have hrApex : (functionSpaceVertexEquiv T C).symm (colimitConeApex r) =
      t ≫ colimitFunctorFromSection s := by
    rw [colimitConeApex_eq_app_coneApex, ← transposeFamily_apply, transposeFamily_twice,
      colimitFunctor_eq_apex]
    simp only [g, Category.assoc]
  obtain ⟨e⟩ := isomorphic_colimitConeApex_of_same_base (colimitDiagram_of_pointwise hq) hr hb
  change AreHomotopic _ (t ≫ colimitFunctorFromSection s)
  rw [← hrApex, AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  exact ⟨e⟩

set_option backward.isDefEq.respectTransparency false in
/-- **A pointwise colimit of functors preserves the limit diagrams that all the functors preserve,
if the colimit functor preserves limits of that shape.** Let `s` be a choice of colimit diagrams
of shape `K` in `C` whose colimit functor preserves limit diagrams of shape `L`. Let `c` be a cone
of shape `L` in `A`, and let `q : K▹ ⟶ Fun(A, C)` be a cone of functors whose values at the
objects of `c` are colimit diagrams. If every functor in the base of `q` sends `c` to a limit
diagram, then so does the functor at the cone point of `q`. -/
theorem isLimitDiagram_comp_of_colimitFunctorFromSection [C.Quasicategory]
    {s : functorSimplicialSet K C ⟶ (colimitDiagrams K C : SSet.{u})}
    (hs : s ≫ colimitDiagramRestriction K C = 𝟙 _)
    (hlim : ∀ t : simplicialLeftCone L ⟶ functorSimplicialSet K C, IsLimitDiagram t →
      IsLimitDiagram (t ≫ colimitFunctorFromSection s))
    (c : simplicialLeftCone L ⟶ A) (q : simplicialRightCone K ⟶ (ihom A).obj C)
    (hq : ∀ x : (simplicialLeftCone L) _⦋0⦌,
      IsColimitDiagram (q ≫ evalAtVertex (c.app (op ⦋0⦌) x) C))
    (hc : ∀ k : K _⦋0⦌, IsLimitDiagram (c ≫ (functionSpaceVertexEquiv A C).symm
      ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k))) :
    IsLimitDiagram (c ≫ (functionSpaceVertexEquiv A C).symm (colimitConeApex q)) := by
  have hpre (z : ((ihom A).obj C) _⦋0⦌) :
      (functionSpaceVertexEquiv _ C).symm (((pre c).app C).app (op ⦋0⦌) z) =
        c ≫ (functionSpaceVertexEquiv A C).symm z := by
    obtain ⟨F, rfl⟩ := (functionSpaceVertexEquiv A C).surjective z
    rw [functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  let q' : simplicialRightCone K ⟶ (ihom (simplicialLeftCone L)).obj C := q ≫ (pre c).app C
  have hq' (x : (simplicialLeftCone L) _⦋0⦌) : IsColimitDiagram (q' ≫ evalAtVertex x C) := by
    dsimp only [q']
    rw [Category.assoc, evalAtVertex_pre]
    exact hq x
  let t : simplicialLeftCone L ⟶ (ihom K).obj C :=
    transposeFamily (simplicialRightConeDiagram.app K ≫ q')
  have ht : IsLimitDiagram t := isLimitDiagram_functor_of_pointwise t fun k ↦ by
    dsimp only [t, q']
    rw [transposeFamily_apply, ← Category.assoc]
    change IsLimitDiagram ((functionSpaceVertexEquiv _ C).symm (((pre c).app C).app (op ⦋0⦌)
      ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k)))
    exact (congrArg (fun f : simplicialLeftCone L ⟶ C ↦ IsLimitDiagram f) (hpre _)).mpr (hc k)
  have h := (isLimitDiagram_iff_of_areHomotopic (areHomotopic_apex_transpose hs q' hq')).2
    (hlim t ht)
  have hapex : colimitConeApex q' = ((pre c).app C).app (op ⦋0⦌) (colimitConeApex q) := by
    unfold colimitConeApex
    rw [← SSet.yonedaEquiv_comp, Category.assoc]
  rwa [hapex, hpre] at h

end

end HigherToposTheory
