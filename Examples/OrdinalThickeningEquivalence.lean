module

import HigherToposTheory.Chapter1.OrdinalThickeningEquivalence

/-! The long Hom of the actual coherent triangle has a moving edge from the
direct path to the composite through the middle vertex. The ordinal
augmentation identifies those vertices with the original arrow 0 → 2. -/

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.OrdinalThickeningExample

private abbrev Ordinal := ULift.{1} (Fin 3)
private abbrev x : SimplicialThickening Ordinal := ⟨⟨0⟩⟩
private abbrev y : SimplicialThickening Ordinal := ⟨⟨1⟩⟩
private abbrev z : SimplicialThickening Ordinal := ⟨⟨2⟩⟩

private theorem hxy : x.as < y.as := by decide
private theorem hyz : y.as < z.as := by decide
private theorem hxz : x.as < z.as := hxy.trans hyz

private abbrev direct : x ⟶ z := thickeningEndpointPath x.as z.as hxz.le
private abbrev viaMiddle : x ⟶ z :=
  (thickeningEndpointPath x.as y.as hxy.le : x ⟶ y) ≫
    (thickeningEndpointPath y.as z.as hyz.le : y ⟶ z)

example :
    ThickeningEndpointComposite [x.as, y.as, z.as] viaMiddle ∧
      ThickeningEndpointComposite [x.as, z.as] direct := by
  constructor
  · simpa only [Category.id_comp, List.cons_append, List.nil_append] using
      (((ThickeningEndpointComposite.single x).appendLast hxy).appendLast hyz)
  · simpa only [Category.id_comp, List.cons_append, List.nil_append] using (ThickeningEndpointComposite.single x).appendLast hxz

example :
    let edge := thickeningTriangleEdge (x := x) (y := y) (z := z) hxy.le hyz.le
    stdSimplex.δ (1 : Fin 2) ≫ edge ≠ stdSimplex.δ (0 : Fin 2) ≫ edge := by
  dsimp only
  rw [thickeningTriangleEdge_source, thickeningTriangleEdge_target,
    ← thickeningVertexOfPath_comp]
  intro h
  have hdeg := (thickeningEndpointVertices_comp_eq_iff (x := x) (y := y) (z := z)
    hxy.le hyz.le).1 h.symm
  exact hdeg.elim hxy.ne hyz.ne

private noncomputable abbrev augmentation :=
  (coherentRealizationStdSimplexIso.{1}.app ⦋2⦌).inv ≫ coherentRealizationOrdinalAugmentation 2

example :
    ∃ f : (augmentation.obj x ⟶[SSet.{1}] augmentation.obj z) _⦋0⦌,
      (augmentation.map x z).app (op ⦋0⦌) (nerveEquiv.symm direct) = f ∧
      (augmentation.map x z).app (op ⦋0⦌) (nerveEquiv.symm viaMiddle) = f := by
  rw [show augmentation = thickeningToOrdinal Ordinal from
    coherentRealizationOrdinalAugmentation_precomp 2]
  exact ⟨_, thickeningToOrdinal_map_app x z _ _, thickeningToOrdinal_map_app x z _ _⟩

example :
    IsEmpty ((augmentation.obj z ⟶[SSet.{1}] augmentation.obj x) _⦋0⦌) := by
  simp only [augmentation, coherentRealizationOrdinalAugmentation_precomp]
  refine ⟨fun f ↦ hxz.not_ge ?_⟩
  have h := @leOfHom Ordinal _ ((thickeningToOrdinal Ordinal).obj z)
    ((thickeningToOrdinal Ordinal).obj x) f
  simpa only [thickeningToOrdinal_obj] using h

end HigherToposTheory.OrdinalThickeningExample
