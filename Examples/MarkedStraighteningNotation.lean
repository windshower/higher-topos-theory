import HigherToposTheory.Chapter3.MarkedStraighteningNotation

/-! Over the interval, `St⁺_Δ¹` of the maximally marked interval marks the joined edge of
its nondegenerate edge. That edge runs from the joined vertex of the source to the translate
of the joined vertex of the target along the edge morphism, whose endpoints are distinct
objects of the realized interval. The unit of `St⁺_Δ¹ ⊣ Un⁺_Δ¹` keeps the nondegenerate
edge marked. -/

open CategoryTheory HigherToposTheory SSet
open LeanFormalizations.Quasicategories.RightMappingComparison (vertex)
open scoped Simplicial

universe u

namespace MarkedStraighteningNotationExamples

noncomputable section

private abbrev I : SSet.{u} := Δ[1]
private abbrev base := coherentRealization.obj I.{u}
private abbrev M : MarkedSSetOver I.{u} := MarkedSSetOver.mk (MarkedSSet.sharp.obj I) (𝟙 I)
private abbrev E := straighteningJoinedEdge (𝟙 I.{u}) (𝟙 base) (𝟙 I)

private theorem δ_ne : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≠ stdSimplex.δ 0 := by
  intro h
  have h' := congrArg (fun g ↦ (SSet.yonedaEquiv g : I.{u} _⦋0⦌) 0) h
  exact absurd h' (by decide)

/-- The two labels of the nondegenerate edge of the interval are distinct objects. -/
private theorem labels_ne :
    straighteningEdgeLabel (𝟙 I.{u}) (𝟙 base) (𝟙 I) ≠
      straighteningEdgeTargetLabel (𝟙 I.{u}) (𝟙 base) (𝟙 I) := by
  intro h
  rw [straighteningEdgeLabel, straighteningEdgeTargetLabel, straighteningLabel_eq,
    straighteningLabel_eq] at h
  have h' : vertex coherentRealization coherentRealizationObjectsIso
        (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ 𝟙 I.{u})) =
      vertex coherentRealization coherentRealizationObjectsIso
        (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ 𝟙 I.{u})) := h
  have key (x : I.{u} _⦋0⦌) :
      coherentRealizationObjectsIso.hom.app I (coherentRealizationObjectsIso.inv.app I x) = x :=
    ConcreteCategory.congr_hom (coherentRealizationObjectsIso.inv_hom_id_app I) x
  have hv := congrArg (coherentRealizationObjectsIso.hom.app I.{u}) h'
  change coherentRealizationObjectsIso.hom.app I (coherentRealizationObjectsIso.inv.app I _) =
    coherentRealizationObjectsIso.hom.app I (coherentRealizationObjectsIso.inv.app I _) at hv
  rw [key, key] at hv
  exact δ_ne (by simpa using SSet.yonedaEquiv.injective hv)

example :
    E.{u} ∈ (((markedStraightening I).obj M).value
        (straighteningEdgeLabel (𝟙 I) (𝟙 base) (𝟙 I))).marked ∧
      stdSimplex.δ (1 : Fin 2) ≫ E.{u} =
        straighteningJoinedVertex (𝟙 I) (𝟙 base) (stdSimplex.δ (1 : Fin 2) ≫ 𝟙 I) ∧
      stdSimplex.δ (0 : Fin 2) ≫ E.{u} =
        (coherentStraighteningPresheaf (𝟙 I) (𝟙 base)).translateSimplex
          (straighteningEdgeMorphism (𝟙 I) (𝟙 base) (𝟙 I))
          (straighteningJoinedVertex (𝟙 I) (𝟙 base) (stdSimplex.δ (0 : Fin 2) ≫ 𝟙 I)) ∧
      straighteningEdgeLabel (𝟙 I.{u}) (𝟙 base) (𝟙 I) ≠
        straighteningEdgeTargetLabel (𝟙 I.{u}) (𝟙 base) (𝟙 I) :=
  ⟨straighteningJoinedEdge_mem (MarkedSSet.sharp.obj I) (𝟙 I) (𝟙 base) (Set.mem_univ _),
    straighteningJoinedEdge_source_eq_joinedVertex _ _ _,
    straighteningJoinedEdge_target_eq_translate _ _ _, labels_ne⟩

/-- The unit of `St⁺_Δ¹ ⊣ Un⁺_Δ¹` at the marked interval keeps its nondegenerate edge marked. -/
example :
    𝟙 I.{u} ≫ ((markedStraighteningAdjunction I).unit.app M).left.hom ∈
      ((markedUnstraightening I).obj ((markedStraightening I).obj M)).left.marked :=
  ((markedStraighteningAdjunction I).unit.app M).left.map_mem (Set.mem_univ _)

end

end MarkedStraighteningNotationExamples
