import HigherToposTheory.Chapter2.CartesianOvercategories
import HigherToposTheory.Chapter2.CocartesianEdges
import HigherToposTheory.Chapter1.StandardSimplexEdges

/-! HTT Propositions 2.4.3.1 and 2.4.3.2 on concrete witnesses. The
shared module `CocartesianInverseEdges`, used for the coCartesian fibration `Δ[1] ⟶ Δ[0]`, is not
imported by the Book root. Build it first with
`lake build LeanFormalizations.Quasicategories.CocartesianInverseEdges`, then run
`lake env lean -DwarningAsError=true Examples/CartesianOvercategories.lean`.

The witnesses are the map `p : Δ[1] ⟶ Δ[0]`, which is both a Cartesian and a coCartesian
fibration, and the diagram `q : Δ[0] ⟶ Δ[1]` at the vertex `1`. The edge of `Δ[1]_{/q}` given by
`Δ[1] ⋆ Δ[0] ≅ Δ[2] ⟶ Δ[1]`, the degeneracy that collapses `{1, 2}`, has image `0 ⟶ 1` in
`Δ[1]`. That image is neither Cartesian nor coCartesian over the point. By (2) of both
propositions the edge is neither Cartesian nor coCartesian for `p' : Δ[1]_{/q} ⟶ Δ[0]_{/pq}`. So
`p'` is a Cartesian and a coCartesian fibration by (1), but neither a right nor a left
fibration. -/

open CategoryTheory Limits MorphismProperty Opposite HigherToposTheory SSet
open scoped Simplicial

universe u

namespace CartesianOvercategoriesTests

noncomputable section

private abbrev toPoint : (Δ[1] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _

local instance : InnerFibration toPoint.{u} :=
  (quasicategory_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).1 inferInstance

-- Each vertex has a Cartesian lift of the unique edge of the base: its degenerate edge.
theorem isCartesianFibration_toPoint : IsCartesianFibration toPoint.{u} := by
  refine ⟨inferInstance, fun f y _ ↦ ⟨SSet.const (yonedaEquiv y), ?_,
    stdSimplex.isTerminalObj₀.hom_ext _ _, isPCartesianEdge_const toPoint _⟩⟩
  rw [SSet.comp_const, ← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

theorem isCocartesianFibration_toPoint : IsCocartesianFibration toPoint.{u} :=
  (isCocartesianFibration_iff_shared _).2
    (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isTerminal _
      stdSimplex.isTerminalObj₀)

-- The edge `0 ⟶ 1` is not an equivalence, so it is not Cartesian over the point
-- (Remark 2.4.1.4 (∗)).
theorem not_isCartesianEdge_toPoint_id : ¬ IsCartesianEdge toPoint.{u} (𝟙 (Δ[1] : SSet.{u})) := by
  intro h
  let f := Edge.mk' (yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
  have hf : yonedaEquiv.symm f.edge = 𝟙 (Δ[1] : SSet.{u}) := Equiv.symm_apply_apply _ _
  rw [← hf, isCartesianEdge_iff_isIso_homMk_of_isTerminal _ stdSimplex.isTerminalObj₀] at h
  obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct f).1 h
  exact stdSimplex_one_false_of_edge I.inv rfl rfl

-- The edge `0 ⟶ 1` is not coCartesian over the point: the first outer horn with edges `0 ⟶ 1`
-- and the degenerate edge at `0` has no filler in `Δ[1]`.
theorem not_isCocartesianEdge_toPoint_id :
    ¬ LeanFormalizations.Quasicategories.IsCocartesianEdge toPoint.{u}
      (𝟙 (Δ[1] : SSet.{u})) := by
  intro h
  let e₀₂ : (Δ[1] : SSet.{u}) ⟶ Δ[1] := stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)
  have src : stdSimplex.δ (1 : Fin 2) ≫ 𝟙 (Δ[1] : SSet.{u}) = stdSimplex.δ (1 : Fin 2) ≫ e₀₂ := by
    rw [Category.comp_id]
    change stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
    rw [← Functor.map_comp]
    congr 1
    decide
  let d := horn₂₀.isPushout.desc (𝟙 (Δ[1] : SSet.{u})) e₀₂ src
  have hd₀₁ : horn₂₀.ι₀₁ ≫ d = 𝟙 _ := horn₂₀.isPushout.inl_desc _ _ _
  have hd₀₂ : horn₂₀.ι₀₂ ≫ d = e₀₂ := horn₂₀.isPushout.inr_desc _ _ _
  have sq : CommSq d (horn 2 0).ι toPoint (stdSimplex.isTerminalObj₀.from _) :=
    ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hinit : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge.{u} 0 ≫ d = 𝟙 _ := by
    have : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge.{u} 0 = horn₂₀.ι₀₁ := by
      apply (cancel_mono (horn 2 0).ι).mp
      rw [LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι, horn.ι_ι]
      congr 1
      ext i : 3
      fin_cases i <;> rfl
    rw [this, hd₀₁]
  obtain ⟨l⟩ := ((LeanFormalizations.Quasicategories.isCocartesianEdge_iff_hasLift_firstOuterHorn
    _ _).1 h 0 sq hinit).exists_lift
  have h₁ : stdSimplex.δ (2 : Fin 3) ≫ l.l = 𝟙 _ := by
    rw [← horn.ι_ι (0 : Fin 3) 2 (by decide), Category.assoc, l.fac_left]
    exact hd₀₁
  have h₂ : stdSimplex.δ (1 : Fin 3) ≫ l.l = e₀₂ := by
    rw [← horn.ι_ι (0 : Fin 3) 1 (by decide), Category.assoc, l.fac_left]
    exact hd₀₂
  have v₁ : SSet.yonedaEquiv l.l 1 = 1 := by
    have := congrArg (fun z : Δ[1] _⦋1⦌ ↦ z 1) (congrArg SSet.yonedaEquiv h₁)
    rw [stdSimplex.yonedaEquiv_δ_comp] at this
    exact this
  have v₂ : SSet.yonedaEquiv l.l 2 = 0 := by
    have := congrArg (fun z : Δ[1] _⦋1⦌ ↦ z 1) (congrArg SSet.yonedaEquiv h₂)
    rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_map] at this
    exact this
  have le : SSet.yonedaEquiv l.l 1 ≤ SSet.yonedaEquiv l.l 2 :=
    stdSimplex.monotone_apply (SSet.yonedaEquiv l.l) (by decide : (1 : Fin 3) ≤ 2)
  rw [v₁, v₂] at le
  exact absurd le (by decide)

/-! ### The overcategory of the vertex `1` -/

/-- The vertex `1` of `Δ[1]`. -/
private abbrev one : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ (0 : Fin 2)

/-- The map `Δ[1] ⋆ Δ[0] ≅ Δ[2] ⟶ Δ[1]` collapsing the vertices `1` and `2`. -/
private abbrev overEdgeMap : simplicialJoin (Δ[1] : SSet.{u}) Δ[0] ⟶ Δ[1] :=
  (simplicialJoinStdIso 1 0).hom ≫ stdSimplex.σ (1 : Fin 2)

private theorem overEdgeMap_inr :
    simplicialJoinInr (Δ[1] : SSet.{u}) Δ[0] ≫ overEdgeMap = one := by
  rw [← Category.assoc, simplicialJoinStdIso_inr]
  change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _
  rw [← Functor.map_comp]
  congr 1
  decide

private theorem overEdgeMap_inl :
    simplicialJoinInl (Δ[1] : SSet.{u}) Δ[0] ≫ overEdgeMap = 𝟙 _ := by
  rw [← Category.assoc, simplicialJoinStdIso_inl, ← CategoryTheory.Functor.map_id stdSimplex]
  change stdSimplex.map _ ≫ stdSimplex.map _ = _
  rw [← Functor.map_comp]
  congr 1
  decide

/-- The edge of `Δ[1]_{/1}` over `0 ⟶ 1`. -/
def overEdge : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory one.{u} :=
  (simplicialOvercategoryHomEquiv one (Δ[1] : SSet.{u})).symm ⟨overEdgeMap, overEdgeMap_inr⟩

theorem overEdge_projection :
    overEdge.{u} ≫ simplicialOvercategoryProjection one = 𝟙 (Δ[1] : SSet.{u}) := by
  rw [simplicialOvercategoryProjection_homEquiv, overEdge, Equiv.apply_symm_apply]
  exact overEdgeMap_inl

/-! ### Proposition 2.4.3.1 -/

-- (1): the induced map of overcategories is a Cartesian fibration.
theorem isCartesianFibration_postcomp :
    IsCartesianFibration (simplicialOvercategoryPostcomp one.{u} toPoint) :=
  isCartesianFibration_toPoint.isCartesianFibration_simplicialOvercategoryPostcomp _

-- (2): the edge over `0 ⟶ 1` is not Cartesian, because its image in `Δ[1]` is not.
theorem not_isCartesianEdge_overEdge :
    ¬ IsCartesianEdge (simplicialOvercategoryPostcomp one.{u} toPoint) overEdge := by
  rw [isCartesianFibration_toPoint.isCartesianEdge_simplicialOvercategoryPostcomp_iff,
    overEdge_projection]
  exact not_isCartesianEdge_toPoint_id

-- So `p'` is a Cartesian fibration that is not a right fibration (Proposition 2.4.2.4).
theorem not_isRightFibration_postcomp :
    ¬ IsRightFibration (simplicialOvercategoryPostcomp one.{u} toPoint) := fun h ↦
  not_isCartesianEdge_overEdge
    (((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1 h).2 _)

-- (2), "if": an edge whose image is degenerate is Cartesian, through the image alone.
example (f : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory one.{u}) (x : (Δ[1] : SSet.{u}) _⦋0⦌)
    (hf : f ≫ simplicialOvercategoryProjection one = SSet.const x) :
    IsCartesianEdge (simplicialOvercategoryPostcomp one.{u} toPoint) f :=
  isCartesianEdge_simplicialOvercategoryPostcomp_of_isCartesianEdge _ _ f
    (hf ▸ isPCartesianEdge_const toPoint x)

-- Assertion (i): the unique edge of `Δ[0]_{/pq}` ending at the image of a vertex lifts to an
-- edge whose image in `Δ[1]` is Cartesian.
example (y : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory one.{u})
    (e : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory (one ≫ toPoint))
    (he : y ≫ simplicialOvercategoryPostcomp one toPoint = stdSimplex.δ (0 : Fin 2) ≫ e) :
    ∃ f : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory one,
      stdSimplex.δ (0 : Fin 2) ≫ f = y ∧ f ≫ simplicialOvercategoryPostcomp one toPoint = e ∧
        IsCartesianEdge (simplicialOvercategoryPostcomp one toPoint) f ∧
          IsCartesianEdge toPoint (f ≫ simplicialOvercategoryProjection one) :=
  isCartesianFibration_toPoint.exists_isCartesianEdge_simplicialOvercategoryPostcomp _ y e he

/-! ### Proposition 2.4.3.2 -/

-- (1): the induced map of overcategories is a coCartesian fibration.
theorem isCocartesianFibration_postcomp :
    IsCocartesianFibration (simplicialOvercategoryPostcomp one.{u} toPoint) :=
  isCocartesianFibration_toPoint.isCocartesianFibration_simplicialOvercategoryPostcomp _

-- (2): the edge over `0 ⟶ 1` is not coCartesian, because its image in `Δ[1]` is not.
theorem not_isCocartesianEdge_overEdge :
    ¬ LeanFormalizations.Quasicategories.IsCocartesianEdge
      (simplicialOvercategoryPostcomp one.{u} toPoint) overEdge := by
  rw [isCocartesianFibration_toPoint.isCocartesianEdge_simplicialOvercategoryPostcomp_iff,
    overEdge_projection]
  exact not_isCocartesianEdge_toPoint_id

-- The same statement with the source's definition of coCartesian edges.
example : ¬ IsCartesianEdge (opFunctor.map (simplicialOvercategoryPostcomp one.{u} toPoint))
    (LeanFormalizations.Quasicategories.opEdgeMap overEdge) := by
  rw [isCocartesianFibration_toPoint.isCartesianEdge_op_simplicialOvercategoryPostcomp_iff,
    overEdge_projection, isCartesianEdge_iff_shared,
    ← LeanFormalizations.Quasicategories.isCocartesianEdge_iff_isCartesianEdge_op]
  exact not_isCocartesianEdge_toPoint_id

-- So `p'` is a coCartesian fibration that is not a left fibration.
theorem not_isLeftFibration_postcomp :
    ¬ IsLeftFibration (simplicialOvercategoryPostcomp one.{u} toPoint) := fun h ↦
  not_isCocartesianEdge_overEdge
    (((LeanFormalizations.Quasicategories.leftFibrations_iff_cocartesianFibrations_and_all_edges
      _).1 ((isLeftFibration_iff_leftFibrations _).1 h)).2 _)

end

end CartesianOvercategoriesTests
