module

public import HigherToposTheory.Chapter7.LocalSurjectivityOnSections
public import HigherToposTheory.Chapter7.SheafPullbackSections
public import HigherToposTheory.Chapter7.SheafSliceLimits
import all HigherToposTheory.Chapter6.MapsToDiscreteObjects
import all HigherToposTheory.Chapter7.LocalSurjectivityOnSections
import all HigherToposTheory.Chapter7.SheafPullbackSections

/-!
# Local fillers in the fibres of a connective morphism of sheaves

Let `f : F ⟶ G` be an `n`-connective morphism of sheaves of spaces on a topological space `X`, for
example an `∞`-connective one, and let `s` be a section of `G` over an open subset `U`. The fibre
`E` of `f` over `s` is a sheaf with `E(V)` the homotopy fibre of `F(V) ⟶ G(V)` over `s` for `V ⊆ U`.
We show that for `k ≤ n` and `V ⊆ U` every map `∂Δ[k] ⟶ E(V)` extends to `Δ[k]` near each point of
`V`.
This is a step towards the hypercompleteness of `Shv(X)` for spaces of finite covering dimension, a
special case of [HTT Corollary 7.2.1.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=740).
Base change of connectivity (HTT Proposition 6.5.1.16) is not used.

## Construction

The functor `F ↦ F(- ∩ U)` turns `s` into a morphism `h : t ⟶ G(- ∩ U)` from a final sheaf, and `E`
is the pullback of `F(- ∩ U)` along `h`. Near points of the boundary of `U` it need not have local
fillers, so only the open subsets of `U` are considered.

## Proof

For `k = 0`, components of `G(V)` lift locally to `F`, and `E(W)` maps onto the fibre product of
components. For `k = j + 1`, let `A` be the cotensor of `f` by `∂Δ[j + 1]` over `G`. Pullback along
`h` carries `A(- ∩ U)` to the cotensor `B` of `E` by `∂Δ[j + 1]`, and the constant spheres
`F ⟶ A` to the constant spheres `E ⟶ B`. A map `∂Δ[j + 1] ⟶ E(V)` determines a component of
`B(V)`. Its image in `A(V)` is locally a constant sphere because `f` is `n`-connective. Since the
square of `E`, `B`, `F(- ∩ U)` and `A(- ∩ U)` is a pullback square, the component of `B(V)` is
locally a constant sphere of `E`.

## Main results

- `exists_edge_isFinal_infSheaves`: sections over `U` as morphisms from a final sheaf.
- `sheafFibre` and `sheafFibreMap`: the fibre and its morphism to `F(- ∩ U)`.
- `IsNConnective.exists_local_boundary_filler_sheafFibre`: the local fillers.
- `exists_isPullbackSquare_sheafFibre`: the pullback square of the sections over `V`.
- `IsNConnective.exists_sheafFibre`: both statements for a given section `s`.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories (IsFinal)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {X : Type (u + 1)} [TopologicalSpace X]

/-! ### Local surjectivity over an open subset -/

/-- Every component of the sections of `Q` over an open subset `V` of `U` comes, near each point of
`V`, from `P`. -/
private def LocallySurjectiveOn (U : Opens X)
    {P Q : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} (e : Edge P Q) : Prop :=
  ∀ ⦃V : Opens X⦄, V ≤ U → ∀ ⦃x : X⦄, x ∈ V → ∀ c : π₀ (sheafSections Q V),
    ∃ (W : Opens X) (hWV : W ≤ V), x ∈ W ∧
      mapπ₀ (sheafSectionsRestriction Q hWV) c ∈ Set.range (mapπ₀ (sheafSectionsMap e W))

/-- The condition depends only on the edge, not on the names of its endpoints. -/
private theorem LocallySurjectiveOn.of_edge_eq {U : Opens X}
    {P Q P' Q' : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} {e : Edge P Q} {e' : Edge P' Q'}
    (h : LocallySurjectiveOn U e) (he : e'.edge = e.edge) : LocallySurjectiveOn U e' := by
  obtain rfl : P' = P := e'.src_eq.symm.trans ((congrArg _ he).trans e.src_eq)
  obtain rfl : Q' = Q := e'.tgt_eq.symm.trans ((congrArg _ he).trans e.tgt_eq)
  rwa [Edge.ext he]

/-- Local surjectivity passes to the restriction to `U`. -/
private theorem LocallySurjectiveOn.map_infSheaves
    {P Q : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} {e : Edge P Q}
    (h : LocallySurjectiveOn ⊤ e) (U : Opens X) :
    LocallySurjectiveOn U (e.map (infSheaves U spaces.{u})) := by
  intro V hVU x hx c
  let c' : π₀ (sheafSections Q (V ⊓ U)) := c
  obtain ⟨W, hW, hxW, y, hy⟩ := h le_top (⟨hx, hVU hx⟩ : x ∈ V ⊓ U) c'
  refine ⟨W, hW.trans inf_le_left, hxW,
    (mapπ₀ (sheafSectionsRestriction P (inf_le_left : W ⊓ U ≤ W)) y : π₀ (sheafSections P (W ⊓ U))),
    ?_⟩
  rw [sheafSectionsMap_infSheaves, sheafSectionsRestriction_infSheaves]
  refine (mapπ₀_sheafSectionsMap_restriction e inf_le_left y).trans ?_
  exact (congrArg _ hy).trans (mapπ₀_sheafSectionsRestriction_comp _ _ _)

/-! ### Constant spheres of sections -/

private theorem conePointClass_eq_const_of_edge {K : SSet.{u}} {S : SSet.{u + 1}}
    (i : (SSet.uliftFunctor.{u + 1, u}).obj K ≅ S) {y₀ y a : spaces.{u} _⦋0⦌}
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) S ⟶ spaces.{u}}
    {κ : simplicialJoin (Δ[1] : SSet.{u + 1}) S ⟶ spaces.{u}} (h : IsConstantConeMorphism y₀ q κ)
    (ha : simplicialLeftConePoint.app S ≫ q = SSet.const a)
    (hy : simplicialLeftConeDiagram.app S ≫ q = SSet.const y) (e : Edge y a)
    (he : e.edge = h.apexEdge.edge) (p : (spaces.vertexEquiv y).obj _⦋0⦌) :
    conePointClass i q ha hy (π₀.mk ((spacesHom e).hom.app _ p)) =
      simplicialMapClass (SSet.const p) := by
  obtain rfl : y = y₀ := e.src_eq.symm.trans ((congrArg _ he).trans h.apexEdge.src_eq)
  obtain rfl : a = _ := e.tgt_eq.symm.trans ((congrArg _ he).trans h.apexEdge.tgt_eq)
  obtain rfl : e = h.apexEdge := Edge.ext he
  exact h.conePointClass_apexEdge i ha hy p

private theorem sphereClass_apexEdge {E : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} {j : ℕ}
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[j + 1] : SSet.{u + 1}) ⟶
      (sheavesOfSpace X spaces.{u} : SSet.{u + 1})}
    {κ : simplicialJoin (Δ[1] : SSet.{u + 1}) (∂Δ[j + 1] : SSet.{u + 1}) ⟶
      (sheavesOfSpace X spaces.{u} : SSet.{u + 1})}
    (hκ : IsConstantConeMorphism E q κ)
    (ha : simplicialLeftConePoint.app _ ≫ q =
      SSet.const (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)))
    (hE : simplicialLeftConeDiagram.app _ ≫ q = SSet.const E) (W : Opens X)
    (p : (sheafSections E W) _⦋0⦌) :
    sphereClass q ha hE W (mapπ₀ (sheafSectionsMap hκ.apexEdge W) (π₀.mk p)) =
      simplicialMapClass (SSet.const p) := by
  rw [mapπ₀_mk]
  exact conePointClass_eq_const_of_edge _
    ((hκ.comp (sheavesOfSpace X spaces.{u}).ι).comp (evalAtVertex (posetOpVertex W) _)) _ _
    (sheafValueMap hκ.apexEdge W) rfl p

/-! ### Fillers in the fibre -/

section Fibre

variable {Z t : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} {h : Edge t Z}
  (P : SlicePullback (SSet.const t) (SSet.const Z) (SSet.yonedaEquiv.symm h.edge))
  {a : (simplicialOvercategory (SSet.const Z : (Δ[0] : SSet.{u + 1}) ⟶
    (sheavesOfSpace X spaces.{u} : SSet.{u + 1}))) _⦋0⦌}

private theorem exists_section_of_locallySurjectiveOn (ht : IsFinal _ t) {U : Opens X}
    (hs : LocallySurjectiveOn U (overVertexEdgeStruct Z a)) {V : Opens X} (hVU : V ≤ U) {x : X}
    (hx : x ∈ V) : ∃ W ≤ V, x ∈ W ∧ Nonempty ((sheafSections ((simplicialOvercategoryProjection
      (SSet.const t)).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) a)) W) _⦋0⦌) := by
  obtain ⟨p⟩ := nonempty_sheafSections_of_isFinal ht V
  obtain ⟨W, hWV, hxW, z, hz⟩ := hs hVU hx (mapπ₀ (sheafSectionsMap h V) (π₀.mk p))
  obtain ⟨m, -, -⟩ := P.exists_π₀_sheafSections_object a
    (mapπ₀ (sheafSectionsRestriction t hWV) (π₀.mk p)) z
    ((mapπ₀_sheafSectionsMap_restriction h hWV _).trans hz.symm)
  obtain ⟨m, rfl⟩ := π₀.mk_surjective m
  exact ⟨W, hWV, hxW, ⟨m⟩⟩

private theorem exists_filler_of_locallySurjectiveOn (ht : IsFinal _ t) {U : Opens X} {j : ℕ}
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[j + 1] : SSet.{u + 1}) ⟶
      simplicialOvercategory (SSet.const Z : (Δ[0] : SSet.{u + 1}) ⟶
        (sheavesOfSpace X spaces.{u} : SSet.{u + 1}))}
    {κ : simplicialJoin (Δ[1] : SSet.{u + 1}) (∂Δ[j + 1] : SSet.{u + 1}) ⟶
      simplicialOvercategory (SSet.const Z : (Δ[0] : SSet.{u + 1}) ⟶
        (sheavesOfSpace X spaces.{u} : SSet.{u + 1}))}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const a) (hlim : IsLimitDiagram q)
    (hκ : IsConstantConeMorphism a q κ)
    (hs : LocallySurjectiveOn U (hκ.apexEdge.map (simplicialOvercategoryProjection _)))
    {V : Opens X} (hVU : V ≤ U)
    (g : (∂Δ[j + 1] : SSet.{u}) ⟶ sheafSections ((simplicialOvercategoryProjection
      (SSet.const t)).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) a)) V) {x : X} (hx : x ∈ V) :
    ∃ (W : Opens X) (hWV : W ≤ V), x ∈ W ∧ ∃ φ : (Δ[j + 1] : SSet.{u}) ⟶ sheafSections _ W,
      (SSet.boundary (j + 1)).ι ≫ φ = g ≫ sheafSectionsRestriction _ hWV := by
  let π := simplicialOvercategoryProjection
    (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ (sheavesOfSpace X spaces.{u} : SSet.{u + 1}))
  let qE := (q ≫ P.functor) ≫ π
  have hE := (hκ.comp P.functor).comp π
  have ha : simplicialLeftConePoint.app _ ≫ qE =
      SSet.const (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qE)) := by
    apply SSet.yonedaEquiv.injective
    exact (SSet.yonedaEquiv_const _).symm
  have hdiag : simplicialLeftConeDiagram.app _ ≫ qE =
      SSet.const (π.app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) a)) := by
    change simplicialJoinInr _ _ ≫ (q ≫ P.functor) ≫ π = _
    rw [← Category.assoc, ← Category.assoc, hq, SSet.const_comp, SSet.const_comp]
  have hlimE : IsLimitDiagram qE := by
    have h := P.isLimitDiagram_comp_functor_projection ht hlim
    rwa [← Category.assoc] at h
  obtain ⟨c, hc⟩ := sphereClass_surjective qE ha hdiag hlimE V (simplicialMapClass g)
  let σ := hκ.apexEdge
  obtain ⟨W, hWV, hxW, y, hy⟩ := hs hVU hx (mapπ₀ (sheafSectionsMap (P.edge _) V) c)
  obtain ⟨y', -, hy'⟩ := P.exists_π₀_sheafSections σ y (mapπ₀ (sheafSectionsRestriction _ hWV) c)
    (hy.trans (mapπ₀_sheafSectionsMap_restriction (P.edge _) hWV c).symm)
  obtain ⟨y', rfl⟩ := π₀.mk_surjective y'
  refine ⟨W, hWV, hxW, (exists_simplex_extension_iff_simplicialMapClass_eq_const _).2 ⟨y', ?_⟩⟩
  rw [← simplicialMapClasses_map_class, ← hc, ← sphereClass_restriction qE ha hdiag,
    ← sphereClass_apexEdge hE ha hdiag W y']
  exact congrArg _ hy'.symm

end Fibre

/-! ### Fibres of morphisms of sheaves over sections -/

/-- A section `s` of a sheaf `G` over `U` is a morphism from a final sheaf `t` to the sheaf
`G(- ∩ U)`. Over every open subset `V`, it picks the component of the restriction of `s` to
`V ∩ U`. -/
theorem exists_edge_isFinal_infSheaves {U : Opens X}
    (G : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) (s : (sheafSections G U) _⦋0⦌) :
    ∃ (t : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) (_ : IsFinal _ t)
      (h : Edge t ((infSheaves U spaces.{u}).app (op ⦋0⦌) G)),
      ∀ (V : Opens X) (p : π₀ (sheafSections t V)),
        (mapπ₀ (sheafSectionsMap h V) p : π₀ (sheafSections G (V ⊓ U))) =
          mapπ₀ (sheafSectionsRestriction G inf_le_right) (π₀.mk s) := by
  obtain ⟨t, ht, h, p₀, hp₀⟩ := exists_edge_isFinal_sheafSections_top
    ((infSheaves U spaces.{u}).app (op ⦋0⦌) G)
    ((sheafSectionsRestriction G (inf_le_right : ⊤ ⊓ U ≤ U)).app _ s)
  refine ⟨t, ht, h, fun V p ↦ ?_⟩
  have : Subsingleton (π₀ (sheafSections t V)) := subsingleton_π₀_of_isFinal_spaces (by
    have h := (isFinal_sheavesOfSpace_iff ⟨_, isFinal_onePointSpace⟩ t).1 ht V
    rwa [sheafEvaluation_app_vertex] at h)
  rw [Subsingleton.elim p (mapπ₀ (sheafSectionsRestriction t (le_top : V ≤ ⊤)) (π₀.mk p₀))]
  refine (mapπ₀_sheafSectionsMap_restriction h le_top _).trans ?_
  refine (congrArg _ hp₀).trans ?_
  rw [sheafSectionsRestriction_infSheaves]
  exact mapπ₀_sheafSectionsRestriction_comp _ _ (π₀.mk s)

variable {F G t : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} {U : Opens X}
  {h : Edge t ((infSheaves U spaces.{u}).app (op ⦋0⦌) G)}

/-- The fibre of a morphism `f : F ⟶ G` of sheaves over a morphism `h : t ⟶ G(- ∩ U)`: the pullback
of `F(- ∩ U)` along `h`, computed by the pullback functor `P`. If `t` is final, then `h` is a
section of `G` over `U`. -/
@[expose] def sheafFibre (P : SlicePullback (SSet.const t)
    (SSet.const ((infSheaves U spaces.{u}).app (op ⦋0⦌) G)) (SSet.yonedaEquiv.symm h.edge))
    (f : Edge F G) : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
  (simplicialOvercategoryProjection (SSet.const t)).app (op ⦋0⦌)
    (P.functor.app (op ⦋0⦌) (overcategoryVertex (f.map (infSheaves U spaces.{u}))))

/-- The morphism from the fibre of `f : F ⟶ G` to `F(- ∩ U)`. -/
@[expose] def sheafFibreMap (P : SlicePullback (SSet.const t)
    (SSet.const ((infSheaves U spaces.{u}).app (op ⦋0⦌) G)) (SSet.yonedaEquiv.symm h.edge))
    (f : Edge F G) : Edge (sheafFibre P f) ((infSheaves U spaces.{u}).app (op ⦋0⦌) F) :=
  (P.edge _).ofEq rfl (simplicialOvercategoryProjection_overcategoryVertex _)

/-- The constant spheres of `f` over `G`, restricted to `U`, are locally surjective over `U`. -/
private theorem exists_constantSpheres_locallySurjectiveOn {f : Edge F G}
    {n : WithBot (WithTop ℕ)} (hf : IsNConnective n f) {j : ℕ}
    (hj : ((j : WithTop ℕ) : WithBot (WithTop ℕ)) < n) (U : Opens X)
    {a : (simplicialOvercategory (SSet.const ((infSheaves U spaces.{u}).app (op ⦋0⦌) G) :
      (Δ[0] : SSet.{u + 1}) ⟶ (sheavesOfSpace X spaces.{u} : SSet.{u + 1}))) _⦋0⦌}
    (ha : (pointSliceMap (infSheaves U spaces.{u}) G).app (op ⦋0⦌) (overcategoryVertex f) = a) :
    ∃ (q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[j + 1] : SSet.{u + 1}) ⟶
        simplicialOvercategory (SSet.const ((infSheaves U spaces.{u}).app (op ⦋0⦌) G)))
      (κ : simplicialJoin (Δ[1] : SSet.{u + 1}) (∂Δ[j + 1] : SSet.{u + 1}) ⟶
        simplicialOvercategory (SSet.const ((infSheaves U spaces.{u}).app (op ⦋0⦌) G)))
      (hκ : IsConstantConeMorphism a q κ), simplicialJoinInr _ _ ≫ q = SSet.const a ∧
        IsLimitDiagram q ∧
          LocallySurjectiveOn U (hκ.apexEdge.map (simplicialOvercategoryProjection _)) := by
  subst ha
  have hv := hf.hasTrivialHomotopyGroup hj
  obtain ⟨q, κ, hq, hlim, hκ⟩ := hv.exists_isConstantConeMorphism
  let R := pointSliceMap (infSheaves U spaces.{u}) G
  let : FunctorToTypes.Small.{u} (∂Δ[j + 1] : SSet.{u + 1}) := fun _ ↦ inferInstance
  refine ⟨q ≫ R, κ ≫ R, hκ.comp R, by rw [← Category.assoc, hq, SSet.const_comp],
    isLimitDiagram_comp_pointSliceMap_infSheaves U G hlim, ?_⟩
  have hs : LocallySurjectiveOn ⊤ (hκ.apexEdge.map (simplicialOvercategoryProjection _)) :=
    fun V _ x hx c ↦ hv.exists_restriction_mem_range_constantSpheres hq hlim hκ hx c
  refine (hs.map_infSheaves U).of_edge_eq ?_
  exact ConcreteCategory.congr_hom
    (congr_app (pointSliceMap_projection (infSheaves U spaces.{u}) G) (op ⦋1⦌)) hκ.apexEdge.edge

/-- **Local fillers in the fibres of a connective morphism.** Let `f : F ⟶ G` be an `n`-connective
morphism of sheaves of spaces on `X`, let `s` be a section of `G` over `U`, given as a morphism `h`
from a final sheaf, and let `E` be the fibre of `f` over `s`. For `k ≤ n` and `V ⊆ U`, every map
`g : ∂Δ[k] ⟶ E(V)` extends to `Δ[k]` near each point of `V`. For `n = ∞` there is no condition on
`k`. -/
theorem IsNConnective.exists_local_boundary_filler_sheafFibre {f : Edge F G}
    {n : WithBot (WithTop ℕ)} (hf : IsNConnective n f) (ht : IsFinal _ t)
    (P : SlicePullback (SSet.const t) (SSet.const ((infSheaves U spaces.{u}).app (op ⦋0⦌) G))
      (SSet.yonedaEquiv.symm h.edge)) {k : ℕ}
    (hk : ((k : WithTop ℕ) : WithBot (WithTop ℕ)) ≤ n) {V : Opens X} (hVU : V ≤ U)
    (g : (∂Δ[k] : SSet.{u}) ⟶ sheafSections (sheafFibre P f) V) {x : X} (hx : x ∈ V) :
    ∃ (W : Opens X) (hWV : W ≤ V), x ∈ W ∧
      ∃ φ : (Δ[k] : SSet.{u}) ⟶ sheafSections (sheafFibre P f) W,
        (SSet.boundary k).ι ≫ φ = g ≫ sheafSectionsRestriction (sheafFibre P f) hWV := by
  cases k with
  | zero =>
    have hs : LocallySurjectiveOn ⊤ f := fun V _ x hx c ↦
      hf.exists_restriction_mem_range hk hx c
    obtain ⟨W, hWV, hxW, ⟨m⟩⟩ := exists_section_of_locallySurjectiveOn P ht
      ((hs.map_infSheaves U).of_edge_eq (overVertexEdgeStruct_overcategoryVertex _)) hVU hx
    exact ⟨W, hWV, hxW, SSet.yonedaEquiv.symm m, by ext⟩
  | succ j =>
    obtain ⟨q, κ, hκ, hq, hlim, hs⟩ := exists_constantSpheres_locallySurjectiveOn hf (j := j)
      (lt_of_lt_of_le (by exact_mod_cast j.lt_succ_self) hk) U
      (pointSliceMap_overcategoryVertex (infSheaves U spaces.{u}) f)
    exact exists_filler_of_locallySurjectiveOn P ht hq hlim hκ hs hVU g hx

/-! ### Sections of the fibre -/

private theorem sheafValueMap_infSheaves_edge (f : Edge F G) (U V : Opens X) :
    (sheafValueMap (f.map (infSheaves U spaces.{u})) V).edge = (sheafValueMap f (V ⊓ U)).edge := by
  change (sheafEvaluation spaces.{u} V).app _ ((infSheaves U spaces.{u}).app _ f.edge) =
    (sheafEvaluation spaces.{u} (V ⊓ U)).app _ f.edge
  rw [← sheafEvaluation_infSheaves U V]
  rfl

/-- **Sections of the fibre are the homotopy fibre.** Let `E` be the fibre of `f : F ⟶ G` over a
morphism `h : t ⟶ G(- ∩ U)`. For `V ⊆ U` there is a pullback square of spaces
```
E(V) ⟶ F(V)
  |      |
t(V) ⟶ G(V)
```
whose right side is given by `f` and whose bottom side is given by `h`. If `t` is final, then `t(V)`
is contractible, so `E(V)` is the homotopy fibre of `F(V) ⟶ G(V)` over a point of `G(V)`. -/
theorem exists_isPullbackSquare_sheafFibre (P : SlicePullback (SSet.const t)
      (SSet.const ((infSheaves U spaces.{u}).app (op ⦋0⦌) G)) (SSet.yonedaEquiv.symm h.edge))
    (f : Edge F G) {V W : Opens X} (hW : V ⊓ U = W) :
    ∃ (S : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ spaces.{u})
      (e₁ : Edge (sheafValue (sheafFibre P f) V) (sheafValue t V))
      (e₂ : Edge (sheafValue (sheafFibre P f) V) (sheafValue F W))
      (e₃ : Edge (sheafValue t V) (sheafValue G W)),
      IsPullbackSquare S ∧
        SSet.yonedaEquiv.symm e₁.edge =
          lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ S ∧
        SSet.yonedaEquiv.symm e₂.edge =
          lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ S ∧
        SSet.yonedaEquiv.symm e₃.edge =
          lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ S ∧
        SSet.yonedaEquiv.symm (sheafValueMap f W).edge =
          lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ S ∧
        e₃.edge = (sheafValueMap h V).edge := by
  subst hW
  let x := overcategoryVertex (f.map (infSheaves U spaces.{u}))
  refine ⟨P.objectSquare x ≫ sheafEvaluation spaces.{u} V,
    sheafValueMap (overVertexEdgeStruct t (P.functor.app (op ⦋0⦌) x)) V,
    sheafValueMap (sheafFibreMap P f) V, sheafValueMap h V,
    (isPullbackSquare_sheavesOfSpace_iff admitsFiniteColimits_op_spaces _).1
      (P.isPullbackSquare_objectSquare x) V, ?_, ?_, ?_, ?_, rfl⟩
  · refine (yonedaEquiv_symm_sheafValueMap _ V).trans ?_
    rw [P.yonedaEquiv_symm_overVertexEdgeStruct_functor x, Category.assoc]
  · refine (yonedaEquiv_symm_sheafValueMap (sheafFibreMap P f) V).trans ?_
    rw [← Category.assoc, P.objectSquare_zero x]
    rfl
  · refine (yonedaEquiv_symm_sheafValueMap h V).trans ?_
    rw [← Category.assoc, P.objectSquare_one x]
  · rw [← sheafValueMap_infSheaves_edge, yonedaEquiv_symm_sheafValueMap, ← Category.assoc,
      ← P.yonedaEquiv_symm_overVertexEdgeStruct x, overVertexEdgeStruct_overcategoryVertex]

/-- **Fibres of a connective morphism over a section.** Let `f : F ⟶ G` be an `n`-connective
morphism of sheaves of spaces on `X` and `s` a section of `G` over an open subset `U`. There is a
sheaf `E` such that

* for `k ≤ n` and `V ⊆ U`, every map `∂Δ[k] ⟶ E(V)` extends to `Δ[k]` near each point of `V`;
* for `V ⊆ U`, the space `E(V)` is the homotopy fibre of `F(V) ⟶ G(V)` over the restriction of `s`:
  it is the apex of a pullback square whose right side is given by `f`, and whose bottom side is a
  map from a contractible space `T` to `G(V)` that picks the component of the restriction of `s`. -/
theorem IsNConnective.exists_sheafFibre {f : Edge F G} {n : WithBot (WithTop ℕ)}
    (hf : IsNConnective n f) {U : Opens X} (s : (sheafSections G U) _⦋0⦌) :
    ∃ E : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌,
      (∀ k : ℕ, ((k : WithTop ℕ) : WithBot (WithTop ℕ)) ≤ n → ∀ V ≤ U,
        ∀ (g : (∂Δ[k] : SSet.{u}) ⟶ sheafSections E V), ∀ x ∈ V,
          ∃ (W : Opens X) (hWV : W ≤ V), x ∈ W ∧ ∃ φ : (Δ[k] : SSet.{u}) ⟶ sheafSections E W,
            (SSet.boundary k).ι ≫ φ = g ≫ sheafSectionsRestriction E hWV) ∧
      ∀ (V : Opens X) (hVU : V ≤ U),
        ∃ (T : spaces.{u} _⦋0⦌) (_ : IsFinal spaces.{u} T)
          (S : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ spaces.{u}) (e₁ : Edge (sheafValue E V) T)
          (e₂ : Edge (sheafValue E V) (sheafValue F V)) (e₃ : Edge T (sheafValue G V)),
          IsPullbackSquare S ∧
            SSet.yonedaEquiv.symm e₁.edge =
              lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ S ∧
            SSet.yonedaEquiv.symm e₂.edge =
              lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ S ∧
            SSet.yonedaEquiv.symm e₃.edge =
              lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ S ∧
            SSet.yonedaEquiv.symm (sheafValueMap f V).edge =
              lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ S ∧
            ∀ p : π₀ (spaces.vertexEquiv T).obj, mapπ₀ (spacesHom e₃).hom p =
              mapπ₀ (sheafSectionsRestriction G hVU) (π₀.mk s) := by
  obtain ⟨t, ht, h, hh⟩ := exists_edge_isFinal_infSheaves G s
  obtain ⟨P⟩ := nonempty_slicePullback isCartesianFibration_arrowTarget_sheavesOfSpace_spaces h
  refine ⟨sheafFibre P f, fun k hk V hVU g x hx ↦
    hf.exists_local_boundary_filler_sheafFibre ht P hk hVU g hx, fun V hVU ↦ ?_⟩
  have htV : IsFinal spaces.{u} (sheafValue t V) := by
    have h := (isFinal_sheavesOfSpace_iff ⟨_, isFinal_onePointSpace⟩ t).1 ht V
    rwa [sheafEvaluation_app_vertex] at h
  obtain ⟨S, e₁, e₂, e₃, hS, h₁, h₂, h₃, h₄, he⟩ :=
    exists_isPullbackSquare_sheafFibre P f (inf_eq_left.2 hVU)
  refine ⟨sheafValue t V, htV, S, e₁, e₂, e₃, hS, h₁, h₂, h₃, h₄, fun p ↦ ?_⟩
  have key {W : Opens X} (hW : V ⊓ U = W) (hWU : W ≤ U) (e : Edge (sheafValue t V) (sheafValue G W))
      (he : e.edge = (sheafValueMap h V).edge) :
      mapπ₀ (spacesHom e).hom p = mapπ₀ (sheafSectionsRestriction G hWU) (π₀.mk s) := by
    subst hW
    obtain rfl : e = sheafValueMap h V := Edge.ext he
    exact hh V p
  exact key (inf_eq_left.2 hVU) hVU e₃ he

end

end HigherToposTheory
