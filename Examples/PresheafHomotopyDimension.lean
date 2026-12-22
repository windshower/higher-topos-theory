module

import HigherToposTheory.Chapter7.PresheafHomotopyDimension
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import all HigherToposTheory.Chapter7.SkyscraperSheaves
import all HigherToposTheory.Chapter6.SubterminalPresheaves
import all HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms

/-!
# Examples for HTT Example 7.2.1.3

1. The hypotheses of the presheaf statement are met by the walking arrow `Δ[1]`, whose last vertex
   is final. So `P(Δ[1])` has finite homotopy dimension, with the bound attained at the Yoneda
   image of the last vertex.
2. The final object of `C` is needed. Let `C` be the partially ordered set `a ← x → b`. A presheaf
   on `C` is a diagram `F(a) ⟶ F(x) ⟵ F(b)`. Let `F(a)` and `F(b)` be points and let `F(x)` consist
   of their two different images. All values are nonempty, so the morphism from `F` to a final
   presheaf is an effective epimorphism. But `F` has no global section, so the homotopy dimension of
   `P(C)` is not at most `0`.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherToposTheory.GroupoidResolution
open LeanFormalizations.Quasicategories (IsFinal)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheoryExamples.PresheafHomotopyDimension

private abbrev last : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1

private theorem lastFinal : IsFinal (Δ[1] : SSet.{0}) last := by
  have h := (isFinal_nerve_iff_nonempty_isTerminal (ULift.up 1 : ULift.{0} (Fin 2))).2
    ⟨IsTerminal.ofUniqueHom (fun a ↦ homOfLE (ULift.up_le.2 (Fin.le_last a.down)))
      (fun _ _ ↦ Subsingleton.elim _ _)⟩
  have hTransport := h.map_iso (stdSimplex.isoNerve 1).symm
  have hVertex : (stdSimplex.isoNerve 1).hom.app (op ⦋0⦌) last =
      nerveEquiv.symm (ULift.up 1 : ULift.{0} (Fin 2)) := ComposableArrows.ext₀ rfl
  rwa [← hVertex, Iso.symm_hom, Iso.hom_inv_id_app_apply] at hTransport

/-- Presheaves on the walking arrow: the Yoneda image of the last vertex is final and the section
test in degree `0` holds there, so `P(Δ[1])` has finite homotopy dimension. -/
example :
    IsFinal (presheaves (Δ[1] : SSet.{0})) (printedYonedaVertex last) ∧
      HasHomotopyDimensionLE (presheaves (Δ[1] : SSet.{0})) (printedYonedaVertex last) 0 ∧
      HasFiniteHomotopyDimension (presheaves (Δ[1] : SSet.{0})) (printedYonedaVertex last) := by
  have hFinal := isFinal_printedYonedaVertex lastFinal
  have hDim := hasHomotopyDimensionLE_zero_presheaves ⟨last, lastFinal⟩ hFinal
  exact ⟨hFinal, hDim, ⟨0, hDim⟩⟩

/-! ### Presheaves on `a ← x → b` -/

/-- A morphism of diagrams of spaces is an effective epimorphism if all its values are. -/
theorem isEffectiveEpimorphism_of_forall_value {D : SSet.{1}}
    {F G : ((ihom D).obj spaces.{0}) _⦋0⦌} (f : Edge F G)
    (h : ∀ s, IsEffectiveEpimorphism (f.map (evalAtVertex s spaces.{0}))) :
    IsEffectiveEpimorphism f := by
  let : ((ihom D).obj spaces.{0}).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hlim : HasZeroTruncationLimits ((ihom D).obj spaces.{0}) :=
    hasZeroTruncationLimits_of_smallLimits fun K hK q ↦ by
      have : FunctorToTypes.Small.{0} K := hK
      obtain ⟨c, hc, hl, -⟩ := exists_pointwiseLimitDiagram q fun s ↦
        (exists_limitDiagram_spaces (q ≫ evalAtVertex s spaces.{0})).imp fun _ h ↦ ⟨h.1, h.2.2⟩
      exact ⟨c, hc, hl⟩
  obtain ⟨V, hV⟩ := exists_isCechNerveOf_of_hasZeroTruncationLimits hlim f
  refine ⟨V, hV, ?_⟩
  unfold IsSimplicialResolution
  rw [augmentedSimplicialObjectConeEquiv_apply]
  refine (@isColimitDiagram_functorSpaces_iff _ _ small_simplexCategoryNerve_op _).2 fun s ↦ ?_
  have hle := presheaves.isLeftExact_value D s
  have hV' : IsCechNerveOf (V ≫ evalAtVertex s spaces.{0}) (f.map (evalAtVertex s spaces.{0})) :=
    ⟨isCechNerve_comp_of_isLeftExactAt hV.1 (hle.isLeftExactAt _) (hle.isLeftExactAt _),
      congrArg ((evalAtVertex s spaces.{0}).app (op ⦋1⦌)) hV.2⟩
  have hres := (h s).isSimplicialResolution hV'
  unfold IsSimplicialResolution at hres
  rwa [augmentedSimplicialObjectConeEquiv_apply, ← Category.assoc] at hres

/-- The nonempty subsets of a set with two elements, ordered by inclusion. -/
abbrev Span : Type := {s : Set Bool // s.Nonempty}

/-- The partially ordered set `a ← x → b`, as the nerve of the opposite of `Span`: here `a` and `b`
are the subsets with one element and `x` is the whole set. -/
abbrev span : SSet.{0} := nerve Spanᵒᵈ

/-- The index simplicial set of the presheaves on `span`. -/
abbrev SpanIndex : SSet.{1} := (SSet.uliftFunctor.{1, 0}).obj span.op

/-- The functor which sends a nonempty subset to the set of its elements. -/
def elements : ULift.{1} Span ⥤ Type where
  obj s := s.down.1
  map f := ↾fun x ↦ ⟨x.1, (leOfHom f : _ ≤ _) x.2⟩

/-- The vertices of the index are the nonempty subsets. -/
noncomputable def toSpan : SpanIndex ⟶ nerve (ULift.{1} Span) :=
  (nervePosetHomEquiv _ _).symm ⟨fun x ↦ ULift.up (OrderDual.ofDual (nerveEquiv x.down)), fun e ↦
    ULift.up_le.2 (leOfHom ((show ComposableArrows Spanᵒᵈ 1 from e.down).map
      (homOfLE (Fin.zero_le 1))))⟩

/-- The presheaf on `a ← x → b` with one point over `a`, one point over `b`, and these two points
over `x`. -/
noncomputable def twoPoints : (presheaves span) _⦋0⦌ :=
  functionSpaceVertexEquiv SpanIndex spaces.{0} (toSpan ≫ discreteSpacesDiagram elements)

/-- The value of `discreteSpacesDiagram elements` at a vertex. -/
theorem elements_vertex (p : (nerve (ULift.{1} Span)) _⦋0⦌) :
    (discreteSpacesDiagram elements).app (op ⦋0⦌) p =
      spaces.ofKan (discreteKan (elements.obj (nerveEquiv p))) := by
  obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective p
  exact discreteSpacesDiagram_vertex elements j

/-- A component of a value of `discreteSpacesDiagram elements`, as an element of the subset. -/
noncomputable def element (p : (nerve (ULift.{1} Span)) _⦋0⦌) :
    π₀ (spaces.vertexEquiv ((discreteSpacesDiagram elements).app (op ⦋0⦌) p)).obj ≃
      (nerveEquiv p).down.1 :=
  discretePointEquiv (elements_vertex p)

/-- The maps of `discreteSpacesDiagram elements` do not change the element. -/
theorem element_map {p q : (nerve (ULift.{1} Span)) _⦋0⦌} (e : Edge p q) (c) :
    (element q (mapπ₀ (spacesHom (e.map (discreteSpacesDiagram elements))).hom c)).1 =
      (element p c).1 := by
  obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective p
  obtain ⟨k, rfl⟩ := nerveEquiv.symm.surjective q
  have hjk : j ≤ k := leOfHom (nerve.homEquiv e)
  obtain rfl : e = nerve.edgeMk (homOfLE hjk) :=
    nerve.homEquiv.injective (Subsingleton.elim _ _)
  exact congrArg Subtype.val (discreteSpacesDiagramπ₀Equiv_map (F := elements) rfl (homOfLE hjk) c)

/-- The object of `span` given by a nonempty subset, as an object of the index. -/
def spanVertex (s : Span) : SpanIndex _⦋0⦌ :=
  ULift.up (nerveEquiv.symm (OrderDual.toDual s))

theorem toSpan_spanVertex (s : Span) :
    (nerveEquiv (toSpan.app (op ⦋0⦌) (spanVertex s))).down = s := by
  have h := nervePosetHomEquiv_apply_val toSpan (spanVertex s)
  rw [toSpan, Equiv.apply_symm_apply] at h
  exact congrArg ULift.down h.symm

/-- An inclusion of subsets, as a morphism of the index. -/
def spanEdge {s t : Span} (h : s ≤ t) : Edge (spanVertex s) (spanVertex t) :=
  Edge.mk (ULift.up (ComposableArrows.mk₁ (homOfLE (OrderDual.toDual_le_toDual.2 h))))
    (congrArg ULift.up (ComposableArrows.ext₀ rfl)) (congrArg ULift.up (ComposableArrows.ext₀ rfl))

/-- On path components, a morphism of diagrams commutes with the maps of the diagrams. -/
theorem mapπ₀_value_naturality {D : SSet.{1}} {F G : D ⟶ spaces.{0}}
    (g : Edge (functionSpaceVertexEquiv D _ F) (functionSpaceVertexEquiv D _ G)) {x y : D _⦋0⦌}
    (e : Edge x y) (c : π₀ (spaces.vertexEquiv (F.app (op ⦋0⦌) x)).obj) :
    mapπ₀ (spacesHom (functionSpaceEdgeValue g y)).hom (mapπ₀ (spacesHom (e.map F)).hom c) =
      mapπ₀ (spacesHom (e.map G)).hom (mapπ₀ (spacesHom (functionSpaceEdgeValue g x)).hom c) := by
  have key {x y z : spaces.{0} _⦋0⦌} (e : Edge x y) (e' : Edge y z) (c) :
      spacesπ₀.map (homMk e ≫ homMk e') c = mapπ₀ (spacesHom e').hom (mapπ₀ (spacesHom e).hom c) :=
    (ConcreteCategory.congr_hom (spacesπ₀.map_comp _ _) c).trans
      ((spacesπ₀_map_homMk e' _).trans (congrArg _ (spacesπ₀_map_homMk e c)))
  exact (key _ _ c).symm.trans ((congrArg (fun k :
    HomotopyCategory.mk (F.app (op ⦋0⦌) x) ⟶ HomotopyCategory.mk (G.app (op ⦋0⦌) y) ↦
      spacesπ₀.map k c) (functionSpaceEdgeValue_naturality g e)).trans (key _ _ c))

/-- There is no morphism to `twoPoints` from a diagram whose values are contractible. It would give
points over `a` and `b` which agree over `x`. -/
theorem isEmpty_edge_twoPoints {T : SpanIndex ⟶ spaces.{0}}
    (hT : ∀ x, IsFinal spaces.{0} (T.app (op ⦋0⦌) x)) :
    IsEmpty (Edge (functionSpaceVertexEquiv _ _ T) twoPoints) := by
  refine ⟨fun g ↦ ?_⟩
  have c (x) : π₀ (spaces.vertexEquiv (T.app (op ⦋0⦌) x)).obj :=
    π₀.mk (nonempty_vertex_of_isFinal_spaces (hT x)).some
  let w (s : Span) : Bool :=
    (element (toSpan.app (op ⦋0⦌) (spanVertex s)) (mapπ₀ (spacesHom
      (functionSpaceEdgeValue (b := toSpan ≫ discreteSpacesDiagram elements) g
        (spanVertex s))).hom (c (spanVertex s)))).1
  have hw (s : Span) : w s ∈ s.1 := by
    have h : w s ∈ (nerveEquiv (toSpan.app (op ⦋0⦌) (spanVertex s))).down.1 :=
      (element _ _).2
    rwa [toSpan_spanVertex] at h
  have hw' {s t : Span} (h : s ≤ t) : w s = w t := by
    have hc : mapπ₀ (spacesHom ((spanEdge h).map T)).hom (c (spanVertex s)) = c (spanVertex t) :=
      have := subsingleton_π₀_of_isFinal_spaces (hT (spanVertex t))
      Subsingleton.elim _ _
    have hn := mapπ₀_value_naturality (G := toSpan ≫ discreteSpacesDiagram elements) g
      (spanEdge h) (c (spanVertex s))
    rw [hc] at hn
    exact (element_map ((spanEdge h).map toSpan) _).symm.trans
      (congrArg (fun c ↦ (element (toSpan.app (op ⦋0⦌) (spanVertex t)) c).1) hn.symm)
  have h (i : Bool) : i = w ⟨Set.univ, Set.univ_nonempty⟩ :=
    (hw ⟨{i}, Set.singleton_nonempty i⟩).symm.trans (hw' (Set.subset_univ _))
  exact Bool.false_ne_true ((h false).trans (h true).symm)

/-- The homotopy dimension of `P(a ← x → b)` is not at most `0`: the morphism from `twoPoints` to
a final presheaf is an effective epimorphism, since all values are nonempty. -/
theorem not_hasHomotopyDimensionLE_zero_span {t : (presheaves span) _⦋0⦌}
    (ht : IsFinal (presheaves span) t) : ¬ HasHomotopyDimensionLE (presheaves span) t 0 := by
  intro h
  have hval (s) : IsFinal spaces.{0} ((evalAtVertex s spaces.{0}).app (op ⦋0⦌) t) :=
    (presheaves.isLeftExact_value _ s).isFinal_image ht
  obtain ⟨f₀, h₁, h₀⟩ := ht.exists_hom twoPoints
  let f : Edge twoPoints t := Edge.mk f₀ h₁ h₀
  have hf : IsEffectiveEpimorphism f := by
    refine isEffectiveEpimorphism_of_forall_value f fun s ↦ ?_
    rw [isEffectiveEpimorphism_spaces_iff_surjective_mapπ₀]
    have := subsingleton_π₀_of_isFinal_spaces (hval s)
    have hs := evalAtVertex_functionSpaceVertexEquiv (toSpan ≫ discreteSpacesDiagram elements) s
    have c := (element (toSpan.app (op ⦋0⦌) s)).symm
      ⟨_, (nerveEquiv (toSpan.app (op ⦋0⦌) s)).down.2.some_mem⟩
    exact fun _ ↦ ⟨hs ▸ c, Subsingleton.elim _ _⟩
  obtain ⟨g⟩ := h twoPoints f ((isNConnective_zero_iff f).2 hf)
  obtain ⟨T, rfl⟩ := (functionSpaceVertexEquiv SpanIndex spaces.{0}).surjective t
  exact (isEmpty_edge_twoPoints fun x ↦ evalAtVertex_functionSpaceVertexEquiv T x ▸ hval x).false g

end HigherToposTheoryExamples.PresheafHomotopyDimension
