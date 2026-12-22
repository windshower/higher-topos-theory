module

public import HigherToposTheory.Chapter1.CoherentTriangleHom
public import HigherToposTheory.Chapter3.MarkedInducedPrism
public import HigherToposTheory.Chapter3.MarkedStraighteningAnodyne.ProjectiveLifting
public import HigherToposTheory.Chapter3.RelativeMarkedPrism
public import LeanFormalizations.Quasicategories.SimplicialNerve.HornThickening.Basic
public import LeanFormalizations.Quasicategories.SimplicialNerve.OrdinalThickening
import all HigherToposTheory.Chapter1.CoherentTriangleHom
import all HigherToposTheory.Chapter2.CoherentStraighteningAdjunction
import all HigherToposTheory.Chapter3.MarkedInducedPrism
import all HigherToposTheory.Chapter3.MarkedPrisms
import all HigherToposTheory.Chapter3.RelativeMarkedPrism
import all LeanFormalizations.Quasicategories.SimplicialNerve.HornThickening.Basic
import all Mathlib.AlgebraicTopology.SimplicialNerve
import all Mathlib.AlgebraicTopology.SimplicialSet.Basic

/-!
# Prisms with specified vertical marks

The chart transports the relative prism of HTT Lemma 3.2.1.9, with its sparse
vertical-edge marking, to the attaching Hom in the coherent horn.

`RelativeMarkedPrism` and its shared cell helpers come from Dharmavati213’s
[Book #721](https://github.com/higher-category-formalization/higher-topos-theory/pull/721)
at `d6482e50c69d9d3d7ac93bf616417c24d8103e59`. The path chart imports the Tau Ceti
contributors’ Apache-2.0 implementation from the pinned lean-formalizations.
-/

public section

/-! ### Relative marked prisms in horn coordinates -/

section

open CategoryTheory MorphismProperty MonoidalCategory Opposite SSet
open HigherToposTheory.MarkedSSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private def markedComapIso (Y : MarkedSSet.{u}) {X : SSet.{u}} (e : X ≅ Y.obj) :
    Y.comap e.hom ≅ Y where
  hom := Y.comapHom e.hom
  inv := ⟨e.inv, fun he ↦ by
    change (_ ≫ e.inv) ≫ e.hom ∈ Y.marked
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using he⟩
  hom_inv_id := MarkedSSet.hom_ext e.hom_inv_id
  inv_hom_id := MarkedSSet.hom_ext e.inv_hom_id

set_option backward.isDefEq.respectTransparency false in
/-- Transport an induced marking and the corresponding subcomplex inclusion through an
isomorphism of underlying simplicial sets. -/
private theorem markedAnodyne_comap_of_preimage {Y : MarkedSSet.{u}} {X : SSet.{u}}
    (e : X ≅ Y.obj) (A : Y.obj.Subcomplex) (B : X.Subcomplex) (h : B = A.preimage e.hom)
    (hA : markedAnodyne (Y.comapHom A.ι)) :
    markedAnodyne ((Y.comap e.hom).comapHom B.ι) := by
  have he' : Subcomplex.range (A.ι ≫ e.inv) ≤ B := by
    rw [← Subcomplex.image_eq_range, Subcomplex.image_le_iff, h,
      ← Subcomplex.preimage_comp, e.inv_hom_id, Subcomplex.preimage_id]
  let a : (B : SSet.{u}) ≅ (A : SSet.{u}) :=
    { hom := A.lift (B.ι ≫ e.hom) (range_le_of_preimage_eq h.symm)
      inv := B.lift (A.ι ≫ e.inv) he'
      hom_inv_id := by
        rw [← cancel_mono B.ι]
        simp
      inv_hom_id := by
        rw [← cancel_mono A.ι]
        simp }
  have ha : a.inv ≫ B.ι = A.ι ≫ e.inv := Subcomplex.lift_ι _ he'
  let a' : (Y.comap e.hom).comap B.ι ≅ Y.comap A.ι :=
    { hom := ⟨a.hom, fun he ↦ by
        change _ ≫ a.hom ≫ A.ι ∈ Y.marked
        rw [Subcomplex.lift_ι, ← Category.assoc]
        exact he⟩
      inv := ⟨a.inv, fun he ↦ by
        change (_ ≫ a.inv) ≫ B.ι ≫ e.hom ∈ Y.marked
        rw [Category.assoc, ← Category.assoc a.inv, ha, Category.assoc,
          Iso.inv_hom_id, Category.comp_id]
        exact he⟩
      hom_inv_id := MarkedSSet.hom_ext a.hom_inv_id
      inv_hom_id := MarkedSSet.hom_ext a.inv_hom_id }
  refine (markedAnodyne.arrow_iso_iff (Arrow.isoMk' _ _ a' (markedComapIso Y e) ?_)).2 hA
  apply MarkedSSet.hom_ext
  exact Subcomplex.lift_ι _ (range_le_of_preimage_eq h.symm)

open TauCeti

/-- The underlying prism chart of the extreme Hom in the ordinal thickening. -/
def markedHornPathCubeIso {J : Type u} [LinearOrder J] {i j c : J} (hi : i < c) (hj : c < j) :
    nerve (SimplicialThickening.Path i j) ≅
      nerve (Set {k : J // i < k ∧ k < j ∧ k ≠ c}) ⊗ Δ[1] :=
  hornPaths.cubeIso hi hj

/-- The actual path-subcomplex inclusion of the horn with the vertical-edge marking in
the prism coordinates. The set of marked vertices must contain the top vertex. -/
theorem markedAnodyne_markedHornPaths
    {J : Type u} [LinearOrder J] {i j c : J} (hi : i < c) (hj : c < j)
    (E : Set ((nerve (Set {k : J // i < k ∧ k < j ∧ k ≠ c})) _⦋0⦌))
    (htop : nerveEquiv.symm (Set.univ : Set {k : J // i < k ∧ k < j ∧ k ≠ c}) ∈ E) :
    markedAnodyne (((verticalMarkedPrism _ E).comap (markedHornPathCubeIso hi hj).hom).comapHom
      (hornPaths i j c).ι) := by
  let D := hornPaths.cubeBoundary i j c
  have hbase : markedAnodyne (relativeFinalVertexMarkedPrismInclusion D E) := by
    apply markedAnodyne_relativeFinalVertexMarkedPrismInclusion
    intro d σ _
    by_cases hσ : σ ∈ D.obj (op ⦋d⦌)
    · exact Or.inl hσ
    right
    have hlast : σ.obj (Fin.last d) = Set.univ := by
      ext k
      refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      by_contra hk
      exact hσ (Or.inl ⟨k, hk⟩)
    change nerveEquiv.symm (σ.obj (Fin.last d)) ∈ E
    simpa only [hlast] using htop
  apply markedAnodyne_comap_of_preimage _ _ _ _ hbase
  ext ⟨⟨d⟩⟩ x
  change _ ↔ (markedHornPathCubeIso hi hj).hom.app (op ⦋d⦌) x ∈ (D.unionProd terminalEndpoint).obj _
  rw [← lastHornOne_eq_terminalEndpoint]
  exact hornPaths.mem_hornPaths_iff_cubeIso hi hj x

end
end HigherToposTheory

end

/-! ### Splitting off a constant suffix -/

section

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

open SimplicialThickening (Path chainMk monotone_chain)

private def pathPrefix {J : Type u} [LinearOrder J] {i k j : J} (p : Path i j)
    (h : k ∈ p.I) : Path i k where
  I := p.I ∩ Set.Iic k
  left := ⟨p.left, p.left_le k h⟩
  right := ⟨h, le_rfl⟩
  left_le t ht := p.left_le t ht.1
  le_right _ ht := ht.2

private def pathSuffix {J : Type u} [LinearOrder J] {i k j : J} (p : Path i j)
    (h : k ∈ p.I) : Path k j where
  I := p.I ∩ Set.Ici k
  left := ⟨h, le_rfl⟩
  right := ⟨p.right, p.le_right k h⟩
  left_le _ ht := ht.2
  le_right t ht := p.le_right t ht.1

set_option backward.isDefEq.respectTransparency false in
/-- If the two paths of a coherent Hom edge both contain a vertex and agree from
that vertex onward, the edge is the composite of a prefix edge with a degenerate suffix edge. -/
private theorem coherentPathEdge_factors_constantSuffix
    {J : Type u} [LinearOrder J] {i k j : J} (x : (nerve (Path i j)) _⦋1⦌)
    (hk : k ∈ (x.obj 0).I)
    (hx : ∀ t ≥ k, t ∈ (x.obj 0).I ↔ t ∈ (x.obj 1).I) :
    ∃ (a : (Δ[1] : SSet.{u}) ⟶ nerve (Path i k)) (y : (nerve (Path k j)) _⦋0⦌),
      (SSet.yonedaEquiv.symm x : (Δ[1] : SSet.{u}) ⟶ nerve (Path i j)) =
        CartesianMonoidalCategory.lift a (SSet.const y) ≫
          eComp SSet.{u} (SimplicialThickening.mk i) (.mk k) (.mk j) := by
  let a : (nerve (Path i k)) _⦋1⦌ := chainMk (fun t : Fin 2 ↦ pathPrefix (x.obj t) (monotone_chain x (Fin.zero_le t) hk))
    (fun _ _ h ↦ Set.inter_subset_inter (monotone_chain x h) (Set.Subset.refl _))
  let y : (nerve (Path k j)) _⦋0⦌ := ComposableArrows.mk₀ (pathSuffix (x.obj 0) hk)
  refine ⟨SSet.yonedaEquiv.symm a, y, ?_⟩
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  have hl : SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.yonedaEquiv.symm a)
      (SSet.const y) : (Δ[1] : SSet.{u}) ⟶ nerve (Path i k) ⊗ nerve (Path k j)) =
      (a, SSet.yonedaEquiv (SSet.const y)) := by
    change (SSet.yonedaEquiv (SSet.yonedaEquiv.symm a), SSet.yonedaEquiv (SSet.const y)) = _
    rw [Equiv.apply_symm_apply]
  rw [hl]
  refine ComposableArrows.ext (fun t ↦ SimplicialThickening.Path.ext (Set.ext fun l ↦ ?_)) (by subsingleton)
  change l ∈ (x.obj t).I ↔
    l ∈ (a.obj t).I ∪ ((SSet.yonedaEquiv (SSet.const y : Δ[1] ⟶ nerve (Path k j))).obj t).I
  have hy : ((SSet.yonedaEquiv (SSet.const y : Δ[1] ⟶ nerve (Path k j))).obj t) =
      pathSuffix (x.obj 0) hk := rfl
  rw [hy, show a.obj t = pathPrefix (x.obj t) (monotone_chain x (Fin.zero_le t) hk) from SimplicialThickening.chainMk_obj _ _ _]
  simp only [Set.mem_union, pathPrefix, pathSuffix, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ici]
  change l ∈ (x.obj t).I ↔
    (l ∈ (x.obj t).I ∧ l ≤ k) ∨ (l ∈ (x.obj 0).I ∧ k ≤ l)
  have htail (h : k ≤ l) : l ∈ (x.obj 0).I ↔ l ∈ (x.obj t).I := by
    fin_cases t
    · rfl
    · exact hx l h
  constructor
  · intro h
    exact (le_total l k).elim (fun hlk ↦ Or.inl ⟨h, hlk⟩)
      (fun hkl ↦ Or.inr ⟨(htail hkl).2 h, hkl⟩)
  · rintro (⟨h, -⟩ | ⟨h, hkl⟩)
    · exact h
    · exact (htail hkl).1 h

end HigherToposTheory

end

/-! ### Vertical edges in the horn chart -/

section

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

open TauCeti HigherToposTheory.MarkedSSet
open SimplicialThickening (Path)

set_option backward.isDefEq.respectTransparency false in
/-- A vertical edge at a prism vertex containing (k>c) factors through (k)
with its suffix degenerate. -/
theorem hornPath_vertical_factors_constantSuffix
    {J : Type u} [LinearOrder J] {i j c : J} (hi : i < c) (hj : c < j)
    (x : (nerve (Set {l : J // i < l ∧ l < j ∧ l ≠ c})) _⦋0⦌)
    (k : {l : J // i < l ∧ l < j ∧ l ≠ c}) (hkc : c < k.val) (hk : k ∈ nerveEquiv x) :
    ∃ (a : (Δ[1] : SSet.{u}) ⟶ nerve (Path i k.val))
      (y : (nerve (Path k.val j)) _⦋0⦌),
      vertexPrismEdge x ≫ (markedHornPathCubeIso hi hj).inv =
      CartesianMonoidalCategory.lift a (SSet.const y) ≫
        eComp SSet.{u} (SimplicialThickening.mk i) (.mk k.val) (.mk j) := by
  let e := markedHornPathCubeIso hi hj
  let z := vertexPrismEdge x ≫ e.inv
  let w := SSet.yonedaEquiv z
  have hw : (e.hom.app (op ⦋1⦌) w).1 =
      SSet.yonedaEquiv (SSet.const x : (Δ[1] : SSet.{u}) ⟶ _) := by
    change SSet.yonedaEquiv ((z ≫ e.hom) ≫ fst _ _) = _
    rw [Category.assoc,
      ← Category.assoc, show z = vertexPrismEdge x ≫ e.inv from rfl,
      Category.assoc (vertexPrismEdge x), Iso.inv_hom_id, Category.comp_id,
      vertexPrismEdge, lift_fst]
  have hmem (t : Fin 2) (l : {l : J // i < l ∧ l < j ∧ l ≠ c}) :
      l.val ∈ (w.obj t).I ↔ l ∈ nerveEquiv x := by
    change ((hornPaths.cubeIso hi hj).hom.app _ w).1 = _ at hw
    rw [hornPaths.cubeIso_hom_app] at hw
    have ht := congrArg (fun v : ComposableArrows (Set {l : J // i < l ∧ l < j ∧ l ≠ c}) 1 ↦
      v.obj t) hw
    change (hornPaths.toCube c w).obj t = nerveEquiv x at ht
    rw [← ht]
    rfl
  have hk₀ : k.val ∈ (w.obj 0).I := (hmem 0 k).2 hk
  have htail (l : J) (hl : k.val ≤ l) : l ∈ (w.obj 0).I ↔ l ∈ (w.obj 1).I := by
    rcases lt_trichotomy l j with hlj | rfl | hjl
    · let t : {l : J // i < l ∧ l < j ∧ l ≠ c} :=
        ⟨l, k.property.1.trans_le hl, hlj, (hkc.trans_le hl).ne'⟩
      exact (hmem 0 t).trans (hmem 1 t).symm
    · exact iff_of_true (w.obj 0).right (w.obj 1).right
    · exact iff_of_false (fun h ↦ hjl.not_ge ((w.obj 0).le_right l h))
        (fun h ↦ hjl.not_ge ((w.obj 1).le_right l h))
  obtain ⟨a, y, h⟩ := coherentPathEdge_factors_constantSuffix w hk₀ htail
  exact ⟨a, y, (Equiv.symm_apply_apply SSet.yonedaEquiv z).symm.trans h⟩

end HigherToposTheory

end

/-! ### Selected vertical edges for the inner horn -/

section

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory Opposite SSet
open scoped Simplicial

namespace HigherToposTheory

open LeanFormalizations.Quasicategories.RightMappingComparison (homMap)
open SimplicialPresheaf.Correspondence
open SimplicialThickening (Path)
open TauCeti

universe u

set_option backward.isDefEq.respectTransparency false in
theorem translate_of_homMap_comp
    {A B : SmallSimplicialCategory.{u}} {F : MarkedSimplicialPresheafDiagram B}
    (f : A ⟶ asSCat F.diagram.presheaf) {x y z : A} {v w : B}
    (hx : f.obj x = old F.diagram.presheaf v)
    (hy : f.obj y = old F.diagram.presheaf w)
    (hz : f.obj z = apex F.diagram.presheaf)
    (g : (Δ[1] : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y))
    (h : (Δ[1] : SSet.{u}) ⟶ (y ⟶[SSet.{u}] z)) :
    (lift g h ≫ eComp SSet.{u} x y z) ≫ homMap f hx hz =
      F.diagram.presheaf.translateSimplex (g ≫ homMap f hx hy) (h ≫ homMap f hy hz) := by
  rw [Category.assoc, homMap_eComp f hx hy hz, ← Category.assoc, lift_map]
  rw [forwardHom_action, SimplicialPresheaf.translateSimplex_eq]

set_option backward.isDefEq.respectTransparency false in
theorem marked_homMap_comp_constant
    {A B : SmallSimplicialCategory.{u}} {F : MarkedSimplicialPresheafDiagram B}
    (f : A ⟶ asSCat F.diagram.presheaf) {x y z : A} {v w : B}
    (hx : f.obj x = old F.diagram.presheaf v)
    (hy : f.obj y = old F.diagram.presheaf w)
    (hz : f.obj z = apex F.diagram.presheaf)
    (g : (Δ[1] : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y))
    (t : (y ⟶[SSet.{u}] z) _⦋0⦌) :
    (lift g (SSet.const t) ≫ eComp SSet.{u} x y z) ≫ homMap f hx hz ∈ F.marked v := by
  rw [translate_of_homMap_comp f hx hy hz, SSet.const_comp]
  exact F.action_mem _ (F.const_mem _ _)

set_option backward.isDefEq.respectTransparency false in
/-- Through an interior vertex both shorter horn Homs are unchanged. This lifts the
factorization with its degenerate suffix to the actual horn Hom before evaluation. -/
theorem hornThickening_edge_factors_constantSuffix
    {J : Type u} [LinearOrder J] [BoundedOrder J] [Nontrivial J]
    {c k : J} (hk₀ : ⊥ < k) (hk₁ : k < ⊤)
    (a : (Δ[1] : SSet.{u}) ⟶ nerve (Path ⊥ k))
    (b : (nerve (Path k ⊤)) _⦋0⦌)
    (e : (Δ[1] : SSet.{u}) ⟶ ((⟨⊥⟩ : HornThickening J c) ⟶[SSet.{u}] ⟨⊤⟩))
    (he : e ≫ (HornThickening.ι J c).map ⟨⊥⟩ ⟨⊤⟩ =
      lift a (SSet.const b) ≫ eComp SSet.{u} (SimplicialThickening.mk ⊥) (.mk k) (.mk ⊤)) :
    ∃ (a' : (Δ[1] : SSet.{u}) ⟶ ((⟨⊥⟩ : HornThickening J c) ⟶[SSet.{u}] ⟨k⟩))
      (b' : ((⟨k⟩ : HornThickening J c) ⟶[SSet.{u}] ⟨⊤⟩) _⦋0⦌),
    e = lift a' (SSet.const b') ≫ eComp SSet.{u} (⟨⊥⟩ : HornThickening J c) ⟨k⟩ ⟨⊤⟩ := by
  let p := (hornHom c (⊥ : J) k).ι
  let q := (hornHom c k (⊤ : J)).ι
  have : IsIso p := isIso_hornHom_ι c (fun h ↦ hk₁.ne h.2)
  have : IsIso q := isIso_hornHom_ι c (fun h ↦ hk₀.ne' h.1)
  let b' := (inv q).app (op ⦋0⦌) b
  refine ⟨a ≫ inv p, b', ?_⟩
  have hb : (SSet.const b' : (Δ[1] : SSet.{u}) ⟶ _) ≫ q = SSet.const b := by
    dsimp only [b']
    rw [← SSet.const_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  apply (cancel_mono (hornHom c (⊥ : J) ⊤).ι).1
  change e ≫ (HornThickening.ι J c).map ⟨⊥⟩ ⟨⊤⟩ = _
  rw [he, Category.assoc, HornThickening.eComp_ι, ← Category.assoc, lift_map]
  change _ = lift ((a ≫ inv p) ≫ p) (SSet.const b' ≫ q) ≫ _
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, hb]

end HigherToposTheory

end

/-! ### Splitting off a constant prefix -/

section

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

open SimplicialThickening (Path chainMk monotone_chain)

private def pathLeftCut {J : Type u} [LinearOrder J] {i k j : J} (p : Path i j)
    (h : k ∈ p.I) : Path i k where
  I := p.I ∩ Set.Iic k
  left := ⟨p.left, p.left_le k h⟩
  right := ⟨h, le_rfl⟩
  left_le t ht := p.left_le t ht.1
  le_right _ ht := ht.2

@[expose] def pathRightCut {J : Type u} [LinearOrder J] {i k j : J} (p : Path i j)
    (h : k ∈ p.I) : Path k j where
  I := p.I ∩ Set.Ici k
  left := ⟨h, le_rfl⟩
  right := ⟨p.right, p.le_right k h⟩
  left_le _ ht := ht.2
  le_right t ht := p.le_right t ht.1

set_option backward.isDefEq.respectTransparency false in
/-- A path chain with fixed prefix through a shared vertex splits off the
constant edge of that prefix. -/
private theorem coherentPathEdge_factors_constantPrefix
    {J : Type u} [LinearOrder J] {i k j : J} (x : (nerve (Path i j)) _⦋1⦌)
    (hk : k ∈ (x.obj 0).I)
    (hx : ∀ t ≤ k, t ∈ (x.obj 0).I ↔ t ∈ (x.obj 1).I) :
    ∃ (y : (nerve (Path i k)) _⦋0⦌),
      (SSet.yonedaEquiv.symm x : (Δ[1] : SSet.{u}) ⟶ nerve (Path i j)) =
        CartesianMonoidalCategory.lift (SSet.const y) (SSet.yonedaEquiv.symm
          (chainMk (fun t : Fin 2 ↦ pathRightCut (x.obj t) (monotone_chain x (Fin.zero_le t) hk))
            (fun _ _ h ↦ Set.inter_subset_inter (monotone_chain x h) (Set.Subset.refl _)))) ≫
          eComp SSet.{u} (SimplicialThickening.mk i) (.mk k) (.mk j) := by
  let a : (nerve (Path k j)) _⦋1⦌ := chainMk (fun t : Fin 2 ↦ pathRightCut (x.obj t) (monotone_chain x (Fin.zero_le t) hk))
    (fun _ _ h ↦ Set.inter_subset_inter (monotone_chain x h) (Set.Subset.refl _))
  let y : (nerve (Path i k)) _⦋0⦌ := ComposableArrows.mk₀ (pathLeftCut (x.obj 0) hk)
  refine ⟨y, ?_⟩
  change _ = CartesianMonoidalCategory.lift (SSet.const y) (SSet.yonedaEquiv.symm a) ≫ _
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  have hl : SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const y) (SSet.yonedaEquiv.symm a) :
      (Δ[1] : SSet.{u}) ⟶ nerve (Path i k) ⊗ nerve (Path k j)) =
      (SSet.yonedaEquiv (SSet.const y), a) := by
    change (SSet.yonedaEquiv (SSet.const y), SSet.yonedaEquiv (SSet.yonedaEquiv.symm a)) = _
    rw [Equiv.apply_symm_apply]
  rw [hl]
  refine ComposableArrows.ext (fun t ↦ SimplicialThickening.Path.ext (Set.ext fun l ↦ ?_)) (by subsingleton)
  change l ∈ (x.obj t).I ↔
    l ∈ ((SSet.yonedaEquiv (SSet.const y : Δ[1] ⟶ nerve (Path i k))).obj t).I ∪ (a.obj t).I
  have hy : ((SSet.yonedaEquiv (SSet.const y : Δ[1] ⟶ nerve (Path i k))).obj t) =
      pathLeftCut (x.obj 0) hk := rfl
  rw [hy, show a.obj t = pathRightCut (x.obj t) (monotone_chain x (Fin.zero_le t) hk) from
    SimplicialThickening.chainMk_obj _ _ _]
  simp only [Set.mem_union, pathLeftCut, pathRightCut, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ici]
  change l ∈ (x.obj t).I ↔
    (l ∈ (x.obj 0).I ∧ l ≤ k) ∨ (l ∈ (x.obj t).I ∧ k ≤ l)
  have hprefix (h : l ≤ k) : l ∈ (x.obj 0).I ↔ l ∈ (x.obj t).I := by
    fin_cases t
    · rfl
    · exact hx l h
  constructor
  · intro h
    exact (le_total l k).elim (fun hlk ↦ Or.inl ⟨(hprefix hlk).2 h, hlk⟩)
      (fun hkl ↦ Or.inr ⟨h, hkl⟩)
  · rintro (⟨h, hlk⟩ | ⟨h, _⟩)
    · exact (hprefix hlk).1 h
    · exact h

end HigherToposTheory

end

/-! ### Vertical edges over the final coordinate -/

section

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory Opposite SSet
open scoped Simplicial

namespace HigherToposTheory

open TauCeti MarkedSSet
open SimplicialThickening (Path chainMk monotone_chain)

universe u

set_option backward.isDefEq.respectTransparency false in
/-- A vertical path whose cube vertex uses the penultimate prefix vertex is the
composite of a constant prefix and the triangle edge on the last three vertices. -/
theorem hornPath_vertical_factors_finalTriangle
    {J : Type u} [LinearOrder J] {i k c j : J} (hik : i < k) (hkc : k < c) (hcj : c < j)
    (hterminal : ∀ t, k ≤ t → t ≤ j → t = k ∨ t = c ∨ t = j)
    (x : (nerve (Set {l : J // i < l ∧ l < j ∧ l ≠ c})) _⦋0⦌)
    (hk : (⟨k, hik, hkc.trans hcj, hkc.ne⟩ : {l : J // i < l ∧ l < j ∧ l ≠ c}) ∈ nerveEquiv x) :
    ∃ y : (nerve (Path i k)) _⦋0⦌,
      vertexPrismEdge x ≫ (markedHornPathCubeIso (hik.trans hkc) hcj).inv =
      lift (SSet.const y) (thickeningTriangleEdge (x := .mk k) (y := .mk c) (z := .mk j) hkc.le hcj.le) ≫
        eComp SSet.{u} (SimplicialThickening.mk i) (.mk k) (.mk j) := by
  let hi := hik.trans hkc
  let E := markedHornPathCubeIso hi hcj
  let z := vertexPrismEdge x ≫ E.inv
  let w := SSet.yonedaEquiv z
  have hchart : z ≫ E.hom = vertexPrismEdge x := by
    dsimp only [z]
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hw : (E.hom.app (op ⦋1⦌) w).1 =
      SSet.yonedaEquiv (SSet.const x : (Δ[1] : SSet.{u}) ⟶ _) := by
    change SSet.yonedaEquiv ((z ≫ E.hom) ≫ fst _ _) = _
    rw [hchart, vertexPrismEdge, lift_fst]
  have hv : (E.hom.app (op ⦋1⦌) w).2 =
      SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) := by
    change SSet.yonedaEquiv ((z ≫ E.hom) ≫ snd _ _) = _
    rw [hchart, vertexPrismEdge, lift_snd]
  have hmem (t : Fin 2) (l : {l : J // i < l ∧ l < j ∧ l ≠ c}) :
      l.val ∈ (w.obj t).I ↔ l ∈ nerveEquiv x := by
    change ((hornPaths.cubeIso hi hcj).hom.app _ w).1 = _ at hw
    rw [hornPaths.cubeIso_hom_app] at hw
    have ht := congrArg (fun v : ComposableArrows (Set {l : J // i < l ∧ l < j ∧ l ≠ c}) 1 ↦
      v.obj t) hw
    change (hornPaths.toCube c w).obj t = nerveEquiv x at ht
    rw [← ht]
    rfl
  have hvar (t : Fin 2) : c ∈ (w.obj t).I ↔ t = 1 := by
    change ((hornPaths.cubeIso hi hcj).hom.app _ w).2 = _ at hv
    rw [hornPaths.cubeIso_hom_app] at hv
    have ht := congrArg (fun v : (Δ[1] : SSet.{u}) _⦋1⦌ ↦ v t) hv
    change (SSet.stdSimplex.objMk.{u} (hornPaths.throughVertex c w)) t = t at ht
    rw [SSet.stdSimplex.objMk_apply] at ht
    exact (hornPaths.throughVertex_eq_one_iff w t).symm.trans (congrArg (fun z ↦ z = 1) ht).to_iff
  have hk₀ : k ∈ (w.obj 0).I := (hmem 0 ⟨k, hik, hkc.trans hcj, hkc.ne⟩).2 hk
  have he (l : J) (hl : l ≤ k) : l ∈ (w.obj 0).I ↔ l ∈ (w.obj 1).I := by
    rcases lt_trichotomy l i with hli | rfl | hil
    · exact iff_of_false (fun h ↦ hli.not_ge ((w.obj 0).left_le l h))
        (fun h ↦ hli.not_ge ((w.obj 1).left_le l h))
    · exact iff_of_true (w.obj 0).left (w.obj 1).left
    · let t : {l : J // i < l ∧ l < j ∧ l ≠ c} :=
        ⟨l, hil, hl.trans_lt (hkc.trans hcj), (hl.trans_lt hkc).ne⟩
      exact (hmem 0 t).trans (hmem 1 t).symm
  obtain ⟨y, hy⟩ := coherentPathEdge_factors_constantPrefix w hk₀ he
  use y
  change z = _
  calc
    z = SSet.yonedaEquiv.symm w := (Equiv.symm_apply_apply _ _).symm
    _ = _ := hy
    _ = _ := ?_
  congr 2
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  let hmid := thickeningTriangleEdge (x := .mk k) (y := .mk c) (z := .mk j) hkc.le hcj.le
  change _ = SSet.yonedaEquiv hmid
  have hs₀ : (SSet.yonedaEquiv hmid).obj 0 = thickeningEndpointPath k j (hkc.trans hcj).le := by
    unfold hmid thickeningTriangleEdge
    rw [Equiv.apply_symm_apply]
    rfl
  have hs₁ : (SSet.yonedaEquiv hmid).obj 1 =
      thickeningEndpointPath k c hkc.le ≫ thickeningEndpointPath c j hcj.le := by
    unfold hmid thickeningTriangleEdge
    rw [Equiv.apply_symm_apply]
    rfl
  refine ComposableArrows.ext (fun t ↦ ?_) (by subsingleton)
  rw [SimplicialThickening.chainMk_obj]
  apply SimplicialThickening.Path.ext
  apply Set.ext
  intro l
  change (l ∈ (w.obj t).I ∧ k ≤ l) ↔ l ∈ ((SSet.yonedaEquiv hmid).obj t).I
  have hb : l ∈ (w.obj t).I → l ≤ j := fun h ↦ (w.obj t).le_right _ h
  have hk' : k ∈ (w.obj t).I := monotone_chain w (Fin.zero_le t) hk₀
  fin_cases t
  · change (l ∈ (w.obj 0).I ∧ k ≤ l) ↔ l ∈ ((SSet.yonedaEquiv hmid).obj 0).I
    rw [hs₀]
    change _ ↔ l ∈ ({k, j} : Set J)
    constructor
    · rintro ⟨h, hl⟩
      rcases hterminal l hl (hb h) with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact False.elim ((by decide : (0 : Fin 2) ≠ 1) ((hvar 0).1 h))
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨hk', le_rfl⟩
      · exact ⟨(w.obj 0).right, (hkc.trans hcj).le⟩
  · change (l ∈ (w.obj 1).I ∧ k ≤ l) ↔ l ∈ ((SSet.yonedaEquiv hmid).obj 1).I
    rw [hs₁]
    change _ ↔ l ∈ (({k, c} : Set J) ∪ {c, j})
    constructor
    · rintro ⟨h, hl⟩
      rcases hterminal l hl (hb h) with rfl | rfl | rfl
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro ((rfl | rfl) | rfl | rfl)
      · exact ⟨hk', le_rfl⟩
      · exact ⟨(hvar 1).2 rfl, hkc.le⟩
      · exact ⟨(hvar 1).2 rfl, hkc.le⟩
      · exact ⟨(w.obj 1).right, (hkc.trans hcj).le⟩

end HigherToposTheory

end
