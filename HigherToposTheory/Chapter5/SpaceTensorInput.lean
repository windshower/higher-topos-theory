module

public import HigherToposTheory.Chapter5.SpaceTensors
import all HigherToposTheory.Chapter5.SpaceTensors
import LeanFormalizations.Quasicategories.TerminalSimplexEvaluation

/-!
# Input maps of the original tensors over spaces

[HTT Remark 5.5.1.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=478),
printed pp. 460–461.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.SpaceTensor

noncomputable section

variable {A K C : SSet.{u}} {x : C _⦋0⦌}

section InputNaturality

variable {y : C _⦋0⦌}

private theorem inputSource_projection (e : C.Edge x y) :
    inputRestrictionSource K e ≫ simplicialUndercategoryProjection (SSet.const x : K ⟶ C) =
      simplicialUndercategoryProjection (inputCylinder K e) := by
  rw [inputRestrictionSource, simplicialUndercategoryChange_projection, Category.comp_id]

private theorem inputTarget_projection (e : C.Edge x y) :
    inputRestrictionTarget K e ≫ simplicialUndercategoryProjection (SSet.const y : K ⟶ C) =
      simplicialUndercategoryProjection (inputCylinder K e) := by
  rw [inputRestrictionTarget, simplicialUndercategoryChange_projection, Category.comp_id]

private theorem inputSource_vertex_projection (e : C.Edge x y)
    (w : (simplicialUndercategory (inputCylinder K e)) _⦋0⦌) :
    (simplicialUndercategoryProjection (SSet.const x : K ⟶ C)).app (op ⦋0⦌)
        ((inputRestrictionSource K e).app (op ⦋0⦌) w) =
      (simplicialUndercategoryProjection (SSet.const y : K ⟶ C)).app (op ⦋0⦌)
        ((inputRestrictionTarget K e).app (op ⦋0⦌) w) := by
  rw [← NatTrans.comp_app_apply, inputSource_projection, ← inputTarget_projection e,
    NatTrans.comp_app_apply]

private theorem inputSource_vertex_apex (t : SpaceTensor C y K) (e : C.Edge x y)
    {w : (simplicialUndercategory (inputCylinder K e)) _⦋0⦌}
    (hw : (inputRestrictionTarget K e).app (op ⦋0⦌) w = t.vertex) :
    (simplicialUndercategoryProjection (SSet.const x : K ⟶ C)).app (op ⦋0⦌)
        ((inputRestrictionSource K e).app (op ⦋0⦌) w) = t.apex := by
  rw [← NatTrans.comp_app_apply, inputSource_projection, ← inputTarget_projection e,
    NatTrans.comp_app_apply, hw, t.vertex_projection]

private abbrev coneProjectionFunctor (x : C _⦋0⦌) (K : SSet.{u}) :=
  SSet.mapHomotopyCategory (simplicialUndercategoryProjection (SSet.const x : K ⟶ C))

private def projectInitialConeMap (s : SpaceTensor C x K)
    (a : (simplicialUndercategory (SSet.const x : K ⟶ C)) _⦋0⦌)
    {z : C _⦋0⦌}
    (ha : (simplicialUndercategoryProjection (SSet.const x : K ⟶ C)).app (op ⦋0⦌) a = z) :
    SSet.HomotopyCategory.mk s.apex ⟶ SSet.HomotopyCategory.mk z :=
  eqToHom (by rw [SSet.mapHomotopyCategory_obj_mk, s.vertex_projection]) ≫
    (coneProjectionFunctor x K).map (s.homotopyInitial.to (SSet.HomotopyCategory.mk a)) ≫
      eqToHom (by rw [SSet.mapHomotopyCategory_obj_mk, ha])

private theorem restrictedConeApex {y : C _⦋0⦌} {B : SSet.{u}}
    (r : simplicialUndercategory (SSet.const y : B ⟶ C) ⟶
      simplicialUndercategory (SSet.const x : K ⟶ C))
    (hr : r ≫ simplicialUndercategoryProjection (SSet.const x : K ⟶ C) =
      simplicialUndercategoryProjection (SSet.const y : B ⟶ C))
    {b : (simplicialUndercategory (SSet.const y : B ⟶ C)) _⦋0⦌} {z : C _⦋0⦌}
    (hb : (simplicialUndercategoryProjection (SSet.const y : B ⟶ C)).app (op ⦋0⦌) b = z) :
    (simplicialUndercategoryProjection (SSet.const x : K ⟶ C)).app (op ⦋0⦌)
      (r.app (op ⦋0⦌) b) = z := by
  rwa [← NatTrans.comp_app_apply, hr]

set_option backward.isDefEq.respectTransparency false in
private theorem projectInitialConeMap_factor {y : C _⦋0⦌} {B : SSet.{u}}
    (s : SpaceTensor C x K) (t : SpaceTensor C y B)
    (r : simplicialUndercategory (SSet.const y : B ⟶ C) ⟶
      simplicialUndercategory (SSet.const x : K ⟶ C))
    (hr : r ≫ simplicialUndercategoryProjection (SSet.const x : K ⟶ C) =
      simplicialUndercategoryProjection (SSet.const y : B ⟶ C))
    {b : (simplicialUndercategory (SSet.const y : B ⟶ C)) _⦋0⦌} {z : C _⦋0⦌}
    (hb : (simplicialUndercategoryProjection (SSet.const y : B ⟶ C)).app (op ⦋0⦌) b = z) :
    s.projectInitialConeMap (r.app (op ⦋0⦌) b) (restrictedConeApex r hr hb) =
      s.projectInitialConeMap (r.app (op ⦋0⦌) t.vertex)
        (restrictedConeApex r hr t.vertex_projection) ≫ t.projectInitialConeMap b hb := by
  let P := coneProjectionFunctor x K
  let Q := coneProjectionFunctor y B
  let R := SSet.mapHomotopyCategory r
  let f := s.homotopyInitial.to (R.obj (SSet.HomotopyCategory.mk t.vertex))
  let g := t.homotopyInitial.to (SSet.HomotopyCategory.mk b)
  let h := s.homotopyInitial.to (R.obj (SSet.HomotopyCategory.mk b))
  have hR : R ⋙ P = Q :=
    (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp _ _).symm).trans
      (congrArg SSet.mapHomotopyCategory hr)
  have hc : f ≫ R.map g = h := s.homotopyInitial.hom_ext _ _
  have hp := congrArg P.map hc
  have hg := CategoryTheory.Functor.congr_hom hR g
  simp only [CategoryTheory.Functor.map_comp] at hp
  simp only [CategoryTheory.Functor.comp_map] at hg
  rw [hg] at hp
  change eqToHom _ ≫ P.map h ≫ eqToHom _ =
    (eqToHom _ ≫ P.map f ≫ eqToHom _) ≫ (eqToHom _ ≫ Q.map g ≫ eqToHom _)
  rw [← hp]
  simp only [Category.assoc, eqToHom_trans]
  rw [← Category.assoc (eqToHom _) (eqToHom _), eqToHom_trans]

private theorem projectInitialConeMap_eq (s : SpaceTensor C x K)
    {a b : (simplicialUndercategory (SSet.const x : K ⟶ C)) _⦋0⦌}
    {z : C _⦋0⦌}
    (ha : (simplicialUndercategoryProjection (SSet.const x : K ⟶ C)).app (op ⦋0⦌) a = z)
    (hb : (simplicialUndercategoryProjection (SSet.const x : K ⟶ C)).app (op ⦋0⦌) b = z)
    (g : SSet.HomotopyCategory.mk a ⟶ SSet.HomotopyCategory.mk b)
    (hg : (coneProjectionFunctor x K).map g = eqToHom (by
      rw [SSet.mapHomotopyCategory_obj_mk, SSet.mapHomotopyCategory_obj_mk, ha, hb])) :
    s.projectInitialConeMap a ha = s.projectInitialConeMap b hb := by
  have h : s.homotopyInitial.to (SSet.HomotopyCategory.mk a) ≫ g =
      s.homotopyInitial.to (SSet.HomotopyCategory.mk b) :=
    s.homotopyInitial.hom_ext _ _
  unfold projectInitialConeMap
  rw [← h, CategoryTheory.Functor.map_comp, hg]
  simp only [Category.assoc, eqToHom_trans]

set_option backward.isDefEq.respectTransparency false in
private theorem inputLift_projection (e : C.Edge x y)
    {w w' : (simplicialUndercategory (inputCylinder K e)) _⦋0⦌}
    (g : SSet.HomotopyCategory.mk w ⟶ SSet.HomotopyCategory.mk w')
    {h : (SSet.mapHomotopyCategory (inputRestrictionTarget K e)).obj
        (SSet.HomotopyCategory.mk w) =
      (SSet.mapHomotopyCategory (inputRestrictionTarget K e)).obj (SSet.HomotopyCategory.mk w')}
    {hproj : (coneProjectionFunctor x K).obj
        ((SSet.mapHomotopyCategory (inputRestrictionSource K e)).obj (SSet.HomotopyCategory.mk w)) =
      (coneProjectionFunctor x K).obj
        ((SSet.mapHomotopyCategory (inputRestrictionSource K e)).obj (SSet.HomotopyCategory.mk w'))}
    (hg : (SSet.mapHomotopyCategory (inputRestrictionTarget K e)).map g = eqToHom h) :
    (coneProjectionFunctor x K).map ((SSet.mapHomotopyCategory (inputRestrictionSource K e)).map g)
      = eqToHom hproj := by
  let L := SSet.mapHomotopyCategory (inputRestrictionSource K e)
  let R := SSet.mapHomotopyCategory (inputRestrictionTarget K e)
  have hfunctor : L ⋙ coneProjectionFunctor x K = R ⋙ coneProjectionFunctor y K := by
    exact (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp _ _).symm).trans
      ((congrArg SSet.mapHomotopyCategory ((inputSource_projection e).trans
        (inputTarget_projection e).symm)).trans
        (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp _ _)))
  have hh := CategoryTheory.Functor.congr_hom hfunctor g
  simp only [CategoryTheory.Functor.comp_map] at hh
  change (coneProjectionFunctor x K).map (L.map g) =
    eqToHom _ ≫ (coneProjectionFunctor y K).map (R.map g) ≫ eqToHom _ at hh
  change R.map g = eqToHom h at hg
  rw [hg, eqToHom_map] at hh
  simpa only [Category.assoc, eqToHom_trans] using hh

variable [C.Quasicategory]

private def inputSection (K : SSet.{u}) (e : C.Edge x y) :=
  (exists_section_of_trivialKanFibrations (trivialKanFibrations_inputRestrictionTarget K e)).choose

private theorem inputSection_target (e : C.Edge x y) :
    inputSection K e ≫ inputRestrictionTarget K e = 𝟙 _ :=
  (exists_section_of_trivialKanFibrations (trivialKanFibrations_inputRestrictionTarget K e)).choose_spec

private abbrev inputTransport (K : SSet.{u}) (e : C.Edge x y) :=
  inputSection K e ≫ inputRestrictionSource K e

private theorem inputTransport_projection (e : C.Edge x y) :
    inputTransport K e ≫ simplicialUndercategoryProjection (SSet.const x : K ⟶ C) =
      simplicialUndercategoryProjection (SSet.const y : K ⟶ C) := by
  rw [Category.assoc, inputSource_projection, ← inputTarget_projection e,
    ← Category.assoc, inputSection_target, Category.id_comp]

private theorem inputExtension_projectInitialConeMap (s : SpaceTensor C x K) (e : C.Edge x y)
    {v w : (simplicialUndercategory (inputCylinder K e)) _⦋0⦌}
    {z : C _⦋0⦌}
    (hv : (simplicialUndercategoryProjection (SSet.const x : K ⟶ C)).app (op ⦋0⦌)
      ((inputRestrictionSource K e).app (op ⦋0⦌) v) = z)
    (hw : (simplicialUndercategoryProjection (SSet.const x : K ⟶ C)).app (op ⦋0⦌)
      ((inputRestrictionSource K e).app (op ⦋0⦌) w) = z)
    (hvw : (inputRestrictionTarget K e).app (op ⦋0⦌) v =
      (inputRestrictionTarget K e).app (op ⦋0⦌) w) :
    s.projectInitialConeMap ((inputRestrictionSource K e).app (op ⦋0⦌) v) hv =
      s.projectInitialConeMap ((inputRestrictionSource K e).app (op ⦋0⦌) w) hw := by
  let R := SSet.mapHomotopyCategory (inputRestrictionTarget K e)
  have he : SimplicialMap.IsCategoricalEquivalence (inputRestrictionTarget K e) :=
    SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (categoricalEquivalence_of_rlp_monomorphisms
        (trivialKanFibrations_eq_rlp_monomorphisms ▸ trivialKanFibrations_inputRestrictionTarget K e))
  let : R.IsEquivalence := he.isEquivalence_mapHomotopyCategory
  have h : R.obj (SSet.HomotopyCategory.mk v) = R.obj (SSet.HomotopyCategory.mk w) := by
    rw [SSet.mapHomotopyCategory_obj_mk, SSet.mapHomotopyCategory_obj_mk, hvw]
  let g := R.preimage (eqToHom h)
  apply s.projectInitialConeMap_eq _ _ ((SSet.mapHomotopyCategory (inputRestrictionSource K e)).map g)
  exact inputLift_projection e g (R.map_preimage (eqToHom h))

private theorem mapInput_eq_of_extension (s : SpaceTensor C x K) (t : SpaceTensor C y K)
    (e : C.Edge x y) (w : (simplicialUndercategory (inputCylinder K e)) _⦋0⦌)
    (hw : (inputRestrictionTarget K e).app (op ⦋0⦌) w = t.vertex) :
    s.mapInput t e =
      s.projectInitialConeMap ((inputRestrictionSource K e).app (op ⦋0⦌) w)
        (inputSource_vertex_apex t e hw) := by
  let sect := (exists_section_of_trivialKanFibrations
    (trivialKanFibrations_inputRestrictionTarget K e)).choose
  let v := sect.app (op ⦋0⦌) t.vertex
  have hv : (inputRestrictionTarget K e).app (op ⦋0⦌) v = t.vertex := by
    change (sect ≫ inputRestrictionTarget K e).app (op ⦋0⦌) t.vertex = t.vertex
    rw [(exists_section_of_trivialKanFibrations
      (trivialKanFibrations_inputRestrictionTarget K e)).choose_spec]
    rfl
  change s.projectInitialConeMap ((inputRestrictionSource K e).app (op ⦋0⦌) v)
      (inputSource_vertex_apex t e hv) = _
  exact s.inputExtension_projectInitialConeMap e _ _ (hv.trans hw.symm)

omit [C.Quasicategory] in
private theorem projectInitialConeMap_congr (s : SpaceTensor C x K)
    {a b : (simplicialUndercategory (SSet.const x : K ⟶ C)) _⦋0⦌}
    {z : C _⦋0⦌} (h : a = b)
    (ha : (simplicialUndercategoryProjection (SSet.const x : K ⟶ C)).app (op ⦋0⦌) a = z)
    (hb : (simplicialUndercategoryProjection (SSet.const x : K ⟶ C)).app (op ⦋0⦌) b = z) :
    s.projectInitialConeMap a ha = s.projectInitialConeMap b hb := by
  subst b
  rfl

omit [C.Quasicategory] in
private theorem map_eq_projectInitialConeMap (s : SpaceTensor C x A) (t : SpaceTensor C x K)
    (k : A ⟶ K) :
    s.map t k = s.projectInitialConeMap ((constantConeRestrict k x).app (op ⦋0⦌) t.vertex)
      (restrictedConeApex (constantConeRestrict k x) (constantConeRestrict_projection k x)
        t.vertex_projection) := rfl

private theorem mapInput_eq_projectInitialConeMap (s : SpaceTensor C x K) (t : SpaceTensor C y K)
    (e : C.Edge x y) :
    s.mapInput t e = s.projectInitialConeMap ((inputTransport K e).app (op ⦋0⦌) t.vertex)
      (restrictedConeApex (inputTransport K e) (inputTransport_projection e)
        t.vertex_projection) := rfl

private abbrev inputCylinderRestrict (k : A ⟶ K) (e : C.Edge x y) :
    simplicialUndercategory (inputCylinder K e) ⟶
      simplicialUndercategory (inputCylinder A e) :=
  simplicialUndercategoryChange (inputCylinder K e) (k ▷ Δ[1]) (𝟙 C) (by
    rw [Category.comp_id, inputCylinder, whiskerRight_snd_assoc])

omit [C.Quasicategory] in
private theorem inputCylinderRestrict_source (k : A ⟶ K) (e : C.Edge x y) :
    inputCylinderRestrict k e ≫ inputRestrictionSource A e =
      inputRestrictionSource K e ≫ constantConeRestrict k x := by
  simp only [inputCylinderRestrict, inputRestrictionSource, constantConeRestrict,
    simplicialUndercategoryChange_comp, Category.id_comp, SSet.ι₀_comp]

omit [C.Quasicategory] in
private theorem inputCylinderRestrict_target (k : A ⟶ K) (e : C.Edge x y) :
    inputCylinderRestrict k e ≫ inputRestrictionTarget A e =
      inputRestrictionTarget K e ≫ constantConeRestrict k y := by
  simp only [inputCylinderRestrict, inputRestrictionTarget, constantConeRestrict,
    simplicialUndercategoryChange_comp, Category.id_comp, SSet.ι₁_comp]

/-- The original apex map on an input edge commutes with restriction of
the indexing shape. -/
theorem map_input_naturality (s : SpaceTensor C x A) (s' : SpaceTensor C x K)
    (t : SpaceTensor C y A) (t' : SpaceTensor C y K) (k : A ⟶ K) (e : C.Edge x y) :
    s.map s' k ≫ s'.mapInput t' e = s.mapInput t e ≫ t.map t' k := by
  let w := (inputSection K e).app (op ⦋0⦌) t'.vertex
  let wA := (inputCylinderRestrict k e).app (op ⦋0⦌) w
  let b := (constantConeRestrict k y).app (op ⦋0⦌) t'.vertex
  let v := (inputSection A e).app (op ⦋0⦌) b
  have hw : (inputRestrictionTarget K e).app (op ⦋0⦌) w = t'.vertex := by
    dsimp only [w]
    rw [← NatTrans.comp_app_apply, inputSection_target]
    rfl
  have hv : (inputRestrictionTarget A e).app (op ⦋0⦌) v = b := by
    dsimp only [v]
    rw [← NatTrans.comp_app_apply, inputSection_target]
    rfl
  have hwA : (inputRestrictionTarget A e).app (op ⦋0⦌) wA = b := by
    dsimp only [wA, b]
    rw [← NatTrans.comp_app_apply, inputCylinderRestrict_target, NatTrans.comp_app_apply, hw]
  have hA : (constantConeRestrict k x).app (op ⦋0⦌)
      ((inputTransport K e).app (op ⦋0⦌) t'.vertex) =
      (inputRestrictionSource A e).app (op ⦋0⦌) wA := by
    exact congrArg (fun f : simplicialUndercategory (inputCylinder K e) ⟶
      simplicialUndercategory (SSet.const x : A ⟶ C) ↦ f.app (op ⦋0⦌) w)
        (inputCylinderRestrict_source k e).symm
  rw [map_eq_projectInitialConeMap s s', mapInput_eq_projectInitialConeMap s',
    mapInput_eq_projectInitialConeMap s, map_eq_projectInitialConeMap t t',
    ← projectInitialConeMap_factor s s' (constantConeRestrict k x) (constantConeRestrict_projection k x),
    ← projectInitialConeMap_factor s t (inputTransport A e) (inputTransport_projection e)]
  have hWA : (simplicialUndercategoryProjection (SSet.const x : A ⟶ C)).app (op ⦋0⦌)
      ((inputRestrictionSource A e).app (op ⦋0⦌) wA) = t'.apex := by
    rw [inputSource_vertex_projection, hwA]
    exact restrictedConeApex (constantConeRestrict k y) (constantConeRestrict_projection k y)
      t'.vertex_projection
  calc
    _ = s.projectInitialConeMap ((inputRestrictionSource A e).app (op ⦋0⦌) wA) hWA :=
      s.projectInitialConeMap_congr hA _ hWA
    _ = _ := s.inputExtension_projectInitialConeMap e hWA _ (hwA.trans hv.symm)

section Triangle

variable {z : C _⦋0⦌} {e : C.Edge x y} {f : C.Edge y z} {g : C.Edge x z}

private abbrev inputTriangle (K : SSet.{u}) (σ : SSet.Edge.CompStruct e f g) :
    K ⊗ Δ[2] ⟶ C :=
  snd K Δ[2] ≫ SSet.yonedaEquiv.symm σ.simplex

omit [C.Quasicategory] in
private theorem inputTriangle_face (σ : SSet.Edge.CompStruct e f g)
    (i : Fin 3) {a b : C _⦋0⦌} (δ : C.Edge a b) (hδ : C.δ i σ.simplex = δ.edge) :
    (K ◁ stdSimplex.δ i) ≫ inputTriangle K σ = inputCylinder K δ := by
  rw [inputTriangle, whiskerLeft_snd_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, hδ]

private abbrev inputTriangleRestrict (σ : SSet.Edge.CompStruct e f g)
    (i : Fin 3) {a b : C _⦋0⦌} (δ : C.Edge a b) (hδ : C.δ i σ.simplex = δ.edge) :
    simplicialUndercategory (inputTriangle K σ) ⟶ simplicialUndercategory (inputCylinder K δ) :=
  simplicialUndercategoryChange (inputTriangle K σ) (K ◁ stdSimplex.δ i) (𝟙 C)
    (by rw [Category.comp_id, inputTriangle_face σ i δ hδ])

private abbrev inputTriangleFirst (σ : SSet.Edge.CompStruct e f g) :=
  inputTriangleRestrict (K := K) σ 2 e σ.d₂

private abbrev inputTriangleSecond (σ : SSet.Edge.CompStruct e f g) :=
  inputTriangleRestrict (K := K) σ 0 f σ.d₀

private abbrev inputTriangleLong (σ : SSet.Edge.CompStruct e f g) :=
  inputTriangleRestrict (K := K) σ 1 g σ.d₁

omit [C.Quasicategory] in
private theorem inputTriangle_first_source (σ : SSet.Edge.CompStruct e f g) :
    inputTriangleFirst (K := K) σ ≫ inputRestrictionSource K e =
      inputTriangleLong (K := K) σ ≫ inputRestrictionSource K g := by
  simp only [inputTriangleFirst, inputTriangleLong, inputTriangleRestrict, inputRestrictionSource,
    simplicialUndercategoryChange_comp, Category.id_comp]
  rfl

set_option maxHeartbeats 500000 in
omit [C.Quasicategory] in
private theorem inputTriangle_middle (σ : SSet.Edge.CompStruct e f g) :
    inputTriangleFirst (K := K) σ ≫ inputRestrictionTarget K e =
      inputTriangleSecond (K := K) σ ≫ inputRestrictionSource K f := by
  simp only [inputTriangleFirst, inputTriangleSecond, inputTriangleRestrict, inputRestrictionTarget,
    inputRestrictionSource, simplicialUndercategoryChange_comp, Category.id_comp]
  rfl

omit [C.Quasicategory] in
private theorem inputTriangle_last (σ : SSet.Edge.CompStruct e f g) :
    inputTriangleSecond (K := K) σ ≫ inputRestrictionTarget K f =
      inputTriangleLong (K := K) σ ≫ inputRestrictionTarget K g := by
  simp only [inputTriangleSecond, inputTriangleLong, inputTriangleRestrict, inputRestrictionTarget,
    simplicialUndercategoryChange_comp, Category.id_comp]
  rfl

private theorem rightAnodyne_inputTriangleTerminal (K : SSet.{u}) :
    rightAnodyneExtensions (SSet.ι₁ (X := K) ≫ K ◁ stdSimplex.δ (0 : Fin 3)) := by
  let v : (Δ[0] : SSet.{u}) ⟶ Δ[2] := SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 2))
  have hv : rightAnodyneExtensions v := rightAnodyneExtensions_stdSimplex_lastVertex 2
  let i : (⊥_ SSet.{u}) ⟶ K := initial.to K
  let : Mono i := inferInstanceAs (Mono (initial.to K))
  have h : rightAnodyneExtensions (K ◁ v) :=
    rightAnodyneExtensions_cartesianPushoutProduct hv
      (.ofIsInitialLeft (curriedTensor _) i v initialIsInitial)
  let j : K ⟶ K ⊗ Δ[0] := lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K)
  let : IsIso j := by
    refine ⟨fst K Δ[0], lift_fst _ _, ?_⟩
    apply CartesianMonoidalCategory.hom_ext
    · simp only [j, Category.assoc, lift_fst, Category.comp_id, Category.id_comp]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have he : SSet.ι₁ (X := K) ≫ K ◁ stdSimplex.δ (0 : Fin 3) = j ≫ K ◁ v := by
    rfl
  rw [he]
  change LeanFormalizations.Quasicategories.rightFibrations.llp (j ≫ K ◁ v)
  exact LeanFormalizations.Quasicategories.rightFibrations.llp.comp_mem _ _
    (MorphismProperty.of_isIso _ _) h

private theorem trivialKanFibrations_inputTriangle_terminal (σ : SSet.Edge.CompStruct e f g) :
    trivialKanFibrations (inputTriangleSecond (K := K) σ ≫ inputRestrictionTarget K f) := by
  suffices ∀ (d : K ⟶ C)
      (hd : (SSet.ι₁ ≫ K ◁ stdSimplex.δ (0 : Fin 3)) ≫ inputTriangle K σ = d),
      trivialKanFibrations (simplicialUndercategoryChange (r := d) (inputTriangle K σ)
        (SSet.ι₁ ≫ K ◁ stdSimplex.δ (0 : Fin 3)) (𝟙 C) (by rw [Category.comp_id, hd])) by
    simp only [inputTriangleSecond, inputTriangleRestrict, inputRestrictionTarget,
      simplicialUndercategoryChange_comp, Category.id_comp]
    apply this
    rw [Category.assoc, inputTriangle_face σ 0 f σ.d₀, inputCylinder_target]
  intro d hd
  subst d
  exact trivialKanFibrations_simplicialUndercategoryRestrict _
    ((isRightAnodyne_iff_rightAnodyneExtensions _).2 (rightAnodyne_inputTriangleTerminal K)) _

/-- The tensor apex maps respect the composition specified by an actual
triangle in the input category. -/
theorem mapInput_comp (s : SpaceTensor C x K) (t : SpaceTensor C y K) (a : SpaceTensor C z K)
    (σ : SSet.Edge.CompStruct e f g) :
    s.mapInput t e ≫ t.mapInput a f = s.mapInput a g := by
  let r := (exists_section_of_trivialKanFibrations
    (trivialKanFibrations_inputTriangle_terminal (K := K) σ)).choose
  let w := r.app (op ⦋0⦌) a.vertex
  let wf := (inputTriangleSecond (K := K) σ).app (op ⦋0⦌) w
  let wg := (inputTriangleLong (K := K) σ).app (op ⦋0⦌) w
  let we := (inputTriangleFirst (K := K) σ).app (op ⦋0⦌) w
  let b := (inputRestrictionSource K f).app (op ⦋0⦌) wf
  let v := (inputSection K e).app (op ⦋0⦌) b
  have hf : (inputRestrictionTarget K f).app (op ⦋0⦌) wf = a.vertex := by
    change (r ≫ (inputTriangleSecond (K := K) σ ≫ inputRestrictionTarget K f)).app
      (op ⦋0⦌) a.vertex = _
    rw [(exists_section_of_trivialKanFibrations
      (trivialKanFibrations_inputTriangle_terminal (K := K) σ)).choose_spec]
    rfl
  have hg : (inputRestrictionTarget K g).app (op ⦋0⦌) wg = a.vertex := by
    change ((inputTriangleLong (K := K) σ ≫ inputRestrictionTarget K g).app
      (op ⦋0⦌)) w = _
    rw [← inputTriangle_last σ]
    exact hf
  have he : (inputRestrictionTarget K e).app (op ⦋0⦌) we = b :=
    congrArg (fun p : simplicialUndercategory (inputTriangle K σ) ⟶
      simplicialUndercategory (SSet.const y : K ⟶ C) ↦ p.app (op ⦋0⦌) w)
      (inputTriangle_middle σ)
  have hv : (inputRestrictionTarget K e).app (op ⦋0⦌) v = b := by
    change (inputSection K e ≫ inputRestrictionTarget K e).app (op ⦋0⦌) b = _
    rw [inputSection_target]
    rfl
  have hsource : (inputRestrictionSource K e).app (op ⦋0⦌) we =
      (inputRestrictionSource K g).app (op ⦋0⦌) wg :=
    congrArg (fun p : simplicialUndercategory (inputTriangle K σ) ⟶
      simplicialUndercategory (SSet.const x : K ⟶ C) ↦ p.app (op ⦋0⦌) w)
      (inputTriangle_first_source σ)
  have hWe : (simplicialUndercategoryProjection (SSet.const x : K ⟶ C)).app (op ⦋0⦌)
      ((inputRestrictionSource K e).app (op ⦋0⦌) we) = a.apex := by
    rw [inputSource_vertex_projection, he]
    exact inputSource_vertex_apex a f hf
  rw [mapInput_eq_projectInitialConeMap s t e, mapInput_eq_of_extension t a f wf hf,
    ← projectInitialConeMap_factor s t (inputTransport K e) (inputTransport_projection e),
    mapInput_eq_of_extension s a g wg hg]
  calc
    _ = s.projectInitialConeMap ((inputRestrictionSource K e).app (op ⦋0⦌) we) hWe :=
      s.inputExtension_projectInitialConeMap e _ hWe (hv.trans he.symm)
    _ = _ := s.projectInitialConeMap_congr hsource hWe _


end Triangle

omit [C.Quasicategory] in
private theorem inputCylinder_id (x : C _⦋0⦌) :
    inputCylinder K (SSet.Edge.id x) = SSet.const x := by
  rw [inputCylinder, SSet.Edge.id_edge, ← stdSimplex.σ_comp_yonedaEquiv_symm,
    SSet.yonedaEquiv_symm_zero, SSet.comp_const, SSet.comp_const]

private abbrev degenerateInputCone (x : C _⦋0⦌) :
    simplicialUndercategory (SSet.const x : K ⟶ C) ⟶
      simplicialUndercategory (inputCylinder K (SSet.Edge.id x)) :=
  simplicialUndercategoryChange (SSet.const x : K ⟶ C) (fst K Δ[1]) (𝟙 C)
    (by rw [Category.comp_id, SSet.comp_const, inputCylinder_id])

omit [C.Quasicategory] in
private theorem degenerateInputCone_source (x : C _⦋0⦌) :
    degenerateInputCone (K := K) x ≫ inputRestrictionSource K (SSet.Edge.id x) = 𝟙 _ := by
  simp only [degenerateInputCone, inputRestrictionSource, simplicialUndercategoryChange_comp,
    Category.id_comp, SSet.ι₀_fst]
  exact constantConeRestrict_id x

omit [C.Quasicategory] in
private theorem degenerateInputCone_target (x : C _⦋0⦌) :
    degenerateInputCone (K := K) x ≫ inputRestrictionTarget K (SSet.Edge.id x) = 𝟙 _ := by
  simp only [degenerateInputCone, inputRestrictionTarget, simplicialUndercategoryChange_comp,
    Category.id_comp, SSet.ι₁_fst]
  exact constantConeRestrict_id x

/-- The map obtained from the degenerate input cylinder is the identity. -/
@[simp]
theorem mapInput_id (t : SpaceTensor C x K) : t.mapInput t (SSet.Edge.id x) = 𝟙 _ := by
  let w := (degenerateInputCone (K := K) x).app (op ⦋0⦌) t.vertex
  have ht : (inputRestrictionTarget K (SSet.Edge.id x)).app (op ⦋0⦌) w = t.vertex := by
    change (degenerateInputCone (K := K) x ≫ inputRestrictionTarget K _).app (op ⦋0⦌) t.vertex = _
    rw [degenerateInputCone_target]
    rfl
  have hs : (inputRestrictionSource K (SSet.Edge.id x)).app (op ⦋0⦌) w = t.vertex := by
    change (degenerateInputCone (K := K) x ≫ inputRestrictionSource K _).app (op ⦋0⦌) t.vertex = _
    rw [degenerateInputCone_source]
    rfl
  rw [mapInput_eq_of_extension t t (SSet.Edge.id x) w ht]
  refine (t.projectInitialConeMap_congr hs _ t.vertex_projection).trans ?_
  unfold projectInitialConeMap
  rw [show t.homotopyInitial.to (SSet.HomotopyCategory.mk t.vertex) = 𝟙 _ from
      t.homotopyInitial.hom_ext _ _, CategoryTheory.Functor.map_id, Category.id_comp,
    eqToHom_trans, eqToHom_refl]

private theorem mapInput_comp_truncated (t : ∀ x : C _⦋0⦌, SpaceTensor C x K)
    {a b c : C _⦋0⦌} {f : ((SSet.truncation 2).obj C).Edge a b}
    {g : ((SSet.truncation 2).obj C).Edge b c} {h : ((SSet.truncation 2).obj C).Edge a c}
    (σ : SSet.Truncated.Edge.CompStruct f g h) :
    (t a).mapInput (t b) (SSet.Edge.ofTruncated f) ≫
      (t b).mapInput (t c) (SSet.Edge.ofTruncated g) =
        (t a).mapInput (t c) (SSet.Edge.ofTruncated h) :=
  mapInput_comp (t a) (t b) (t c)
    (show SSet.Edge.CompStruct (SSet.Edge.ofTruncated f) (SSet.Edge.ofTruncated g)
      (SSet.Edge.ofTruncated h) from σ)

/-- Chosen constant colimits give a functor on the homotopy category of
the input, using the original cylinder-induced maps. -/
@[expose] def inputFunctor (t : ∀ x : C _⦋0⦌, SpaceTensor C x K) :
    C.HomotopyCategory ⥤ C.HomotopyCategory :=
  SSet.Truncated.HomotopyCategory.lift (V := (SSet.truncation 2).obj C)
    (fun x ↦ SSet.HomotopyCategory.mk (t x).apex)
    (fun {x y} e ↦ (t x).mapInput (t y) (SSet.Edge.ofTruncated e))
    (fun x ↦ (t x).mapInput_id)
    (fun {_ _ _} {_ _ _} σ ↦ by exact mapInput_comp_truncated t σ)

@[simp]
theorem inputFunctor_obj_mk (t : ∀ x : C _⦋0⦌, SpaceTensor C x K) (x : C _⦋0⦌) :
    (inputFunctor t).obj (SSet.HomotopyCategory.mk x) = SSet.HomotopyCategory.mk (t x).apex := rfl

@[simp]
theorem inputFunctor_map_homMk (t : ∀ x : C _⦋0⦌, SpaceTensor C x K)
    (e : C.Edge x y) :
    (inputFunctor t).map (SSet.HomotopyCategory.homMk e) = (t x).mapInput (t y) e :=
  SSet.Truncated.HomotopyCategory.lift_map_homMk (V := (SSet.truncation 2).obj C)
    (fun x ↦ SSet.HomotopyCategory.mk (t x).apex)
    (fun {x y} e ↦ (t x).mapInput (t y) (SSet.Edge.ofTruncated e))
    (fun x ↦ (t x).mapInput_id)
    (fun {_ _ _} {_ _ _} σ ↦ mapInput_comp_truncated t σ)
    e.toTruncated

/-- Shape change is a natural transformation between the actual tensor
functors on the input homotopy category. -/
@[expose] def inputShapeComparison (s : ∀ x : C _⦋0⦌, SpaceTensor C x A)
    (t : ∀ x : C _⦋0⦌, SpaceTensor C x K) (k : A ⟶ K) :
    inputFunctor s ⟶ inputFunctor t :=
  SSet.Truncated.HomotopyCategory.mkNatTrans (V := (SSet.truncation 2).obj C)
    (fun x ↦ (s x).map (t x) k)
    (fun {x y} e ↦ by
      change (inputFunctor s).map (SSet.HomotopyCategory.homMk (SSet.Edge.ofTruncated e)) ≫
          (s y).map (t y) k =
        (s x).map (t x) k ≫
          (inputFunctor t).map (SSet.HomotopyCategory.homMk (SSet.Edge.ofTruncated e))
      rw [inputFunctor_map_homMk, inputFunctor_map_homMk]
      exact (map_input_naturality (s x) (t x) (s y) (t y) k (SSet.Edge.ofTruncated e)).symm)

@[simp]
theorem inputShapeComparison_app_mk (s : ∀ x : C _⦋0⦌, SpaceTensor C x A)
    (t : ∀ x : C _⦋0⦌, SpaceTensor C x K) (k : A ⟶ K) (x : C _⦋0⦌) :
    (inputShapeComparison s t k).app (SSet.HomotopyCategory.mk x) = (s x).map (t x) k := rfl

end InputNaturality

end

end HigherToposTheory.SpaceTensor
