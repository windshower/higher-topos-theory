module

public import HigherToposTheory.Chapter5.FiniteKanHomotopyClasses
public import LeanFormalizations.Quasicategories.SectionSpaceRestriction

import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.IsConnected
import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import HigherToposTheory.Chapter1.RealizedKanComparison
import all HigherToposTheory.Chapter1.CubicalBoundaryLifting
import HigherToposTheory.Chapter1.KanFibrationComponentLifting
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import LeanFormalizations.Quasicategories.KanQuillenCriterion
import LeanFormalizations.Quasicategories.SimplicialCardinalPresentability
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.FilteredColimitKanHomotopyEquivalences
import LeanFormalizations.Quasicategories.RightAnodyneCylinderEndpoint
import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import LeanFormalizations.Quasicategories.FilteredColimitFiniteCotensor
import LeanFormalizations.Quasicategories.KanPullbackCospans

/-! # Small filtered subdiagrams of Kan complexes

HTT Lemma 5.4.3.1 (April 2017, pp. 428–429). Finite restriction fibers
commute with filtered colimits and have a small set of components when the
stages admit small Kan models. At each step, lift representatives of all
boundary-square classes at a common later stage. The initial subset and the
resulting countable chain give the required subposet.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u v w q

namespace HigherToposTheory

noncomputable section

private theorem preservesFiniteLimits_colim_sSet (J : Type v) [Category.{w} J]
    [IsFiltered J] [Small.{u} J] [HasColimitsOfShape J (Type u)] :
    PreservesFiniteLimits (colim : (J ⥤ SSet.{u}) ⥤ _) := by
  apply preservesFiniteLimits_of_evaluation
  intro n
  let E := (evaluation SimplexCategoryᵒᵖ (Type u)).obj n
  change PreservesFiniteLimits (colim ⋙ E)
  let : PreservesFiniteLimits ((Functor.whiskeringRight J SSet.{u} (Type u)).obj E) :=
    ⟨fun I _ _ ↦ inferInstance⟩
  exact preservesFiniteLimits_of_natIso (preservesColimitNatIso (J := J) E).symm

section FilteredPullback

variable {J : Type v} [Category.{w} J]
variable {P Q R : J ⥤ SSet.{u}} (f : P ⟶ R) (g : Q ⟶ R)
variable (a : Cocone P) (b : Cocone Q) (c : Cocone R)
variable (p : a.pt ⟶ c.pt) (q : b.pt ⟶ c.pt)
variable (hp : ∀ j, f.app j ≫ c.ι.app j = a.ι.app j ≫ p)
variable (hq : ∀ j, g.app j ≫ c.ι.app j = b.ι.app j ≫ q)

private def simplicialPullbackCocone :
    Cocone (pullback f g) where
  pt := pullback p q
  ι :=
    { app j := pullback.lift ((pullback.fst f g).app j ≫ a.ι.app j)
        ((pullback.snd f g).app j ≫ b.ι.app j) (by
          rw [Category.assoc, ← hp, Category.assoc, ← hq,
            ← Category.assoc, ← Category.assoc]
          exact congrArg (fun t : pullback f g ⟶ R ↦ t.app j ≫ c.ι.app j)
            (pullback.condition (f := f) (g := g)))
      naturality i j h := by
        apply pullback.hom_ext
        · simp only [Functor.const_obj_obj, Category.assoc, pullback.lift_fst,
            NatTrans.naturality_assoc, Cocone.w, Functor.const_obj_map, Category.comp_id]
        · simp only [Functor.const_obj_obj, Category.assoc, pullback.lift_snd,
            NatTrans.naturality_assoc, Cocone.w, Functor.const_obj_map, Category.comp_id] }

private def isColimit_simplicialPullbackCocone [IsFiltered J] [Small.{u} J]
    [HasColimitsOfShape J (Type u)] (ha : IsColimit a) (hb : IsColimit b)
    (hc : IsColimit c) : IsColimit (simplicialPullbackCocone f g a b c p q hp hq) := by
  let eP := (colimit.isColimit P).coconePointUniqueUpToIso ha
  let eQ := (colimit.isColimit Q).coconePointUniqueUpToIso hb
  let eR := (colimit.isColimit R).coconePointUniqueUpToIso hc
  have hP (j : J) : colimit.ι P j ≫ eP.hom = a.ι.app j :=
    IsColimit.comp_coconePointUniqueUpToIso_hom _ _ _
  have hQ (j : J) : colimit.ι Q j ≫ eQ.hom = b.ι.app j :=
    IsColimit.comp_coconePointUniqueUpToIso_hom _ _ _
  have hR (j : J) : colimit.ι R j ≫ eR.hom = c.ι.app j :=
    IsColimit.comp_coconePointUniqueUpToIso_hom _ _ _
  have wp : colim.map f ≫ eR.hom = eP.hom ≫ p := by
    apply colimit.hom_ext
    intro j
    rw [colimit.ι_map_assoc, hR, ← Category.assoc, hP, hp]
  have wq : colim.map g ≫ eR.hom = eQ.hom ≫ q := by
    apply colimit.hom_ext
    intro j
    rw [colimit.ι_map_assoc, hR, ← Category.assoc, hQ, hq]
  let : PreservesFiniteLimits (colim : (J ⥤ SSet.{u}) ⥤ SSet.{u}) :=
    preservesFiniteLimits_colim_sSet J
  let e := asIso (pullbackComparison colim f g ≫
    pullback.map (colim.map f) (colim.map g) p q eP.hom eQ.hom eR.hom wp wq)
  apply IsColimit.ofIsoColimit (colimit.isColimit _)
  refine Cocone.ext e ?_
  intro j
  apply pullback.hom_ext
  · simp only [simplicialPullbackCocone, Category.assoc, pullback.lift_fst]
    change colimit.ι (pullback f g) j ≫ pullbackComparison colim f g ≫
      pullback.map _ _ p q eP.hom eQ.hom eR.hom wp wq ≫ pullback.fst p q = _
    simp only [pullback.map, pullback.lift_fst, pullbackComparison_comp_fst_assoc, colimit.ι_map_assoc, hP]
  · simp only [simplicialPullbackCocone, Category.assoc, pullback.lift_snd]
    change colimit.ι (pullback f g) j ≫ pullbackComparison colim f g ≫
      pullback.map _ _ p q eP.hom eQ.hom eR.hom wp wq ≫ pullback.snd p q = _
    simp only [pullback.map, pullback.lift_snd, pullbackComparison_comp_snd_assoc, colimit.ι_map_assoc, hQ]

end FilteredPullback

/-- The actual space of maps from `B` that restrict to the prescribed map on `A`. -/
abbrev simplicialRestrictionFiber {A B X : SSet.{u}} (i : A ⟶ B) (b : A ⟶ X) :
    SSet.{u} :=
  pullback ((pre i).app X) (functionSpaceDiagramPoint b)

private theorem diagramPoint_post {A X Y : SSet.{u}} (b : A ⟶ X) (k : X ⟶ Y) :
    functionSpaceDiagramPoint b ≫ (ihom A).map k = functionSpaceDiagramPoint (b ≫ k) := by
  apply SSet.yonedaEquiv.injective
  simpa only [SSet.yonedaEquiv_comp, functionSpaceDiagramPoint, Equiv.apply_symm_apply] using
    functionSpaceVertexEquiv_post b k

section RestrictionFiber

variable {J : Type v} [Category.{w} J] (F : J ⥤ SSet.{u})
variable {A B : SSet.{u}} (i : A ⟶ B) (j : J) (b : A ⟶ F.obj j)

private def underDiagramPoints :
    (Functor.const (Under j)).obj (Δ[0] : SSet.{u}) ⟶
      Under.forget j ⋙ F ⋙ ihom A where
  app k := functionSpaceDiagramPoint (b ≫ F.map k.hom)
  naturality X Y f := by
    change 𝟙 _ ≫ functionSpaceDiagramPoint (b ≫ F.map Y.hom) =
      functionSpaceDiagramPoint (b ≫ F.map X.hom) ≫ (ihom A).map (F.map f.right)
    rw [Category.id_comp, diagramPoint_post, Category.assoc, ← Functor.map_comp, Under.w]

/-- The diagram of restriction fibers over a fixed initial boundary, using the
actual maps from its stage to each later stage. -/
private abbrev simplicialRestrictionFiberDiagram : Under j ⥤ SSet.{u} :=
  pullback (Functor.whiskerLeft (Under.forget j ⋙ F) (pre i)) (underDiagramPoints F j b)

/-- The cocone on the pointed restriction fibers induced by a simplicial cocone. -/
private def simplicialRestrictionFiberCocone (c : Cocone F) :
    Cocone (simplicialRestrictionFiberDiagram F i j b) :=
  let c' := c.whisker (Under.forget j)
  simplicialPullbackCocone (Functor.whiskerLeft (Under.forget j ⋙ F) (pre i))
    (underDiagramPoints F j b) ((ihom B).mapCocone c')
    (constCocone (Under j) (Δ[0] : SSet.{u})) ((ihom A).mapCocone c')
    ((pre i).app c.pt) (functionSpaceDiagramPoint (b ≫ c.ι.app j))
    (fun k ↦ ((pre i).naturality (c.ι.app k.right)).symm)
    (fun k ↦ by
      change functionSpaceDiagramPoint (b ≫ F.map k.hom) ≫ (ihom A).map (c.ι.app k.right) =
        𝟙 _ ≫ functionSpaceDiagramPoint (b ≫ c.ι.app j)
      rw [Category.id_comp, diagramPoint_post, Category.assoc, c.w]
      rfl)

/-- Restriction to a fixed boundary at one stage commutes with taking the
filtered colimit over the ordinary undercategory of that stage. -/
private def isColimit_simplicialRestrictionFiberCocone [A.Finite] [B.Finite]
    [IsFiltered J] [UnivLE.{max v w, u}] [UnivLE.{w, u}]
    {c : Cocone F} (hc : IsColimit c) :
    IsColimit (simplicialRestrictionFiberCocone F i j b c) := by
  let c' := c.whisker (Under.forget j)
  let hc' : IsColimit c' := (Functor.Final.isColimitWhiskerEquiv _ _).symm hc
  let : IsConnected (Under j) := isConnected_of_isInitial _ Under.mkIdInitial
  unfold simplicialRestrictionFiberCocone
  exact isColimit_simplicialPullbackCocone _ _ _ _ _ _ _ _ _
    (isColimitOfPreserves (ihom B) hc') (isColimitConstCocone _ _)
    (isColimitOfPreserves (ihom A) hc')

end RestrictionFiber

section FiberComponents

private def componentEquivOfHomotopyInverse {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : HasSimplicialHomotopyInverse f) : π₀ X ≃ π₀ Y :=
  Equiv.ofBijective (mapπ₀ f) ((isIso_iff_bijective (π₀Functor.map f)).mp
    (simplicialGeometricWeakEquivalences_invertedBy_components f
      (simplicialGeometricWeakEquivalences_of_homotopyInverse hf)))

private theorem fiberComponents_equiv_of_component_eq {X Y : SSet.{u}} (p : X ⟶ Y)
    [Fibration p] {x y : Y _⦋0⦌} (h : π₀.mk x = π₀.mk y) :
    Nonempty (π₀ (pullback p (SSet.yonedaEquiv.symm x)) ≃
      π₀ (pullback p (SSet.yonedaEquiv.symm y))) := by
  have hp : leftFibrations p := by
    have hp := (mem_fibrations p)
    rw [kanFibrations_eq_left_inf_right] at hp
    exact hp.1
  have he (a b : Y _⦋0⦌) (e : Y.Edge a b) :
      Nonempty (π₀ (pullback p (SSet.yonedaEquiv.symm a)) ≃
        π₀ (pullback p (SSet.yonedaEquiv.symm b))) := by
    let g : Δ[1] ⟶ Y := SSet.yonedaEquiv.symm e.edge
    obtain ⟨s, _, hs⟩ := (fibration_iff_edgeTransport_homotopyInverse p hp).mp inferInstance g
    have h₀ : stdSimplex.δ (1 : Fin 2) ≫ g = SSet.yonedaEquiv.symm a := by
      apply SSet.yonedaEquiv.injective
      change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ g) = _
      rw [← SSet.yonedaEquiv_naturality]
      simp only [g, Equiv.apply_symm_apply]
      exact e.src_eq
    have h₁ : stdSimplex.δ (0 : Fin 2) ≫ g = SSet.yonedaEquiv.symm b := by
      apply SSet.yonedaEquiv.injective
      change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ g) = _
      rw [← SSet.yonedaEquiv_naturality]
      simp only [g, Equiv.apply_symm_apply]
      exact e.tgt_eq
    let e₀ := π₀Functor.mapIso (pullback.congrHom (f₁ := p) rfl h₀)
    let e₁ := π₀Functor.mapIso (pullback.congrHom (f₁ := p) rfl h₁)
    exact ⟨e₀.toEquiv.symm.trans ((componentEquivOfHomotopyInverse hs).trans e₁.toEquiv)⟩
  have hxy := (π₀.mk_eq_mk_iff x y).mp h
  clear h
  induction hxy with
  | rel x y hxy =>
    obtain ⟨e⟩ := hxy
    exact he x y e
  | refl x => exact ⟨Equiv.refl _⟩
  | symm x y _ hh => exact ⟨hh.some.symm⟩
  | trans x y z _ _ hxy hyz => exact ⟨hxy.some.trans hyz.some⟩

private theorem hasCardinalLT_restrictionFiberComponents_of_model
    {A B M X : SSet.{u}} [B.Finite] [M.KanComplex] [X.KanComplex]
    (i : A ⟶ B) [Mono i] (b : A ⟶ X) (a : M ⟶ X)
    (ha : HasSimplicialHomotopyInverse a)
    {κ : Cardinal.{q}} [Fact κ.IsRegular] (hκ : Cardinal.aleph0 < κ)
    (hM : IsKappaSmall M κ) :
    HasCardinalLT (π₀ (simplicialRestrictionFiber i b)) κ := by
  have ha' := ha
  obtain ⟨r, _, ⟨H⟩⟩ := ha'
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let b₀ : A ⟶ M := b ≫ r
  have hEq (K : SSet.{u}) : HasSimplicialHomotopyInverse ((ihom K).map a) :=
    (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).mp
      (((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan a).mpr ha).ihom_map K)
  have hId : HasSimplicialHomotopyInverse (𝟙 (Δ[0] : SSet.{u})) :=
    (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse
      (X := ⟨Δ[0], kanComplex_standardPoint⟩) (Y := ⟨Δ[0], kanComplex_standardPoint⟩) _).1
      (by rw [KanHomotopyCategory.classOf_id]; infer_instance)
  have hClass : π₀.mk (functionSpaceVertexEquiv A X (b₀ ≫ a)) =
      π₀.mk (functionSpaceVertexEquiv A X b) := by
    change simplicialMapClass (b₀ ≫ a) = simplicialMapClass b
    apply (simplicialMapClass_eq_iff_homotopy _ _).2
    simpa only [b₀, Category.assoc, Category.comp_id] using
      KanHomotopyCategory.homotopy_precomp b H
  obtain ⟨e⟩ := fiberComponents_equiv_of_component_eq ((pre i).app X) hClass
  have hMap := hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans
    (p := (pre i).app M) (p' := (pre i).app X)
    (t := functionSpaceDiagramPoint b₀) (t' := functionSpaceDiagramPoint (b₀ ≫ a))
    (𝟙 (Δ[0] : SSet.{u})) ((ihom B).map a) ((ihom A).map a)
    (by rw [Category.id_comp, diagramPoint_post])
    ((pre i).naturality a) hId (hEq B) (hEq A)
  let t := functionSpaceDiagramPoint b₀
  let p := (pre i).app M
  have hm : Mono t := by
    apply (NatTrans.mono_iff_mono_app t).mpr
    intro n
    refine (mono_iff_injective _).2 fun x y _ ↦ ?_
    apply (SSet.yonedaEquiv (n := n.unop) (X := (Δ[0] : SSet.{u}))).symm.injective
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hInj : Function.Injective ((pullback.fst p t).app (op ⦋0⦌)) :=
    (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 inferInstance _)
  have hSmall : HasCardinalLT (π₀ (simplicialRestrictionFiber i b₀)) κ :=
    (((hasCardinalLT_iff_of_equiv (functionSpaceVertexEquiv B M) κ).mp
      (hasCardinalLT_finiteSimplicialHom (K := B) hκ hM)).of_injective _ hInj).of_surjective
      π₀.mk π₀.mk_surjective
  exact (hasCardinalLT_iff_of_equiv ((componentEquivOfHomotopyInverse hMap).trans e) κ).mp hSmall

end FiberComponents

private theorem hasCardinalLT_restrictionFiberComponents_of_colimit
    {J : Type v} [Category.{w} J] [UnivLE.{max v w, u}] [UnivLE.{w, u}]
    {κ τ : Cardinal.{q}} [Fact κ.IsRegular] [Fact τ.IsRegular] [IsCardinalFiltered J τ]
    (hκ : Cardinal.aleph0 < κ) (hκτ : κ < τ)
    {F : J ⥤ SSet.{u}} {c : Cocone F} (hc : IsColimit c)
    (hKan : ∀ k, (F.obj k).KanComplex)
    (hModel : ∀ k, ∃ M : SSet.{u}, M.KanComplex ∧ IsKappaSmall M κ ∧
      ∃ a : M ⟶ F.obj k, HasSimplicialHomotopyInverse a)
    {A B : SSet.{u}} [A.Finite] [B.Finite] (i : A ⟶ B) [Mono i]
    (j : J) (b : A ⟶ F.obj j) :
    HasCardinalLT (π₀ (simplicialRestrictionFiber i (b ≫ c.ι.app j))) κ := by
  let : IsFiltered J := isFiltered_of_isCardinalFiltered J τ
  let c' := simplicialRestrictionFiberCocone F i j b c
  have hc' := isColimit_simplicialRestrictionFiberCocone F i j b hc
  refine hasCardinalLT_isCardinalFiltered_colimit hκτ (isColimit_simplicialComponents hc') ?_
  intro k
  let : (F.obj k.right).KanComplex := hKan k.right
  obtain ⟨M, hMkan, hM, a, ha⟩ := hModel k.right
  let : M.KanComplex := hMkan
  let E := (evaluation (Under j) SSet.{u}).obj k
  let e := π₀Functor.mapIso (asIso (pullbackComparison E
    (Functor.whiskerLeft (Under.forget j ⋙ F) (pre i)) (underDiagramPoints F j b)))
  exact (hasCardinalLT_iff_of_equiv e.toEquiv κ).mpr
    (hasCardinalLT_restrictionFiberComponents_of_model i (b ≫ F.map k.hom) a ha hκ hM)

private theorem hasCardinalLT_components_of_fibration {X Y : SSet.{u}} (p : X ⟶ Y)
    [Fibration p] {κ : Cardinal.{q}} [Fact κ.IsRegular] (hY : HasCardinalLT (π₀ Y) κ)
    (hFiber : ∀ z : Y _⦋0⦌, HasCardinalLT (π₀ (pullback p (SSet.yonedaEquiv.symm z))) κ) :
    HasCardinalLT (π₀ X) κ := by
  classical
  choose v hv using (π₀.mk_surjective (X := Y))
  let W (a : π₀ Y) := pullback p (SSet.yonedaEquiv.symm (v a))
  refine (hasCardinalLT_sigma (fun a ↦ π₀ (W a)) κ hY
    (fun a ↦ hFiber (v a))).of_surjective (fun a ↦ mapπ₀ (pullback.fst _ _) a.2) ?_
  intro x
  obtain ⟨z, hz, hz'⟩ := liftVertexInComponent p x (hv (mapπ₀ p x)).symm
  let k : (Δ[0] : SSet.{u}) ⟶ W (mapπ₀ p x) :=
    pullback.lift (SSet.yonedaEquiv.symm z) (𝟙 _) (by
      apply SSet.yonedaEquiv.injective
      rw [Category.id_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, hz])
  refine ⟨⟨mapπ₀ p x, π₀.mk (SSet.yonedaEquiv k)⟩, ?_⟩
  change mapπ₀ (pullback.fst p (SSet.yonedaEquiv.symm (v (mapπ₀ p x))))
    (π₀.mk (SSet.yonedaEquiv k)) = x
  rw [mapπ₀_mk, ← SSet.yonedaEquiv_comp]
  change π₀.mk (SSet.yonedaEquiv (pullback.lift _ _ _ ≫ pullback.fst _ _)) = x
  rw [pullback.lift_fst, Equiv.apply_symm_apply, hz']

private theorem hasCardinalLT_kanSquareComponents
    {J : Type v} [Category.{w} J] [UnivLE.{max v w, u}] [UnivLE.{w, u}]
    {κ τ : Cardinal.{q}} [Fact κ.IsRegular] [Fact τ.IsRegular] [IsCardinalFiltered J τ]
    (hκ : Cardinal.aleph0 < κ) (hκτ : κ < τ)
    {F : J ⥤ SSet.{u}} {c : Cocone F} (hc : IsColimit c)
    (hKan : ∀ k, (F.obj k).KanComplex) [c.pt.KanComplex]
    (hModel : ∀ k, ∃ M : SSet.{u}, M.KanComplex ∧ IsKappaSmall M κ ∧
      ∃ a : M ⟶ F.obj k, HasSimplicialHomotopyInverse a)
    {A B : SSet.{u}} [A.Finite] [B.Finite] (i : A ⟶ B) [Mono i] (j : J) :
    HasCardinalLT (π₀ (liftingMatch i (c.ι.app j)).pt) κ := by
  let p := c.ι.app j
  let D := liftingMatch i p
  let : (F.obj j).KanComplex := hKan j
  let : Fibration ((pre i).app c.pt) := inferInstance
  let : Fibration D.fst := kanFibration_pullback_fst ((ihom A).map p) ((pre i).app c.pt)
  obtain ⟨M, hMkan, hM, a, ha⟩ := hModel j
  let : M.KanComplex := hMkan
  apply hasCardinalLT_components_of_fibration D.fst
    (hasCardinalLT_finiteSimplicialMapClasses_of_model (K := A) hκ hM a ha)
  intro z
  let b := (functionSpaceVertexEquiv A (F.obj j)).symm z
  let e := pullbackRightPullbackFstIso ((ihom A).map p) ((pre i).app c.pt) (SSet.yonedaEquiv.symm z)
  let e' := pullbackSymmetry
    (SSet.yonedaEquiv.symm z ≫ (ihom A).map p) ((pre i).app c.pt)
  have h : SSet.yonedaEquiv.symm z ≫ (ihom A).map p = functionSpaceDiagramPoint (b ≫ p) := by
    have hv : functionSpaceDiagramPoint b = SSet.yonedaEquiv.symm z :=
      congrArg SSet.yonedaEquiv.symm ((functionSpaceVertexEquiv A (F.obj j)).apply_symm_apply z)
    exact (congrArg (· ≫ (ihom A).map p) hv.symm).trans (diagramPoint_post b p)
  let iso := pullbackSymmetry D.fst (SSet.yonedaEquiv.symm z) ≪≫ e ≪≫ e' ≪≫
    pullback.congrHom (f₁ := (pre i).app c.pt) rfl h
  exact (hasCardinalLT_iff_of_equiv (π₀Functor.mapIso iso).toEquiv κ).mpr
    (hasCardinalLT_restrictionFiberComponents_of_colimit hκ hκτ hc hKan hModel i j b)

private theorem exists_matchingPoint_of_vertex {A B X Y : SSet.{u}} (i : A ⟶ B) (p : X ⟶ Y)
    (v : (liftingMatch i p).pt _⦋0⦌) :
    ∃ (f : A ⟶ X) (g : B ⟶ Y) (sq : CommSq f i p g), SSet.yonedaEquiv (matchingPoint sq) = v := by
  let D := liftingMatch i p
  let x := SSet.yonedaEquiv.symm v
  obtain ⟨f, hf⟩ := (functionPointEquiv A X).surjective (x ≫ D.fst)
  obtain ⟨g, hg⟩ := (functionPointEquiv B Y).surjective (x ≫ D.snd)
  have sq : CommSq f i p g := ⟨(functionPointEquiv A Y).injective (by
    rw [← functionPoint_post, ← functionPoint_pre, hf, hg]
    exact (Category.assoc _ _ _).trans
      ((congrArg (x ≫ ·) D.isPullback.w).trans (Category.assoc _ _ _).symm))⟩
  refine ⟨f, g, sq, ?_⟩
  have e : matchingPoint sq = x := by
    apply D.isPullback.hom_ext
    · exact (matchingPoint_fst sq).trans hf
    · exact (matchingPoint_snd sq).trans hg
  rw [e, Equiv.apply_symm_apply]

section FactorSquares

variable {J : Type v} [Category.{w} J] [UnivLE.{v, u}] [UnivLE.{w, u}]
variable [IsFiltered J]
variable {F : J ⥤ SSet.{u}} {c : Cocone F}

private theorem exists_factor_boundary_square (hc : IsColimit c)
    {A B : SSet.{u}} [A.Finite] [B.Finite] {i : A ⟶ B} {j : J}
    {f : A ⟶ F.obj j} {g : B ⟶ c.pt} (s : CommSq f i (c.ι.app j) g) :
    ∃ (k : J) (e : j ⟶ k) (g' : B ⟶ F.obj k),
      g' ≫ c.ι.app k = g ∧ i ≫ g' = f ≫ F.map e := by
  let P (K : SSet.{u}) := coyoneda.obj (op K)
  have hColim (K : SSet.{u}) [K.Finite] : IsColimit ((P K).mapCocone c) := by
    let : PreservesFilteredColimitsOfSize.{w, v} (P K) :=
      preservesFilteredColimitsOfSize_of_univLE.{u, u, w, v} _
    exact isColimitOfPreserves (P K) hc
  obtain ⟨k, g', hg⟩ := Types.jointly_surjective_of_isColimit (hColim B) g
  change g' ≫ c.ι.app k = g at hg
  have he : ((P A).mapCocone c).ι.app j f =
      ((P A).mapCocone c).ι.app k (i ≫ g') := by
    change f ≫ c.ι.app j = (i ≫ g') ≫ c.ι.app k
    rw [Category.assoc]
    exact s.w.trans (congrArg (i ≫ ·) hg.symm)
  obtain ⟨l, e, m, h⟩ := (Types.FilteredColimit.isColimit_eq_iff _ (hColim A)).mp he
  refine ⟨l, e, g' ≫ F.map m, ?_, ?_⟩
  · rw [Category.assoc, c.w, hg]
  · rw [← Category.assoc]
    exact h.symm

end FactorSquares

section SquareComparison

variable {A B X Y Z : SSet.{u}} (i : A ⟶ B) {p : X ⟶ Y} {q : Z ⟶ Y}
  (d : X ⟶ Z) (w : d ≫ q = p)

private def squareChangeSource : (liftingMatch i p).pt ⟶ (liftingMatch i q).pt :=
  pullback.map ((ihom A).map p) ((pre i).app Y)
    ((ihom A).map q) ((pre i).app Y)
    ((ihom A).map d) (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, ← Functor.map_comp, w]) (by simp)

private theorem squareChangeSource_fst :
    squareChangeSource i d w ≫ (liftingMatch i q).fst =
      (liftingMatch i p).fst ≫ (ihom A).map d :=
  pullback.lift_fst _ _ _

private theorem squareChangeSource_snd :
    squareChangeSource i d w ≫ (liftingMatch i q).snd = (liftingMatch i p).snd :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

set_option backward.isDefEq.respectTransparency false in
private theorem squareChangeSource_comm :
    (liftingMatch i p).π ≫ squareChangeSource i d w =
      (ihom B).map d ≫ (liftingMatch i q).π := by
  let D := liftingMatch i p
  let E := liftingMatch i q
  have hfst :
      squareChangeSource i d w ≫ E.fst = D.fst ≫ (ihom A).map d :=
    squareChangeSource_fst i d w
  have hsnd : squareChangeSource i d w ≫ E.snd = D.snd := squareChangeSource_snd i d w
  refine E.isPullback.hom_ext ?_ ?_
  · change (D.π ≫ squareChangeSource i d w) ≫ E.fst = ((ihom B).map d ≫ E.π) ≫ E.fst
    rw [Category.assoc D.π, hfst, ← Category.assoc D.π, D.π_fst,
      Category.assoc ((ihom B).map d), E.π_fst]
    exact ((pre i).naturality d).symm
  · change (D.π ≫ squareChangeSource i d w) ≫ E.snd = ((ihom B).map d ≫ E.π) ≫ E.snd
    rw [Category.assoc D.π, hsnd, D.π_snd, Category.assoc ((ihom B).map d), E.π_snd]
    change (ihom B).map p = (ihom B).map d ≫ (ihom B).map q
    exact (congrArg ((ihom B).map) w.symm).trans ((ihom B).map_comp d q)

set_option backward.isDefEq.respectTransparency false in
private theorem squareChangeSource_point {f : A ⟶ X} {g : B ⟶ Y}
    (sq : CommSq f i p g) (sq' : CommSq (f ≫ d) i q g) :
    matchingPoint sq ≫ squareChangeSource i d w = matchingPoint sq' := by
  let D := liftingMatch i p
  let E := liftingMatch i q
  have hfst :
      squareChangeSource i d w ≫ E.fst = D.fst ≫ (ihom A).map d :=
    squareChangeSource_fst i d w
  have hsnd : squareChangeSource i d w ≫ E.snd = D.snd := squareChangeSource_snd i d w
  refine E.isPullback.hom_ext ?_ ?_
  · change (matchingPoint sq ≫ squareChangeSource i d w) ≫ E.fst = matchingPoint sq' ≫ E.fst
    rw [Category.assoc (matchingPoint sq), hfst, ← Category.assoc (matchingPoint sq),
      matchingPoint_fst sq, matchingPoint_fst sq', functionPoint_post]
  · change (matchingPoint sq ≫ squareChangeSource i d w) ≫ E.snd = matchingPoint sq' ≫ E.snd
    rw [Category.assoc (matchingPoint sq), hsnd, matchingPoint_snd sq, matchingPoint_snd sq']

private theorem bijective_squareChangeSource [Mono i]
    [X.KanComplex] [Y.KanComplex] [Z.KanComplex] (hd : HasSimplicialHomotopyInverse d) :
    Function.Bijective (mapπ₀ (squareChangeSource i d w)) := by
  let id₀ : (ihom B).obj Y ⟶ (ihom B).obj Y := 𝟙 _
  let id₁ : (ihom A).obj Y ⟶ (ihom A).obj Y := 𝟙 _
  let : Fibration ((pre i).app Y) := inferInstance
  have hid (U : SSet.{u}) : HasSimplicialHomotopyInverse (𝟙 U) :=
    hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
      (MorphismProperty.rlp_of_isIso _ (𝟙 U))
  have h : HasSimplicialHomotopyInverse ((ihom A).map d) :=
    (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).mp
      (((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan d).mpr hd).ihom_map A)
  -- The cospan comparison uses the restriction leg as its fibration.
  let e₀ := pullbackSymmetry ((ihom A).map p) ((pre i).app Y)
  let e₁ := pullbackSymmetry ((pre i).app Y) ((ihom A).map q)
  let k := pullback.map ((pre i).app Y) ((ihom A).map p)
    ((pre i).app Y) ((ihom A).map q) id₀ ((ihom A).map d) id₁
    (by simp [id₀, id₁]) (by simp [id₁, ← Functor.map_comp, w])
  have hk : HasSimplicialHomotopyInverse k :=
    hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans
      ((ihom A).map d) id₀ id₁
      (by simp [id₁, ← Functor.map_comp, w]) (by simp [id₀, id₁]) h (hid _) (hid _)
  have he : e₀.hom ≫ k ≫ e₁.hom = squareChangeSource i d w := by
    apply pullback.hom_ext <;> simp [e₀, e₁, k, id₀, id₁, squareChangeSource, pullbackSymmetry]
  have hmap : mapπ₀ (squareChangeSource i d w) =
      mapπ₀ e₁.hom ∘ mapπ₀ k ∘ mapπ₀ e₀.hom := by
    rw [← he]
    funext x
    exact (mapπ₀_comp_apply e₀.hom (k ≫ e₁.hom) x).trans
      (mapπ₀_comp_apply k e₁.hom _)
  rw [hmap]
  exact (π₀Functor.mapIso e₁).toEquiv.bijective.comp
    ((componentEquivOfHomotopyInverse hk).bijective.comp (π₀Functor.mapIso e₀).toEquiv.bijective)

end SquareComparison

/-- The relative simplex lifting test up to components detects a homotopy
equivalence between Kan complexes. -/
private theorem hasHomotopyInverse_of_boundarySquareSurjective
    {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] (p : X ⟶ Y)
    (h : ∀ n : ℕ, Function.Surjective (mapπ₀ (liftingMatch (boundary n).ι p).π)) :
    HasSimplicialHomotopyInverse p := by
  let d := MorphismProperty.factorizationData modelCategoryQuillen.J.rlp.llp
    modelCategoryQuillen.J.rlp p
  let : Fibration d.p := (modelCategoryQuillen.fibration_iff d.p).mpr d.hp
  let : d.Z.KanComplex := isFibrant_of_fibration (p := d.p)
  have hi : anodyneExtensions d.i := by
    rw [anodyneExtensions, modelCategoryQuillen.fibrations_eq]
    exact d.hi
  have hI := isIso_toKanHomotopyCategory_map_of_anodyneExtensions hi
  have hd := (isIso_toKanHomotopyCategory_map_iff_of_kan d.i).mp hI
  have hBd (n : ℕ) : HasLiftingProperty (boundary n).ι d.p := by
    constructor
    intro f g sq
    let i := (boundary n).ι
    let D := liftingMatch i p
    let E := liftingMatch i d.p
    let m := squareChangeSource i d.i d.fac
    let : Fibration E.π := SSet.fibration_pullbackObjObjπ E
    obtain ⟨z, hz⟩ := (bijective_squareChangeSource i d.i d.fac hd).surjective
      (π₀.mk (SSet.yonedaEquiv (matchingPoint sq)))
    obtain ⟨x, hx⟩ := h n z
    apply (matchingPoint_hasLift_iff sq).mpr
    refine exists_vertex_of_mapπ₀_eq E.π (mapπ₀ ((ihom Δ[n]).map d.i) x) ?_
    calc
      mapπ₀ E.π (mapπ₀ ((ihom Δ[n]).map d.i) x) =
          mapπ₀ (((ihom Δ[n]).map d.i) ≫ E.π) x := (mapπ₀_comp_apply _ _ _).symm
      _ = mapπ₀ (D.π ≫ m) x := congrArg (fun g' ↦ mapπ₀ g' x)
        (squareChangeSource_comm i d.i d.fac).symm
      _ = mapπ₀ m (mapπ₀ D.π x) := mapπ₀_comp_apply _ _ _
      _ = π₀.mk (SSet.yonedaEquiv (matchingPoint sq)) := by rw [hx]; exact hz
  have hR : (MorphismProperty.monomorphisms SSet.{u}).rlp d.p := by
    rw [SSet.rlp_monomorphisms]
    intro _ _ _ hi'
    obtain ⟨n⟩ := hi'
    exact hBd n
  let : IsIso (toKanHomotopyCategory.map d.i) := hI
  let : IsIso (toKanHomotopyCategory.map d.p) :=
    (rlp_monomorphisms_iff_isIso_toKanHomotopyCategory_map_of_fibration _).mp hR
  apply (isIso_toKanHomotopyCategory_map_iff_of_kan p).mp
  rw [← d.fac, Functor.map_comp]
  infer_instance

section StageSelection

variable {J : Type v} [Category.{w} J] [UnivLE.{max v w, u}] [UnivLE.{v, u}] [UnivLE.{w, u}]
variable {κ τ : Cardinal.{q}} [Fact κ.IsRegular] [Fact τ.IsRegular] [IsCardinalFiltered J τ]
variable (hκ : Cardinal.aleph0 < κ) (hκτ : κ < τ)
variable {F : J ⥤ SSet.{u}} {c : Cocone F} (hc : IsColimit c)
variable (hKan : ∀ k, (F.obj k).KanComplex) [c.pt.KanComplex]
variable (hModel : ∀ k, ∃ M : SSet.{u}, M.KanComplex ∧ IsKappaSmall M κ ∧
  ∃ a : M ⟶ F.obj k, HasSimplicialHomotopyInverse a)

private def liftsBoundaryClasses {j k : J} (e : j ⟶ k) : Prop :=
  ∀ (n : ℕ) (x : π₀ (liftingMatch (boundary n).ι (c.ι.app j)).pt),
    ∃ (f : (∂Δ[n] : SSet.{u}) ⟶ F.obj j) (g : (Δ[n] : SSet.{u}) ⟶ c.pt)
      (sq : CommSq f (boundary n).ι (c.ι.app j) g) (g' : Δ[n] ⟶ F.obj k),
        π₀.mk (SSet.yonedaEquiv (matchingPoint sq)) = x ∧
          (boundary n).ι ≫ g' = f ≫ F.map e ∧ g' ≫ c.ι.app k = g

include hκ hκτ hc hKan hModel in
private theorem exists_stage_liftingBoundaryClasses (j : J) :
    ∃ (k : J) (e : j ⟶ k), liftsBoundaryClasses (c := c) e := by
  let : IsFiltered J := isFiltered_of_isCardinalFiltered J τ
  classical
  let T (n : ℕ) := (liftingMatch (boundary n).ι (c.ι.app j)).pt
  let R := Σ n : ℕ, π₀ (T n)
  have hN : HasCardinalLT ℕ κ := by
    rw [HasCardinalLT, Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_id'.{0, q}]
    exact hκ
  have hR : HasCardinalLT R κ := hasCardinalLT_sigma _ κ hN
    (fun n ↦ hasCardinalLT_kanSquareComponents hκ hκτ hc hKan hModel (boundary n).ι j)
  have reps (r : R) :
      ∃ (f : (∂Δ[r.1] : SSet.{u}) ⟶ F.obj j) (g : (Δ[r.1] : SSet.{u}) ⟶ c.pt)
        (sq : CommSq f (boundary r.1).ι (c.ι.app j) g),
          π₀.mk (SSet.yonedaEquiv (matchingPoint sq)) = r.2 := by
    obtain ⟨v, hv⟩ := π₀.mk_surjective r.2
    obtain ⟨f, g, sq, h⟩ := exists_matchingPoint_of_vertex (boundary r.1).ι (c.ι.app j) v
    exact ⟨f, g, sq, (congrArg π₀.mk h).trans hv⟩
  choose f g sq hclass using reps
  choose k e lift hright hleft using fun r ↦ exists_factor_boundary_square hc (sq r)
  obtain ⟨l, t, a, ht⟩ := IsCardinalFiltered.wideSpan e (hR.of_le hκτ.le)
  refine ⟨l, a, fun n x ↦ ?_⟩
  let r : R := ⟨n, x⟩
  refine ⟨f r, g r, sq r, lift r ≫ F.map (t r), hclass r, ?_, ?_⟩
  · rw [← Category.assoc, hleft r, Category.assoc, ← Functor.map_comp, ht r]
  · rw [Category.assoc, c.w, hright r]

end StageSelection

/-- The actual comparison from the colimit over a subposet to the point
of a cocone on the original diagram. -/
def simplicialSubposetColimitComparison {I : Type u} [PartialOrder I]
    {F : I ⥤ SSet.{u}} (c : Cocone F) (U : Set I) :
    colimit (U.mono_coe.functor ⋙ F) ⟶ c.pt :=
  colimit.desc _ (c.whisker U.mono_coe.functor)

/-- A leg of a subposet comparison is the corresponding leg of the original cocone. -/
@[reassoc]
theorem simplicialSubposetColimitComparison_ι {I : Type u} [PartialOrder I]
    {F : I ⥤ SSet.{u}} (c : Cocone F) {U : Set I} (a : U) :
    colimit.ι (U.mono_coe.functor ⋙ F) a ≫ simplicialSubposetColimitComparison c U =
      c.ι.app a.1 :=
  colimit.ι_desc _ _

/-- **HTT Lemma 5.4.3.1.** Each `τ`-small subset of a `τ`-filtered poset
of essentially `κ`-small Kan complexes lies in a filtered `τ`-small subset
whose canonical comparison to the given colimit is a homotopy equivalence.

The stage size condition is expressed by the small Kan model criterion of
HTT Corollary 5.4.1.5 (3). -/
theorem exists_smallFilteredSubposet_kanColimit
    {I : Type u} [PartialOrder I] {κ τ : Cardinal.{q}}
    [Fact κ.IsRegular] [Fact τ.IsRegular] [IsCardinalFiltered I τ]
    (hκ : Cardinal.aleph0 < κ) (hκτ : κ < τ)
    {F : I ⥤ SSet.{u}} {c : Cocone F} (hc : IsColimit c)
    (hKan : ∀ k, (F.obj k).KanComplex)
    (hModel : ∀ k, ∃ M : SSet.{u}, M.KanComplex ∧ IsKappaSmall M κ ∧
      ∃ a : M ⟶ F.obj k, HasSimplicialHomotopyInverse a)
    (S : Set I) (hS : HasCardinalLT S τ) :
    ∃ U : Set I, S ⊆ U ∧ HasCardinalLT U τ ∧ IsFiltered U ∧
      HasSimplicialHomotopyInverse (simplicialSubposetColimitComparison c U) := by
  classical
  let : IsFiltered I := isFiltered_of_isCardinalFiltered I τ
  let e := (colimit.isColimit F).coconePointUniqueUpToIso hc
  let : (colimit F).KanComplex := kanComplex_colimit_of_filtered F hKan
  let : c.pt.KanComplex := (isFibrant_iff _).2 (by
    have h : Fibration (e.inv ≫ terminal.from (colimit F)) := inferInstance
    have he : e.inv ≫ terminal.from (colimit F) = terminal.from c.pt :=
      terminalIsTerminal.hom_ext _ _
    exact he ▸ h)
  choose next step hstep using fun j : I ↦ exists_stage_liftingBoundaryClasses hκ hκτ hc hKan hModel j
  let s₀ := IsCardinalFiltered.max Subtype.val hS
  let α : ℕ → I := Nat.rec s₀ fun _ j ↦ next j
  have hα : Monotone α := monotone_nat_of_le_succ fun n ↦ leOfHom (step (α n))
  let U := S ∪ Set.range α
  have hN : HasCardinalLT ℕ τ := by
    rw [HasCardinalLT, Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_id'.{0, q}]
    exact hκ.trans hκτ
  have hU : HasCardinalLT U τ := hasCardinalLT_union (hκ.trans hκτ).le hS
    (hN.of_surjective (Set.rangeFactorization α) Set.rangeFactorization_surjective)
  let β (n : ℕ) : U := ⟨α n, Or.inr ⟨n, rfl⟩⟩
  have hβ : Monotone β := fun i j hij ↦ hα hij
  have hcof (x : U) : ∃ n, x ≤ β n := by
    rcases x.2 with hx | ⟨n, hn⟩
    · exact ⟨0, leOfHom (IsCardinalFiltered.toMax Subtype.val hS ⟨x.1, hx⟩)⟩
    · exact ⟨n, hn.ge⟩
  let : IsDirectedOrder U := ⟨fun a b ↦ by
    obtain ⟨i, hi⟩ := hcof a
    obtain ⟨j, hj⟩ := hcof b
    exact ⟨β (max i j), hi.trans (hβ (le_max_left _ _)), hj.trans (hβ (le_max_right _ _))⟩⟩
  let : Nonempty U := ⟨β 0⟩
  let : IsFiltered U := inferInstance
  refine ⟨U, Set.subset_union_left, hU, inferInstance, ?_⟩
  let D : U ⥤ SSet.{u} := U.mono_coe.functor ⋙ F
  let : HasColimit D := by
    dsimp only [D]
    infer_instance
  let p := simplicialSubposetColimitComparison c U
  let d (n : ℕ) := colimit.ι D (β n)
  let : (colimit D).KanComplex := kanComplex_colimit_of_filtered D (fun j ↦ hKan j.1)
  let : hβ.functor.Final := (hβ.final_functor_iff).2 hcof
  have hd : IsColimit ((colimit.cocone D).whisker hβ.functor) :=
    (Functor.Final.isColimitWhiskerEquiv _ _).symm (colimit.isColimit D)
  have hp (n : ℕ) : d n ≫ p = c.ι.app (α n) := colimit.ι_desc _ _
  have hw (n : ℕ) : F.map (step (α n)) ≫ d (n + 1) = d n :=
    colimit.w D (homOfLE (show β n ≤ β (n + 1) from leOfHom (step (α n))))
  apply hasHomotopyInverse_of_boundarySquareSurjective p
  intro n x
  obtain ⟨v, rfl⟩ := π₀.mk_surjective x
  let i := (boundary n).ι
  obtain ⟨f, g, sq, hs⟩ := exists_matchingPoint_of_vertex i p v
  let P := coyoneda.obj (op (∂Δ[n] : SSet.{u}))
  let : PreservesFilteredColimitsOfSize.{0, 0} P :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits _
  obtain ⟨m, f₀, hf₀⟩ := Types.jointly_surjective_of_isColimit (isColimitOfPreserves P hd) f
  change f₀ ≫ d m = f at hf₀
  subst f
  have sq₀ : CommSq f₀ i (c.ι.app (α m)) g :=
    ⟨by rw [← hp, ← Category.assoc]; exact sq.w⟩
  let x₀ := π₀.mk (SSet.yonedaEquiv (matchingPoint sq₀))
  obtain ⟨f₁, g₁, sq₁, g₂, hclass, hleft, hright⟩ :=
    hstep (α m) n x₀
  let sqZ : CommSq (f₁ ≫ d m) i p g₁ :=
    ⟨by rw [Category.assoc, hp]; exact sq₁.w⟩
  let gZ := g₂ ≫ d (m + 1)
  have hLift : sqZ.HasLift := by
    refine ⟨⟨⟨gZ, ?_, ?_⟩⟩⟩
    · rw [show i ≫ gZ = (i ≫ g₂) ≫ d (m + 1) from (Category.assoc _ _ _).symm,
        hleft, Category.assoc, hw]
    · exact (Category.assoc g₂ (d (m + 1)) p).trans
        ((congrArg (g₂ ≫ ·) (hp (m + 1))).trans hright)
  obtain ⟨z, hz⟩ := (matchingPoint_hasLift_iff sqZ).mp hLift
  let q := squareChangeSource i (d m) (hp m)
  have compPoint {a : (∂Δ[n] : SSet.{u}) ⟶ F.obj (α m)} {b : Δ[n] ⟶ c.pt}
      (s : CommSq a i (c.ι.app (α m)) b) (t : CommSq (a ≫ d m) i p b) :
      mapπ₀ q (π₀.mk (SSet.yonedaEquiv (matchingPoint s))) =
        π₀.mk (SSet.yonedaEquiv (matchingPoint t)) := by
    rw [mapπ₀_mk, ← SSet.yonedaEquiv_comp]
    exact congrArg (fun z ↦ π₀.mk (SSet.yonedaEquiv z))
      (squareChangeSource_point i (d m) (hp m) s t)
  refine ⟨π₀.mk z, ?_⟩
  calc
    mapπ₀ (liftingMatch i p).π (π₀.mk z) =
        π₀.mk (SSet.yonedaEquiv (matchingPoint sqZ)) :=
      (mapπ₀_mk _ _).trans (congrArg π₀.mk hz)
    _ = mapπ₀ q (π₀.mk (SSet.yonedaEquiv (matchingPoint sq₁))) := (compPoint sq₁ sqZ).symm
    _ = mapπ₀ q x₀ := congrArg (mapπ₀ q) hclass
    _ = π₀.mk (SSet.yonedaEquiv (matchingPoint sq)) := compPoint sq₀ sq
    _ = π₀.mk v := congrArg π₀.mk hs

end

end HigherToposTheory
