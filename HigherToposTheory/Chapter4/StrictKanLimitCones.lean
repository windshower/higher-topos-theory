module

public import HigherToposTheory.Chapter1.SliceNerve
public import HigherToposTheory.Chapter4.StrictKanPullbacks
public import LeanFormalizations.Quasicategories.NerveJoin
import all HigherToposTheory.Chapter4.StrictKanPullbacks
import all HigherToposTheory.Chapter4.NativeClassifiedLeftFibrationLimits
import HigherToposTheory.Chapter4.RelativeNerveOppositeValues
import HigherToposTheory.Chapter4.SectionSpaceGluing
import LeanFormalizations.Quasicategories.CofinalComposition

/-!
# Limit cones in spaces from strict diagrams of Kan complexes

Let `F` be a strict diagram of Kan complexes on a small category `C`, and let `κ` be a map
from a left cone on `K` to the nerve of `C`. Then `κ` and `F` give a cone in `spaces`. It is a
limit cone exactly when sections of the relative nerve of `F` over the left cone restrict to
sections over `K` by a homotopy equivalence
(`isLimitDiagram_strictKanCone_iff`). This is the section criterion of
[HTT Corollary 3.3.3.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=234) for diagrams
which are given strictly, with the relative nerve of `F` itself as the classified fibration.
An ordinary cone in `C` gives such a map `κ` by `nerveLeftCone`.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories HigherToposTheory.RelativeNerve
open scoped Simplicial Prod

universe u

namespace HigherToposTheory

noncomputable section

private abbrev UL := SSet.uliftFunctor.{u + 1, u}

variable {C : Type u} [SmallCategory C]

section StrictCone

variable {K : SSet.{u}}

/-- The cone in `spaces` given by a cone of indices `κ` and a strict diagram of Kan complexes. -/
def strictKanCone (κ : simplicialLeftCone K ⟶ nerve C) (F : C ⥤ SSet.{u})
    (hF : ∀ c, (F.obj c).KanComplex) :
    simplicialLeftCone ((SSet.uliftFunctor.{u + 1, u}).obj K) ⟶ spaces.{u} :=
  (liftLeftConeIso.{u, u + 1} K).inv ≫ UL.map κ ≫ strictKanDiagramNerve F hF

/-- The diagram of the cone is the nerve of `F` on the restriction of `κ`. -/
theorem simplicialLeftConeDiagram_strictKanCone (κ : simplicialLeftCone K ⟶ nerve C)
    (F : C ⥤ SSet.{u}) (hF : ∀ c, (F.obj c).KanComplex) :
    simplicialLeftConeDiagram.app _ ≫ strictKanCone κ F hF =
      (SSet.uliftFunctor.{u + 1, u}).map (simplicialLeftConeDiagram.app K ≫ κ) ≫
        strictKanDiagramNerve F hF := by
  rw [strictKanCone, ← liftLeftConeIso_inclusion.{u, u + 1} K, Category.assoc,
    Iso.hom_inv_id_assoc, Functor.map_comp, Category.assoc]

/-- The apex of the cone is the nerve of `F` on the apex of `κ`. -/
theorem simplicialLeftConePoint_strictKanCone (κ : simplicialLeftCone K ⟶ nerve C)
    (F : C ⥤ SSet.{u}) (hF : ∀ c, (F.obj c).KanComplex) :
    simplicialLeftConePoint.app _ ≫ strictKanCone κ F hF =
      (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
        (SSet.uliftFunctor.{u + 1, u}).map (simplicialLeftConePoint.app K ≫ κ) ≫
          strictKanDiagramNerve F hF := by
  have h : UL.map (simplicialLeftConePoint.app K) ≫ (liftLeftConeIso.{u, u + 1} K).hom =
      (uliftStdIso.{u, u + 1} ⦋0⦌).hom ≫ simplicialLeftConePoint.app (UL.obj K) :=
    uliftStdJoinIso_inl.{u, u + 1} ⦋0⦌ K
  have h' : simplicialLeftConePoint.app (UL.obj K) ≫ (liftLeftConeIso.{u, u + 1} K).inv =
      (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫ UL.map (simplicialLeftConePoint.app K) := by
    rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]
  rw [strictKanCone, ← Category.assoc, h', Category.assoc, Functor.map_comp, Category.assoc]

/-- The cone in `spaces` of a strict diagram of Kan complexes is a limit cone exactly when
sections of its relative nerve over the cone restrict to sections over the base of the cone by a
homotopy equivalence. -/
theorem isLimitDiagram_strictKanCone_iff (κ : simplicialLeftCone K ⟶ nerve C) (F : C ⥤ SSet.{u})
    (hF : ∀ c, (F.obj c).KanComplex) :
    IsLimitDiagram (strictKanCone κ F hF) ↔ HasSimplicialHomotopyInverse
      (sectionSpaceRestriction (simplicialLeftConeDiagram.app K)
        (relativeNerveProjection F) κ) := by
  have hFop : ∀ c, ((F ⋙ SSet.opFunctor).obj c).KanComplex := fun c ↦ by
    let : (F.obj c).KanComplex := hF c
    exact inferInstanceAs (F.obj c).op.KanComplex
  have h : strictKanCone κ F hF =
      ((liftLeftConeIso.{u, u + 1} K).inv ≫ UL.map κ) ≫ strictKanDiagramNerve F hF :=
    (Category.assoc _ _ _).symm
  rw [h, isLimitDiagram_iff_pointedSectionRestriction,
    sectionRestriction_iff_comp leftFibrations_pointedSpacesProjection]
  refine ((strictKanDiagram_relativeNerve_classifies F hF).sectionRestriction_iff _ _).symm.trans ?_
  refine (hasSimplicialHomotopyInverse_uliftSectionRestriction_iff
    (simplicialLeftConeDiagram.app K) (leftFibrations_relativeNerveProjection _ hFop) κ
    (Iso.refl _) (liftLeftConeIso.{u, u + 1} K) _ ?_).trans
      ((relativeNerve_covariantZigzag_opFunctor F hF).sectionRestriction_iff κ _)
  rw [Iso.refl_hom, Category.id_comp]
  exact liftLeftConeIso_inclusion.{u, u + 1} K

/-- When the apex of a map `c` from the left cone is a left anodyne vertex of `W`, for example
an initial vertex, the limit condition can be tested on sections over `W`. -/
theorem isLimitDiagram_strictKanCone_comp_iff {W : SSet.{u}} (c : simplicialLeftCone K ⟶ W)
    (hc : leftAnodyneExtensions (simplicialLeftConePoint.app K ≫ c)) (g : W ⟶ nerve C)
    (F : C ⥤ SSet.{u}) (hF : ∀ c, (F.obj c).KanComplex) :
    IsLimitDiagram (strictKanCone (c ≫ g) F hF) ↔ HasSimplicialHomotopyInverse
      (sectionSpaceRestriction (simplicialLeftConeDiagram.app K ≫ c)
        (relativeNerveProjection F) g) := by
  let p := relativeNerveProjection F
  have hp : leftFibrations p := leftFibrations_relativeNerveProjection F hF
  have hK : ∀ {A : SSet.{u}} (a : A ⟶ nerve C), (sectionSpace p a).KanComplex :=
    fun a ↦ kanComplex_sectionSpace_left hp a
  let i := simplicialLeftConeDiagram.app K
  have hcof : IsLeftCofinal c := (isLeftCofinal_comp_iff (isLeftCofinal_of_leftAnodyne
    (leftAnodyneExtensions_simplicialJoinInl_point K)) c).1 (isLeftCofinal_of_leftAnodyne hc)
  let : (sectionSpace p g).KanComplex := hK g
  let : (sectionSpace p (c ≫ g)).KanComplex := hK _
  let : (sectionSpace p (i ≫ c ≫ g)).KanComplex := hK _
  have hr := (geometric_iff_homotopyInverse _).2
    (hcof.hasSimplicialHomotopyInverse_restriction hp g)
  have h : sectionSpaceRestriction c p g ≫ sectionSpaceRestriction i p (c ≫ g) =
      sectionSpaceRestriction (i ≫ c) p g := sectionSpaceRestrictTo_comp p c i rfl rfl
  have hcomp : HasSimplicialHomotopyInverse (sectionSpaceRestriction (i ≫ c) p g) ↔
      simplicialGeometricWeakEquivalences
        (sectionSpaceRestriction c p g ≫ sectionSpaceRestriction i p (c ≫ g)) := by
    rw [h]
    exact (geometric_iff_homotopyInverse (B := sectionSpace p (i ≫ c ≫ g)) _).symm
  have h₂ : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  rw [isLimitDiagram_strictKanCone_iff, hcomp, ← geometric_iff_homotopyInverse]
  exact ⟨fun h ↦ simplicialGeometricWeakEquivalences.comp_mem _ _ hr h,
    fun h ↦ simplicialGeometricWeakEquivalences.of_precomp _ _ hr h⟩

end StrictCone

section NerveCone

variable {A : Type u} [SmallCategory A] {G : A ⥤ C}

/-- The functor out of the join with a point given by a cone. -/
private def coneFunctor (t : Cone G) : Join (Discrete PUnit.{u + 1}) A ⥤ C :=
  Join.mkFunctor ((Functor.const _).obj t.pt) G
    { app x := t.π.app x.2
      naturality _ _ f := t.π.naturality f.2 }

private def joinConeMap (t : Cone G) :
    simplicialJoin (Δ[0] : SSet.{u}) (nerve A) ⟶ nerve C :=
  simplicialJoinBifunctor.map (nervePoint (⟨PUnit.unit⟩ : Discrete PUnit.{u + 1}) ×ₘ 𝟙 (nerve A)) ≫
    (nerveJoinIso (Discrete PUnit.{u + 1}) A).inv ≫ nerveMap (coneFunctor t)

/-- The map from the left cone on a nerve given by a cone in an ordinary category. -/
def nerveLeftCone (t : Cone G) : simplicialLeftCone (nerve A) ⟶ nerve C :=
  joinConeMap t

/-- On its diagram the map of a cone is the nerve of the diagram. -/
theorem simplicialLeftConeDiagram_nerveLeftCone (t : Cone G) :
    simplicialLeftConeDiagram.app (nerve A) ≫ nerveLeftCone t = nerveMap G := by
  change simplicialJoinInr (Δ[0] : SSet.{u}) (nerve A) ≫ joinConeMap t = _
  have hn := LeanFormalizations.Quasicategories.simplicialJoinInr_naturality
    (nervePoint (⟨PUnit.unit⟩ : Discrete PUnit.{u + 1})) (𝟙 (nerve A))
  have hi := nerveJoinIso_inr (Discrete PUnit.{u + 1}) A
  let N := nerveMap (coneFunctor t)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _ ≫ N) hn).trans
    ((congrArg (· ≫ _ ≫ N) (Category.id_comp _)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ N) hi))))

/-- On the cone point the map of a cone is the apex of the cone. -/
theorem simplicialLeftConePoint_nerveLeftCone (t : Cone G) :
    simplicialLeftConePoint.app (nerve A) ≫ nerveLeftCone t = nervePoint t.pt := by
  change simplicialJoinInl (Δ[0] : SSet.{u}) (nerve A) ≫ joinConeMap t = _
  have hn := LeanFormalizations.Quasicategories.simplicialJoinInl_naturality
    (nervePoint (⟨PUnit.unit⟩ : Discrete PUnit.{u + 1})) (𝟙 (nerve A))
  have hi := nerveJoinIso_inl (Discrete PUnit.{u + 1}) A
  let v := nervePoint (⟨PUnit.unit⟩ : Discrete PUnit.{u + 1})
  let N := nerveMap (coneFunctor t)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _ ≫ N) hn).trans
    ((Category.assoc v _ _).trans (congrArg (v ≫ ·)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ N) hi)))))

/-- The map of a cone is compatible with functors. -/
theorem nerveLeftCone_nerveMap {D : Type u} [SmallCategory D] (H : C ⥤ D) (t : Cone G) :
    nerveLeftCone t ≫ nerveMap H = nerveLeftCone (H.mapCone t) := by
  have h : coneFunctor t ⋙ H = coneFunctor (H.mapCone t) := by
    refine CategoryTheory.Functor.ext (fun x ↦ by cases x <;> rfl) fun x y f ↦ ?_
    match x, y, f with
    | .left _, .left _, _ =>
      change H.map (𝟙 t.pt) = 𝟙 _ ≫ 𝟙 (H.obj t.pt) ≫ 𝟙 _
      rw [H.map_id, Category.comp_id, Category.comp_id]
    | .left _, .right _, _ => exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    | .right _, .right _, _ => exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  change joinConeMap t ≫ nerveMap H = joinConeMap (H.mapCone t)
  rw [joinConeMap, joinConeMap, ← h, Category.assoc, Category.assoc]
  rfl

end NerveCone

end

end HigherToposTheory
