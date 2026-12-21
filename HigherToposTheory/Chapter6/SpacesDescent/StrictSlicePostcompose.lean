module

import all LeanFormalizations.Quasicategories.EnrichedOver
import LeanFormalizations.Quasicategories.EnrichedOverNerve
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import LeanFormalizations.Quasicategories.OvercategoryRelativeComparison
import HigherToposTheory.Chapter2.StrictSliceComparison
import HigherToposTheory.Chapter1.EnrichedPrecompositionEquivalence

open CategoryTheory Limits MonoidalCategory SSet
open LeanFormalizations.Quasicategories
open CartesianMonoidalCategory (toUnit)

universe u v h

namespace HigherToposTheory

noncomputable section

section Enriched

variable {V : Type u} [Category V] [CartesianMonoidalCategory V]
  {C : Type v} [Category.{h} C] [EnrichedOrdinaryCategory V C] {X Y : C}
  (F : EnrichedOver.Fibers V X) (G : EnrichedOver.Fibers V Y) (f : X ⟶ Y)

set_option backward.isDefEq.respectTransparency false
set_option hygiene false
set_option quotPrecheck false

/-- The enriched map on strict slice Homs keeps the ambient family unchanged. -/
def strictPostcomposeHom (a b : Over X) : F.obj a b ⟶ G.obj ((Over.map f).obj a) ((Over.map f).obj b) :=
  (G.isPullback _ _).lift (F.ι a b) (toUnit _) (by
    change F.ι a b ≫ eHomWhiskerLeft V a.left (b.hom ≫ f) = toUnit _ ≫ eHomEquiv V (a.hom ≫ f)
    rw [eHomWhiskerLeft_comp, ← Category.assoc, F.triangle, Category.assoc,
      EnrichedOver.Fibers.point_postcomp])

@[reassoc]
theorem strictPostcomposeHom_projection (a b : Over X) :
    strictPostcomposeHom F G f a b ≫ G.ι _ _ = F.ι a b :=
  (G.isPullback _ _).lift_fst _ _ _

/-- The strict postcomposition functor is enriched using the original slice projections. -/
def strictPostcompose :
    letI := F.enrichment
    letI := G.enrichment
    EnrichedFunctor V (Over X) (Over Y) := by
  letI := F.enrichment
  letI := G.enrichment
  refine ⟨(Over.map f).obj, strictPostcomposeHom F G f, ?_, ?_⟩
  · intro a
    apply G.hom_ext
    change (F.point (𝟙 a) ≫ strictPostcomposeHom F G f a a) ≫ G.ι _ _ =
      G.point (𝟙 _) ≫ G.ι _ _
    rw [Category.assoc, strictPostcomposeHom_projection, F.point_ι, G.point_ι]
    rfl
  · intro a b c
    apply G.hom_ext
    change (F.comp a b c ≫ strictPostcomposeHom F G f a c) ≫ G.ι _ _ =
      (_ ≫ G.comp _ _ _) ≫ G.ι _ _
    rw [Category.assoc, strictPostcomposeHom_projection, Category.assoc, F.comp_ι, G.comp_ι,
      tensorHom_comp_tensorHom_assoc, strictPostcomposeHom_projection, strictPostcomposeHom_projection]
    rfl

/-- A strict triangle over the original arrow with its actual postcomposed object. -/
abbrev triangleObject (a : Over X) : Over (Over.mk f) :=
  Over.mk (Over.homMk (U := (Over.map f).obj a) a.hom rfl)

local notation "H" => EnrichedOver.Fibers.ofHasPullbacks V (Over.mk f)

/-- Postcomposition acts as a commuting triangle with apex the arrow itself. -/
def strictTriangleHom [HasPullbacks V] (a b : Over X) :
    letI := G.enrichment
    F.obj a b ⟶ (H).obj (triangleObject f a) (triangleObject f b) := by
  letI := G.enrichment
  apply (H).isPullback _ _ |>.lift (strictPostcomposeHom F G f a b) (toUnit _)
  apply G.hom_ext
  let q := (triangleObject f b).hom
  have hq : eHomWhiskerLeft V ((Over.map f).obj a) q ≫ G.ι _ _ =
      G.ι _ _ ≫ eHomWhiskerLeft V a.left b.hom := by
    change ((ρ_ _).inv ≫ _ ◁ G.point q ≫ G.comp _ _ _) ≫ G.ι _ _ = _
    simp only [Category.assoc, G.comp_ι, whiskerLeft_comp_tensorHom_assoc, G.point_ι]
    change (ρ_ _).inv ≫
      (G.ι ((Over.map f).obj a) ((Over.map f).obj b) ⊗ₘ eHomEquiv V b.hom) ≫
        eComp V a.left b.left X = _
    change _ = G.ι ((Over.map f).obj a) ((Over.map f).obj b) ≫
      (ρ_ _).inv ≫ _ ◁ eHomEquiv V b.hom ≫ eComp V a.left b.left X
    rw [rightUnitor_inv_naturality_assoc]
    simpa only [Category.assoc] using congrArg (fun m => (ρ_ _).inv ≫ m ≫ eComp V a.left b.left X)
      (tensorHom_def (G.ι ((Over.map f).obj a) ((Over.map f).obj b)) (eHomEquiv V b.hom))
  change (strictPostcomposeHom F G f a b ≫ _ ) ≫ G.ι _ _ =
    (toUnit _ ≫ G.point (triangleObject f a).hom) ≫ G.ι _ _
  change (strictPostcomposeHom F G f a b ≫ eHomWhiskerLeft V ((Over.map f).obj a) q) ≫
      G.ι ((Over.map f).obj a) (Over.mk f) =
    (toUnit _ ≫ G.point (triangleObject f a).hom) ≫ G.ι ((Over.map f).obj a) (Over.mk f)
  rw [Category.assoc, hq]
  change strictPostcomposeHom F G f a b ≫ G.ι ((Over.map f).obj a) ((Over.map f).obj b) ≫
      eHomWhiskerLeft V a.left b.hom = (toUnit _ ≫ G.point (triangleObject f a).hom) ≫ _
  rw [strictPostcomposeHom_projection_assoc, F.triangle, Category.assoc]
  let v : (Over.map f).obj a ⟶ Over.mk f := Over.homMk a.hom rfl
  have hv := G.point_ι v
  exact congrArg (toUnit _ ≫ ·) hv.symm

@[reassoc]
theorem strictTriangleHom_projection [HasPullbacks V] (a b : Over X) :
    letI := G.enrichment
    strictTriangleHom F G f a b ≫ (H).ι _ _ = strictPostcomposeHom F G f a b := by
  let := G.enrichment
  unfold strictTriangleHom
  exact (H).isPullback _ _ |>.lift_fst _ _ _

/-- All triangles over the original arrow assemble to an enriched functor. -/
def strictTriangle [HasPullbacks V] :
    letI := F.enrichment
    letI := G.enrichment
    letI := (H).enrichment
    EnrichedFunctor V (Over X) (Over (Over.mk f)) := by
  letI := F.enrichment
  letI := G.enrichment
  letI := (H).enrichment
  refine ⟨triangleObject f, strictTriangleHom F G f, ?_, ?_⟩
  · intro a
    apply (H).hom_ext
    change (F.point (𝟙 a) ≫ strictTriangleHom F G f a a) ≫ (H).ι _ _ =
      (H).point (𝟙 _) ≫ (H).ι _ _
    rw [Category.assoc, strictTriangleHom_projection, (H).point_ι]
    exact (strictPostcompose F G f).map_id a
  · intro a b c
    apply (H).hom_ext
    change (F.comp a b c ≫ strictTriangleHom F G f a c) ≫ (H).ι _ _ =
      (_ ≫ (H).comp _ _ _) ≫ (H).ι _ _
    rw [Category.assoc, strictTriangleHom_projection, Category.assoc, (H).comp_ι,
      tensorHom_comp_tensorHom_assoc, strictTriangleHom_projection, strictTriangleHom_projection]
    exact (strictPostcompose F G f).map_comp a b c

theorem strictTriangle_forget [HasPullbacks V] :
    let := F.enrichment
    let := G.enrichment
    let := (H).enrichment
    (strictTriangle F G f).comp V (H).forget = strictPostcompose F G f := by
  let := F.enrichment
  let := G.enrichment
  let := (H).enrichment
  refine EnrichedFunctor.ext V (fun _ => rfl) fun a b => ?_
  change (strictTriangleHom F G f a b ≫ (H).ι _ _) ≫ 𝟙 _ = strictPostcomposeHom F G f a b
  rw [Category.comp_id, strictTriangleHom_projection]

end Enriched

section Nerve
set_option hygiene false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {D : Type u} [Category.{u} D] [SimplicialCategory D] {x y : D}
  (F : EnrichedOver.Fibers SSet.{u} x) (G : EnrichedOver.Fibers SSet.{u} y) (f : x ⟶ y)

local notation "V" => SSet.{u}
local notation "H" => EnrichedOver.Fibers.ofHasPullbacks V (Over.mk f)

/-- The coherent strict triangles in the slice over the vertex of the original arrow. -/
def strictIteratedNerveComparison :
    letI := F.enrichment
    letI := G.enrichment
    SimplicialNerve (Over x) ⟶
      leftJoinExtensions (EnrichedOver.nervePoint (Over.mk f) ≫ G.nerveComparison) := by
  letI := F.enrichment
  letI := G.enrichment
  letI := (H).enrichment
  exact SimplicialNerve.map (strictTriangle F G f) ≫
    (H).nerveComparison ≫ leftJoinExtensionsPostcomp _ G.nerveComparison

/-- The actual projection from the iterated slice is the nerve of strict postcomposition
followed by the original target comparison. -/
theorem strictIteratedNerveComparison_projection :
    letI := F.enrichment
    letI := G.enrichment
    strictIteratedNerveComparison F G f ≫
      leftJoinExtensionsProjection (EnrichedOver.nervePoint (Over.mk f) ≫ G.nerveComparison) =
    SimplicialNerve.map (strictPostcompose F G f) ≫ G.nerveComparison := by
  let := F.enrichment
  let := G.enrichment
  let := (H).enrichment
  rw [strictIteratedNerveComparison, Category.assoc, Category.assoc,
    leftJoinExtensionsPostcomp_projection, ← Category.assoc (H).nerveComparison,
    (H).nerveComparison_projection, ← Category.assoc, ← strictTriangle_forget]
  apply NatTrans.ext
  funext r
  apply ConcreteCategory.hom_ext
  intro σ
  exact congrArg (fun τ => G.nerveComparison.app r τ)
    (HigherToposTheory.EnrichedFunctor.comp_assoc σ (strictTriangle F G f) (H).forget)

end Nerve

end
end HigherToposTheory
