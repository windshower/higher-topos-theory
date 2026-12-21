module

import all HigherToposTheory.Chapter6.SpacesDescent.KanAmbientComparison
import all HigherToposTheory.Chapter6.SpacesDescent.OriginalKanModelGap
import all HigherToposTheory.Chapter6.BifibrantSliceNerveUniverse
import all HigherToposTheory.Chapter6.BifibrantSliceNerve
import HigherToposTheory.Chapter1.DiscreteSpaces

open CategoryTheory Limits HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

open BifibrantSliceNerve KanAmbientComparison

set_option quotPrecheck false
set_option hygiene false
set_option backward.isDefEq.respectTransparency false

local notation "V" => SSet.{u}
local notation "W" => SSet.{u+1}

local instance (priority := 2000) originalKanRepresentativeSelfEnrichment : EnrichedOrdinaryCategory V V :=
  MonoidalClosed.enrichedOrdinaryCategorySelf V

local instance originalKanRepresentativeKanModel : ModelCategory V := kanQuillenModelCategory

attribute [local instance] liftedModelCategory

local notation "D" => liftedModelEnrichment.{u,u+1,u} V
local notation "U" => ForgetEnrichment W D
local notation "B" => DerivedQuillenAdjunction.bifibrant D
local notation "ι" => DerivedQuillenAdjunction.bifibrantInclusion D
local notation "N" => simplicialNerveFunctor

private def restrictMap {a b : B} (f : ForgetEnrichment.of W a.val ⟶ ForgetEnrichment.of W b.val) :
    ForgetEnrichment.of W a ⟶ ForgetEnrichment.of W b :=
  ForgetEnrichment.homOf W (eHomEquiv W f)

private theorem restrictMap_ι {a b : B}
    (f : ForgetEnrichment.of W a.val ⟶ ForgetEnrichment.of W b.val) :
    (ι).forget.map (restrictMap f) = f := bifibrantInclusion_fromMap f

private theorem inclusion_injective {a b : B}
    {f g : ForgetEnrichment.of W a ⟶ ForgetEnrichment.of W b}
    (h : (ι).forget.map f = (ι).forget.map g) : f = g := by
  rw [bifibrantInclusion_map, bifibrantInclusion_map] at h
  exact h

/-- A Kan fibration representative of a supplied original edge, including
the actual triangle with an equivalence on the source side. -/
structure OriginalKanRepresentative (e : (Δ[1] : W) ⟶ spaces.{u}) where
  source : B
  replacement : B
  target : B
  inclusion : ForgetEnrichment.of W source ⟶ ForgetEnrichment.of W replacement
  fibration : ForgetEnrichment.of W replacement ⟶ ForgetEnrichment.of W target
  fibration_isKan : Fibration ((down V).functor.map ((ι).forget.map fibration))
  original :
    (coherentNerveEdgeOfPoint (C := B) (eHomEquiv W (inclusion ≫ fibration))).val ≫
      ambientNerveIso.hom = e
  sourceEquivalence : IsIso (SSet.HomotopyCategory.homMk
    ((ordinaryPointEdge (C := B) inclusion).map ambientNerveIso.hom))
  triangle : SSet.Edge.CompStruct
    ((ordinaryPointEdge (C := B) inclusion).map ambientNerveIso.hom)
    ((ordinaryPointEdge (C := B) fibration).map ambientNerveIso.hom)
    ((ordinaryPointEdge (C := B) (inclusion ≫ fibration)).map ambientNerveIso.hom)

/-- Extract and factor the map underlying any original coherent edge,
retaining the triangle and the equivalence to its original source. -/
theorem exists_originalKanRepresentative (e : (Δ[1] : W) ⟶ spaces.{u}) :
    Nonempty (OriginalKanRepresentative e) := by
  let k := e ≫ ambientNerveIso.inv
  let a : B := (SSet.yonedaEquiv k).obj coherentIntervalSource
  let y : B := (SSet.yonedaEquiv k).obj coherentIntervalTarget
  let mk : CoherentNerveEdge a y := ⟨k, coherentNerveEdge_source k, coherentNerveEdge_target k⟩
  let E : (ForgetEnrichment.of W a ⟶ ForgetEnrichment.of W y) ≃ CoherentNerveEdge a y :=
    (eHomEquiv W).trans ((SSet.unitHomEquiv _).trans (coherentNerveEdgeEquiv a y).symm)
  let m := E.symm mk
  let j : ForgetEnrichment.of W a.val ⟶ ForgetEnrichment.of W y.val := (ι).forget.map m
  let M := MorphismProperty.factorizationData (trivialCofibrations U) (fibrations U) j
  let : IsCofibrant (ForgetEnrichment.of W a.val) := a.property.1
  let : IsFibrant (ForgetEnrichment.of W y.val) := y.property.2
  obtain ⟨hi, hi'⟩ := (mem_trivialCofibrations_iff M.i).1 M.hi
  let : Cofibration M.i := hi
  let : Fibration M.p := (fibration_iff _).2 M.hp
  let z : B := ⟨ForgetEnrichment.to W M.Z, isCofibrant_of_cofibration M.i, isFibrant_of_fibration M.p⟩
  let i : ForgetEnrichment.of W a ⟶ ForgetEnrichment.of W z := restrictMap M.i
  let p : ForgetEnrichment.of W z ⟶ ForgetEnrichment.of W y := restrictMap M.p
  have hiM : (ι).forget.map i = M.i := restrictMap_ι (a := a) (b := z) M.i
  have hpM : (ι).forget.map p = M.p := restrictMap_ι (a := z) (b := y) M.p
  have hip : i ≫ p = m := by
    apply inclusion_injective
    rw [Functor.map_comp, hiM, hpM, M.fac]
  have h₁ : IsIso (ordinaryPointHom (C := B) i) :=
    trivialCofibration_ordinaryPointHom_isIso kanModelHomAxiom i (hiM.symm ▸ hi) (hiM.symm ▸ hi')
  obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff i p (i ≫ p)).2 rfl
  let t' := t.map (ordinaryToSimplicialNerve (ForgetEnrichment W B))
  let T : SSet.Edge.CompStruct (ordinaryPointEdge (C := B) i) (ordinaryPointEdge (C := B) p)
      (ordinaryPointEdge (C := B) (i ≫ p)) :=
    SSet.Edge.CompStruct.mk t'.simplex
      (t'.d₂.trans (congrArg SSet.Edge.edge (ordinaryNerve_edge i)))
      (t'.d₀.trans (congrArg SSet.Edge.edge (ordinaryNerve_edge p)))
      (t'.d₁.trans (congrArg SSet.Edge.edge (ordinaryNerve_edge (i ≫ p))))
  refine ⟨⟨a, z, y, i, p, ?_, ?_, ?_, T.map ambientNerveIso.hom⟩⟩
  · exact (fibration_iff _).2 (hpM.symm ▸ M.hp)
  · rw [hip]
    change (E (E.symm mk)).val ≫ ambientNerveIso.hom = e
    rw [E.apply_symm_apply]
    change (e ≫ ambientNerveIso.inv) ≫ ambientNerveIso.hom = e
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · change IsIso ((SSet.mapHomotopyCategory ambientNerveIso.hom).map (ordinaryPointHom (C := B) i))
    infer_instance

end
end HigherToposTheory
