module

public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredPosetConeChart
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredPosetConeChart
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredConeWeights
import all HigherToposTheory.Chapter1.EndpointChainFlags
import all HigherToposTheory.Chapter1.CoherentPosetHom
import all HigherToposTheory.Chapter1.CoherentRealizationOpposite

public section

open CategoryTheory EnrichedCategory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.EndpointChain

noncomputable section

variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]

set_option backward.isDefEq.respectTransparency false in
theorem flagNerve_naturality (f : P →o Q) :
    nerveMap f.monotone.functor ≫ flagNerve Q = flagNerve P ≫ simplicialNerveFunctor.map (flagMap f) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro s
  change fromOrdinal (labels (s ⋙ f.monotone.functor)) = (fromOrdinal (labels s)).comp SSet.{u} (flagMap f)
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun i j ↦ ?_)
  simp only [eqToHom_refl, Category.comp_id]
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro w
  apply nerve.ext_of_isThin
  funext k
  change (image (f.comp (labels s)) i j).obj (w.obj k) = ( (image (labels s) i j).obj (w.obj k)).map f
  ext z
  rw [mem_image, mem_map]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨labels s t, (mem_image _ _ _ _ _).2 ⟨t, ht, rfl⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨v, hv, rfl⟩ := (mem_image _ _ _ _ _).1 ht
    exact ⟨v, hv, rfl⟩

set_option backward.isDefEq.respectTransparency false in
theorem realizationIso_inv_naturality (f : P →o Q) :
    coherentRealization.map (nerveMap f.monotone.functor) ≫ (realizationIso Q).inv =
      (realizationIso P).inv ≫ flagMap f := by
  apply (coherentRealizationAdjunction.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  change nerveMap f.monotone.functor ≫
      coherentRealizationAdjunction.homEquiv _ _
        ((coherentRealizationAdjunction.homEquiv _ _).symm (flagNerve Q)) =
    coherentRealizationAdjunction.homEquiv _ _
      ((coherentRealizationAdjunction.homEquiv _ _).symm (flagNerve P)) ≫
        simplicialNerveFunctor.map (flagMap f)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact flagNerve_naturality f

set_option backward.isDefEq.respectTransparency false in
theorem realizationIso_hom_naturality (f : P →o Q) :
    (realizationIso P).hom ≫ coherentRealization.map (nerveMap f.monotone.functor) =
      flagMap f ≫ (realizationIso Q).hom := by
  apply (cancel_mono (realizationIso Q).inv).1
  rw [Category.assoc, realizationIso_inv_naturality, ← Category.assoc,
    Iso.hom_inv_id, Category.id_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]


/-- Compare opposite flags with the actual coherent realization of the
opposite nerve, before adjoining or identifying any cones. -/
def oppositeFlagRealizationIso (P : Type u) [PartialOrder P] :
    oppositeFlags P ≅ coherentRealization.obj (nerve P).op :=
  NativeCoherentOpposite.enrichedOp.mapIso (realizationIso P) ≪≫
    (NativeCoherentOpposite.coherentRealizationOpIso.app (nerve P)).symm

set_option backward.isDefEq.respectTransparency false in
theorem oppositeFlagRealizationIso_naturality (f : P →o Q) :
    (oppositeFlagRealizationIso P).hom ≫ coherentRealization.map (SSet.opFunctor.map (nerveMap f.monotone.functor)) =
      oppositeFlagMap f ≫ (oppositeFlagRealizationIso Q).hom := by
  let N := NativeCoherentOpposite.coherentRealizationOpIso.{u}
  let O := NativeCoherentOpposite.enrichedOp.{u}
  let b := nerveMap f.monotone.functor
  have h := N.inv.naturality b
  have h' : O.map (coherentRealization.map b) ≫ (N.app (nerve Q)).inv =
      (N.app (nerve P)).inv ≫ coherentRealization.map (SSet.opFunctor.map b) := h
  simp only [oppositeFlagRealizationIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Category.assoc]
  rw [← h', ← Category.assoc, ← Functor.map_comp, realizationIso_hom_naturality,
    Functor.map_comp, Category.assoc]
  rfl

/-- Adjunction transports a flag label to a map out of the actual opposite
simplicial nerve. -/
def oppositeFlagNerve {P : Type u} [PartialOrder P] {D : SmallSimplicialCategory.{u}}
    (φ : oppositeFlags P ⟶ D) : (nerve P).op ⟶ simplicialNerveFunctor.obj D :=
  coherentRealizationAdjunction.homEquiv _ _ ((oppositeFlagRealizationIso P).inv ≫ φ)

set_option backward.isDefEq.respectTransparency false in
theorem oppositeFlagNerve_naturality {D : SmallSimplicialCategory.{u}}
    (f : P →o Q) (φ : oppositeFlags Q ⟶ D) :
    SSet.opFunctor.map (nerveMap f.monotone.functor) ≫ oppositeFlagNerve φ =
      oppositeFlagNerve (oppositeFlagMap f ≫ φ) := by
  rw [oppositeFlagNerve, oppositeFlagNerve, ← Adjunction.homEquiv_naturality_left]
  congr 1
  rw [← Category.assoc, ← Category.assoc]
  apply (cancel_epi (oppositeFlagRealizationIso P).hom).1
  simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  rw [oppositeFlagRealizationIso_naturality]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency false in
theorem topFlagLabel_roundtrip (Q : Type (u + 1)) [PartialOrder Q]
    (c : simplicialLeftCone (nerve Q).op ⟶ ambientOppositeCatInfinity.{u}) :
    (topFlagLeftConeChart Q).hom ≫ oppositeFlagNerve (labelFromTopFlagCone Q c) = c := by
  rw [oppositeFlagNerve, ← Adjunction.homEquiv_naturality_left]
  apply (coherentRealizationAdjunction.homEquiv _ _).symm.injective
  rw [Equiv.symm_apply_apply]
  let t := topFlagLeftConeChart Q
  let R := oppositeFlagRealizationIso (WithTop Q)
  have hchart : topFlagRealizationChart Q = R ≪≫ coherentRealization.mapIso t.symm := rfl
  rw [labelFromTopFlagCone, hchart]
  change coherentRealization.map t.hom ≫
      (R.inv ≫ (R.hom ≫ coherentRealization.map t.inv) ≫
        (coherentRealizationAdjunction.homEquiv _ _).symm c) = _
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

end

end HigherToposTheory.EndpointChain
