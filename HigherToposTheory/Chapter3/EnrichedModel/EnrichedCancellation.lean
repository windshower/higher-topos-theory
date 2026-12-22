module

public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedHomTransport
public import HigherToposTheory.Chapter3.EnrichedModel.LocalizationReflection
public import HigherToposTheory.Chapter3.EnrichedModel.FilteredEnrichedWeakEquivalences

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory.EnrichedModel

noncomputable section
universe w u a b
attribute [local instance] enrichedCategory

set_option backward.isDefEq.respectTransparency false in
def underlyingFullyFaithful {M : Type u} [Category.{w} M] [MonoidalCategory M]
    {C : Type a} [EnrichedCategory M C] {D : Type b} [EnrichedCategory M D]
    (G : EnrichedFunctor M C D) (h : ∀ x y, IsIso (G.map x y)) : G.forget.FullyFaithful where
  preimage {x y} f := ForgetEnrichment.homOf M (ForgetEnrichment.homTo M f ≫ inv (G.map x y))
  map_preimage {x y} f := by
    change ForgetEnrichment.homOf M
      ((ForgetEnrichment.homTo M f ≫ inv (G.map x y)) ≫ G.map x y) = f
    erw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rfl
  preimage_map {x y} f := by
    change ForgetEnrichment.homOf M
      ((ForgetEnrichment.homTo M f ≫ G.map x y) ≫ inv (G.map x y)) = f
    erw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rfl

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]
  [ModelCategory V]

section AlongLocalization

variable {H : Type*} [Category* H] [MonoidalCategory H]
  (L : V ⥤ H) [L.LaxMonoidal] [L.IsLocalization (weakEquivalences V)]
  {C D E : EnrichedCat.{w,u,w} V} (f : C ⟶ D) (g : D ⟶ E)

set_option backward.isDefEq.respectTransparency false in
theorem enrichedWeakEquivalenceAlong_cancel_g
    (hg : enrichedWeakEquivalencesAlong L g) (hfg : enrichedWeakEquivalencesAlong L (f ≫ g)) :
    enrichedWeakEquivalencesAlong L f := by
  refine ⟨fun x y => ?_, ⟨fun y => ?_⟩⟩
  · have := hg.1 (f.obj x) (f.obj y)
    have : WeakEquivalence (f.map x y ≫ g.map (f.obj x) (f.obj y)) := hfg.1 x y
    exact weakEquivalence_of_postcomp (f.map x y) (g.map (f.obj x) (f.obj y))
  · obtain ⟨x, ⟨e⟩⟩ := hfg.2.mem_essImage ((forgetAlong L g).obj y)
    let invImage := underlyingFullyFaithful (transport L g) fun x y =>
      Localization.inverts L (weakEquivalences V) _
        ((weakEquivalence_iff _).mp (hg.1 x y))
    exact ⟨x, ⟨invImage.preimageIso e⟩⟩

set_option backward.isDefEq.respectTransparency false in
private theorem enrichedWeakEquivalenceAlong_cancel_f_of_reflection
    (reflect : ∀ {X Y : V} (a : X ⟶ Y), IsIso (L.map a) → WeakEquivalence a)
    (hf : enrichedWeakEquivalencesAlong L f) (hfg : enrichedWeakEquivalencesAlong L (f ≫ g)) :
    enrichedWeakEquivalencesAlong L g := by
  refine ⟨fun x y => ?_, ⟨fun z => ?_⟩⟩
  · obtain ⟨a, ⟨e⟩⟩ := hf.2.mem_essImage x
    obtain ⟨b, ⟨e'⟩⟩ := hf.2.mem_essImage y
    have := hf.1 a b
    have : WeakEquivalence (f.map a b ≫ g.map (f.obj a) (f.obj b)) := hfg.1 a b
    have hg : WeakEquivalence (g.map (f.obj a) (f.obj b)) :=
      weakEquivalence_of_precomp (f.map a b) (g.map (f.obj a) (f.obj b))
    let G := transport L g
    have : IsIso (G.map ((forgetAlong L f).obj a) ((forgetAlong L f).obj b)) :=
      Localization.inverts L (weakEquivalences V) _
        ((weakEquivalence_iff _).mp hg)
    exact reflect (g.map x y) (EnrichedHomTransport.localIso_of_iso G e e')
  · obtain ⟨x, ⟨e⟩⟩ := hfg.2.mem_essImage z
    exact ⟨f.obj x, ⟨e⟩⟩

theorem enrichedWeakEquivalenceAlong_cancel_f
    (hf : enrichedWeakEquivalencesAlong L f) (hfg : enrichedWeakEquivalencesAlong L (f ≫ g)) :
    enrichedWeakEquivalencesAlong L g :=
  enrichedWeakEquivalenceAlong_cancel_f_of_reflection L f g
    (fun a ha ↦ by
      let : IsIso (L.map a) := ha
      exact weakEquivalence_of_isIso_modelLocalizationMap L a) hf hfg

end AlongLocalization

variable [(weakEquivalences V).IsMonoidal]
  {C D E : EnrichedCat.{w,u,w} V} (f : C ⟶ D) (g : D ⟶ E)

theorem enrichedWeakEquivalence_cancel_g
    (hg : enrichedWeakEquivalences V g) (hfg : enrichedWeakEquivalences V (f ≫ g)) :
    enrichedWeakEquivalences V f :=
  enrichedWeakEquivalenceAlong_cancel_g (homotopyBase V) f g hg hfg

theorem enrichedWeakEquivalence_cancel_f (allCofibrant : ∀ X : V, IsCofibrant X)
    (hf : enrichedWeakEquivalences V f) (hfg : enrichedWeakEquivalences V (f ≫ g)) :
    enrichedWeakEquivalences V g := by
  apply enrichedWeakEquivalenceAlong_cancel_f_of_reflection (homotopyBase V) f g _ hf hfg
  intro X Y a ha
  let : IsIso ((weakEquivalences V).Q.map a) := ha
  exact weakEquivalence_of_localized_iso (weakEquivalences V).Q allCofibrant a

end

end HigherToposTheory.EnrichedModel
