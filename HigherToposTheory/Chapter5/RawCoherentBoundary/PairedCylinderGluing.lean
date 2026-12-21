module

import HigherToposTheory.Chapter5.CoherentBoundaryHomotopy
import LeanFormalizations.Quasicategories.CategoricalGluing
import LeanFormalizations.Quasicategories.CategoricalPushoutSpanEquivalences

/-!
Two extensions across the same categorical equivalence give a relative
cylinder if their restrictions factor through a single common base. The
second lemma replaces a common part of that base by geometric cylinder
labels (after passage to collapsed cones).
-/

open CategoryTheory HigherToposTheory Limits MorphismProperty SSet
open HigherToposTheory.CoherentBoundaryHomotopy
open LeanFormalizations.Quasicategories

namespace PairedCylinderGluing

universe u

noncomputable section

/-- Attach the same categorical trivial cofibration twice over a common base. -/
theorem of_two_attachments
    {A Δ S L B D : SSet.{u}} (i : A ⟶ Δ) (j : S ⟶ L)
    (hj : innerAnodyneExtensions j) (a : Δ ⟶ L) (v : L ⟶ Δ) (ha : a ≫ v = 𝟙 _)
    (b : A ⟶ S) (hb : b ≫ j = i ≫ a)
    (p : B ⟶ Δ) (hp : categoricalEquivalences p) (k : B ⟶ D)
    (u₀ u₁ : S ⟶ B) (h₀ : u₀ ≫ p = j ≫ v) (h₁ : u₁ ≫ p = j ≫ v)
    (hb' : b ≫ u₀ = b ≫ u₁)
    (f g : L ⟶ D) (hf : u₀ ≫ k = j ≫ f) (hg : u₁ ≫ k = j ≫ g) :
    RelativeLeftHomotopy categoricalEquivalences i (i ≫ a ≫ f) (a ≫ f) (a ≫ g) := by
  let T₀ := pushout j u₀
  let l₀ : L ⟶ T₀ := pushout.inl j u₀
  let k₀ : B ⟶ T₀ := pushout.inr j u₀
  let T₁ := pushout j (u₁ ≫ k₀)
  let l₁ : L ⟶ T₁ := pushout.inl j (u₁ ≫ k₀)
  let k₁ : T₀ ⟶ T₁ := pushout.inr j (u₁ ≫ k₀)
  have square₀ : j ≫ l₀ = u₀ ≫ k₀ := pushout.condition
  have square₁ : j ≫ l₁ = u₁ ≫ k₀ ≫ k₁ := by
    rw [← Category.assoc]
    exact pushout.condition
  let p₀ : T₀ ⟶ Δ := pushout.desc v p h₀.symm
  have hk₀ : k₀ ≫ p₀ = p := pushout.inr_desc ..
  have hl₀ : l₀ ≫ p₀ = v := pushout.inl_desc ..
  let p₁ : T₁ ⟶ Δ := pushout.desc v p₀
    ((by rw [Category.assoc, hk₀, h₁]) : j ≫ v = (u₁ ≫ k₀) ≫ p₀)
  have hk₁ : k₁ ≫ p₁ = p₀ := pushout.inr_desc ..
  have hl₁ : l₁ ≫ p₁ = v := pushout.inl_desc ..
  have w₀ : categoricalEquivalences k₀ :=
    (innerAnodyneExtensions.of_isPushout (IsPushout.of_hasPushout j u₀).flip hj).categoricalEquivalence
  have w₁ : categoricalEquivalences k₁ :=
    (innerAnodyneExtensions.of_isPushout (IsPushout.of_hasPushout j (u₁ ≫ k₀)).flip hj).categoricalEquivalence
  have wp₀ := categoricalEquivalences.of_precomp k₀ p₀ w₀ (hk₀.symm ▸ hp)
  have wp₁ := categoricalEquivalences.of_precomp k₁ p₁ w₁ (hk₁.symm ▸ wp₀)
  let H₀ : T₀ ⟶ D := pushout.desc f k hf.symm
  have hkH₀ : k₀ ≫ H₀ = k := pushout.inr_desc ..
  have hlH₀ : l₀ ≫ H₀ = f := pushout.inl_desc ..
  let H₁ : T₁ ⟶ D := pushout.desc g H₀
    ((by rw [Category.assoc, hkH₀, hg]) : j ≫ g = (u₁ ≫ k₀) ≫ H₀)
  have hkH₁ : k₁ ≫ H₁ = H₀ := pushout.inr_desc ..
  have hlH₁ : l₁ ≫ H₁ = g := pushout.inl_desc ..
  let Q : HomotopicalAlgebra.Precylinder Δ :=
    { I := T₁
      i₀ := a ≫ l₀ ≫ k₁
      i₁ := a ≫ l₁
      π := p₁
      i₀_π := by rw [Category.assoc, Category.assoc, hk₁, hl₀, ha]
      i₁_π := by rw [Category.assoc, hl₁, ha] }
  let H : Q.LeftHomotopy (a ≫ f) (a ≫ g) :=
    { h := H₁
      h₀ := by change (a ≫ l₀ ≫ k₁) ≫ H₁ = _; rw [Category.assoc, Category.assoc, hkH₁, hlH₀]
      h₁ := by change (a ≫ l₁) ≫ H₁ = _; rw [Category.assoc, hlH₁] }
  have hleft : i ≫ Q.i₀ = b ≫ u₀ ≫ k₀ ≫ k₁ := by
    change i ≫ a ≫ l₀ ≫ k₁ = _
    rw [← Category.assoc i a, ← hb, Category.assoc, ← Category.assoc j l₀, square₀,
      Category.assoc]
  have hright : i ≫ Q.i₁ = b ≫ u₀ ≫ k₀ ≫ k₁ := by
    change i ≫ a ≫ l₁ = _
    rw [← Category.assoc i a, ← hb, Category.assoc, square₁, ← Category.assoc b u₁,
      ← hb', Category.assoc]
  refine ⟨Q, b ≫ u₀ ≫ k₀ ≫ k₁, H, wp₁, hleft, hright, ?_⟩
  rw [← hleft, Category.assoc, H.h₀]

set_option maxHeartbeats 1000000 in
/-- In the common base, replace the cone of each endpoint label by the
cone of a given geometric cylinder, gluing through the fixed restriction. -/
theorem of_replaced_subobject
    {A Δ U E F X L D : SSet.{u}}
    (s : U ⟶ X) [Mono s] (e : U ⟶ E) (q : U ⟶ F)
    (r₀ r₁ : E ⟶ F) (hr₀ : e ≫ r₀ = q) (hr₁ : e ≫ r₁ = q)
    (wr₀ : categoricalEquivalences r₀)
    {x : X ⟶ L} {y : E ⟶ L} (hxy : s ≫ x = e ≫ y)
    (hj : innerAnodyneExtensions (pushout.desc x y hxy))
    (i : A ⟶ Δ) (a : Δ ⟶ L) (v : L ⟶ Δ)
    (hv : categoricalEquivalences v) (ha : a ≫ v = 𝟙 _)
    (b : A ⟶ X) (hb : b ≫ x = i ≫ a)
    (z : F ⟶ Δ) (hz₀ : r₀ ≫ z = y ≫ v) (hz₁ : r₁ ≫ z = y ≫ v)
    (k : F ⟶ D) (t : X ⟶ D) (ht : s ≫ t = q ≫ k)
    (f g : L ⟶ D)
    (hxf : x ≫ f = t) (hxg : x ≫ g = t)
    (hyf : y ≫ f = r₀ ≫ k) (hyg : y ≫ g = r₁ ≫ k) :
    RelativeLeftHomotopy categoricalEquivalences i (i ≫ a ≫ f) (a ≫ f) (a ≫ g) := by
  let j := pushout.desc x y hxy
  have j_inl : pushout.inl s e ≫ j = x := pushout.inl_desc ..
  have j_inr : pushout.inr s e ≫ j = y := pushout.inr_desc ..
  let X₀ := pushout s e
  let X₁ := pushout s q
  let b' : A ⟶ X₀ := b ≫ pushout.inl s e
  let z' : X₁ ⟶ Δ := pushout.desc (x ≫ v) z (by
    rw [← Category.assoc, hxy, Category.assoc, ← hz₀, ← Category.assoc e r₀, hr₀])
  let t' : X₁ ⟶ D := pushout.desc t k ht
  let u (r : E ⟶ F) (h : e ≫ r = q) : X₀ ⟶ X₁ :=
    pushout.map s e s q (𝟙 X) r (𝟙 U) (by simp) (by simpa only [Category.id_comp] using h)
  have u_inl (r : E ⟶ F) (h : e ≫ r = q) :
      pushout.inl s e ≫ u r h = pushout.inl s q := by simp [u]
  have u_inr (r : E ⟶ F) (h : e ≫ r = q) :
      pushout.inr s e ≫ u r h = r ≫ pushout.inr s q := by simp [u]
  have w₀ : categoricalEquivalences (u r₀ hr₀) := by
    subst q
    exact categoricalEquivalences_pushout_changeRight s e r₀ wr₀
  have uz (r : E ⟶ F) (h : e ≫ r = q) (hr : r ≫ z = y ≫ v) : u r h ≫ z' = j ≫ v := by
    apply pushout.hom_ext
    · rw [← Category.assoc, u_inl r h, pushout.inl_desc, ← Category.assoc, j_inl]
    · rw [← Category.assoc, u_inr r h, Category.assoc, pushout.inr_desc, hr,
        ← Category.assoc, j_inr]
  have ut (r : E ⟶ F) (h : e ≫ r = q) (G : L ⟶ D) (hG : x ≫ G = t)
      (hG' : y ≫ G = r ≫ k) : u r h ≫ t' = j ≫ G := by
    apply pushout.hom_ext
    · rw [← Category.assoc, u_inl r h, pushout.inl_desc, ← Category.assoc, j_inl, hG]
    · rw [← Category.assoc, u_inr r h, Category.assoc, pushout.inr_desc, ← Category.assoc,
        j_inr, hG']
  have wz := categoricalEquivalences.of_precomp _ _ w₀
    ((uz r₀ hr₀ hz₀).symm ▸ categoricalEquivalences.comp_mem _ _ hj.categoricalEquivalence hv)
  have hb' : b' ≫ j = i ≫ a := by
    change (b ≫ pushout.inl s e) ≫ pushout.desc x y hxy = _
    rw [Category.assoc, pushout.inl_desc, hb]
  have heq : b' ≫ u r₀ hr₀ = b' ≫ u r₁ hr₁ := by
    change (b ≫ pushout.inl s e) ≫ _ = (b ≫ pushout.inl s e) ≫ _
    simp only [Category.assoc, u_inl]
  exact of_two_attachments i j hj a v ha b' hb' z' wz t' _ _ (uz r₀ hr₀ hz₀)
    (uz r₁ hr₁ hz₁) heq f g (ut r₀ hr₀ f hxf hyf) (ut r₁ hr₁ g hxg hyg)

end

end PairedCylinderGluing
