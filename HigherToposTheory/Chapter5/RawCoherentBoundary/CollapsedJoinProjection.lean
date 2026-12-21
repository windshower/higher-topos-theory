module

import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import LeanFormalizations.Quasicategories.JoinInnerAnodyneExtensions

open CategoryTheory Limits SSet MorphismProperty
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace CollapsedJoinProjection

universe u

noncomputable section

private abbrev tp := SSet.stdSimplex.isTerminalObj₀.{u}

abbrev collapse {A B : SSet.{u}} (i : A ⟶ B) : SSet.{u} :=
  pushout i (tp.from A)

def map {A B A' B' : SSet.{u}} {i : A ⟶ B} {i' : A' ⟶ B'}
    (a : A ⟶ A') (b : B ⟶ B') (h : i ≫ b = a ≫ i') :
    collapse i ⟶ collapse i' :=
  pushout.map i (tp.from A) i' (tp.from A') b (𝟙 _) a h
    (tp.hom_ext _ _)

@[reassoc]
theorem inl_map {A B A' B' : SSet.{u}} {i : A ⟶ B} {i' : A' ⟶ B'}
    (a : A ⟶ A') (b : B ⟶ B') (h : i ≫ b = a ≫ i') :
    pushout.inl i (tp.from A) ≫ map a b h = b ≫ pushout.inl i' (tp.from A') := by
  simp [map]

@[reassoc]
theorem inr_map {A B A' B' : SSet.{u}} {i : A ⟶ B} {i' : A' ⟶ B'}
    (a : A ⟶ A') (b : B ⟶ B') (h : i ≫ b = a ≫ i') :
    pushout.inr i (tp.from A) ≫ map a b h = pushout.inr i' (tp.from A') := by
  simp [map]

/-- With a fixed base, the induced map after collapse is a cobase change. -/
theorem isPushout_map_fixed {A B C : SSet.{u}} {i : A ⟶ B} {i' : A ⟶ C}
    (j : B ⟶ C) (h : i ≫ j = i') :
    IsPushout j (pushout.inl i (tp.from A)) (pushout.inl i' (tp.from A))
      (map (𝟙 A) j (h.trans (Category.id_comp _).symm)) := by
  subst i'
  let left := IsPushout.of_hasPushout i (tp.from A)
  let outer := IsPushout.of_hasPushout (i ≫ j) (tp.from A)
  have hp := outer.of_left' left
  have h' : left.desc (j ≫ pushout.inl (i ≫ j) (tp.from A))
      (pushout.inr (i ≫ j) (tp.from A)) ((Category.assoc _ _ _).symm.trans outer.w) =
        map (𝟙 A) j (i' := i ≫ j) (Category.id_comp _).symm := by
    apply left.hom_ext
    · rw [left.inl_desc, inl_map]
    · rw [left.inr_desc, inr_map]
  exact h' ▸ hp

theorem innerAnodyne_map_fixed {A B C : SSet.{u}} {i : A ⟶ B} {i' : A ⟶ C}
    (j : B ⟶ C) (h : i ≫ j = i') (hj : innerAnodyneExtensions j) :
    innerAnodyneExtensions (map (𝟙 A) j (h.trans (Category.id_comp _).symm)) :=
  innerAnodyneExtensions.of_isPushout (isPushout_map_fixed j h).flip hj

/-- Collapse the two rows of bases of a pushout, when the new piece and
its overlap use the same smaller base. -/
theorem isPushout_collapse
    {A B W X Y Z : SSet.{u}}
    (aW : A ⟶ W) (aX : A ⟶ X) (aY : B ⟶ Y) (aZ : B ⟶ Z) (c : A ⟶ B)
    {i : W ⟶ X} {j : W ⟶ Y} {k : X ⟶ Z} {l : Y ⟶ Z}
    (po : IsPushout i j k l)
    (hi : aW ≫ i = aX) (hj : aW ≫ j = c ≫ aY)
    (hk : aX ≫ k = c ≫ aZ) (hl : aY ≫ l = aZ) :
    IsPushout (map (𝟙 A) i (hi.trans (Category.id_comp _).symm)) (map c j hj)
      (map c k hk) (map (𝟙 B) l (hl.trans (Category.id_comp _).symm)) := by
  let i' := map (𝟙 A) i (hi.trans (Category.id_comp _).symm)
  let j' := map c j hj
  let k' := map c k hk
  let l' := map (𝟙 B) l (hl.trans (Category.id_comp _).symm)
  let ιW := pushout.inl aW (tp.from A)
  let ιX := pushout.inl aX (tp.from A)
  let ιY := pushout.inl aY (tp.from B)
  let ιZ := pushout.inl aZ (tp.from B)
  let pW := pushout.inr aW (tp.from A)
  let pX := pushout.inr aX (tp.from A)
  let pY := pushout.inr aY (tp.from B)
  let pZ := pushout.inr aZ (tp.from B)
  have iι : ιW ≫ i' = i ≫ ιX := inl_map ..
  have jι : ιW ≫ j' = j ≫ ιY := inl_map ..
  have kι : ιX ≫ k' = k ≫ ιZ := inl_map ..
  have lι : ιY ≫ l' = l ≫ ιZ := inl_map ..
  have ip : pW ≫ i' = pX := inr_map ..
  have jp : pW ≫ j' = pY := inr_map ..
  have kp : pX ≫ k' = pZ := inr_map ..
  have lp : pY ≫ l' = pZ := inr_map ..
  have cY : aY ≫ ιY = tp.from B ≫ pY := pushout.condition
  have homW {T : SSet.{u}} {u v : collapse aW ⟶ T}
      (h₁ : ιW ≫ u = ιW ≫ v) (h₂ : pW ≫ u = pW ≫ v) : u = v :=
    pushout.hom_ext h₁ h₂
  have hcomm : i' ≫ k' = j' ≫ l' := by
    apply homW
    · rw [← Category.assoc, iι, Category.assoc, kι, ← Category.assoc i, po.w,
        Category.assoc, ← lι, ← Category.assoc, ← jι, Category.assoc]
    · rw [← Category.assoc, ip, kp, ← Category.assoc, jp, lp]
  change IsPushout i' j' k' l'
  refine IsPushout.of_isColimit' ⟨hcomm⟩ (PushoutCocone.IsColimit.mk hcomm (fun s ↦ ?_) ?_ ?_ ?_)
  · have hh : i ≫ ιX ≫ s.inl = j ≫ ιY ≫ s.inr := by
      rw [← Category.assoc, ← iι, Category.assoc, s.condition,
        ← Category.assoc, jι, Category.assoc]
    let med := po.desc (ιX ≫ s.inl) (ιY ≫ s.inr) hh
    exact pushout.desc med (pY ≫ s.inr) (by
      rw [← hl, Category.assoc, po.inr_desc, ← Category.assoc, cY, Category.assoc])
  · intro s
    apply pushout.hom_ext
    · change ιX ≫ k' ≫ _ = _
      rw [← Category.assoc, kι, Category.assoc, pushout.inl_desc, po.inl_desc]
    · change pX ≫ k' ≫ _ = _
      rw [← Category.assoc, kp, pushout.inr_desc, ← jp, Category.assoc, ← s.condition,
        ← Category.assoc, ip]
  · intro s
    apply pushout.hom_ext
    · change ιY ≫ l' ≫ _ = _
      rw [← Category.assoc, lι, Category.assoc, pushout.inl_desc, po.inr_desc]
    · change pY ≫ l' ≫ _ = _
      rw [← Category.assoc, lp, pushout.inr_desc]
  · intro s x hx hy
    apply pushout.hom_ext
    · apply po.hom_ext
      · change k ≫ ιZ ≫ x = _
        rw [← Category.assoc k ιZ, ← kι, Category.assoc, hx, pushout.inl_desc, po.inl_desc]
      · change l ≫ ιZ ≫ x = _
        rw [← Category.assoc l ιZ, ← lι, Category.assoc, hy, pushout.inl_desc, po.inr_desc]
    · change pZ ≫ x = _
      rw [← lp, Category.assoc, hy, pushout.inr_desc]


/-- Collapsing the common base of a square with monic pushout union gives
a monomorphism. The pushout-union hypothesis identifies the intersection. -/
theorem mono_collapse_of_union
    {A B X Y Z : SSet.{u}} {i : A ⟶ X} {c : A ⟶ B}
    {b : X ⟶ Z} {a : B ⟶ Z} {v : X ⟶ Y} {j : B ⟶ Y}
    (h : IsPushout i c b a) (w : Z ⟶ Y) [Mono w] (hw : a ≫ w = j) (hv : b ≫ w = v)
    (comm : i ≫ v = c ≫ j) : Mono (map c v comm) := by
  let d : Z ⟶ collapse i :=
    h.desc (pushout.inl i (tp.from A)) (tp.from B ≫ pushout.inr i (tp.from A)) (by
      rw [← Category.assoc, tp.hom_ext (c ≫ _) (tp.from A), pushout.condition])
  have hd : IsPushout a (tp.from B) d (pushout.inr i (tp.from A)) := by
    have ho : IsPushout i (c ≫ tp.from B) (b ≫ d) (pushout.inr i (tp.from A)) := by
      rw [tp.hom_ext (c ≫ _) (tp.from A), h.inl_desc]
      exact IsPushout.of_hasPushout i (tp.from A)
    exact ho.of_top (h.inr_desc _ _ _) h
  let t := map c v comm
  have ht : w ≫ pushout.inl j (tp.from B) = d ≫ t := by
    apply h.hom_ext
    · rw [← Category.assoc, hv, ← Category.assoc, h.inl_desc, inl_map]
    · rw [← Category.assoc, hw, pushout.condition, ← Category.assoc, h.inr_desc, Category.assoc, inr_map]
  have hp : IsPushout w d (pushout.inl j (tp.from B)) t := by
    refine (show IsPushout (a ≫ w) (tp.from B) (pushout.inl j (tp.from B))
      (pushout.inr i (tp.from A) ≫ t) by
        rw [hw, inr_map]
        exact IsPushout.of_hasPushout j (tp.from B)).of_left ht hd
  exact (monomorphisms SSet.{u}).of_isPushout hp.flip (inferInstance : Mono w)

/-- Replacing a base by a pushout along its defining union leaves the
collapsed object unchanged. -/
theorem isPushout_of_collapse_base_union
    {A B X W : SSet.{u}} {i : A ⟶ X} {c : A ⟶ B}
    {b : X ⟶ W} {a : B ⟶ W} (h : IsPushout i c b a) :
    IsPushout a (tp.from B)
      (h.desc (pushout.inl i (tp.from A)) (tp.from B ≫ pushout.inr i (tp.from A)) (by
        rw [← Category.assoc, tp.hom_ext (c ≫ _) (tp.from A), pushout.condition]))
      (pushout.inr i (tp.from A)) := by
  let d : W ⟶ collapse i :=
    h.desc (pushout.inl i (tp.from A)) (tp.from B ≫ pushout.inr i (tp.from A)) (by
      rw [← Category.assoc, tp.hom_ext (c ≫ _) (tp.from A), pushout.condition])
  have ho : IsPushout i (c ≫ tp.from B) (b ≫ d) (pushout.inr i (tp.from A)) := by
    rw [tp.hom_ext (c ≫ _) (tp.from A), h.inl_desc]
    exact IsPushout.of_hasPushout i (tp.from A)
  exact ho.of_top (h.inr_desc _ _ _) h

/-- In a collapsed pushout, replace an overlap consisting of a smaller
piece union the pure base by the collapse of the smaller piece. -/
theorem isPushout_collapse_overlap_union
    {A B X W E C T : SSet.{u}} {i : A ⟶ X} {c : A ⟶ B}
    {b : X ⟶ W} {a : B ⟶ W} (h : IsPushout i c b a)
    (e : B ⟶ E) (s : B ⟶ C) (t : B ⟶ T)
    {f : W ⟶ E} {g : W ⟶ C} {j : E ⟶ T} {k : C ⟶ T}
    (po : IsPushout f g j k) (hf : a ≫ f = e) (hg : a ≫ g = s)
    (hj : e ≫ j = t) (hk : s ≫ k = t)
    (hX : i ≫ (b ≫ f) = c ≫ e) (hY : i ≫ (b ≫ g) = c ≫ s) :
    IsPushout (map c (b ≫ f) hX) (map c (b ≫ g) hY)
      (map (𝟙 B) j (hj.trans (Category.id_comp _).symm))
      (map (𝟙 B) k (hk.trans (Category.id_comp _).symm)) := by
  let h' := isPushout_of_collapse_base_union h
  let p := isPushout_collapse a e s t (𝟙 B) po hf
    (hg.trans (Category.id_comp _).symm) (hj.trans (Category.id_comp _).symm) hk
  let u := h'.isoPushout
  let F := map c (b ≫ f) hX
  let G := map c (b ≫ g) hY
  have hF : u.inv ≫ F = map (𝟙 B) f (hf.trans (Category.id_comp _).symm) := by
    apply pushout.hom_ext
    · rw [← Category.assoc, h'.inl_isoPushout_inv, inl_map]
      apply h.hom_ext
      · rw [← Category.assoc b, show b ≫ _ = pushout.inl i (tp.from A) from h.inl_desc .., inl_map, Category.assoc]
      · rw [← Category.assoc a, show a ≫ _ = tp.from B ≫ pushout.inr i (tp.from A) from h.inr_desc ..,
          Category.assoc, inr_map, ← Category.assoc, hf, pushout.condition]
    · rw [← Category.assoc, h'.inr_isoPushout_inv, inr_map, inr_map]
  have hG : u.inv ≫ G = map (𝟙 B) g (hg.trans (Category.id_comp _).symm) := by
    apply pushout.hom_ext
    · rw [← Category.assoc, h'.inl_isoPushout_inv, inl_map]
      apply h.hom_ext
      · rw [← Category.assoc b, show b ≫ _ = pushout.inl i (tp.from A) from h.inl_desc .., inl_map, Category.assoc]
      · rw [← Category.assoc a, show a ≫ _ = tp.from B ≫ pushout.inr i (tp.from A) from h.inr_desc ..,
          Category.assoc, inr_map, ← Category.assoc, hg, pushout.condition]
    · rw [← Category.assoc, h'.inr_isoPushout_inv, inr_map, inr_map]
  exact p.of_iso u.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simpa only [Iso.refl_hom, Category.comp_id, Iso.symm_hom] using hF.symm)
    (by simpa only [Iso.refl_hom, Category.comp_id, Iso.symm_hom] using hG.symm)
    (by simp) (by simp)

end

end CollapsedJoinProjection
