module

import HigherToposTheory.Chapter5.AbelianGroupIndCompletion
import Mathlib.Algebra.Module.Rat
import Mathlib.Tactic.NormNum

/-! The ordinary Ind comparison sends a map from the integers to the rationals
to postcomposition with that same map on the restricted Yoneda presheaf. -/

open CategoryTheory Opposite Presheaf

namespace HigherToposTheory.Examples

open AbelianGroupIndCompletion

private abbrev Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
private abbrev Q : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℚ

private abbrev finiteZ : FGModuleCat.{0} ℤ := ⟨Z, show Module.Finite ℤ ℤ by infer_instance⟩

private def generatorMap (q : ℚ) : Z ⟶ Q :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ ℚ q)

private noncomputable def readGenerator
    (g : abelianGroupIndEquivalence.functor.obj Z ⟶ abelianGroupIndEquivalence.functor.obj Q) : ℚ :=
  let e := moduleIndCompInclusion ℤ
  let v := (e.inv.app Z).app (op finiteZ) (𝟙 Z)
  let w := ((Ind.inclusion (FGModuleCat.{0} ℤ)).map g).app (op finiteZ) v
  let f : Z ⟶ Q := (e.hom.app Q).app (op finiteZ) w
  f.hom (1 : ℤ)

private theorem readGenerator_map (q : ℚ) :
    readGenerator (abelianGroupIndEquivalence.functor.map (generatorMap q)) = q := by
  let e := moduleIndCompInclusion ℤ
  let v := (e.inv.app Z).app (op finiteZ) (𝟙 Z)
  have hp : (e.hom.app Z).app (op finiteZ) v = 𝟙 Z := by
    change ((e.inv.app Z ≫ e.hom.app Z).app (op finiteZ)) (𝟙 Z) = _
    have he : e.inv.app Z ≫ e.hom.app Z = 𝟙 _ := (e.app Z).inv_hom_id
    rw [he]
    rfl
  have h := congrArg (fun η ↦ η.app (op finiteZ) v) (e.hom.naturality (generatorMap q))
  change (e.hom.app Q).app (op finiteZ)
      (((Ind.inclusion (FGModuleCat.{0} ℤ)).map
        (abelianGroupIndEquivalence.functor.map (generatorMap q))).app (op finiteZ) v) =
    ((restrictedYoneda (inclusion ℤ)).map (generatorMap q)).app (op finiteZ)
      ((e.hom.app Z).app (op finiteZ) v) at h
  rw [hp] at h
  have hh := congrArg (fun f : Z ⟶ Q ↦ f.hom (1 : ℤ)) h
  exact hh.trans (LinearMap.toSpanSingleton_apply_one ℤ ℚ q)

example :
    abelianGroupIndEquivalence.functor.map (generatorMap (2 : ℚ)) ≠
      abelianGroupIndEquivalence.functor.map (generatorMap (3 : ℚ)) := by
  intro h
  have he := congrArg readGenerator h
  rw [readGenerator_map, readGenerator_map] at he
  norm_num at he

end HigherToposTheory.Examples
