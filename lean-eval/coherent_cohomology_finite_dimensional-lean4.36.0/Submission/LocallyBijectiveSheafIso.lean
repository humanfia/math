import Mathlib.Algebra.Category.ModuleCat.Sheaf

open CategoryTheory

namespace Submission.LocallyBijectiveSheafIso

noncomputable section

universe u v

variable {C : Type u} [Category C]
variable {J : GrothendieckTopology C}
variable {R : Sheaf J RingCat.{u}}

noncomputable def hom
    (P : PresheafOfModules.{v} R.obj)
    (M N : SheafOfModules.{v} R)
    (f : P ⟶ M.val) (g : P ⟶ N.val)
    [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
    [PresheafOfModules.IsLocallySurjective J f]
    [PresheafOfModules.IsLocallyInjective J f] :
    M ⟶ N :=
  ⟨(PresheafOfModules.homEquivOfIsLocallyBijective
    (f := f) N.isSheaf).symm g⟩

lemma val_hom_precomp
    (P : PresheafOfModules.{v} R.obj)
    (M N : SheafOfModules.{v} R)
    (f : P ⟶ M.val) (g : P ⟶ N.val)
    [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
    [PresheafOfModules.IsLocallySurjective J f]
    [PresheafOfModules.IsLocallyInjective J f] :
    f ≫ (hom P M N f g).val = g :=
  (PresheafOfModules.homEquivOfIsLocallyBijective
    (f := f) N.isSheaf).apply_symm_apply g

noncomputable def iso
    (P : PresheafOfModules.{v} R.obj)
    (M N : SheafOfModules.{v} R)
    (f : P ⟶ M.val) (g : P ⟶ N.val)
    [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
    [PresheafOfModules.IsLocallySurjective J f]
    [PresheafOfModules.IsLocallyInjective J f]
    [PresheafOfModules.IsLocallySurjective J g]
    [PresheafOfModules.IsLocallyInjective J g] :
    M ≅ N where
  hom := hom P M N f g
  inv := hom P N M g f
  hom_inv_id := by
    apply SheafOfModules.hom_ext
    apply (PresheafOfModules.homEquivOfIsLocallyBijective
      (f := f) M.isSheaf).injective
    change f ≫ ((hom P M N f g).val ≫ (hom P N M g f).val) =
      f ≫ 𝟙 M.val
    rw [← Category.assoc, val_hom_precomp P M N f g,
      val_hom_precomp P N M g f, Category.comp_id]
  inv_hom_id := by
    apply SheafOfModules.hom_ext
    apply (PresheafOfModules.homEquivOfIsLocallyBijective
      (f := g) N.isSheaf).injective
    change g ≫ ((hom P N M g f).val ≫ (hom P M N f g).val) =
      g ≫ 𝟙 N.val
    rw [← Category.assoc, val_hom_precomp P N M g f,
      val_hom_precomp P M N f g, Category.comp_id]

end

end Submission.LocallyBijectiveSheafIso
