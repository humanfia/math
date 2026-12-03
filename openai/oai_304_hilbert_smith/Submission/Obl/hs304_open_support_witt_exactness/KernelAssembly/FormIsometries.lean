-- Adapted from this LOT tree, o211, session x0753, commit 52e12159b92a, Submission/Obl/hs304_localization_witt_kernel_forms/FormIsometries.lean.
-- Original attribution comments are retained below.
import Submission.Obl.hs304_open_support_witt_exactness.KernelAssembly.Representatives

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_open_support_witt_exactness.KernelAssembly

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304WittBridge.Witt.SharedBridge

universe v u v' u'

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasBinaryBiproducts C] (D : Duality C)

local instance isometryParentAdditive : (parentDuality D).functor.Additive := D.additive
local instance isometryParentShift : (parentDuality D).functor.CommShift ℤ := D.commShift

/-- Convert an arbitrary native orthogonal decomposition into its actual isometry. -/
noncomputable def isometryOfOrthogonal {A B Z : D.Form} (h : A.IsOrthogonalSum B Z) :
    Z.Isometry (sumForm D A B) := by
  exact ⟨Classical.choose h, Classical.choose_spec h⟩

def isometryRefl (A : D.Form) : A.Isometry A :=
  sharedIsometry D (Submission.Lib.HS304CategoricalForms.Duality.Form.Isometry.refl (parentForm D A))

def isometrySymm {A B : D.Form} (e : A.Isometry B) : B.Isometry A :=
  sharedIsometry D (Submission.Lib.HS304CategoricalForms.Duality.Form.Isometry.symm _ _ (parentIsometry D e))

def isometryTrans {A B Z : D.Form} (e : A.Isometry B) (f : B.Isometry Z) :
    A.Isometry Z :=
  sharedIsometry D (Submission.Lib.HS304CategoricalForms.Duality.Form.Isometry.trans _ _ _
    (parentIsometry D e) (parentIsometry D f))

/-- An isometry on each summand gives an isometry of the orthogonal sums. -/
noncomputable def sumIsometry {A A' B B' : D.Form}
    (e : A.Isometry A') (f : B.Isometry B') :
    (sumForm D A B).Isometry (sumForm D A' B') where
  iso := biprod.mapIso e.iso f.iso
  preserves := by
    let Q := biprod.map e.iso.hom f.iso.hom
    have hQ₁ : Q ≫ biprod.fst = biprod.fst ≫ e.iso.hom := biprod.map_fst _ _
    have hQ₂ : Q ≫ biprod.snd = biprod.snd ≫ f.iso.hom := biprod.map_snd _ _
    let p₁ : A.obj ⊞ B.obj ⟶ A.obj := biprod.fst
    let p₂ : A.obj ⊞ B.obj ⟶ B.obj := biprod.snd
    let q₁ : A'.obj ⊞ B'.obj ⟶ A'.obj := biprod.fst
    let q₂ : A'.obj ⊞ B'.obj ⟶ B'.obj := biprod.snd
    change Q ≫ ((q₁ ≫ A'.pairing.hom ≫ D.map q₁) +
        (q₂ ≫ B'.pairing.hom ≫ D.map q₂)) ≫ D.map Q =
      (p₁ ≫ A.pairing.hom ≫ D.map p₁) + (p₂ ≫ B.pairing.hom ≫ D.map p₂)
    calc
      _ = ((Q ≫ q₁) ≫ A'.pairing.hom ≫ D.map (Q ≫ q₁)) +
          ((Q ≫ q₂) ≫ B'.pairing.hom ≫ D.map (Q ≫ q₂)) := by
        simp only [Preadditive.comp_add, Preadditive.add_comp, D.map_comp, Category.assoc]
      _ = _ := by
        rw [hQ₁, hQ₂, D.map_comp, D.map_comp]
        congr 1
        · simpa only [Category.assoc] using
            congrArg (fun t => p₁ ≫ t ≫ D.map p₁) e.preserves
        · simpa only [Category.assoc] using
            congrArg (fun t => p₂ ≫ t ≫ D.map p₂) f.preserves

/-- Transport neutrality with the full distinguished lagrangian triangle. -/
theorem neutralOfIsometry {A B : D.Form} (e : A.Isometry B) (hA : A.IsNeutral) :
    B.IsNeutral := by
  exact (parent_neutral_iff D B).mp
    ((parentForm D A).isNeutral_of_isometry (parentIsometry D e)
      ((parent_neutral_iff D A).mpr hA))

section Functor

variable {B : Type u'} [Category.{v'} B] [Preadditive B] [HasShift B ℤ]
  [HasZeroObject B] [∀ n : ℤ, (shiftFunctor B n).Additive]
  [Pretriangulated B] [HasBinaryBiproducts B] {E : Duality B}

/-- The native sum comparison is the actual categorical biproduct isometry. -/
noncomputable def mapSumIsometry (F : DualityFunctor D E) (hF : F.functor.Additive)
    (A A' : D.Form) :
    (F.mapForm (sumForm D A A')).Isometry (sumForm E (F.mapForm A) (F.mapForm A')) := by
  letI : (parentDuality E).functor.Additive := E.additive
  letI : (parentFunctor F).functor.Additive := hF
  let e := (parentFunctor F).mapOrthogonalIsometry (parentForm D A) (parentForm D A')
  exact ⟨e.iso, e.preserves⟩

end Functor
end Submission.Obl.hs304_open_support_witt_exactness.KernelAssembly
