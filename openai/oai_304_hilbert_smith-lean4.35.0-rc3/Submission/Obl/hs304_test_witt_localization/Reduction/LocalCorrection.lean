-- Adapted from LOT tree oai_304_hilbert_smith, obligation o238, session x0851,
-- commit d8a80319012a12eaf8b3472bda8bc7309a5ba842, file Submission/Obl/hs304_localization_sublagrangian_reduction/LocalCorrection.lean.
-- Original same-tree source credits below are retained unchanged.
import Submission.Obl.hs304_shift_dense_double_relation_reflection.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_test_witt_localization.Reduction

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_shift_dense_double_relation_reflection

universe u v u' v'

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  {B : Type u'} [Category.{v'} B] [Preadditive B] [HasShift B ℤ]
  {D : Duality C} {E : Duality B}

/-- The coherent duality comparison carries a killed arrow to a killed dual arrow. -/
theorem map_dual_zero (F : DualityFunctor D E) {X Y : C} (f : X ⟶ Y)
    (hf : F.functor.map f = 0) : F.functor.map (D.map f) = 0 := by
  apply (cancel_mono (F.compare X).hom).mp
  rw [F.naturality f, hf, Dual.map_zero', comp_zero, zero_comp]

variable [Linear ℚ C]

-- Scalar kernel stability also appears in same-tree o185, session x0669,
-- SymmetricRoofs.lean (commit 4ecd9e8). It needs no target scalar structure.
theorem map_rat_smul_zero (F : C ⥤ B) [F.Additive] {X Y : C}
    (f : X ⟶ Y) (hf : F.map f = 0) (r : ℚ) : F.map (r • f) = 0 := by
  have hr : r • f = (r • 𝟙 X) ≫ f := by
    simp only [Linear.smul_comp, Category.id_comp]
  rw [hr, F.map_comp, hf, comp_zero]

/-- The half-correction is zero on the localized isotropic inclusion.
Epimorphicity of the localized third arrow is the split-lagrangian input. -/
theorem map_inclusion_correction_zero (F : DualityFunctor D E) [F.functor.Additive]
    {L A M : C} (i : L ⟶ A) (j : A ⟶ M) [Epi (F.functor.map j)]
    (h : M ⟶ D.obj A) (u : A ⟶ D.obj A)
    (hju : j ≫ h = u) (hiu : i ≫ u = 0)
    (hus : u = (D.eta A).hom ≫ D.map u) :
    F.functor.map (i ≫ ((-1 / 2 : ℚ) • ((D.eta A).hom ≫ D.map h))) = 0 := by
  have hui : u ≫ D.map i = 0 := by
    calc
      _ = (D.eta A).hom ≫ D.map (i ≫ u) := by
        rw [D.map_comp, ← Category.assoc, ← hus]
      _ = 0 := by rw [hiu, Dual.map_zero', comp_zero]
  have hhi : F.functor.map (h ≫ D.map i) = 0 := by
    apply (cancel_epi (F.functor.map j)).mp
    rw [← F.functor.map_comp, ← Category.assoc, hju, hui,
      Functor.map_zero, comp_zero]
  have hz : F.functor.map (i ≫ (D.eta A).hom ≫ D.map h) = 0 := by
    rw [← Category.assoc, Dual.bidual_naturality, Category.assoc, ← D.map_comp,
      F.functor.map_comp, map_dual_zero F _ hhi, comp_zero]
  rw [Linear.comp_smul]
  exact map_rat_smul_zero F.functor _ hz _

omit [HasShift C ℤ] [Linear ℚ C] in
/-- The explicit inverse of a square-zero perturbation of the identity. -/
def squareZeroIso {X : B} (z : X ⟶ X) (hz : z ≫ z = 0) : X ≅ X where
  hom := 𝟙 X + z
  inv := 𝟙 X - z
  hom_inv_id := by
    simp only [Preadditive.add_comp, Preadditive.comp_sub, Category.comp_id,
      Category.id_comp, hz]
    abel
  inv_hom_id := by
    simp only [Preadditive.sub_comp, Preadditive.comp_add, Category.comp_id,
      Category.id_comp, hz]
    abel

/-- The corrected comparison is still inverted: its change is a square-zero
perturbation after the original comparison has been inverted. -/
theorem map_half_correction_isIso (F : DualityFunctor D E) [F.functor.Additive]
    {L A M N : C} (i : L ⟶ A) (j : A ⟶ M) [Epi (F.functor.map j)]
    (a : L ⟶ D.obj M) (r : D.obj M ⟶ N) (f : A ⟶ N)
    [IsIso (F.functor.map a)] [IsIso (F.functor.map f)]
    (har : a ≫ r = i ≫ f)
    (h : M ⟶ D.obj A) (u : A ⟶ D.obj A)
    (hju : j ≫ h = u) (hiu : i ≫ u = 0)
    (hus : u = (D.eta A).hom ≫ D.map u) :
    IsIso (F.functor.map (f + ((-1 / 2 : ℚ) • ((D.eta A).hom ≫ D.map h)) ≫ r)) := by
  let g : A ⟶ D.obj M := (-1 / 2 : ℚ) • ((D.eta A).hom ≫ D.map h)
  have hig : F.functor.map (i ≫ g) = 0 :=
    map_inclusion_correction_zero F i j h u hju hiu hus
  let e := asIso (F.functor.map a)
  have hr : F.functor.map r = e.inv ≫ F.functor.map i ≫ F.functor.map f := by
    apply (cancel_epi e.hom).mp
    change F.functor.map a ≫ F.functor.map r =
      e.hom ≫ e.inv ≫ F.functor.map i ≫ F.functor.map f
    rw [Iso.hom_inv_id_assoc, ← F.functor.map_comp, har, F.functor.map_comp]
  let z : F.functor.obj A ⟶ F.functor.obj A :=
    F.functor.map g ≫ e.inv ≫ F.functor.map i
  have hzz : z ≫ z = 0 := by
    calc
      _ = F.functor.map g ≫ e.inv ≫ F.functor.map (i ≫ g) ≫ e.inv ≫
          F.functor.map i := by simp only [z, F.functor.map_comp, Category.assoc]
      _ = 0 := by rw [hig]; simp only [comp_zero, zero_comp]
  have heq : F.functor.map (f + g ≫ r) = (squareZeroIso z hzz).hom ≫ F.functor.map f := by
    rw [Functor.map_add, F.functor.map_comp, hr]
    simp only [squareZeroIso, z, Preadditive.add_comp, Category.id_comp, Category.assoc]
  change IsIso (F.functor.map (f + g ≫ r))
  rw [heq]
  infer_instance

end Submission.Obl.hs304_test_witt_localization.Reduction
