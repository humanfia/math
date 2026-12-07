-- Adapted from LOT tree oai_304_hilbert_smith, obligation o238, session x0851,
-- commit d8a80319012a12eaf8b3472bda8bc7309a5ba842, file Submission/Obl/hs304_localization_sublagrangian_reduction/HalfCorrection.lean.
-- Original same-tree source credits below are retained unchanged.
import Submission.Obl.hs304_shift_dense_double_relation_reflection.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Submission.Lib.HS304WittBridge
import Submission.Lib.HS304CategoricalForms.CategoricalOrthogonality

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_test_witt_localization.Reduction

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_shift_dense_double_relation_reflection
open Submission.Lib.HS304WittBridge.Witt.SharedBridge
open scoped Submission.Lib.HS304WittBridge.Witt.SharedBridge

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  {D : Duality C}

-- The cross transpose calculation follows the same-tree o185 helper
-- cross_transpose_transpose, session x0669, commit 4ecd9e8,
-- Submission/Obl/hs304_open_support_witt_exactness/SelfdualTriangles.lean.
theorem cross_transpose_involutive {X Y : C} (h : X ⟶ D.obj Y) :
    (D.eta X).hom ≫ D.map ((D.eta Y).hom ≫ D.map h) = h := by
  rw [D.map_comp, ← Category.assoc, ← Dual.bidual_naturality D h,
    Category.assoc, D.coherence]
  exact Category.comp_id h

theorem pullback_pairing_symmetric (N : D.Form) {X : C} (f : X ⟶ N.obj) :
    f ≫ N.pairing.hom ≫ D.map f =
      (D.eta X).hom ≫ D.map (f ≫ N.pairing.hom ≫ D.map f) := by
  exact (parentForm D N).cross_transpose f f

theorem pairing_defect_symmetric (A N : D.Form) (f : A.obj ⟶ N.obj) :
    f ≫ N.pairing.hom ≫ D.map f - A.pairing.hom =
      (D.eta A.obj).hom ≫
        D.map (f ≫ N.pairing.hom ≫ D.map f - A.pairing.hom) := by
  rw [Dual.map_sub', Preadditive.comp_sub,
    ← pullback_pairing_symmetric N f, ← A.symmetric]

/-- The other pairing square follows from symmetry and the second square. -/
theorem comparison_other_square (N : D.Form) {A M : C}
    (f : A ⟶ N.obj) (r : D.obj M ⟶ N.obj) (j : A ⟶ M)
    (hfr : f ≫ N.pairing.hom ≫ D.map r = j ≫ (D.eta M).hom) :
    r ≫ N.pairing.hom ≫ D.map f = D.map j := by
  calc
    _ = (D.eta (D.obj M)).hom ≫
        D.map (f ≫ N.pairing.hom ≫ D.map r) := (parentForm D N).cross_transpose f r
    _ = D.map j := by
      rw [hfr, D.map_comp, ← Category.assoc, D.coherence]
      exact Category.id_comp (D.map j)

/-- The comparison defect vanishes on the isotropic source object. -/
theorem pairing_defect_on_inclusion (A N : D.Form) {L M : C}
    (i : L ⟶ A.obj) (a : L ⟶ D.obj M)
    (f : A.obj ⟶ N.obj) (r : D.obj M ⟶ N.obj) (j : A.obj ⟶ M)
    (hif : i ≫ f = a ≫ r)
    (hfr : f ≫ N.pairing.hom ≫ D.map r = j ≫ (D.eta M).hom)
    (ha : a ≫ D.map j = i ≫ A.pairing.hom) :
    i ≫ (f ≫ N.pairing.hom ≫ D.map f - A.pairing.hom) = 0 := by
  have hrf := comparison_other_square N f r j hfr
  rw [Preadditive.comp_sub, ← Category.assoc i f, hif, Category.assoc,
    hrf, ha, sub_self]

variable [Linear ℚ C]

theorem dual_map_rat_smul {X Y : C} (r : ℚ) (f : X ⟶ Y) :
    D.map (r • f) = r • D.map f := by
  let μ : (X ⟶ Y) →+ (D.obj Y ⟶ D.obj X) := {
    toFun := D.map
    map_zero' := Dual.map_zero' D
    map_add' := Dual.map_add' D }
  exact μ.toRatLinearMap.map_smul r f

/-- A factorization of the pairing defect through the third object can be
removed by changing the comparison through an isotropic inclusion. -/
theorem half_correction_pairing (A N : D.Form) {M : C}
    (f : A.obj ⟶ N.obj) (r : D.obj M ⟶ N.obj) (j : A.obj ⟶ M)
    (h : M ⟶ D.obj A.obj)
    (hu : j ≫ h = f ≫ N.pairing.hom ≫ D.map f - A.pairing.hom)
    (hrf : r ≫ N.pairing.hom ≫ D.map f = D.map j)
    (hfr : f ≫ N.pairing.hom ≫ D.map r = j ≫ (D.eta M).hom)
    (hrr : r ≫ N.pairing.hom ≫ D.map r = 0) :
    let g := (-1 / 2 : ℚ) • ((D.eta A.obj).hom ≫ D.map h)
    (f + g ≫ r) ≫ N.pairing.hom ≫ D.map (f + g ≫ r) = A.pairing.hom := by
  let u := f ≫ N.pairing.hom ≫ D.map f - A.pairing.hom
  have hus : u = (D.eta A.obj).hom ≫ D.map u := by
    dsimp only [u]
    rw [Dual.map_sub', Preadditive.comp_sub,
      ← pullback_pairing_symmetric N f, ← A.symmetric]
  let g := (-1 / 2 : ℚ) • ((D.eta A.obj).hom ≫ D.map h)
  have hgj : g ≫ D.map j = (-1 / 2 : ℚ) • u := by
    dsimp only [g]
    rw [Linear.smul_comp, Category.assoc, ← D.map_comp, hu, ← hus]
  have hjg : j ≫ (D.eta M).hom ≫ D.map g = (-1 / 2 : ℚ) • u := by
    dsimp only [g]
    rw [dual_map_rat_smul, Linear.comp_smul, Linear.comp_smul,
      cross_transpose_involutive, hu]
  have hcross₁ : (g ≫ r) ≫ N.pairing.hom ≫ D.map f = (-1 / 2 : ℚ) • u := by
    simpa only [Category.assoc, hrf] using hgj
  have hcross₂ : f ≫ N.pairing.hom ≫ D.map (g ≫ r) = (-1 / 2 : ℚ) • u := by
    calc
      _ = (f ≫ N.pairing.hom ≫ D.map r) ≫ D.map g := by
        simp only [D.map_comp, Category.assoc]
      _ = _ := by simpa only [hfr, Category.assoc] using hjg
  have hquad : (g ≫ r) ≫ N.pairing.hom ≫ D.map (g ≫ r) = 0 := by
    simpa only [D.map_comp, Category.assoc, comp_zero, zero_comp] using
      congrArg (fun z => g ≫ z ≫ D.map g) hrr
  change (f + g ≫ r) ≫ N.pairing.hom ≫ D.map (f + g ≫ r) = _
  calc
    _ = (f ≫ N.pairing.hom ≫ D.map f) +
        ((g ≫ r) ≫ N.pairing.hom ≫ D.map f) +
        (f ≫ N.pairing.hom ≫ D.map (g ≫ r)) +
        ((g ≫ r) ≫ N.pairing.hom ≫ D.map (g ≫ r)) := by
      simp only [Dual.map_add', Preadditive.add_comp, Preadditive.comp_add]
      abel
    _ = _ := by
      rw [hcross₁, hcross₂, hquad, add_zero, add_assoc, ← add_smul]
      norm_num
      dsimp only [u]
      abel

end Submission.Obl.hs304_test_witt_localization.Reduction
