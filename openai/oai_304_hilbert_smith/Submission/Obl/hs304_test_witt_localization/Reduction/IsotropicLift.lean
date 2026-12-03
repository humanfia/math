-- Adapted from LOT tree oai_304_hilbert_smith, obligation o238, session x0851,
-- commit d8a80319012a12eaf8b3472bda8bc7309a5ba842, file Submission/Obl/hs304_localization_sublagrangian_reduction/IsotropicLift.lean.
-- Original same-tree source credits below are retained unchanged.
import Submission.Lib.HS304FiniteCoefficientForms.ReindexLagrangian
import Mathlib.CategoryTheory.Localization.CalculusOfFractions

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_test_witt_localization.Reduction

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304FiniteCoefficientForms

universe u v u' v'

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  {B : Type u'} [Category.{v'} B] [Preadditive B] [HasShift B ℤ]
  {D : Duality C} {E : Duality B}

-- Adapted from this LOT tree, o185, session x0669, commit 4ecd9e8,
-- Submission/Obl/hs304_open_support_witt_exactness/SymmetricRoofs.lean,
-- isotropic_roof. The contribution is not yet in accepted lib.
/-- Clear the fraction and its zero isotropy defect by actual denominators. -/
theorem isotropic_localized_lift (F : DualityFunctor D E) [F.functor.Additive]
    (W : MorphismProperty C) [W.HasRightCalculusOfFractions]
    [F.functor.IsLocalization W] (A : D.Form) (L : C)
    (i : F.functor.obj L ⟶ F.functor.obj A.obj)
    (hi : i ≫ (F.mapForm A).pairing.hom ≫ E.map i = 0) :
    ∃ (L' : C) (s : L' ⟶ L) (t : L' ⟶ A.obj), W s ∧
      t ≫ A.pairing.hom ≫ D.map t = 0 ∧
      F.functor.map t = F.functor.map s ≫ i := by
  obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction F.functor W i
  have ht : F.functor.map φ.f = F.functor.map φ.s ≫ i := by
    rw [hφ]
    exact (φ.map_s_comp_map F.functor (Localization.inverts F.functor W)).symm
  let b : φ.X' ⟶ D.obj φ.X' := φ.f ≫ A.pairing.hom ≫ D.map φ.f
  have hb : F.functor.map b = 0 := by
    apply (cancel_mono (F.compare φ.X').hom).mp
    simp only [Functor.map_zero, zero_comp]
    dsimp only [b]
    rw [F.functor.map_comp, F.functor.map_comp, Category.assoc, Category.assoc,
      F.naturality φ.f, ht]
    change (F.functor.map φ.s ≫ i) ≫ F.functor.map A.pairing.hom ≫
      (F.compare A.obj).hom ≫ E.map (F.functor.map φ.s ≫ i) = 0
    rw [E.map_comp]
    have h : i ≫ F.functor.map A.pairing.hom ≫ (F.compare A.obj).hom ≫ E.map i = 0 := by
      simpa only [DualityFunctor.mapForm, Iso.trans_hom, Functor.mapIso_hom,
        Category.assoc] using hi
    calc
      _ = F.functor.map φ.s ≫
          (i ≫ F.functor.map A.pairing.hom ≫ (F.compare A.obj).hom ≫ E.map i) ≫
            E.map (F.functor.map φ.s) := by simp only [Category.assoc]
      _ = 0 := by rw [h, zero_comp, comp_zero]
  obtain ⟨L', u, hu, hub⟩ :=
    (W.map_eq_iff_precomp F.functor b (0 : φ.X' ⟶ D.obj φ.X')).mp
      (hb.trans (F.functor.map_zero _ _).symm)
  refine ⟨L', u ≫ φ.s, u ≫ φ.f, W.comp_mem u φ.s hu φ.hs, ?_, ?_⟩
  · have hub0 : u ≫ b = 0 := by simpa only [comp_zero] using hub
    calc
      _ = (u ≫ b) ≫ D.map u := by simp only [b, D.map_comp, Category.assoc]
      _ = 0 := by rw [hub0, zero_comp]
  · rw [F.functor.map_comp, F.functor.map_comp, ht, Category.assoc]

variable [HasZeroObject B] [∀ n : ℤ, (shiftFunctor B n).Additive]
  [Pretriangulated B]

/-- An image split lagrangian whose object lifts has an actually isotropic
source lift which is still a split lagrangian after localization. -/
theorem exists_split_isotropic_lift (F : DualityFunctor D E) [F.functor.Additive]
    (W : MorphismProperty C) [W.HasRightCalculusOfFractions]
    [F.functor.IsLocalization W] (A : D.Form) (L : C)
    (Q : (F.mapForm A).Lagrangian) (e : F.functor.obj L ≅ Q.obj)
    (hQ : Q.connecting = 0) :
    ∃ (L' : C) (t : L' ⟶ A.obj),
      t ≫ A.pairing.hom ≫ D.map t = 0 ∧
      (F.mapForm A).lagrangianTriangle (F.functor.obj L') (F.functor.map t) 0 ∈
        distTriang B := by
  let Q₀ := reindexLagrangian Q e
  have hQ₀ : Q₀.connecting = 0 := by
    change E.map e.inv ≫ Q.connecting ≫ (shiftFunctor B (1 : ℤ)).map e.inv = 0
    rw [hQ, zero_comp, comp_zero]
  have hi : Q₀.inclusion ≫ (F.mapForm A).pairing.hom ≫ E.map Q₀.inclusion = 0 :=
    comp_distTriang_mor_zero₁₂ _ Q₀.distinguished
  obtain ⟨L', s, t, hs, hiso, ht⟩ :=
    isotropic_localized_lift F W A L Q₀.inclusion hi
  letI : IsIso (F.functor.map s) := Localization.inverts F.functor W s hs
  let eF : F.functor.obj L' ≅ F.functor.obj L := asIso (F.functor.map s)
  let Q₁ := reindexLagrangian Q₀ eF
  refine ⟨L', t, hiso, ?_⟩
  have hd := Q₁.distinguished
  change (F.mapForm A).lagrangianTriangle (F.functor.obj L')
    (F.functor.map s ≫ Q₀.inclusion)
    (E.map eF.inv ≫ Q₀.connecting ≫
      (shiftFunctor B (1 : ℤ)).map eF.inv) ∈ distTriang B at hd
  rw [hQ₀, zero_comp, comp_zero, ← ht] at hd
  exact hd

end Submission.Obl.hs304_test_witt_localization.Reduction
