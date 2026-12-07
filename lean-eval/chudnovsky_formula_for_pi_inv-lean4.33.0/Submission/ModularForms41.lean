import Submission.ModularReduction
import Mathlib.NumberTheory.ModularForms.NormTrace
import Mathlib.NumberTheory.ModularForms.Cusps

namespace Submission.Helpers

open Complex Matrix UpperHalfPlane
open scoped CongruenceSubgroup MatrixGroups ModularForm OnePoint Pointwise Real

noncomputable def chudnovskyScale41 : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(41 : ℝ), 0; 0, 1] (by
    norm_num [Matrix.det_fin_two])

@[simp] lemma chudnovskyScale41_apply (i j : Fin 2) :
    chudnovskyScale41 i j = !![(41 : ℝ), 0; 0, 1] i j := rfl

lemma chudnovskyScale41_det : chudnovskyScale41.det.val = 41 := by
  norm_num [chudnovskyScale41, Matrix.det_fin_two]

lemma chudnovskyScale41_smul (z : ℍ) :
    ((chudnovskyScale41 • z : ℍ) : ℂ) = 41 * (z : ℂ) := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (by
    rw [chudnovskyScale41_det]
    norm_num)]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, chudnovskyScale41]

lemma chudnovskyScale41_denom (z : ℍ) :
    UpperHalfPlane.denom chudnovskyScale41 z = 1 := by
  simp [UpperHalfPlane.denom, chudnovskyScale41]

noncomputable def chudnovskyScale41Inv : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![((41 : ℝ)⁻¹), 0; 0, 1] (by
    norm_num [Matrix.det_fin_two])

lemma chudnovskyScale41Inv_det : chudnovskyScale41Inv.det.val = (41 : ℝ)⁻¹ := by
  norm_num [chudnovskyScale41Inv, Matrix.det_fin_two]

lemma chudnovskyScale41Inv_smul (z : ℍ) :
    ((chudnovskyScale41Inv • z : ℍ) : ℂ) = (41 : ℝ)⁻¹ * (z : ℂ) := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (by
    rw [chudnovskyScale41Inv_det]
    positivity)]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, chudnovskyScale41Inv]

lemma chudnovskyScale41Inv_eq_inv :
    chudnovskyScale41Inv = chudnovskyScale41⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [chudnovskyScale41Inv, chudnovskyScale41, Matrix.mul_apply,
      Fin.sum_univ_two]

lemma gamma0_41_le_scale_conj :
    (CongruenceSubgroup.Gamma0 41 : Subgroup (GL (Fin 2) ℝ)) ≤
      ConjAct.toConjAct chudnovskyScale41⁻¹ •
        (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)) := by
  rintro h ⟨A, hA, rfl⟩
  have hcZMod : (A 1 0 : ZMod 41) = 0 := CongruenceSubgroup.Gamma0_mem.mp hA
  have hc : (41 : ℤ) ∣ A 1 0 := by
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (A 1 0) 41).mp hcZMod
  let B : Matrix (Fin 2) (Fin 2) ℤ :=
    !![A 0 0, 41 * A 0 1; A 1 0 / 41, A 1 1]
  have hBdet : B.det = 1 := by
    have hcancel : A 1 0 / 41 * 41 = A 1 0 := Int.ediv_mul_cancel hc
    have hAdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
      simpa only [Matrix.det_fin_two] using A.property
    rw [show B.det = A 0 0 * A 1 1 - 41 * A 0 1 * (A 1 0 / 41) by
      simp [B, Matrix.det_fin_two]]
    calc
      _ = A 0 0 * A 1 1 - A 0 1 * ((A 1 0 / 41) * 41) := by ring
      _ = 1 := by rw [hcancel]; exact hAdet
  let b : SL(2, ℤ) := ⟨B, hBdet⟩
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  refine ⟨b, ?_⟩
  change Matrix.SpecialLinearGroup.mapGL ℝ b =
    chudnovskyScale41 * Matrix.SpecialLinearGroup.mapGL ℝ A * chudnovskyScale41⁻¹
  rw [← chudnovskyScale41Inv_eq_inv]
  have hcastcancel : ((A 1 0 / 41 : ℤ) : ℝ) * 41 = (A 1 0 : ℝ) := by
    exact_mod_cast Int.ediv_mul_cancel hc
  have hbmap (i j : Fin 2) :
      (Matrix.SpecialLinearGroup.mapGL ℝ b : Matrix (Fin 2) (Fin 2) ℝ) i j =
        (B i j : ℝ) := by
    rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix]
    rfl
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    rw [hbmap] <;>
    simp [B, chudnovskyScale41, chudnovskyScale41Inv, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.SpecialLinearGroup.mapGL, Matrix.vecMul, dotProduct,
      SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Int.coe_castRingHom]
  all_goals field_simp
  exact hcastcancel

abbrev ChudnovskyGamma0_41 : Subgroup (GL (Fin 2) ℝ) :=
  (CongruenceSubgroup.Gamma0 41 : Subgroup (GL (Fin 2) ℝ))

lemma gamma0_41_le_levelOne :
    ChudnovskyGamma0_41 ≤ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)) := by
  rintro g ⟨A, hA, rfl⟩
  exact ⟨A, rfl⟩

noncomputable def restrictModularForm
    {G H : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} (hGH : G ≤ H)
    (f : ModularForm H k) : ModularForm G k where
  toFun := f
  slash_action_eq' g hg := f.slash_action_eq' g (hGH hg)
  holo' := f.holo'
  bdd_at_cusps' hc := f.bdd_at_cusps' (hc.mono hGH)

noncomputable def chudnovskyE4At1 : ModularForm ChudnovskyGamma0_41 4 :=
  restrictModularForm gamma0_41_le_levelOne ModularForm.E₄

noncomputable def chudnovskyDeltaAt1 : ModularForm ChudnovskyGamma0_41 12 :=
  restrictModularForm gamma0_41_le_levelOne
    (CuspForm.discriminant : ModularForm 𝒮ℒ 12)

noncomputable def chudnovskyE4At41 : ModularForm ChudnovskyGamma0_41 4 :=
  ((41 : ℂ) ^ (-3 : ℤ)) •
    restrictModularForm gamma0_41_le_scale_conj
      (ModularForm.translate ModularForm.E₄ chudnovskyScale41)

noncomputable def chudnovskyDeltaAt41 : ModularForm ChudnovskyGamma0_41 12 :=
  ((41 : ℂ) ^ (-11 : ℤ)) •
    restrictModularForm gamma0_41_le_scale_conj
      (ModularForm.translate
        (CuspForm.discriminant : ModularForm 𝒮ℒ 12) chudnovskyScale41)

lemma slash_chudnovskyScale41_apply (f : ℍ → ℂ) (k : ℤ) (z : ℍ) :
    (f ∣[k] chudnovskyScale41) z =
      (41 : ℂ) ^ (k - 1) * f (chudnovskyScale41 • z) := by
  rw [ModularForm.slash_apply, chudnovskyScale41_denom]
  simp [UpperHalfPlane.σ, chudnovskyScale41, Matrix.det_fin_two]
  ring

@[simp] lemma chudnovskyE4At1_apply (z : ℍ) :
    chudnovskyE4At1 z = ModularForm.E₄ z := rfl

@[simp] lemma chudnovskyDeltaAt1_apply (z : ℍ) :
    chudnovskyDeltaAt1 z = CuspForm.discriminant z := rfl

@[simp] lemma chudnovskyE4At41_apply (z : ℍ) :
    chudnovskyE4At41 z = ModularForm.E₄ (chudnovskyScale41 • z) := by
  change (41 : ℂ) ^ (-3 : ℤ) *
      ModularForm.translate ModularForm.E₄ chudnovskyScale41 z = _
  rw [show ModularForm.translate ModularForm.E₄ chudnovskyScale41 z =
      (⇑ModularForm.E₄ ∣[(4 : ℤ)] chudnovskyScale41) z by rfl]
  rw [slash_chudnovskyScale41_apply]
  norm_num
  ring

@[simp] lemma chudnovskyDeltaAt41_apply (z : ℍ) :
    chudnovskyDeltaAt41 z = CuspForm.discriminant (chudnovskyScale41 • z) := by
  change (41 : ℂ) ^ (-11 : ℤ) *
      ModularForm.translate
        (CuspForm.discriminant : ModularForm 𝒮ℒ 12) chudnovskyScale41 z = _
  rw [show ModularForm.translate
      (CuspForm.discriminant : ModularForm 𝒮ℒ 12) chudnovskyScale41 z =
      (⇑(CuspForm.discriminant : ModularForm 𝒮ℒ 12) ∣[(12 : ℤ)]
        chudnovskyScale41) z by rfl]
  rw [slash_chudnovskyScale41_apply]
  norm_num
  ring

theorem gamma0_41_cusp_representatives {c : OnePoint ℝ}
    (hc : IsCusp c ChudnovskyGamma0_41) :
    ∃ g : GL (Fin 2) ℝ, g ∈ ChudnovskyGamma0_41 ∧
      (c = g • (∞ : OnePoint ℝ) ∨
        c = g • (↑(0 : ℝ) : OnePoint ℝ)) := by
  letI : Fact (Nat.Prime 41) := ⟨by decide +kernel⟩
  obtain ⟨A, hAorbit⟩ := isCusp_SL2Z_iff'.mp
    ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z ChudnovskyGamma0_41).mp hc)
  by_cases hdiv : (41 : ℤ) ∣ A 1 0
  · refine ⟨Matrix.SpecialLinearGroup.mapGL ℝ A, ?_, Or.inl hAorbit⟩
    exact ⟨A, CongruenceSubgroup.Gamma0_mem.mpr
      ((ZMod.intCast_zmod_eq_zero_iff_dvd (A 1 0) 41).mpr hdiv), rfl⟩
  · have hcInt : A 1 0 ≠ 0 := by
      intro hzero
      exact hdiv (hzero ▸ dvd_zero 41)
    have hcZMod : (A 1 0 : ZMod 41) ≠ 0 := by
      rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    obtain ⟨k : ℤ, hk⟩ := ZMod.intCast_surjective
      ((A 1 1 : ZMod 41) / (A 1 0 : ZMod 41))
    let x : ℤ := -A 0 1 + A 0 0 * k
    let y : ℤ := -A 1 1 + A 1 0 * k
    have hyZMod : (y : ZMod 41) = 0 := by
      simp only [y, Int.cast_add, Int.cast_neg, Int.cast_mul]
      rw [hk]
      field_simp
      ring
    have hy : (41 : ℤ) ∣ y :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd y 41).mp hyZMod
    let B : Matrix (Fin 2) (Fin 2) ℤ :=
      !![x, A 0 0; y, A 1 0]
    have hBdet : B.det = 1 := by
      have hAdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
        simpa only [Matrix.det_fin_two] using A.property
      simp [B, x, y, Matrix.det_fin_two]
      linarith
    let b : SL(2, ℤ) := ⟨B, hBdet⟩
    have hbmap (i j : Fin 2) :
        (Matrix.SpecialLinearGroup.mapGL ℝ b : Matrix (Fin 2) (Fin 2) ℝ) i j =
          (B i j : ℝ) := by
      rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix]
      rfl
    refine ⟨Matrix.SpecialLinearGroup.mapGL ℝ b, ?_, Or.inr ?_⟩
    · exact ⟨b, CongruenceSubgroup.Gamma0_mem.mpr
        ((ZMod.intCast_zmod_eq_zero_iff_dvd (b 1 0) 41).mpr
          (by simpa [b, B] using hy)), rfl⟩
    · rw [hAorbit]
      have hcReal : (A 1 0 : ℝ) ≠ 0 := by exact_mod_cast hcInt
      rw [OnePoint.smul_infty_eq_ite, OnePoint.smul_some_eq_ite]
      simp [hbmap, B, hcReal, SpecialLinearGroup.map_apply_coe,
        RingHom.mapMatrix_apply, Int.coe_castRingHom]

end Submission.Helpers
