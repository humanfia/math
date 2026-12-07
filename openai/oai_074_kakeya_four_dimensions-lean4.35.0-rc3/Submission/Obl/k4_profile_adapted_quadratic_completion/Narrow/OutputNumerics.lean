import Mathlib

/-!
# Scalar numerics of the terminal output

The scalar premises of `width_of_actual_plank_family`, for the actual choices
* `H = N^λ`, `θ_dur ≥ H^-6`, `ε_class = H^-13`, `share = H^-10`, `C_T1 ≤ H`, `1936 ≤ H`,
  `D_fine^ε_T1 ≤ N^ζ`, `prepTau ≤ λ`, `N^α ≤ H`;
* `ρ = θ_dur ε_class share N^(-f - prepTau) / (1936 C_T1 D_fine^ε_T1)`, `U = 4 N^(2α)`;
* `floor = N^(-f - ε_out/2)`, `ceiling = N^(-f + prepTau)`, `K_l = N^(3 ε_out / 4)`,
  `ε_m = 1/4`;
under `100 λ + 2 ζ ≤ ε_out / 4` and `2 ≤ N^(ε_out / 8)`.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open scoped ENNReal

noncomputable section

/-- The actual T1 density floor is at least `N^(-f - 32 λ - ζ)`. -/
theorem output_rho_lower {N lam ζ f prepTau CT1 thetaDur Dfe : ℝ}
    (hN : 2 ≤ N) (hprep : prepTau ≤ lam) (hCT1 : 0 < CT1) (hCT1H : CT1 ≤ N ^ lam)
    (h1936 : 1936 ≤ N ^ lam) (hθ : ((N ^ lam) ^ 6)⁻¹ ≤ thetaDur) (hDfe : 0 < Dfe)
    (hDfeζ : Dfe ≤ N ^ ζ) :
    N ^ (-f - 32 * lam - ζ) ≤
      thetaDur * ((N ^ lam) ^ 13)⁻¹ * ((N ^ lam) ^ 10)⁻¹ * N ^ (-f - prepTau) /
        (1936 * CT1 * Dfe) := by
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hH0 : 0 < N ^ lam := Real.rpow_pos_of_pos hN0 _
  have hpowneg : ∀ k : ℕ, ((N ^ lam) ^ k)⁻¹ = N ^ (-((k : ℝ) * lam)) := by
    intro k
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, Real.rpow_neg hN0.le, mul_comm]
  have hθ0 : 0 ≤ thetaDur := le_trans (inv_nonneg.mpr (pow_nonneg hH0.le _)) hθ
  have h13 : 0 ≤ ((N ^ lam) ^ 13)⁻¹ := inv_nonneg.mpr (pow_nonneg hH0.le _)
  have h10 : 0 ≤ ((N ^ lam) ^ 10)⁻¹ := inv_nonneg.mpr (pow_nonneg hH0.le _)
  have hNp : N ^ (-f - lam) ≤ N ^ (-f - prepTau) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hnum : ((N ^ lam) ^ 6)⁻¹ * ((N ^ lam) ^ 13)⁻¹ * ((N ^ lam) ^ 10)⁻¹ * N ^ (-f - lam) ≤
      thetaDur * ((N ^ lam) ^ 13)⁻¹ * ((N ^ lam) ^ 10)⁻¹ * N ^ (-f - prepTau) :=
    mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hθ h13) h10) hNp
      (Real.rpow_nonneg hN0.le _) (mul_nonneg (mul_nonneg hθ0 h13) h10)
  have hden : 1936 * CT1 * Dfe ≤ N ^ lam * N ^ lam * N ^ ζ :=
    mul_le_mul (mul_le_mul h1936 hCT1H hCT1.le (by linarith)) hDfeζ hDfe.le
      (mul_nonneg hH0.le hH0.le)
  have hid : ((N ^ lam) ^ 6)⁻¹ * ((N ^ lam) ^ 13)⁻¹ * ((N ^ lam) ^ 10)⁻¹ * N ^ (-f - lam) /
      (N ^ lam * N ^ lam * N ^ ζ) = N ^ (-f - 32 * lam - ζ) := by
    rw [hpowneg, hpowneg, hpowneg, ← Real.rpow_add hN0, ← Real.rpow_add hN0,
      ← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_sub hN0]
    congr 1
    push_cast
    ring
  rw [← hid]
  exact div_le_div₀ (mul_nonneg (mul_nonneg (mul_nonneg hθ0 h13) h10) (Real.rpow_nonneg hN0.le _))
    hnum (by positivity) hden

/-- The observation-support constant is at most `N^(6 λ)`. -/
theorem output_support_le {N lam α : ℝ} (hN : 2 ≤ N) (hα : N ^ α ≤ N ^ lam)
    (h1936 : 1936 ≤ N ^ lam) :
    16 * (1 + (4 * N ^ (2 * α)) ^ 2) * (Real.pi * 2 ^ 2) ≤ N ^ (6 * lam) := by
  have hN0 : 0 < N := by linarith
  set H := N ^ lam with hHdef
  have hH1 : 1 ≤ H := by linarith
  have hU : N ^ (2 * α) ≤ H ^ 2 := by
    rw [mul_comm, Real.rpow_mul hN0.le, Real.rpow_two]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hN0.le α) hα 2
  have hU0 : 0 ≤ N ^ (2 * α) := Real.rpow_nonneg hN0.le _
  have h6 : N ^ (6 * lam) = H ^ 6 := by
    rw [hHdef, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    congr 1
    push_cast
    ring
  rw [h6]
  have hpi : Real.pi ≤ 4 := Real.pi_le_four
  have hH2 : 1936 ^ 2 ≤ H ^ 2 := pow_le_pow_left₀ (by norm_num) h1936 2
  have hH4 : 1 ≤ H ^ 4 := one_le_pow₀ hH1
  calc 16 * (1 + (4 * N ^ (2 * α)) ^ 2) * (Real.pi * 2 ^ 2)
      ≤ 16 * (1 + (4 * H ^ 2) ^ 2) * (4 * 2 ^ 2) := by gcongr
    _ ≤ 16 * (17 * H ^ 4) * 16 := by nlinarith
    _ ≤ H ^ 2 * H ^ 4 := by nlinarith
    _ = H ^ 6 := by ring

/-- **The terminal output's scalar premises.** -/
theorem terminal_output_numerics {N lam ζ εOut f prepTau α CT1 thetaDur Dfe : ℝ}
    (hN : 2 ≤ N) (hlam : 0 ≤ lam) (hζ : 0 ≤ ζ) (hprep : prepTau ≤ lam)
    (hα : N ^ α ≤ N ^ lam) (hCT1 : 0 < CT1) (hCT1H : CT1 ≤ N ^ lam) (h1936 : 1936 ≤ N ^ lam)
    (hθ : ((N ^ lam) ^ 6)⁻¹ ≤ thetaDur) (hDfe : 0 < Dfe) (hDfeζ : Dfe ≤ N ^ ζ)
    (hsmall : 100 * lam + 2 * ζ ≤ εOut / 4) (htwo : 2 ≤ N ^ (εOut / 8)) :
    ENNReal.ofReal (N ^ (-f - εOut / 2)) ≠ 0 ∧ ENNReal.ofReal (N ^ (-f - εOut / 2)) ≠ ⊤ ∧
    0 ≤ N ^ (3 * εOut / 4) ∧
    ENNReal.ofReal (N ^ (-f + prepTau)) / ENNReal.ofReal (N ^ (-f - εOut / 2)) ≤
      ENNReal.ofReal (N ^ (3 * εOut / 4)) ∧
    2 * N ^ (3 * εOut / 4) ≤ N ^ εOut ∧ (1 / 4 : ℝ≥0∞) ≤ 1 / 2 ∧
    ENNReal.ofReal (N ^ (-f - εOut / 2)) *
        (ENNReal.ofReal (16 * (1 + (4 * N ^ (2 * α)) ^ 2)) * ENNReal.ofReal (Real.pi * 2 ^ 2)) ≤
      (1 / 4 : ℝ≥0∞) * ENNReal.ofReal
        (thetaDur * ((N ^ lam) ^ 13)⁻¹ * ((N ^ lam) ^ 10)⁻¹ * N ^ (-f - prepTau) /
          (1936 * CT1 * Dfe)) := by
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hεOut : 0 ≤ εOut := by nlinarith
  have hfl : 0 < N ^ (-f - εOut / 2) := Real.rpow_pos_of_pos hN0 _
  refine ⟨(ENNReal.ofReal_pos.mpr hfl).ne', ENNReal.ofReal_ne_top,
    Real.rpow_nonneg hN0.le _, ?_, ?_, by norm_num, ?_⟩
  · rw [← ENNReal.ofReal_div_of_pos hfl, ← Real.rpow_sub hN0]
    apply ENNReal.ofReal_le_ofReal
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  · calc 2 * N ^ (3 * εOut / 4) ≤ N ^ (εOut / 8) * N ^ (3 * εOut / 4) :=
          mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hN0.le _)
      _ = N ^ (7 * εOut / 8) := by rw [← Real.rpow_add hN0]; ring_nf
      _ ≤ N ^ εOut := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  · have hρ := output_rho_lower (f := f) hN hprep hCT1 hCT1H h1936 hθ hDfe hDfeζ
    have hsupp := output_support_le hN hα h1936
    have h4 : 4 ≤ N ^ (εOut / 4) := by
      have h := mul_le_mul htwo htwo (by norm_num) (Real.rpow_nonneg hN0.le _)
      rw [← Real.rpow_add hN0] at h
      calc (4 : ℝ) = 2 * 2 := by norm_num
        _ ≤ _ := h.trans_eq (by ring_nf)
    have hkey : N ^ (-f - εOut / 2) * N ^ (6 * lam) ≤ N ^ (-f - 32 * lam - ζ) / 4 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4), ← Real.rpow_add hN0]
      calc N ^ (-f - εOut / 2 + 6 * lam) * 4 ≤
            N ^ (-f - εOut / 2 + 6 * lam) * N ^ (εOut / 4) :=
            mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hN0.le _)
        _ = N ^ (-f - εOut / 4 + 6 * lam) := by rw [← Real.rpow_add hN0]; ring_nf
        _ ≤ N ^ (-f - 32 * lam - ζ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have hsupp0 : 0 ≤ 16 * (1 + (4 * N ^ (2 * α)) ^ 2) := by positivity
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hfl.le,
      show (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp,
      ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    calc N ^ (-f - εOut / 2) * (16 * (1 + (4 * N ^ (2 * α)) ^ 2) * (Real.pi * 2 ^ 2))
        ≤ N ^ (-f - εOut / 2) * N ^ (6 * lam) := mul_le_mul_of_nonneg_left hsupp hfl.le
      _ ≤ N ^ (-f - 32 * lam - ζ) / 4 := hkey
      _ ≤ 1 / 4 * (thetaDur * ((N ^ lam) ^ 13)⁻¹ * ((N ^ lam) ^ 10)⁻¹ * N ^ (-f - prepTau) /
            (1936 * CT1 * Dfe)) := by linarith

/-- The output mass target is met by any total at least `H^(-n)`, for `n ≤ 25`. -/
theorem output_total_numerics {N lam ζ εOut : ℝ} (hN : 2 ≤ N) (hlam : 0 ≤ lam) (hζ : 0 ≤ ζ)
    (hsmall : 100 * lam + 2 * ζ ≤ εOut / 4) (htwo : 2 ≤ N ^ (εOut / 8)) {n : ℕ} (hn : n ≤ 25) :
    2 * N ^ (-εOut) ≤ ((N ^ lam) ^ n)⁻¹ := by
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hn' : (n : ℝ) ≤ 25 := by exact_mod_cast hn
  have hinv : ((N ^ lam) ^ n)⁻¹ = N ^ (-((n : ℝ) * lam)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, Real.rpow_neg hN0.le, mul_comm]
  rw [hinv]
  calc 2 * N ^ (-εOut) ≤ N ^ (εOut / 8) * N ^ (-εOut) :=
        mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hN0.le _)
    _ = N ^ (-(7 * εOut / 8)) := by rw [← Real.rpow_add hN0]; ring_nf
    _ ≤ N ^ (-((n : ℝ) * lam)) := by
        apply Real.rpow_le_rpow_of_exponent_le hN1
        nlinarith

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
