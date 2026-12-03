import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NativeOriginalFrames
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.WindowGeometry

/-! The ORIGINAL parent frame has subpower conditioning from its actual
isotropic determinant and entry budgets. The raw parent-format exponent is
absent from these geometric estimates. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open Submission.Lib.K4ChartLifting

noncomputable section

section Original

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {N L κ₁ δ₀ σ : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 N L ω ν E B f κ₁ m s δ₀ Mp Dp σ)

include hp in
theorem original_isotropic_det_bounds (hN : 1 ≤ N) (b : Fin p.C) :
    N ^ (-(2 * δ₀ * L)) * (originalClockLength p b) ^ 2 ≤ |(p.frame b).det| ∧
      |(p.frame b).det| ≤ N ^ (2 * δ₀ * L) * (originalClockLength p b) ^ 2 := by
  have hq : 0 < originalClockLength p b := originalClockLength_pos p b
  have hl := original_isotropic_packet_volume_lower hp hN b
  have hb := hp.level_bounds (p.lev b) (hp.label_level b)
  have hnw : |p.nw (p.lev b)| ≤ δ₀ * L := by simpa using hb.2.2.2.2.1
  have hpw : N ^ (-(p.nw (p.lev b) - δ₀ * L)) ≤ N ^ (2 * δ₀ * L) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith [(abs_le.mp hnw).1])
  have hu := (hp.narrowness b).2.trans hpw
  have hfour : (4 : ℝ) ^ p.T (p.lev b) = ((2 : ℝ) ^ p.T (p.lev b)) ^ 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, pow_two]
  refine ⟨?_, ?_⟩
  · apply (mul_le_mul_iff_right₀ hq).mp
    convert hl using 1 <;> dsimp [originalClockLength] <;> ring
  · have h := mul_le_mul_of_nonneg_right hu (sq_nonneg (originalClockLength p b))
    convert h using 1
    dsimp [originalClockLength]
    rw [hfour]
    field_simp

include hp in
/-- Enlarging the original frame by four times kappa exactly cancels the
entry slack in the inverse budget. The remaining loss is the grid error. -/
theorem originalPlankFrame_inverse_budget (hN : 1 ≤ N) (b : Fin p.C) :
    (∑ i : Fin 2, ∑ j : Fin 2, |(originalPlankFrame p b).D⁻¹ i j|) *
      originalClockLength p b ≤ N ^ (2 * δ₀ * L) / 4 := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  have hq : 0 < originalClockLength p b := originalClockLength_pos p b
  have hc := hp.chart b
  have hd : 0 < |(p.frame b).det| := abs_pos.mpr hc.1
  have hdlo := (original_isotropic_det_bounds hp hN b).1
  have hcancel : N ^ (2 * δ₀ * L) * N ^ (-(2 * δ₀ * L)) = 1 := by
    rw [← Real.rpow_add hN0]
    simp
  have hscaled : (originalClockLength p b) ^ 2 ≤
      N ^ (2 * δ₀ * L) * |(p.frame b).det| := by
    calc
      _ = N ^ (2 * δ₀ * L) *
          (N ^ (-(2 * δ₀ * L)) * (originalClockLength p b) ^ 2) := by rw [← mul_assoc, hcancel, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hdlo (by positivity)
  have hQi : (∑ i : Fin 2, ∑ j : Fin 2, |(p.frame b)⁻¹ i j|) *
      originalClockLength p b ≤ p.κ * N ^ (2 * δ₀ * L) := by
    rw [Submission.Lib.K4XInterface.sum_abs_inv_fin2, div_mul_eq_mul_div, div_le_iff₀ hd]
    calc
      _ ≤ (p.κ / (2 : ℝ) ^ p.T (p.lev b)) * originalClockLength p b :=
        mul_le_mul_of_nonneg_right hc.2.2.2.1 hq.le
      _ = p.κ * (originalClockLength p b) ^ 2 := by dsimp [originalClockLength]; ring
      _ ≤ p.κ * (N ^ (2 * δ₀ * L) * |(p.frame b).det|) :=
        mul_le_mul_of_nonneg_left hscaled hκ.le
      _ = _ := by ring
  have hinv := real_smul_matrix_inv (4 * p.κ) (by positivity) (p.frame b)
    (isUnit_iff_ne_zero.mpr hc.1)
  change (∑ i : Fin 2, ∑ j : Fin 2, |((4 * p.κ) • p.frame b)⁻¹ i j|) * _ ≤ _
  rw [hinv]
  simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_inv,
    abs_of_pos (show 0 < 4 * p.κ by positivity), ← Finset.mul_sum]
  calc
    _ = (4 * p.κ)⁻¹ * ((∑ i : Fin 2, ∑ j : Fin 2, |(p.frame b)⁻¹ i j|) *
        originalClockLength p b) := by ring
    _ ≤ (4 * p.κ)⁻¹ * (p.κ * N ^ (2 * δ₀ * L)) :=
      mul_le_mul_of_nonneg_left hQi (by positivity)
    _ = _ := by field_simp [hκ.ne']

include hp in
theorem originalPlankFrame_volume_budget (hN : 1 ≤ N) (b : Fin p.C) :
    (originalPlankFrame p b).q * |(originalPlankFrame p b).D.det| ≤
      (16 * p.κ ^ 2 * N ^ (2 * δ₀ * L)) * (originalClockLength p b) ^ 3 := by
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  have hq : 0 < originalClockLength p b := originalClockLength_pos p b
  have hdet := (original_isotropic_det_bounds hp hN b).2
  change originalClockLength p b * |((4 * p.κ) • p.frame b).det| ≤ _
  rw [Matrix.det_smul]
  simp only [Fintype.card_fin, abs_mul, abs_pow, abs_of_pos (show 0 < 4 * p.κ by positivity)]
  calc
    _ ≤ originalClockLength p b * ((4 * p.κ) ^ 2 *
        (N ^ (2 * δ₀ * L) * (originalClockLength p b) ^ 2)) := by gcongr
    _ = _ := by ring

include hp in
/-- The other original saturation inequality bounds each FULL reference
above by the same isotropic clock cube. This converts band counts to actual
light-group or slab mass sums without selected-class denominators. -/
theorem original_reference_isotropic_upper (hN : 1 ≤ N) (b : Fin p.C) :
    originalReference p ω ν b ≤ ENNReal.ofReal (ω (p.world b)) *
      ENNReal.ofReal (p.κ * N ^ (-f (p.r (p.lev b)) + 2 * δ₀ * L) *
        (originalClockLength p b) ^ 3) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  have hq : 0 < originalClockLength p b := originalClockLength_pos p b
  have hsat := (hp.saturation b).2
  have hdet := (original_isotropic_det_bounds hp hN b).2
  have hvalue : p.κ * N ^ (-f (p.r (p.lev b))) * |(p.frame b).det| ≤
      p.κ * N ^ (-f (p.r (p.lev b)) + 2 * δ₀ * L) * (originalClockLength p b) ^ 2 := by
    calc
      _ ≤ p.κ * N ^ (-f (p.r (p.lev b))) *
          (N ^ (2 * δ₀ * L) * (originalClockLength p b) ^ 2) := by gcongr
      _ = _ := by rw [Real.rpow_add hN0]; ring
  rw [originalReference_eq]
  calc
    _ ≤ ENNReal.ofReal (ω (p.world b)) * ENNReal.ofReal (originalClockLength p b) *
        ENNReal.ofReal (p.κ * N ^ (-f (p.r (p.lev b))) * |(p.frame b).det|) :=
      mul_le_mul' le_rfl hsat
    _ ≤ ENNReal.ofReal (ω (p.world b)) * ENNReal.ofReal (originalClockLength p b) *
        ENNReal.ofReal (p.κ * N ^ (-f (p.r (p.lev b)) + 2 * δ₀ * L) *
          (originalClockLength p b) ^ 2) := mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hvalue)
    _ = _ := by
      rw [mul_assoc, ← ENNReal.ofReal_mul hq.le]
      congr 2
      ring

end Original
end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
