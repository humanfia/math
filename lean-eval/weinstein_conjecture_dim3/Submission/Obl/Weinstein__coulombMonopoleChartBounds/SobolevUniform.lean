-- Adapted from this LOT tree, o008/x0023 at e7ce6a1, SobolevUniform.lean.
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Real.Pi.Bounds

/-! # A uniform interpolation inequality in dimension at most three -/

noncomputable section

namespace Submission.Obl.Weinstein__coulombMonopoleChartBounds.SobolevUniform

open MeasureTheory FourierTransform Filter Real Module
open scoped FourierTransform SchwartzMap Topology Laplacian ENNReal

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

private def weight (n : ℕ) (ξ : V) : ℝ := ((n:ℝ)+1+(2*π)^2*‖ξ‖^2)⁻¹

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem weight_pos (n : ℕ) (ξ : V) : 0 < weight n ξ := by unfold weight; positivity

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem weight_sq_bound (n : ℕ) (ξ : V) :
    (weight n ξ)^2 ≤ ((1+‖ξ‖^2)⁻¹)^2 := by
  have c : 1 ≤ (2*π)^2 := by nlinarith [pi_gt_three]
  apply pow_le_pow_left₀ (weight_pos n ξ).le
  unfold weight
  apply inv_anti₀ (by positivity)
  nlinarith only [Nat.cast_nonneg (α := ℝ) n,mul_le_mul_of_nonneg_right c (sq_nonneg ‖ξ‖)]

private theorem weight_majorant (hd : finrank ℝ V < 4) :
    Integrable (fun ξ : V => ((1+‖ξ‖^2)⁻¹)^2) := by
  have h := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure V)) (r := 4) (by exact_mod_cast hd)
  convert h using 1
  ext ξ
  rw [show (-4/2:ℝ) = -(2:ℝ) by norm_num,Real.rpow_neg (by positivity),Real.rpow_two,inv_pow]

private theorem weight_limit (hd : finrank ℝ V < 4) :
    Tendsto (fun n : ℕ => √(∫ ξ : V, (weight n ξ)^2)) atTop (𝓝 0) := by
  have tend (ξ : V) : Tendsto (fun n : ℕ => weight n ξ) atTop (𝓝 0) := by
    apply tendsto_inv_atTop_zero.comp
    exact tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hm (n : ℕ) : AEStronglyMeasurable (fun ξ : V => (weight n ξ)^2) := by unfold weight; fun_prop
  have h := tendsto_integral_of_dominated_convergence (fun ξ : V => ((1+‖ξ‖^2)⁻¹)^2) hm (weight_majorant hd)
    (fun n => ae_of_all _ fun ξ => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact weight_sq_bound n ξ)
    (ae_of_all _ fun ξ => (tend ξ).pow 2)
  simpa using h.sqrt

private theorem fourier_laplacian (f : 𝓢(V,F)) (ξ : V) :
    𝓕 (Δ f) ξ = (-(2*π)^2*‖ξ‖^2) • 𝓕 f ξ := by
  rw [SchwartzMap.laplacian_eq_fourierMultiplierCLM,SchwartzMap.fourierMultiplierCLM_apply,
    fourier_smul,fourier_fourierInv_eq]
  rw [smul_apply,SchwartzMap.smulLeftCLM_apply_apply (by fun_prop),smul_smul]

private theorem resolvent_symbol (f : 𝓢(V,F)) (n : ℕ) (ξ : V) :
    𝓕 (((n:ℝ)+1) • f - Δ f) ξ = ((n:ℝ)+1+(2*π)^2*‖ξ‖^2) • 𝓕 f ξ := by
  rw [fourier_sub,fourier_smul,sub_apply,smul_apply,fourier_laplacian,← sub_smul]
  congr 1; ring

omit [CompleteSpace F] in
theorem norm_L2 (f : 𝓢(V,F)) : ‖f.toLp 2 volume‖ = √(∫ ξ, ‖f ξ‖^2) := by
  rw [SchwartzMap.norm_toLp' (p := 2) (by norm_num) (by norm_num),ENNReal.toReal_ofNat,Real.sqrt_eq_rpow,one_div]
  simp only [Real.rpow_two]

set_option maxHeartbeats 600000 in
private theorem resolvent_estimate (hd : finrank ℝ V < 4) (n : ℕ) (f : 𝓢(V,F)) (x : V) :
    ‖f x‖ ≤ √(∫ ξ : V, (weight n ξ)^2) * ‖(((n:ℝ)+1) • f - Δ f).toLp 2 volume‖ := by
  let v := ((n:ℝ)+1) • f - Δ f
  have hi : MemLp (weight (V := V) n) 2 := by
    apply (memLp_two_iff_integrable_sq (by unfold weight; fun_prop)).mpr
    exact (weight_majorant hd).mono' (by unfold weight; fun_prop) (ae_of_all _ fun ξ =>
      (Real.norm_of_nonneg (sq_nonneg (weight n ξ))).le.trans (weight_sq_bound n ξ))
  have id (ξ : V) : ‖𝓕 f ξ‖ = weight n ξ * ‖𝓕 v ξ‖ := by
    change _ = weight n ξ * ‖𝓕 (((n:ℝ)+1) • f - Δ f) ξ‖
    rw [resolvent_symbol,norm_smul,Real.norm_of_nonneg (by positivity),weight,← mul_assoc,
      inv_mul_cancel₀ (by positivity),one_mul]
  have H := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2) (by rw [Real.holderConjugate_iff]; norm_num)
    (ae_of_all volume (fun ξ : V => (weight_pos n ξ).le)) (ae_of_all volume (fun ξ : V => norm_nonneg (𝓕 v ξ)))
    (by simpa using hi) (by simpa using ((𝓕 v).memLp 2).norm)
  calc
    ‖f x‖ = ‖(𝓕⁻ (𝓕 f : 𝓢(V,F)) : 𝓢(V,F)) x‖ := by rw [fourierInv_fourier_eq]
    _ = ‖𝓕 ((𝓕 f : 𝓢(V,F)) : V → F) (-x)‖ := rfl
    _ ≤ ∫ ξ : V, ‖𝓕 f ξ‖ := Real.norm_fourier_le_integral_norm ((𝓕 f : 𝓢(V,F)) : V → F) (-x)
    _ = ∫ ξ : V, weight n ξ * ‖𝓕 v ξ‖ := integral_congr_ae (ae_of_all _ id)
    _ ≤ √(∫ ξ : V, (weight n ξ)^2) * ‖(𝓕 v).toLp 2 volume‖ := by
      rw [norm_L2 (𝓕 v)]
      simpa only [sqrt_eq_rpow,Real.rpow_two] using H
    _ = _ := by rw [SchwartzMap.norm_fourier_toL2_eq]

set_option maxHeartbeats 600000 in
/-- Uniform control by a second-order Sobolev norm. The coefficient on the
Laplacian can be chosen arbitrarily small; the coefficient on the L² term
then depends only on that choice and the fixed Euclidean space. -/
theorem sup_bound (hd : finrank ℝ V < 4) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ (0:ℝ), ∀ f : 𝓢(V,F), ∀ x, ‖f x‖ ≤ C * ‖f.toLp 2 volume‖ + ε * ‖(Δ f).toLp 2 volume‖ := by
  obtain ⟨n,hn⟩ := ((weight_limit hd).eventually_lt_const hε).exists
  let t := (n:ℝ)+1
  have ht : 0 ≤ t := by dsimp [t]; positivity
  refine ⟨ε*t,mul_nonneg hε.le ht,fun f x => ?_⟩
  let L := SchwartzMap.toLpCLM ℝ F 2 (volume : Measure V)
  have norm_est : ‖(t • f - Δ f).toLp 2 volume‖ ≤ t * ‖f.toLp 2 volume‖ + ‖(Δ f).toLp 2 volume‖ := by
    change ‖L (t • f - Δ f)‖ ≤ _
    rw [map_sub,map_smul]
    have h := norm_sub_le (t • L f) (L (Δ f))
    rw [norm_smul,Real.norm_of_nonneg ht] at h
    exact h
  calc
    ‖f x‖ ≤ _ := resolvent_estimate hd n f x
    _ ≤ ε * (t * ‖f.toLp 2 volume‖ + ‖(Δ f).toLp 2 volume‖) := mul_le_mul hn.le norm_est (norm_nonneg _) hε.le
    _ = _ := by ring

end Submission.Obl.Weinstein__coulombMonopoleChartBounds.SobolevUniform
