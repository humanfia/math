-- Adapted from: here:o018
import Submission.Lib.FourierEllipticRegularity.Freeze

/-! # One derivative of decay from the localized equation -/

noncomputable section
namespace Submission.Lib.FourierEllipticRegularity

open Set MeasureTheory Filter Function FourierTransform
open scoped Topology SchwartzMap ContDiff

variable {V F G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

def FourierBound (n : ℕ) (v : V → F) : Prop :=
  ∃ C ≥ 0, ∀ ξ, freqWeight 1 n ξ * ‖𝓕 v ξ‖ ≤ C

omit [CompleteSpace F] in
theorem fourierBound_zero (v : V → F) : FourierBound 0 v :=
  ⟨_, integral_nonneg fun _ ↦ norm_nonneg _, fun ξ ↦ by
    simpa [freqWeight] using Real.norm_fourier_le_integral_norm v ξ⟩

omit [CompleteSpace F] in
theorem fourier_continuous {v : V → F} (hv : Integrable v) : Continuous (𝓕 v) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hv

omit [CompleteSpace F] in
theorem norm_weight_integrable (a : 𝓢(V,F)) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (n : ℕ) :
    Integrable (fun ξ ↦ ‖a ξ‖ * freqWeight ρ n ξ) := by
  let C := (2 : ℝ) ^ (n-1)
  apply Integrable.mono' ((a.integrable.norm.add (a.integrable_pow_mul volume n)).const_mul C)
  · exact (a.continuous.norm.mul ((continuous_const.add (continuous_const.mul continuous_norm)).pow _)).aestronglyMeasurable
  · filter_upwards with ξ
    have hw : freqWeight ρ n ξ ≤ C * (1 + ‖ξ‖^n) := calc
      _ ≤ (1 + ‖ξ‖)^n := by
        apply pow_le_pow_left₀ (by positivity)
        linarith [mul_le_mul_of_nonneg_right hρ' (norm_nonneg ξ)]
      _ ≤ _ := by simpa [C] using add_pow_le zero_le_one (norm_nonneg ξ) n
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (zero_le_one.trans (one_le_freqWeight hρ _ _)))]
    calc
      _ ≤ ‖a ξ‖ * (C * (1 + ‖ξ‖^n)) := mul_le_mul_of_nonneg_left hw (norm_nonneg _)
      _ = _ := by change _ = C * (‖a ξ‖ + ‖ξ‖ ^ n * ‖a ξ‖); ring

omit [CompleteSpace F] [CompleteSpace G] in
theorem norm_kernel_integrable (a : 𝓢(V,G)) {v : V → F} (hv : Integrable v) (ξ : V) :
    Integrable (fun η ↦ ‖a η‖ * ‖𝓕 v (ξ-η)‖) := by
  apply Integrable.mono' (a.integrable.norm.mul_const (∫ x, ‖v x‖))
  · exact (a.continuous.norm.mul ((fourier_continuous hv).comp
      (continuous_const.sub continuous_id)).norm).aestronglyMeasurable
  · filter_upwards with η
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.norm_fourier_le_integral_norm _ _) (norm_nonneg _)

theorem FourierBound.mulOp {n : ℕ} {v : V → F} (h : FourierBound n v)
    (hv : Integrable v) (a : 𝓢(V, F →L[ℂ] G)) : FourierBound n (fun x ↦ a x (v x)) := by
  obtain ⟨C, hC, hc⟩ := h
  let w := freqWeight (V := V) 1 n
  have hw ξ : 0 ≤ w ξ := zero_le_one.trans (one_le_freqWeight zero_le_one n ξ)
  refine ⟨(∫ η, ‖𝓕 a η‖ * w η) * C, mul_nonneg (integral_nonneg fun η ↦ mul_nonneg (norm_nonneg _) (hw η)) hC, fun ξ ↦ ?_⟩
  apply (mul_le_mul_of_nonneg_left (norm_fourier_mulOp_le a hv ξ) (hw ξ)).trans
  rw [← integral_const_mul, ← integral_mul_const]
  apply integral_mono_of_nonneg (Eventually.of_forall (fun η ↦ mul_nonneg (hw _) (by positivity)))
    ((norm_weight_integrable (𝓕 a) zero_le_one le_rfl n).mul_const C)
  filter_upwards with η
  calc
    _ ≤ (w η * w (ξ-η)) * (‖𝓕 a η‖ * ‖𝓕 v (ξ-η)‖) :=
      mul_le_mul_of_nonneg_right (freqWeight_sub_le zero_le_one n ξ η) (by positivity)
    _ = (‖𝓕 a η‖ * w η) * (w (ξ-η) * ‖𝓕 v (ξ-η)‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hc _) (mul_nonneg (norm_nonneg _) (hw η))

/-- The frozen-symbol estimate in Fourier space controls the next order.
The cutoff scale only enters the norm of the principal-part errors. -/
theorem gain_of_frozen_symbol {ι : Type*} [Fintype ι] {n : ℕ} {ρ C : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hC : 0 ≤ C)
    (b : ι → 𝓢(V,F →L[ℂ] F)) {v f : V → F} (hv : Integrable v) (hf : FourierBound n f)
    (hsmall : C * ∑ j, (∫ η, ‖𝓕 (b j) η‖ * freqWeight ρ (n+1) η) < 1)
    (he : ∀ ξ, ‖ξ‖ * ‖𝓕 v ξ‖ ≤ C * (‖𝓕 f ξ‖ + ‖ξ‖ * ∑ j, ‖𝓕 (fun x ↦ b j x (v x)) ξ‖)) :
    FourierBound (n+1) v := by
  let W := freqWeight (V := V) ρ (n+1)
  let U := ∫ x, ‖v x‖
  have hU : 0 ≤ U := integral_nonneg (fun x ↦ norm_nonneg _)
  have hvU (ξ) : ‖𝓕 v ξ‖ ≤ U := Real.norm_fourier_le_integral_norm _ _
  obtain ⟨S, hS, hSf⟩ := hf
  let T := 2^(n+1)*U + 2*C*S
  have hT : 0 ≤ T := by dsimp [T]; positivity
  let K (η : V) := C * ∑ j, ‖𝓕 (b j) η‖
  have hK₀ η : 0 ≤ K η := by dsimp [K]; positivity
  have hKe : (fun η ↦ K η * W η) = fun η ↦ C * ∑ j, (‖𝓕 (b j) η‖ * W η) := by
    ext; simp [K, mul_assoc, Finset.sum_mul]
  have hkI j : Integrable (fun η ↦ ‖𝓕 (b j) η‖ * W η) :=
    norm_weight_integrable (𝓕 (b j)) hρ.le hρ' _
  have hkW : Integrable (fun η ↦ K η * W η) := by
    rw [hKe]
    exact (integrable_finsetSum Finset.univ (fun j _ ↦ hkI j)).const_mul C
  have hkM : (∫ η, K η * W η) < 1 := by
    rw [hKe, integral_const_mul, integral_finsetSum _ (fun j _ ↦ hkI j)]
    exact hsmall
  have hforcing (ξ : V) :
      ‖𝓕 v ξ‖ ≤ T / W ξ + ∫ η, K η * ‖𝓕 v (ξ-η)‖ := by
    have hwpos : 0 < W ξ := zero_lt_one.trans_le (one_le_freqWeight hρ.le _ _)
    by_cases hl : ‖ξ‖ ≤ 1
    · have hw : W ξ ≤ 2 ^ (n+1) := by
        apply pow_le_pow_left₀ (by positivity)
        nlinarith [mul_le_mul hρ' hl (norm_nonneg ξ) zero_le_one]
      have hle : ‖𝓕 v ξ‖ ≤ T / W ξ := (le_div_iff₀ hwpos).mpr (by
        dsimp [T]
        nlinarith [mul_le_mul (hvU ξ) hw hwpos.le hU, mul_nonneg hC hS])
      exact hle.trans (le_add_of_nonneg_right (integral_nonneg fun η ↦ mul_nonneg (hK₀ η) (norm_nonneg _)))
    · have hh : 1 ≤ ‖ξ‖ := le_of_lt (lt_of_not_ge hl)
      have hr : 0 < ‖ξ‖ := zero_lt_one.trans_le hh
      have hweight : W ξ ≤ (2 * ‖ξ‖) * freqWeight 1 n ξ := by
        have h₁ : 1 + ρ * ‖ξ‖ ≤ 1 + ‖ξ‖ := by linarith [mul_le_mul_of_nonneg_right hρ' (norm_nonneg ξ)]
        have hw' := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ρ * ‖ξ‖) h₁ n
        dsimp [W, freqWeight]
        rw [pow_succ', one_mul]
        apply mul_le_mul (by linarith) hw' (by positivity) (by positivity)
      have hsourced : C * ‖𝓕 f ξ‖ / ‖ξ‖ ≤ T / W ξ := by
        rw [div_le_div_iff₀ hr hwpos]
        calc
          _ ≤ C * ‖𝓕 f ξ‖ * ((2 * ‖ξ‖) * freqWeight 1 n ξ) := by gcongr
          _ = 2 * C * (freqWeight 1 n ξ * ‖𝓕 f ξ‖) * ‖ξ‖ := by ring
          _ ≤ 2 * C * S * ‖ξ‖ := by gcongr; exact hSf ξ
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hr.le
      have hk' : (∫ η, K η * ‖𝓕 v (ξ-η)‖) = C * ∑ j, (∫ η, ‖𝓕 (b j) η‖ * ‖𝓕 v (ξ-η)‖) := by
        simp only [K, mul_assoc, Finset.sum_mul, integral_const_mul,
          integral_finsetSum _ (fun j _ ↦ norm_kernel_integrable (𝓕 (b j)) hv ξ)]
      rw [hk']
      have hb := Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ norm_fourier_mulOp_le (b j) hv ξ)
      apply le_trans _ (add_le_add hsourced (mul_le_mul_of_nonneg_left hb hC))
      apply le_of_mul_le_mul_left (a := ‖ξ‖) _ hr
      rw [mul_add, mul_div_cancel₀ _ hr.ne']
      linarith only [he ξ, mul_add C ‖𝓕 f ξ‖ (‖ξ‖ * ∑ j, ‖𝓕 (fun x ↦ b j x (v x)) ξ‖)]
  have hdec := weighted_convolution_absorb hρ.le (n+1) (μ := volume) hK₀ (fun ξ ↦ norm_nonneg (𝓕 v ξ))
    hT hvU hkW hkM hforcing
  let L := T / (1 - ∫ η, K η * W η)
  refine ⟨(ρ⁻¹)^(n+1) * L, mul_nonneg (by positivity) (div_nonneg hT (sub_pos.mpr hkM).le), fun ξ ↦ ?_⟩
  have h₁ : 1 + 1 * ‖ξ‖ ≤ ρ⁻¹ * (1 + ρ * ‖ξ‖) := by
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hρ.ne']
    linarith [(one_le_inv₀ hρ).mpr hρ']
  have hpow := pow_le_pow_left₀ (show 0 ≤ 1 + 1 * ‖ξ‖ by positivity) h₁ (n+1)
  rw [mul_pow] at hpow
  calc
    _ ≤ ((ρ⁻¹)^(n+1) * W ξ) * ‖𝓕 v ξ‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ = _ := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (hdec ξ) (by positivity)

end Submission.Lib.FourierEllipticRegularity
