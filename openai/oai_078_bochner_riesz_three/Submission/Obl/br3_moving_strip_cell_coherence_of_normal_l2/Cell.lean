import Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.Model
import Submission.Obl.br3_restricted_root_packet_bounds.Packing
import Submission.Obl.br3_high_low_box_duality.Data

namespace Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2

open MeasureTheory Finset
open scoped ContDiff

theorem norm_sub_le_of_cell (U : Plane →ₗᵢ[ℝ] Plane) (X x : Plane)
    {δ : ℝ} (hδ : 0 ≤ δ) (hx : Rectangle U X δ δ x) :
    ‖x - X‖ ≤ 2 * δ := by
  have hn : ‖x - X‖ ^ 2 = (U (x - X) 0) ^ 2 + (U (x - X) 1) ^ 2 := by
    rw [← U.norm_map (x - X)]
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have h0 : (U (x - X) 0) ^ 2 ≤ δ ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx.1 2
  have h1 : (U (x - X) 1) ^ 2 ≤ δ ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx.2 2
  nlinarith [norm_nonneg (x - X)]

/-- The fixed number of separation colors bounds the whole population in one
velocity patch and one position cell. -/
theorem cell_card_le {m J : ℕ} (W P : Fin m → Plane) (χ : Fin m → Fin J)
    {ρ δ R : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (hR : 0 ≤ R)
    (V X : Plane)
    (hsep : ∀ i j, i ≠ j → χ i = χ j →
      ρ ≤ ‖W i - W j‖ ∨ δ ≤ ‖P i - P j‖)
    (hW : ∀ i, ‖W i - V‖ ≤ R * ρ)
    (hP : ∀ i, ‖P i - X‖ ≤ 2 * δ) :
    (m : ℝ) ≤ J * ((8 * R + 2) ^ 2 * 18 ^ 2) := by
  classical
  have hn (r : ℝ) (hr : 0 < r) (x y : Plane) :
      ‖r⁻¹ • x - r⁻¹ • y‖ = ‖x - y‖ / r := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
    ring
  have hc (k : Fin J) :
      ((univ.filter (fun i => χ i = k)).card : ℝ) ≤
        (8 * R + 2) ^ 2 * 18 ^ 2 := by
    apply (br3_restricted_root_packet_bounds.phase_space_count_le
      (univ.filter (fun i => χ i = k))
      (fun i => ρ⁻¹ • W i) (fun i => δ⁻¹ • P i) ?_
      (ρ⁻¹ • V) (δ⁻¹ • X) hR (by norm_num : (0 : ℝ) ≤ 2) ?_ ?_).trans_eq
    · norm_num
    · intro i hi j hj hij
      have hχ : χ i = χ j := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
      simp only [hn ρ hρ, hn δ hδ]
      rcases hsep i j hij hχ with h | h
      · exact Or.inl ((one_le_div hρ).mpr h)
      · exact Or.inr ((one_le_div hδ).mpr h)
    · intro i _
      rw [hn ρ hρ]
      exact (div_le_iff₀ hρ).mpr (hW i)
    · intro i _
      rw [hn δ hδ]
      exact (div_le_iff₀ hδ).mpr (hP i)
  calc
    (m : ℝ) = ∑ k : Fin J, ((univ.filter (fun i => χ i = k)).card : ℝ) := by
      simpa using (sum_fiberwise_of_maps_to
        (s := (univ : Finset (Fin m))) (t := (univ : Finset (Fin J)))
        (g := χ) (fun i _ => mem_univ (χ i)) (fun _ => (1 : ℝ))).symm
    _ ≤ ∑ _k : Fin J, (8 * R + 2) ^ 2 * 18 ^ 2 := sum_le_sum fun k _ => hc k
    _ = _ := by simp

/-- Cauchy--Schwarz on a velocity ball, for any uniformly bounded kernel. -/
theorem norm_integral_mul_sq_le_ball (f K : Plane → ℂ) (hf : MemLp f 2)
    (V : Plane) {s B : ℝ} (hs : 0 ≤ s) (hB : 0 ≤ B)
    (hfs : ∀ v, f v ≠ 0 → ‖v - V‖ ≤ s) (hK : ∀ v, ‖K v‖ ≤ B) :
    ‖∫ v, K v * f v‖ ^ 2 ≤ B ^ 2 * (s ^ 2 * Real.pi) * ∫ v, ‖f v‖ ^ 2 := by
  let S := Metric.closedBall V s
  let μ : Measure Plane := volume.restrict S
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have hzero (v : Plane) (hv : v ∉ S) : f v = 0 := by
    by_contra h
    apply hv
    simpa only [S, Metric.mem_closedBall, dist_eq_norm] using hfs v h
  have hfi : MemLp f 2 μ := hf.restrict S
  have hfi1 : Integrable f μ := hfi.integrable (by norm_num)
  have hf2 : Integrable (fun v => ‖f v‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hfi.aestronglyMeasurable).mp hfi
  have hEq : (∫ v, K v * f v) = ∫ v, K v * f v ∂μ := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro v hv
    rw [hzero v hv, mul_zero]
  have hEnergy : (∫ v, ‖f v‖ ^ 2 ∂μ) = ∫ v, ‖f v‖ ^ 2 := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro v hv
    simp only [hzero v hv, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  have hvol : μ.real Set.univ = s ^ 2 * Real.pi := by
    simp only [μ, S, measureReal_def, Measure.restrict_apply_univ,
      EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hs, ENNReal.toReal_ofReal Real.pi_pos.le]
  have hCS := br3_high_low_box_duality.integral_mul_le_sqrt_sq
    (f := fun v => ‖f v‖) (g := fun _ : Plane => (1 : ℝ))
    hfi.aestronglyMeasurable.norm (μ := μ) aestronglyMeasurable_const
    hf2 (by simpa using (integrable_const (1 : ℝ) : Integrable _ μ))
  simp only [mul_one, one_pow, integral_const, smul_eq_mul, mul_one] at hCS
  have hbound : ‖∫ v, K v * f v‖ ≤
      B * (Real.sqrt (∫ v, ‖f v‖ ^ 2 ∂μ) * Real.sqrt (μ.real Set.univ)) := by
    rw [hEq]
    calc
      _ ≤ ∫ v, B * ‖f v‖ ∂μ := by
        apply norm_integral_le_of_norm_le (hfi1.norm.const_mul B)
        exact Filter.Eventually.of_forall fun v => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hK v) (norm_nonneg _)
      _ = B * ∫ v, ‖f v‖ ∂μ := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hCS hB
  have hb := pow_le_pow_left₀ (norm_nonneg _) hbound 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (by positivity : 0 ≤ μ.real Set.univ), hEnergy, hvol] at hb
  convert hb using 1 <;> ring

/-- The cell gain uses no oscillatory cancellation. -/
theorem cell_analysis (R : ℝ) (M : ℕ → ℝ) {m J : ℕ}
    (Φ : ℝ → Plane → Plane → ℝ) {s ρ c₀ : ℝ}
    (U : Plane →ₗᵢ[ℝ] Plane) (V X : Plane)
    (c : Fin m → ℝ) (W Y : Fin m → Plane)
    (ψ : Fin m → Plane → ℂ) (χ : Fin m → Fin J)
    (hR : 0 ≤ R) (hs : 0 < s) (hρ : 0 < ρ)
    (hW : ∀ O, ‖W O - V‖ ≤ R * ρ)
    (hψ : ∀ O, Window R M (ψ O))
    (hP : ∀ O, Rectangle U X (s ^ 2 / ρ) (s ^ 2 / ρ)
      (Y O + (c₀ - c O) • W O))
    (hsep : ∀ O O', O ≠ O' → χ O = χ O' →
      ρ ≤ ‖W O - W O'‖ ∨ s ^ 2 / ρ ≤
        ‖(Y O + (c₀ - c O) • W O) - (Y O' + (c₀ - c O') • W O')‖)
    (f : Plane → ℂ) (hf : MemLp f 2)
    (hfs : ∀ v, f v ≠ 0 → ‖v - V‖ ≤ s) :
    (∑ O, ‖test Φ s ρ (c O) (W O) (Y O) (ψ O) f‖ ^ 2) ≤
      (J * ((8 * R + 2) ^ 2 * 18 ^ 2) * (|M 0| ^ 2 * Real.pi)) *
        (s / ρ) ^ 2 * ∫ v, ‖f v‖ ^ 2 := by
  have hδ : 0 < s ^ 2 / ρ := div_pos (sq_pos_of_pos hs) hρ
  have hcard := cell_card_le W (fun O => Y O + (c₀ - c O) • W O) χ
    hρ hδ hR V X hsep hW (fun O => norm_sub_le_of_cell U X _ hδ.le (hP O))
  have hbound (O : Fin m) : ‖test Φ s ρ (c O) (W O) (Y O) (ψ O) f‖ ^ 2 ≤
      (|M 0| ^ 2 * Real.pi) * (s / ρ) ^ 2 * ∫ v, ‖f v‖ ^ 2 := by
    have hψ0 (z : Plane) : ‖ψ O z‖ ≤ |M 0| := by
      have h := (hψ O).2.2 0 z
      rw [norm_iteratedFDeriv_zero] at h
      exact h.trans (le_abs_self _)
    have hker (v : Plane) : ‖Complex.exp (Complex.I *
        ((s ^ (-2 : ℤ) * Φ (c O) (Y O) v : ℝ) : ℂ)) *
        ψ O (ρ⁻¹ • (v - W O))‖ ≤ |M 0| := by
      simpa only [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero,
        sub_zero, Real.exp_zero, one_mul] using hψ0 (ρ⁻¹ • (v - W O))
    have hb := norm_integral_mul_sq_le_ball f _ hf V hs.le (abs_nonneg (M 0)) hfs hker
    rw [test, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), mul_pow]
    calc
      _ ≤ (ρ⁻¹) ^ 2 * (|M 0| ^ 2 * (s ^ 2 * Real.pi) * ∫ v, ‖f v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hb (sq_nonneg _)
      _ = _ := by ring
  calc
    _ ≤ ∑ _O : Fin m, (|M 0| ^ 2 * Real.pi) * (s / ρ) ^ 2 * ∫ v, ‖f v‖ ^ 2 :=
      sum_le_sum fun O _ => hbound O
    _ = (m : ℝ) * ((|M 0| ^ 2 * Real.pi) * (s / ρ) ^ 2 * ∫ v, ‖f v‖ ^ 2) := by simp
    _ ≤ (J * ((8 * R + 2) ^ 2 * 18 ^ 2)) *
        ((|M 0| ^ 2 * Real.pi) * (s / ρ) ^ 2 * ∫ v, ‖f v‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

end Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2
