-- Adapted from this LOT tree, o016, session x0179, commit f1f3ffc00ce9,
-- Submission/Obl/br3_measurable_oscillatory_of_ren_wang/BoxCoefficient.lean. Namespace and imports adapted.
import Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.Sampling.BoxFourier
import Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.Sampling.DualFourierDecay

open Set MeasureTheory Finset
open scoped ContDiff BigOperators ComplexConjugate

namespace Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.Sampling

noncomputable def boxFrequency (n : Fin 2 → ℤ) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  (2 * Real.pi) • ∑ i, (n i : ℝ) • ContinuousLinearMap.proj i

theorem boxFrequency_apply (n : Fin 2 → ℤ) (x : Fin 2 → ℝ) :
    boxFrequency n x = 2 * Real.pi * ∑ i, (n i : ℝ) * x i := by
  simp [boxFrequency, smul_eq_mul]
  ring

theorem norm_boxFrequency_ge (n : Fin 2 → ℤ) (i : Fin 2) :
    |(n i : ℝ)| ≤ ‖boxFrequency n‖ := by
  classical
  have heq : boxFrequency n (Pi.single i 1) = 2 * Real.pi * (n i : ℝ) := by
    simp [boxFrequency_apply, Pi.single_apply]
  have hsingle : ‖(Pi.single i (1 : ℝ) : Fin 2 → ℝ)‖ = 1 := by
    rw [Pi.norm_single]
    norm_num
  have h := (boxFrequency n).le_opNorm (Pi.single i 1)
  rw [heq] at h
  have hnorm : (2 * Real.pi) * |(n i : ℝ)| ≤ ‖boxFrequency n‖ := by
    simpa [norm_mul, Real.norm_eq_abs, abs_of_pos Real.pi_pos, hsingle] using h
  exact (le_mul_of_one_le_left (abs_nonneg (n i : ℝ)) (by nlinarith [Real.pi_gt_three])).trans hnorm

theorem conj_boxExp_eq (n : Fin 2 → ℤ) (x : Fin 2 → ℝ) :
    conj (BoxFourier.boxExp n x) = Complex.exp (-Complex.I * ((boxFrequency n x : ℝ) : ℂ)) := by
  unfold BoxFourier.boxExp
  rw [← Complex.exp_conj, boxFrequency_apply]
  congr 1
  simp only [map_mul, map_sum, map_ofNat, map_intCast, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

/-- Smooth functions supported in the central quarter of a unit box have
Fourier coefficients bounded by one common rapid-decay sequence. -/
theorem exists_uniform_box_coefficients (A : ℕ → ℝ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : (Fin 2 → ℝ) → ℂ, ContDiff ℝ ∞ a →
      tsupport a ⊆ Metric.closedBall 0 (1 / 4 : ℝ) →
      (∀ j x, ‖iteratedFDeriv ℝ j a x‖ ≤ A j) → ∀ n : Fin 2 → ℤ,
      ‖UnitAddTorus.mFourierCoeff (BoxFourier.lift (fun _ => -(1 / 2 : ℝ)) a) n‖ ≤
        C / (1 + max |(n 0 : ℝ)| |(n 1 : ℝ)|) ^ N := by
  obtain ⟨C, hC, hdecay⟩ := exists_uniform_dual_fourier_decay (E := Fin 2 → ℝ) (μ := volume)
    A (Metric.closedBall 0 (1 / 4 : ℝ)) (isCompact_closedBall _ _) N
  refine ⟨C, hC, ?_⟩
  intro a ha haS haD n
  have hsub : Metric.closedBall (0 : Fin 2 → ℝ) (1 / 4 : ℝ) ⊆
      BoxFourier.box (fun _ => -(1 / 2 : ℝ)) := by
    intro x hx i
    have hn : ‖x‖ ≤ (1 / 4 : ℝ) := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    have hxi : |x i| ≤ (1 / 4 : ℝ) := (norm_le_pi_norm x i).trans hn
    obtain ⟨hlo, hhi⟩ := abs_le.mp hxi
    constructor <;> linarith
  rw [BoxFourier.mFourierCoeff_lift]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_)]
  · have heq : (fun x => conj (BoxFourier.boxExp n x) * a x) =
        fun x => a x * Complex.exp (-Complex.I * ((boxFrequency n x : ℝ) : ℂ)) := by
      funext x
      rw [conj_boxExp_eq, mul_comm]
    rw [heq]
    apply (hdecay a ha haS haD (boxFrequency n)).trans
    apply div_le_div_of_nonneg_left hC (by positivity)
    exact pow_le_pow_left₀ (by positivity)
      (by linarith [max_le (norm_boxFrequency_ge n 0) (norm_boxFrequency_ge n 1)]) N
  · have hax : a x = 0 := image_eq_zero_of_notMem_tsupport (fun ht => hx (hsub (haS ht)))
    rw [hax, mul_zero]

end Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.Sampling
