import Submission.Obl.SphereFlow__PoissonSurface__local_regularity.MollifierCauchy

open Set MeasureTheory Filter
open scoped Topology

namespace Submission.Obl.SphereFlow__PoissonSurface__local_regularity

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time
open Submission.Obl.SphereFlow__SurfaceParabolic__short_time.EuclidAux

theorem sobolev_sequence_derivative_bound
    {K : Set R2} (hK : IsCompact K) {f : ℕ → R2 → ℝ}
    (hf : ∀ n, CA.SC (f n)) (hsupp : ∀ n, tsupport (f n) ⊆ K)
    (j : ℕ) {M : ℝ} (hM : ∀ n, CA.Nm (j+2) (f n) ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n x, ‖iteratedFDeriv ℝ j (f n) x‖ ≤ C := by
  obtain ⟨D, hD⟩ := CA.sobolev_local j hK
  refine ⟨|D| * Real.sqrt |M|, by positivity, fun n x => ?_⟩
  calc
    _ ≤ D * Real.sqrt (CA.Nm (j+2) (f n)) := hD _ (hf n) (hsupp n) x
    _ ≤ |D| * Real.sqrt |M| := by
      gcongr
      · exact le_abs_self D
      · exact (hM n).trans (le_abs_self M)

/-- Compact Sobolev regularity in every order gives a smooth representative. -/
theorem smooth_representative_of_all_compactSobolev {u : R2 → ℝ}
    (hu : ∀ n : ℕ, CompactSobolev n u) :
    ∃ w : R2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) w ∧ u =ᵐ[volume] w := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ)+1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε1 (n : ℕ) : ε n ≤ 1 := by
    dsimp [ε]
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let f : ℕ → R2 → ℝ := fun n => mollify volume (mollA (ε n)) u
  have hf (n : ℕ) : CA.SC (f n) :=
    ⟨contDiff_mollify (mollA_smooth _) (mollA_hcs (hε n)) (hu 0).locallyIntegrable,
      by
        have h := (hu 0).support.convolution (μ := volume) (ContinuousLinearMap.mul ℝ ℝ)
          (mollA_hcs (hε n))
        exact h⟩
  obtain ⟨K, hK, hKs⟩ := mollify_support_in_compact (hu 0).support
  have hsupp (n : ℕ) : tsupport (f n) ⊆ K := hKs _ (hε n) (hε1 n)
  have hbound (j : ℕ) : ∃ C : ℝ, ∀ n, CA.Nm j (f n) ≤ C := by
    obtain ⟨C, hC⟩ := (hu j).mollify_Nm_bound
    exact ⟨C, fun n => hC _ (hε n)⟩
  obtain ⟨M, hM⟩ := hbound 3
  obtain ⟨L, hL0, hL⟩ := sobolev_sequence_derivative_bound hK hf hsupp 1 hM
  have hD (n : ℕ) (x : R2) : ‖fderiv ℝ (f n) x‖ ≤ L := by
    simpa only [norm_iteratedFDeriv_one] using hL n x
  have hCauchy : Tendsto (fun p : ℕ × ℕ => CA.Nm 0 (fun x => f p.1 x - f p.2 x))
      atTop (𝓝 0) := by
    have hfst : Tendsto (fun p : ℕ × ℕ => p.1) atTop atTop := by
      rw [← prod_atTop_atTop_eq]
      exact tendsto_fst
    have hsnd : Tendsto (fun p : ℕ × ℕ => p.2) atTop atTop := by
      rw [← prod_atTop_atTop_eq]
      exact tendsto_snd
    have hzero : Tendsto
        (fun p : ℕ × ℕ => 4*L*(ε p.1 + ε p.2)*(∫ x, |u x|)) atTop (𝓝 0) := by
      have hh := (((hεlim.comp hfst).add (hεlim.comp hsnd)).const_mul
        (4*L)).mul_const (∫ x, |u x|)
      simpa using hh
    apply squeeze_zero (fun p => CA.Nm_nonneg _ _) (fun p => ?_) hzero
    rw [CA.Nm_zero_eq]
    exact mollify_difference_sq_bound (hu 0).memLp (hu 0).support (hε p.1) (hε p.2)
      (hD p.1) (hD p.2)
  obtain ⟨w, hw, hwpt⟩ := smooth_limit_of_sobolev_approximation hK hf hsupp hbound hCauchy
  refine ⟨w, hw, ?_⟩
  obtain ⟨M₀, hM₀⟩ := hbound 2
  obtain ⟨C, hC0, hC⟩ := sobolev_sequence_derivative_bound hK hf hsupp 0 hM₀
  have hfC (n : ℕ) (x : R2) : ‖f n x‖ ≤ C := by
    simpa only [norm_iteratedFDeriv_zero] using hC n x
  apply ae_eq_of_integral_contDiff_smul_eq (hu 0).locallyIntegrable hw.continuous.locallyIntegrable
  intro ψ hψ hψc
  have hlim := mollify_pairing_tendsto (integrable_of_memLp_compact (hu 0).memLp (hu 0).support)
    hψ hψc hεlim hε
  have hlim' : Tendsto (fun n => ∫ x, f n x * ψ x) atTop (𝓝 (∫ x, w x * ψ x)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => C * ‖ψ x‖)
    · intro n
      exact ((hf n).1.continuous.mul hψ.continuous).aestronglyMeasurable
    · exact (hψ.continuous.integrable_of_hasCompactSupport hψc).norm.const_mul C
    · intro n
      filter_upwards [] with x
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hfC n x) (norm_nonneg _)
    · filter_upwards [] with x
      exact (hwpt x).mul_const (ψ x)
  have hh := tendsto_nhds_unique hlim hlim'
  simpa only [smul_eq_mul, mul_comm] using hh

end Submission.Obl.SphereFlow__PoissonSurface__local_regularity
