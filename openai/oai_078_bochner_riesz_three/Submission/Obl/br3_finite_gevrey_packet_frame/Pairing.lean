import Submission.Obl.br3_finite_gevrey_packet_frame.Windows
import Submission.Obl.br3_endpoint_moment_of_finite_synthesis_estimates.CountableTruncation

open MeasureTheory Finset
open scoped ContDiff

namespace Submission.Obl.br3_finite_gevrey_packet_frame

noncomputable def testKernel (Φ : ℝ → E2 → E2 → ℝ) (lam c ρ : ℝ)
    (W Y : E2) (ψ : E2 → ℂ) (v : E2) : ℂ :=
  ((ρ⁻¹ : ℝ) : ℂ) *
    (Complex.exp (Complex.I * ((lam * Φ c Y v : ℝ) : ℂ)) * ψ (ρ⁻¹ • (v - W)))

theorem integral_testKernel (Φ : ℝ → E2 → E2 → ℝ) (lam c ρ : ℝ)
    (W Y : E2) (ψ f : E2 → ℂ) :
    (∫ v, testKernel Φ lam c ρ W Y ψ v * f v) = test Φ lam c ρ W Y ψ f := by
  unfold test testKernel
  rw [← integral_const_mul]
  congr 1
  ext v
  ring

theorem normalized_testKernel_memLp {Φ : ℝ → E2 → E2 → ℝ}
    (hΦ : ContDiff ℝ ∞ (Function.uncurry (fun c => Function.uncurry (Φ c))))
    (lam c : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (W Y : E2)
    {R : ℝ} {M : ℕ → ℝ} {ψ : E2 → ℂ} (hψ : Win R M ψ) :
    MemLp (testKernel Φ lam c ρ W Y ψ) 2 volume := by
  have hcont : Continuous (testKernel Φ lam c ρ W Y ψ) := by
    have hphase : Continuous (fun v => Φ c Y v) :=
      hΦ.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    have hwin : Continuous (fun v : E2 => ψ (ρ⁻¹ • (v - W))) :=
      hψ.1.continuous.comp ((continuous_id.sub continuous_const).const_smul ρ⁻¹)
    unfold testKernel
    exact continuous_const.mul
      ((Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.mul hphase)))).mul hwin)
  apply hcont.memLp_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_closedBall W (R * ρ))
  intro v hv
  have hz : ψ (ρ⁻¹ • (v - W)) = 0 := by
    by_contra h
    have hb := hψ.2.1 _ h
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), inv_mul_le_iff₀ hρ] at hb
    apply hv
    rw [Metric.mem_closedBall, dist_eq_norm]
    linarith
  simp [testKernel, hz]

theorem test_const_mul (Φ : ℝ → E2 → E2 → ℝ) (lam c ρ : ℝ)
    (W Y : E2) (ψ f : E2 → ℂ) (z : ℂ) :
    test Φ lam c ρ W Y ψ (fun v => z * f v) = z * test Φ lam c ρ W Y ψ f := by
  rw [← integral_testKernel, ← integral_testKernel, ← integral_const_mul]
  congr 1
  ext v
  ring

theorem test_sub_synthesis {Φ : ℝ → E2 → E2 → ℝ} {lam c ρ : ℝ}
    (W Y : E2) (ψ f : E2 → ℂ) (p : Finset ℕ) (e : Fin p.card ≃ p)
    (co : ℕ → ℂ) (a : ℕ → E2 → ℂ)
    (hf : MemLp f 2 volume)
    (hk : MemLp (testKernel Φ lam c ρ W Y ψ) 2 volume)
    (ha : ∀ i, MemLp (a i) 2 volume) :
    test Φ lam c ρ W Y ψ (fun v => f v - ∑ j : Fin p.card, co (e j) * a (e j) v) =
      test Φ lam c ρ W Y ψ f - ∑ i ∈ p, co i * test Φ lam c ρ W Y ψ (a i) := by
  let g : E2 → ℂ := fun v => ∑ j : Fin p.card, co (e j) * a (e j) v
  have hg : MemLp g 2 volume :=
    memLp_finsetSum _ (fun j _ => (ha (e j)).const_mul (co (e j)))
  rw [← integral_testKernel]
  have hid : (fun v => testKernel Φ lam c ρ W Y ψ v * (f v - g v)) =
      fun v => testKernel Φ lam c ρ W Y ψ v * f v -
        testKernel Φ lam c ρ W Y ψ v * g v := by ext v; ring
  change (∫ v, testKernel Φ lam c ρ W Y ψ v * (f v - g v)) = _
  rw [hid]
  have hsub : (∫ v, testKernel Φ lam c ρ W Y ψ v * f v -
      testKernel Φ lam c ρ W Y ψ v * g v) =
      (∫ v, testKernel Φ lam c ρ W Y ψ v * f v) -
        (∫ v, testKernel Φ lam c ρ W Y ψ v * g v) := by
    simpa only [Pi.mul_apply, Pi.sub_apply] using
      integral_sub (hk.integrable_mul hf) (hk.integrable_mul hg)
  rw [hsub, integral_testKernel,
    Submission.Obl.br3_endpoint_moment_of_finite_synthesis_estimates.integral_finite_synthesis
      p e co a _ hk ha]
  simp_rw [integral_testKernel]

end Submission.Obl.br3_finite_gevrey_packet_frame
