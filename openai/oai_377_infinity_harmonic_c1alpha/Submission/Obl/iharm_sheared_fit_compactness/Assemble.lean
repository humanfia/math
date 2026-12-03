import Submission.Obl.iharm_sheared_fit_compactness.EventualAscoli
import Submission.Obl.iharm_sheared_fit_compactness.FitClosure

namespace Submission.Obl.iharm_sheared_fit_compactness

open Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Assemble extraction and fit closure from eventual bounds and a local modulus. -/
theorem compactness_of_estimates (v : ℕ → E × ℝ → ℝ)
    (h0 : ∀ i, v i (0, 0) = 0)
    (hc : ∀ K : ℝ, 0 < K →
      ∀ᶠ i in atTop, ContinuousOn (v i) (Metric.closedBall (0 : E × ℝ) K))
    (hfit : ∀ K S : ℝ, 1 ≤ K → 0 < S → ∃ B : ℝ, 0 < B ∧
      ∀ᶠ i in atTop, ∀ (x : E) (t : ℝ), ‖x‖ ≤ K → |t| ≤ K →
        ∃ (p : E) (q : ℝ), ‖p‖ + |q| ≤ B ∧
          ∀ (h : E) (l : ℝ), |l| ≤ S → ‖h - l • p‖ ≤ S →
            |v i (x + h, t + l) - v i (x, t) - inner ℝ p h - q * l| ≤ 128 * S)
    (he : ∀ z ε, 0 < ε → ∃ δ > 0,
      ∀ᶠ i in atTop, ∀ y, dist y z < δ → dist (v i z) (v i y) < ε)
    (hb : ∀ z, ∃ M : ℝ, ∀ᶠ i in atTop, |v i z| ≤ M) :
    ∃ (s : ℕ → ℕ) (g : E × ℝ → ℝ), StrictMono s ∧
      TendstoLocallyUniformly (fun i => v (s i)) g atTop ∧ Continuous g ∧
      g (0, 0) = 0 ∧ iharm_fit_compactness.Fits 256 g := by
  obtain ⟨s, g, hs, hlim, hg⟩ := exists_subsequence_of_eventual_modulus v hc he hb
  refine ⟨s, g, hs, hlim, hg, ?_, ?_⟩
  · have hpt : Tendsto (fun i => v (s i) (0, 0)) atTop (𝓝 (g (0, 0))) :=
      hlim.tendstoLocallyUniformlyOn.tendsto_at (mem_univ (0, 0))
    exact tendsto_nhds_unique hpt (by simpa only [h0] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))
  · intro x t R hR
    let K := max 1 (max ‖x‖ |t|)
    have hK : 1 ≤ K := le_max_left _ _
    have hx : ‖x‖ ≤ K := (le_max_left ‖x‖ |t|).trans (le_max_right _ _)
    have ht : |t| ≤ K := (le_max_right ‖x‖ |t|).trans (le_max_right _ _)
    obtain ⟨B, hB, hfits⟩ := hfit K R hK hR
    obtain ⟨p, a, hpa⟩ := fit_of_eventual_bounded_coefficients hB.le
      ((hs.tendsto_atTop.eventually hfits).mono (fun _ hi => hi x t hx ht)) hlim hg
    exact ⟨p, a, hpa.mono_error (by norm_num) hR.le⟩

end Submission.Obl.iharm_sheared_fit_compactness
