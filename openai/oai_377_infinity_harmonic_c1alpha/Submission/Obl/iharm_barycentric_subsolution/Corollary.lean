import Submission.Obl.iharm_barycentric_subsolution.Hessian
import Submission.Obl.iharm_barycentric_subsolution.EnvelopeTest

open Filter
open scoped Topology BigOperators ContDiff

namespace Submission.Obl.iharm_barycentric_subsolution

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Corollary 5.3, from finite attainment/support and the common-time sum inequality. -/
theorem barycentric_subsolution_of_common_time
    (C : ℝ → (E × ℝ → ℝ) → E × ℝ → ℝ) (f : E × ℝ → ℝ)
    (hregular : ∀ (s : ℝ) (z : E × ℝ), 0 < s →
      ∃ (n : ℕ) (θ : Fin n → ℝ) (y : Fin n → E) (p : E),
        (∀ i, 0 < θ i) ∧ (∑ i, θ i) = 1 ∧ (∑ i, θ i • y i) = z.1 ∧
        C s f z = (∑ i, θ i * f (y i, z.2)) -
          (∑ i, θ i * ‖y i - z.1‖ ^ 2) / (2 * s) ∧
        ∀ w : E, f (w, z.2) - ‖w‖ ^ 2 / (2 * s) - inner ℝ p (w - z.1) ≤
          C s f z - ‖z.1‖ ^ 2 / (2 * s))
    (hcommon : ∀ {n : ℕ} (θ : Fin n → ℝ), (∀ i, 0 < θ i) →
      ∀ (Φ : (Fin n → E) × ℝ → ℝ) (Z : (Fin n → E) × ℝ),
        ContDiffAt ℝ 2 Φ Z →
        (∀ᶠ W in 𝓝 Z, (∑ i, θ i * f (W.1 i, W.2)) - Φ W ≤
          (∑ i, θ i * f (Z.1 i, Z.2)) - Φ Z) →
        0 ≤ fderiv ℝ (fderiv ℝ Φ) Z (commonDir θ (fderiv ℝ Φ Z))
          (commonDir θ (fderiv ℝ Φ Z)))
    (c : ℝ) (z : E × ℝ) (ht : 0 < z.2) (φ : E × ℝ → ℝ)
    (hφ : ContDiffAt ℝ 2 φ z) (htouch : φ z = C z.2 f z - c * z.2)
    (hupper : ∀ᶠ w in 𝓝 z, C w.2 f w - c * w.2 ≤ φ w) :
    0 ≤ fderiv ℝ (fderiv ℝ φ) z
      ((InnerProductSpace.toDual ℝ E).symm
        ((fderiv ℝ φ z).comp (ContinuousLinearMap.inl ℝ E ℝ)), 1)
      ((InnerProductSpace.toDual ℝ E).symm
        ((fderiv ℝ φ z).comp (ContinuousLinearMap.inl ℝ E ℝ)), 1) := by
  have hconf {m : ℕ} (θ : Fin m → ℝ) (hpos : ∀ i, 0 < θ i)
      (hsum : ∑ i, θ i = 1) (Y : Fin m → E) (t : ℝ) (ht' : 0 < t) :
      (∑ i, θ i * f (Y i, t)) - variance θ Y / (2 * t) ≤
        C t f (spacetimeMean θ (Y, t)) := by
    obtain ⟨_, _, _, p, _, _, _, _, hsupport⟩ :=
      hregular t (spacetimeMean θ (Y, t)) ht'
    exact configuration_le_of_support θ hsum (fun i => (hpos i).le) Y t _ p f hsupport
  obtain ⟨n, θ, Y, p, hpos, hsum, hmean, hvalue, hsupport⟩ := hregular z.2 z ht
  have hmean' : barycenter θ Y = z.1 := by simpa only [barycenter_apply] using hmean
  let Z : (Fin n → E) × ℝ := (Y, z.2)
  have hm : spacetimeMean θ Z = z := by
    apply Prod.ext
    · exact hmean'
    · rfl
  have hvariance : variance θ Y = ∑ i, θ i * ‖Y i - z.1‖ ^ 2 := by
    rw [variance_eq_sum θ hsum]
    rw [hmean']
  have hvalue' : C z.2 f z = (∑ i, θ i * f (Y i, z.2)) - variance θ Y / (2 * z.2) := by
    rw [hvariance]
    exact hvalue
  have hbase : (∑ i, θ i * f (Z.1 i, Z.2)) - liftedTest θ c φ Z = 0 := by
    dsimp only [liftedTest]
    rw [hm]
    dsimp [Z]
    linarith
  have hφ' : ContDiffAt ℝ 2 φ (spacetimeMean θ Z) := hm.symm ▸ hφ
  have hΦ : ContDiffAt ℝ 2 (liftedTest θ c φ) Z :=
    liftedTest_contDiffAt θ c Z ht.ne' hφ'
  have hmeanT : Tendsto (spacetimeMean θ : ((Fin n → E) × ℝ) → E × ℝ) (𝓝 Z) (𝓝 z) := by
    simpa only [hm] using
      (spacetimeMean θ : ((Fin n → E) × ℝ) →L[ℝ] E × ℝ).continuous.tendsto Z
  have htime : ∀ᶠ W : (Fin n → E) × ℝ in 𝓝 Z, 0 < W.2 := by
    exact (continuous_snd.tendsto Z).eventually (lt_mem_nhds ht)
  have hmax : ∀ᶠ W in 𝓝 Z, (∑ i, θ i * f (W.1 i, W.2)) - liftedTest θ c φ W ≤
      (∑ i, θ i * f (Z.1 i, Z.2)) - liftedTest θ c φ Z := by
    filter_upwards [hmeanT.eventually hupper, htime] with W hw htW
    have hb := hconf θ hpos hsum W.1 W.2 htW
    change (∑ i, θ i * f (W.1 i, W.2)) - variance θ W.1 / (2 * W.2) ≤
      C W.2 f (spacetimeMean θ W) at hb
    change C W.2 f (spacetimeMean θ W) - c * W.2 ≤ φ (spacetimeMean θ W) at hw
    rw [hbase]
    dsimp only [liftedTest]
    linarith
  have hh := hcommon θ hpos (liftedTest θ c φ) Z hΦ hmax
  rw [commonDir_liftedTest θ (fun i => (hpos i).ne') c Z ht.ne' hφ'] at hh
  rw [liftedTest_hessian θ hsum c Z ht.ne' hφ'] at hh
  simpa only [hm] using hh

end Submission.Obl.iharm_barycentric_subsolution
