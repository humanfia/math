import Submission.Obl.iharm_sum_regularization.CompactContact
import Submission.Obl.iharm_sum_regularization.Perturbation
import Submission.Obl.iharm_visc_stability.StrictTest

namespace Submission.Obl.iharm_sum_regularization

open Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Strictification and compact maxima produce local contacts with convergent jets. -/
lemma local_contacts_of_uniform_limit {G : ℕ → E → ℝ} {g Ψ : E → ℝ}
    {x₀ : E} {R : ℝ} (hR : 0 < R)
    (hG : ∀ n, ContinuousOn (G n) (Metric.closedBall x₀ R))
    (hg : ContinuousOn g (Metric.closedBall x₀ R))
    (hlim : TendstoUniformlyOn G g atTop (Metric.closedBall x₀ R))
    (hΨ : ContDiffAt ℝ 2 Ψ x₀)
    (hmax : ∀ᶠ y in 𝓝 x₀, g y - Ψ y ≤ g x₀ - Ψ x₀) :
    ∃ (n : ℕ → ℕ) (Φ : E → ℝ) (x : ℕ → E), StrictMono n ∧
      Tendsto x atTop (𝓝 x₀) ∧
      (∀ k, x k ∈ Metric.ball x₀ R ∧ ContDiffAt ℝ 2 Φ (x k) ∧
        (∀ᶠ y in 𝓝 (x k), G (n k) y - Φ y ≤ G (n k) (x k) - Φ (x k))) ∧
      Tendsto (fun k => fderiv ℝ Φ (x k)) atTop (𝓝 (fderiv ℝ Ψ x₀)) ∧
      Tendsto (fun k => fderiv ℝ (fderiv ℝ Φ) (x k)) atTop
        (𝓝 (fderiv ℝ (fderiv ℝ Ψ) x₀)) := by
  classical
  obtain ⟨q, hq, hq₀, hqnonneg, hqzero, hqD, hqDD⟩ :=
    Submission.Obl.iharm_visc_stability.exists_strict_perturbation x₀
  let Φ : E → ℝ := fun y => Ψ y + q y
  have hΦ : ContDiffAt ℝ 2 Φ x₀ := hΨ.add (hq.of_le (by norm_num)).contDiffAt
  have hlocal : ∀ᶠ y in 𝓝 x₀, y ∈ Metric.ball x₀ R ∧
      ContDiffAt ℝ 2 Ψ y ∧ g y - Ψ y ≤ g x₀ - Ψ x₀ := by
    filter_upwards [Metric.ball_mem_nhds x₀ hR, hΨ.eventually (by norm_num), hmax]
      with y hy hdy hmy
    exact ⟨hy, hdy, hmy⟩
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hlocal
  let K := Metric.closedBall x₀ r
  have hKR : K ⊆ Metric.closedBall x₀ R :=
    fun y hy => Metric.ball_subset_closedBall (hball hy).1
  have hΦK : ContinuousOn Φ K := by
    intro y hy
    exact ((hball hy).2.1.add (hq.of_le (by norm_num)).contDiffAt).continuousAt.continuousWithinAt
  have hconv : TendstoUniformlyOn (fun n y => G n y - Φ y)
      (fun y => g y - Φ y) atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hlim.mono hKR) ε hε] with n hn
    intro y hy
    simpa only [dist_sub_right] using hn y hy
  have hstrict : ∀ y ∈ K, y ≠ x₀ → g y - Φ y < g x₀ - Φ x₀ := by
    intro y hy hne
    have hqne : q y ≠ 0 := fun hz => hne (hqzero y hz)
    have hqpos : 0 < q y := lt_of_le_of_ne (hqnonneg y) (Ne.symm hqne)
    have hmy := (hball hy).2.2
    dsimp [Φ]
    rw [hq₀]
    linarith
  obtain ⟨n, hn, x, hxK, hxmax, hxlim⟩ := compact_maximizers_subseq
    (isCompact_closedBall x₀ r) (Metric.mem_closedBall_self hr.le)
    (Metric.ball_mem_nhds x₀ hr)
    (fun n => (hG n |>.mono hKR).sub hΦK) ((hg.mono hKR).sub hΦK) hconv hstrict
  have hD₀ : fderiv ℝ Φ x₀ = fderiv ℝ Ψ x₀ := by
    simpa only [one_smul, hqD, add_zero] using
      perturbation_fderiv (hΨ.differentiableAt (by norm_num))
        (hq.differentiable (by norm_num) x₀) 1
  have hDD₀ : fderiv ℝ (fderiv ℝ Φ) x₀ = fderiv ℝ (fderiv ℝ Ψ) x₀ := by
    simpa only [one_smul, hqDD, add_zero] using
      perturbation_fderiv2 hΨ (hq.of_le (by norm_num)).contDiffAt 1
  refine ⟨n, Φ, x, hn, hxlim, ?_, ?_, ?_⟩
  · intro k
    refine ⟨(hball (hxK k).1).1,
      (hball (hxK k).1).2.1.add (hq.of_le (by norm_num)).contDiffAt, ?_⟩
    have hKnhds : K ∈ 𝓝 (x k) := mem_of_superset
      (Metric.isOpen_ball.mem_nhds (hxK k).2) Metric.ball_subset_closedBall
    filter_upwards [hKnhds] with y hy
    exact hxmax k hy
  · simpa only [hD₀, Function.comp_def] using
      (hΦ.continuousAt_fderiv (by norm_num)).tendsto.comp hxlim
  · simpa only [hDD₀, Function.comp_def] using
      ((hΦ.fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv
        (by norm_num)).tendsto.comp hxlim

end Submission.Obl.iharm_sum_regularization
