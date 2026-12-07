import Submission.P2M.Context_a04d01d5f7964e2a881630e7be4cbc82
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
                                         
                                                    

open Filter Topology

theorem _root_.P2M_Sol_6169744bea854d36bbb07dcbf1b265f6.solution (f : ℂ → ℂ) (a : ℂ) (n : ℕ) (hn : 0 < n)
    (hd : ∀ᶠ z in 𝓝[≠] a, DifferentiableAt ℂ f z)
    (hp : MeromorphicAt (fun z => f z ^ n) a) : MeromorphicAt f a := by
  obtain ⟨m, hm⟩ := hp
  have hF : AnalyticAt ℂ (fun z => (z - a) ^ m * f z ^ n) a := by
    simpa only [smul_eq_mul] using hm
  let g : ℂ → ℂ := fun z => (z - a) ^ (m + 1) * f z
  let k : ℕ := (m + 1) * n - m
  have hmn : m < (m + 1) * n :=
    lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_mul_of_pos_right _ hn)
  have hk : 0 < k := Nat.sub_pos_of_lt hmn
  have heq (z : ℂ) : g z ^ n =
      (z - a) ^ k * ((z - a) ^ m * f z ^ n) := by
    dsimp [g]
    rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
    congr 2
    exact (Nat.sub_add_cancel hmn.le).symm
  have hpow : Tendsto (fun z => g z ^ n) (𝓝 a) (𝓝 0) := by
    have hK : AnalyticAt ℂ (fun z : ℂ => (z - a) ^ k) a :=
      (analyticAt_id.sub analyticAt_const).pow k
    have ht := hK.continuousAt.tendsto.mul hF.continuousAt.tendsto
    simpa only [← heq, sub_self, zero_pow hk.ne', zero_mul] using ht
  have hg0 : g a = 0 := by simp [g]
  have hgc : ContinuousAt g a := by
    rw [ContinuousAt, hg0]
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have ht : ∀ᶠ z in 𝓝 a, ‖g z ^ n‖ < ε ^ n :=
      hpow.norm.eventually (gt_mem_nhds (by simpa using pow_pos hε n))
    filter_upwards [ht] with z hz
    rw [norm_pow] at hz
    simpa only [dist_zero_right] using lt_of_pow_lt_pow_left₀ n hε.le hz
  have hgd : ∀ᶠ z in 𝓝[≠] a, DifferentiableAt ℂ g z := by
    filter_upwards [hd] with z hz
    exact (((differentiableAt_id.sub_const a).pow (m + 1)).mul hz)
  have hga := Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hgd hgc
  exact ⟨m + 1, by simpa only [smul_eq_mul] using hga⟩

