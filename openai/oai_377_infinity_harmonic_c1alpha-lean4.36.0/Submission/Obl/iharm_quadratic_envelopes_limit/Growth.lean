import Mathlib
open Filter
open scoped Topology
namespace Submission.Obl.iharm_quadratic_envelopes_limit

lemma growth_ratio_tendsto_zero (G : ℝ) :
    Tendsto (fun K : ℝ => G * (1 + Real.log K) ^ 2 / K) atTop (𝓝 0) := by
  have hlog : Tendsto (fun K : ℝ => Real.log K / K) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hlog2 : Tendsto (fun K : ℝ => (Real.log K) ^ 2 / K) atTop (𝓝 0) := by
    simpa only [Real.rpow_two, Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (s := 1) zero_lt_one).tendsto_div_nhds_zero
  have hh := (tendsto_inv_atTop_zero.add ((hlog.const_mul 2).add hlog2)).const_mul G
  convert hh using 1
  · funext K
    ring
  · simp

lemma growth_quadratic_tail (G T ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, 2 ≤ R ∧ T ≤ R ∧
      ∀ K : ℝ, R ≤ K → G * K * (1 + Real.log K) ^ 2 ≤ ε * K ^ 2 := by
  have ht := (growth_ratio_tendsto_zero G).eventually (gt_mem_nhds hε)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 ht
  refine ⟨max 2 (max T R₀), le_max_left _ _, (le_max_left T R₀).trans
    (le_max_right 2 _), ?_⟩
  intro K hK
  have hK0 : 0 < K := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2)
    ((le_max_left _ _).trans hK)
  have hR : R₀ ≤ K := (le_max_right T R₀).trans ((le_max_right 2 _).trans hK)
  have hh := (div_le_iff₀ hK0).1 (hR₀ K hR).le
  calc
    G * K * (1 + Real.log K) ^ 2 = K * (G * (1 + Real.log K) ^ 2) := by ring
    _ ≤ K * (ε * K) := mul_le_mul_of_nonneg_left hh hK0.le
    _ = ε * K ^ 2 := by ring

variable {E : Type*} [NormedAddCommGroup E]

def BoxGrowth (G : ℝ) (f : E × ℝ → ℝ) : Prop :=
  ∀ K : ℝ, 2 ≤ K → ∀ (x : E) (t : ℝ), ‖x‖ ≤ K → |t| ≤ K →
    |f (x, t)| ≤ G * K * (1 + Real.log K) ^ 2

lemma boxGrowth_uniform_tail (G T ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, 2 ≤ R ∧ T ≤ R ∧
      ∀ f : E × ℝ → ℝ, BoxGrowth G f →
        ∀ (x : E) (t : ℝ), R ≤ ‖x‖ → |t| ≤ T → |f (x, t)| ≤ ε * ‖x‖ ^ 2 := by
  obtain ⟨R, hR, hT, hg⟩ := growth_quadratic_tail G T ε hε
  refine ⟨R, hR, hT, ?_⟩
  intro f hf x t hx ht
  exact (hf ‖x‖ (hR.trans hx) x t le_rfl (ht.trans (hT.trans hx))).trans (hg ‖x‖ hx)

lemma boxGrowth_uniform_majorant (G T ε : ℝ) (hG : 0 ≤ G) (hε : 0 < ε) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ f : E × ℝ → ℝ, BoxGrowth G f →
      ∀ (x : E) (t : ℝ), |t| ≤ T → |f (x, t)| ≤ ε * ‖x‖ ^ 2 + D := by
  obtain ⟨R, hR, hT, hg⟩ := boxGrowth_uniform_tail (E := E) G T ε hε
  refine ⟨G * R * (1 + Real.log R) ^ 2, by positivity, ?_⟩
  intro f hf x t ht
  by_cases hx : R ≤ ‖x‖
  · exact (hg f hf x t hx ht).trans (le_add_of_nonneg_right (by positivity))
  · exact (hf R hR x t (le_of_not_ge hx) (ht.trans hT)).trans
      (le_add_of_nonneg_left (by positivity))

end Submission.Obl.iharm_quadratic_envelopes_limit
