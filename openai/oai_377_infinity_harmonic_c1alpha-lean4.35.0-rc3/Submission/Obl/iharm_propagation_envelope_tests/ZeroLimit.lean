import Submission.Obl.iharm_propagation_envelope_tests.Attainment

namespace Submission.Obl.iharm_propagation_envelope_tests

open Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The forward envelopes converge uniformly on compact subsets of the time domain. -/
theorem Penv_tendstoUniformlyOn {f : E × ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hc : ContinuousOn f {z : E × ℝ | z.2 ∈ I}) (hg : Subquadratic f I)
    {S : Set (E × ℝ)} (hS : IsCompact S) (hSI : ∀ z ∈ S, z.2 ∈ I) :
    TendstoUniformlyOn (fun r => Penv r f) f (𝓝[>] 0) S := by
  obtain ⟨B₀, hb⟩ := hS.isBounded.exists_norm_le
  let B : ℝ := |B₀| + 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hxB (z : E × ℝ) (hz : z ∈ S) : ‖z.1‖ ≤ B - 1 := by
    have hh : ‖z.1‖ ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_left _ _
    dsimp [B]
    linarith [hb z hz, le_abs_self B₀]
  have htB (z : E × ℝ) (hz : z ∈ S) : |z.2| ≤ B - 1 := by
    have hh : |z.2| ≤ ‖z‖ := by rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_right _ _
    dsimp [B]
    linarith [hb z hz, le_abs_self B₀]
  let U : Set (E × ℝ) := {z | z.2 ∈ I}
  have hU : IsOpen U := hI.preimage continuous_snd
  obtain ⟨δ₀, hδ₀, hd₀⟩ := hS.exists_cthickening_subset_open hU hSI
  obtain ⟨C, hC, hd⟩ := hg.optimizer_distance_bound (R := 1) zero_lt_one hB
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have huc := hS.uniformContinuousAt_of_continuousAt (r := {p : ℝ × ℝ | dist p.1 p.2 < ε}) f
    (fun z hz => hc.continuousAt (hU.mem_nhds (hSI z hz)))
    (Metric.mem_uniformity_dist.mpr ⟨ε, hε, fun _ _ h => h⟩)
  obtain ⟨δ, hδ, hδf⟩ := Metric.mem_uniformity_dist.mp huc
  let η : ℝ := min 1 (min δ₀ (min δ (δ ^ 2 / (C + 1))))
  have hη : 0 < η := by dsimp [η]; positivity
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hη)] with r hr hrη
  change 0 < r at hr
  change r < η at hrη
  have hr1 : r ≤ 1 := hrη.le.trans (min_le_left _ _)
  have hrδ₀ : r ≤ δ₀ := hrη.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrδ : r < δ := hrη.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hrsq : r < δ ^ 2 / (C + 1) := hrη.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  intro z hz
  have hshift : (z.1, z.2 + r) ∈ U := by
    apply hd₀
    apply Metric.mem_cthickening_of_dist_le _ z δ₀ S hz
    simpa only [Prod.dist_eq, dist_self, Real.dist_eq, add_sub_cancel_left,
      abs_of_pos hr, max_eq_right hr.le] using hrδ₀
  have htime : |z.2 + r| ≤ B := by
    calc
      |z.2 + r| ≤ |z.2| + |r| := abs_add_le _ _
      _ ≤ B := by rw [abs_of_pos hr]; linarith [htB z hz]
  obtain ⟨y, hy, hmax⟩ := Penv_attains hc hg hr hshift
  have hbase : f (z.1, z.2 + r) ≤ Penv r f z := by simpa using hmax z.1
  have hdist := hd r z.1 (z.2 + r) y hr hr1 (by linarith [hxB z hz]) hshift htime
    (by simpa only [hy] using hbase)
  have hnorm : ‖y - z.1‖ < δ := by
    have hh := (lt_div_iff₀ (by positivity : 0 < C + 1)).mp hrsq
    nlinarith [norm_nonneg (y - z.1)]
  have hdistz : dist z (y, z.2 + r) < δ := by
    rw [Prod.dist_eq]
    apply max_lt
    · simpa only [dist_eq_norm, norm_sub_rev] using hnorm
    · simpa only [Real.dist_eq, sub_add_cancel_left, abs_neg, abs_of_pos hr] using hrδ
  have hdistbase : dist z (z.1, z.2 + r) < δ := by
    rw [Prod.dist_eq]
    apply max_lt
    · simpa using hδ
    · simpa only [Real.dist_eq, sub_add_cancel_left, abs_neg, abs_of_pos hr] using hrδ
  have hfy : dist (f z) (f (y, z.2 + r)) < ε := hδf hdistz hz
  have hfx : dist (f z) (f (z.1, z.2 + r)) < ε := hδf hdistbase hz
  have hupper : Penv r f z ≤ f (y, z.2 + r) := by rw [hy]; exact sub_le_self _ (by positivity)
  rw [Real.dist_eq, abs_lt] at hfy hfx ⊢
  constructor <;> linarith

end Submission.Obl.iharm_propagation_envelope_tests
