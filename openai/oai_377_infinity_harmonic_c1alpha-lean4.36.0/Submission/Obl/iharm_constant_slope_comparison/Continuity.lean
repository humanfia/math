import Submission.Obl.iharm_constant_slope_comparison.Envelopes

open Filter
open scoped Topology

namespace Submission.Obl.iharm_constant_slope_comparison

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]

lemma HasQuarticGrowth.box_bound {v : E × ℝ → ℝ} (hv : HasQuarticGrowth v)
    (X T : ℝ) : ∃ B : ℝ, 1 ≤ B ∧ ∀ (x : E) (t : ℝ),
      ‖x‖ ≤ X → |t| ≤ T → |v (x, t)| ≤ B := by
  obtain ⟨C, hC, hg⟩ := hv
  let R : ℝ := max 1 (max X T)
  have hR : 1 ≤ R := le_max_left _ _
  have hRpow : R ≤ R ^ 4 := le_self_pow₀ hR (by norm_num)
  have hB : 0 ≤ C * R ^ 5 := by positivity
  refine ⟨1 + C * R ^ 5, by linarith, ?_⟩
  intro x t hx ht
  have hX : X ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hT : T ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  exact (hg R hR x t (hx.trans (hX.trans hRpow)) (ht.trans (hT.trans hRpow))).trans
    (by linarith)

lemma HasQuarticGrowth.uniform_optimizer_bound {v : E × ℝ → ℝ}
    (hv : HasQuarticGrowth v) (x : E) (t L : ℝ) (hL : 0 < L) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (r : ℝ), 0 < r → r ≤ L → ∀ y : E,
      v (x, t + r) ≤ v (y, t + r) - ‖y - x‖ ^ 2 / (2 * r) → ‖y‖ ≤ R := by
  obtain ⟨B, hB, hbound⟩ := hv.box_bound ‖x‖ (|t| + L)
  obtain ⟨S, hS, hsub⟩ := hv.subquadratic (|t| + L) (1 / (16 * L)) (by positivity)
  let R := max S (max (2 * ‖x‖) (max 1 (16 * L * (B + 1) + 1)))
  have hR1 : 1 ≤ R :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨R, by linarith, ?_⟩
  intro r hr hrL y hy
  by_contra! hyR
  have hyS : S ≤ ‖y‖ := (le_max_left _ _).trans hyR.le
  have hyx : 2 * ‖x‖ ≤ ‖y‖ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hyR.le)
  have hy1 : 1 ≤ ‖y‖ := hR1.trans hyR.le
  have hyB : 16 * L * (B + 1) + 1 < ‖y‖ :=
    lt_of_le_of_lt ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))) hyR
  have htime : |t + r| ≤ |t| + L := by
    calc
      |t + r| ≤ |t| + |r| := abs_add_le _ _
      _ ≤ |t| + L := by rw [abs_of_pos hr]; linarith
  have hbase := (abs_le.mp (hbound x (t + r) le_rfl htime)).1
  have hval : 16 * L * v (y, t + r) ≤ ‖y‖ ^ 2 := by
    have hh := (le_abs_self (v (y, t + r))).trans (hsub y (t + r) hyS htime)
    have hh' : v (y, t + r) ≤ ‖y‖ ^ 2 / (16 * L) := by
      simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul] using hh
    simpa only [mul_comm] using (le_div_iff₀ (by positivity : 0 < 16 * L)).mp hh'
  have hnorm : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := norm_le_norm_sub_add y x
  have hcost : ‖y‖ ^ 2 ≤ 4 * ‖y - x‖ ^ 2 := by
    have hh : ‖y‖ ≤ 2 * ‖y - x‖ := by linarith only [hnorm, hyx]
    calc
      ‖y‖ ^ 2 ≤ (2 * ‖y - x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hh 2
      _ = _ := by ring
  have hdiff : 0 ≤ v (y, t + r) - v (x, t + r) := by
    have : 0 ≤ ‖y - x‖ ^ 2 / (2 * r) := by positivity
    linarith only [hy, this]
  have hcost' : ‖y - x‖ ^ 2 ≤ 2 * L * (v (y, t + r) - v (x, t + r)) := by
    have hh : ‖y - x‖ ^ 2 / (2 * r) ≤ v (y, t + r) - v (x, t + r) := by
      linarith only [hy]
    have hh' := (div_le_iff₀ (by positivity : 0 < 2 * r)).mp hh
    have hhL := mul_le_mul_of_nonneg_right hrL hdiff
    nlinarith only [hh', hhL]
  have hsq : ‖y‖ ^ 2 ≤ 16 * L * B := by
    have hh := mul_le_mul_of_nonneg_left hbase hL.le
    nlinarith only [hcost, hcost', hval, hh]
  nlinarith only [hsq, hyB, hy1, hL, hB]

lemma HasQuarticGrowth.optimizer_distance_bound {v : E × ℝ → ℝ}
    (hv : HasQuarticGrowth v) (x : E) (t L : ℝ) (hL : 0 < L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℝ), 0 < r → r ≤ L → ∀ y : E,
      v (x, t + r) ≤ v (y, t + r) - ‖y - x‖ ^ 2 / (2 * r) →
        ‖y - x‖ ^ 2 ≤ C * r := by
  obtain ⟨R, hR, hloc⟩ := hv.uniform_optimizer_bound x t L hL
  obtain ⟨B, hB, hb⟩ := hv.box_bound (max R ‖x‖) (|t| + L)
  refine ⟨4 * B, by linarith, ?_⟩
  intro r hr hrL y hy
  have htime : |t + r| ≤ |t| + L := by
    calc
      |t + r| ≤ |t| + |r| := abs_add_le _ _
      _ ≤ |t| + L := by rw [abs_of_pos hr]; linarith
  have hby := (abs_le.mp (hb y (t + r)
    ((hloc r hr hrL y hy).trans (le_max_left _ _)) htime)).2
  have hbx := (abs_le.mp (hb x (t + r) (le_max_right _ _) htime)).1
  have hh : ‖y - x‖ ^ 2 / (2 * r) ≤ 2 * B := by linarith only [hy, hby, hbx]
  have hh' := (div_le_iff₀ (by positivity : 0 < 2 * r)).mp hh
  nlinarith only [hh']

lemma forwardEnvelope_continuousAt_pos {v : E × ℝ → ℝ}
    (hv : HasQuarticGrowth v) (hc : Continuous v) (x : E) (t r₀ : ℝ) (hr₀ : 0 < r₀) :
    ContinuousAt (forwardEnvelope v x t) r₀ := by
  obtain ⟨R, hR, hloc⟩ := hv.uniform_optimizer_bound x t (2 * r₀) (by positivity)
  let ρ : ℝ → ℝ := fun r => max (r₀ / 2) (min (2 * r₀) r)
  have hρ : Continuous ρ := continuous_const.max (continuous_const.min continuous_id)
  have hρpos (r : ℝ) : 0 < ρ r := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hρle (r : ℝ) : ρ r ≤ 2 * r₀ := max_le (by linarith) (min_le_left _ _)
  let f : ℝ → E → ℝ := fun r y => v (y, t + ρ r) - ‖y - x‖ ^ 2 / (2 * ρ r)
  have hfc : Continuous (Function.uncurry f) := by
    apply Continuous.sub
    · exact hc.comp (continuous_snd.prodMk
        (continuous_const.add (hρ.comp continuous_fst)))
    · exact (((continuous_snd.sub continuous_const).norm.pow 2).div
        (continuous_const.mul (hρ.comp continuous_fst))
        (fun z => mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) (hρpos z.1).ne'))
  have heq (r : ℝ) : forwardEnvelope v x t (ρ r) =
      sSup (f r '' Metric.closedBall (0 : E) R) := by
    obtain ⟨y, hy⟩ := hv.exists_quadratic_max hc x (t + ρ r) (ρ r) (hρpos r)
    have hyloc : ‖y‖ ≤ R := hloc (ρ r) (hρpos r) (hρle r) y (by
      simpa only [sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div,
        sub_zero] using hy x)
    have hyball : y ∈ Metric.closedBall (0 : E) R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hyloc
    have hRange : IsGreatest (Set.range (f r)) (f r y) := by
      refine ⟨Set.mem_range_self y, ?_⟩
      rintro _ ⟨z, rfl⟩
      exact hy z
    have hImage : IsGreatest (f r '' Metric.closedBall (0 : E) R) (f r y) := by
      refine ⟨Set.mem_image_of_mem (f r) hyball, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      exact hy z
    exact hRange.csSup_eq.trans hImage.csSup_eq.symm
  have hF : Continuous (fun r => forwardEnvelope v x t (ρ r)) := by
    simp_rw [heq]
    exact (isCompact_closedBall (0 : E) R).continuous_sSup hfc
  apply hF.continuousAt.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (show r₀ / 2 < r₀ by linarith)
    (show r₀ < 2 * r₀ by linarith)] with r hr
  have hρr : ρ r = r := by
    dsimp [ρ]
    rw [min_eq_right hr.2.le, max_eq_right hr.1.le]
  rw [hρr]

lemma forwardEnvelope_tendsto_zero {v : E × ℝ → ℝ}
    (hv : HasQuarticGrowth v) (hc : Continuous v) (x : E) (t : ℝ) :
    Tendsto (forwardEnvelope v x t) (𝓝[>] 0) (𝓝 (v (x, t))) := by
  classical
  let y : ℝ → E := fun r => if hr : 0 < r then
    (forwardEnvelope_attained hv hc x t r hr).choose else x
  have hy (r : ℝ) (hr : 0 < r) :
      forwardEnvelope v x t r = v (y r, t + r) - ‖y r - x‖ ^ 2 / (2 * r) := by
    simpa only [y, dif_pos hr] using (forwardEnvelope_attained hv hc x t r hr).choose_spec
  have hcomp (r : ℝ) (hr : 0 < r) :
      v (x, t + r) ≤ v (y r, t + r) - ‖y r - x‖ ^ 2 / (2 * r) := by
    have hh := le_forwardEnvelope hv hc x x t r hr
    simpa only [sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div,
      sub_zero, hy r hr] using hh
  obtain ⟨C, hC, hdist⟩ := hv.optimizer_distance_bound x t 1 zero_lt_one
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with r hr hr1
    exact ⟨hr, hr1.le⟩
  have hzero : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hsq : Tendsto (fun r => ‖y r - x‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero' (Filter.Eventually.of_forall (fun r => sq_nonneg ‖y r - x‖))
      (hsmall.mono fun r hr => hdist r hr.1 hr.2 (y r) (hcomp r hr.1))
    simpa using tendsto_const_nhds.mul hzero
  have hnorm : Tendsto (fun r => ‖y r - x‖) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hsq
  have hy_lim : Tendsto y (𝓝[>] 0) (𝓝 x) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hnorm
  have htime : Tendsto (fun r : ℝ => t + r) (𝓝[>] 0) (𝓝 t) := by
    simpa using tendsto_const_nhds.add hzero
  have hlow : Tendsto (fun r : ℝ => v (x, t + r)) (𝓝[>] 0) (𝓝 (v (x, t))) :=
    hc.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds htime)
  have hhigh : Tendsto (fun r : ℝ => v (y r, t + r)) (𝓝[>] 0) (𝓝 (v (x, t))) :=
    hc.continuousAt.tendsto.comp (hy_lim.prodMk_nhds htime)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
  · filter_upwards [hsmall] with r hr
    rw [hy r hr.1]
    exact hcomp r hr.1
  · filter_upwards [hsmall] with r hr
    rw [hy r hr.1]
    exact sub_le_self _ (div_nonneg (sq_nonneg _) (by linarith [hr.1]))

lemma forwardEnvelope_continuousOn {v : E × ℝ → ℝ}
    (hv : HasQuarticGrowth v) (hc : Continuous v) (x : E) (t : ℝ) :
    ContinuousOn (fun r : ℝ => if r = 0 then v (x, t) else forwardEnvelope v x t r)
      (Set.Ici 0) := by
  intro r hr
  change 0 ≤ r at hr
  rcases eq_or_lt_of_le hr with rfl | hr
  · apply continuousWithinAt_Ioi_iff_Ici.mp
    change Tendsto _ (𝓝[>] (0 : ℝ)) _
    simp only [ite_true]
    apply (forwardEnvelope_tendsto_zero hv hc x t).congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    change 0 < r at hr
    simp only [if_neg (ne_of_gt hr)]
  · apply ContinuousAt.continuousWithinAt
    apply (forwardEnvelope_continuousAt_pos hv hc x t r hr).congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hr.ne'] with s hs
    simp only [if_neg hs]

end Submission.Obl.iharm_constant_slope_comparison
