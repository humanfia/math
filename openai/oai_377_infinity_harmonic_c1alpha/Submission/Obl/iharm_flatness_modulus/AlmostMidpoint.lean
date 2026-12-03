import Submission.Obl.iharm_flatness_modulus.Compactness
import Submission.Obl.iharm_flatness_modulus.LocalMidpoint

namespace Submission.Obl.iharm_flatness_modulus

open Set Filter Topology

/-- Almost midpoint-preserving Lipschitz functions on a fixed ball are almost linear. -/
lemma linear_approx_of_small_midpoint (n : ℕ) (L ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ U : EuclideanSpace ℝ (Fin n) → ℝ, U 0 = 0 →
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 2,
        ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 2,
          |U x - U y| ≤ L * ‖x - y‖) →
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 2,
        ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 2,
          |U x + U y - 2 * U ((1 / 2 : ℝ) • (x + y))| ≤ η * ‖x - y‖) →
      ∃ P : EuclideanSpace ℝ (Fin n),
        ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 2,
          |U x - inner ℝ P x| ≤ ε := by
  classical
  by_contra hfail
  push Not at hfail
  let t : ℕ → ℝ := fun i => 1 / ((i : ℝ) + 1)
  have htpos (i : ℕ) : 0 < t i := by dsimp [t]; positivity
  have htlim : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose U hU0 hUL hmid hbad using fun i => hfail (t i) (htpos i)
  let K : NNReal := Real.toNNReal L
  have hLip (i : ℕ) : LipschitzOnWith K (U i)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 2) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    rw [Real.dist_eq, dist_eq_norm]
    exact (hUL i x hx y hy).trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L) (norm_nonneg _))
  obtain ⟨v, φ, hφ, hvcont, hv0, hlim⟩ :=
    lipschitz_compactness_on_ball K 2 (by norm_num) U hU0 hLip
  have hvMid : ∀ x y : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ 2 → ‖y‖ ≤ 2 →
      v ((1 / 2 : ℝ) • (x + y)) = (v x + v y) / 2 := by
    intro x y hx hy
    have hx' : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 2 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    have hy' : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 2 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hy
    have hmnorm : ‖(1 / 2 : ℝ) • (x + y)‖ ≤ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have h := norm_add_le x y
      linarith
    have hm' : (1 / 2 : ℝ) • (x + y) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 2 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hmnorm
    have hdefect : Tendsto (fun i => |U (φ i) x + U (φ i) y -
        2 * U (φ i) ((1 / 2 : ℝ) • (x + y))|) atTop
        (𝓝 |v x + v y - 2 * v ((1 / 2 : ℝ) • (x + y))|) :=
      ((hlim.tendsto_at hx').add (hlim.tendsto_at hy') |>.sub
        ((hlim.tendsto_at hm').const_mul 2)).abs
    have hzero : Tendsto (fun i => |U (φ i) x + U (φ i) y -
        2 * U (φ i) ((1 / 2 : ℝ) • (x + y))|) atTop (𝓝 0) := by
      apply squeeze_zero (fun i => abs_nonneg _) (fun i => hmid (φ i) x hx' y hy')
      simpa using (htlim.comp hφ.tendsto_atTop).mul_const ‖x - y‖
    have h := abs_eq_zero.mp (tendsto_nhds_unique hdefect hzero)
    linarith
  obtain ⟨P, hP⟩ := LocalMidpoint.exists_inner_of_midpoint_on_closedBall
    (by norm_num : (0 : ℝ) < 2) hvcont.continuousAt hvMid
  have hclose : ∀ᶠ i in atTop,
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 2,
        |U (φ i) x - v x| < ε := by
    simpa only [Real.dist_eq, abs_sub_comm] using
      Metric.tendstoUniformlyOn_iff.mp hlim ε hε
  obtain ⟨i, hi⟩ := hclose.exists
  obtain ⟨x, hx, hxbad⟩ := hbad (φ i) P
  have hxnorm : ‖x‖ ≤ 2 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  have hpv : v x = inner ℝ P x := by simpa only [hv0, add_zero] using hP x hxnorm
  have h := hi x hx
  rw [hpv] at h
  exact (not_lt_of_ge h.le) hxbad

end Submission.Obl.iharm_flatness_modulus
