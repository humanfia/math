import Submission.Obl.iharm_flatness_modulus.Hypotheses
import Submission.Obl.iharm_flatness_modulus.Rescale

namespace Submission.Obl.iharm_flatness_modulus

open Set Filter Topology

/-- A fixed small affine blowup of the limit gives a common midpoint estimate nearby. -/
lemma outer_midpoint {n : ℕ} {L : ℝ}
    (hblow : BlowupProperty n) (hthree : ThreePointProperty n L)
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ∀ i, IsInfinityHarmonic (Metric.ball 0 1) (u i))
    (hL : ∀ i, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (7 / 8),
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (7 / 8),
        |u i x - u i y| ≤ L * ‖x - y‖)
    (hv : IsInfinityHarmonic (Metric.ball 0 (7 / 8)) v)
    (hlim : TendstoUniformlyOn u v atTop (Metric.closedBall 0 (7 / 8 : ℝ)))
    (z : EuclideanSpace ℝ (Fin n)) (hz : ‖z‖ ≤ 3 / 4) {η : ℝ} (hη : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in atTop,
      ∀ x ∈ Metric.ball z ρ, ∀ y ∈ Metric.ball z ρ,
        |u i x + u i y - 2 * u i ((1 / 2 : ℝ) • (x + y))| ≤ η * ‖x - y‖ := by
  obtain ⟨ε, hε, hεthree⟩ := hthree η hη
  let Rseq : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hRpos (j : ℕ) : 0 < Rseq j := by dsimp [Rseq]; positivity
  have hRlim : Tendsto Rseq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hzv : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (7 / 8) := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  obtain ⟨φ, P, hφ, hflat⟩ := hblow (Metric.ball 0 (7 / 8)) v z Rseq
    Metric.isOpen_ball hv hzv hRpos hRlim
  have hsmall : ∀ᶠ j in atTop, Rseq (φ j) < 1 / 16 :=
    (hRlim.comp hφ.tendsto_atTop).eventually_lt_const (by norm_num)
  obtain ⟨j, hjflat, hjR⟩ := ((hflat (ε / 2) (by positivity)).and hsmall).exists
  let R := Rseq (φ j)
  have hR : 0 < R := hRpos _
  have hRsmall : R < 1 / 16 := hjR
  have hsub (X : EuclideanSpace ℝ (Fin n)) (hX : X ∈ Metric.ball 0 1) :
      z + R • X ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (7 / 8) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [Metric.mem_ball, dist_zero_right] at hX
    calc
      ‖z + R • X‖ ≤ ‖z‖ + ‖R • X‖ := norm_add_le _ _
      _ = ‖z‖ + R * ‖X‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
      _ ≤ 7 / 8 := by nlinarith
  have hzclosed : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (7 / 8) := by
    rw [Metric.mem_closedBall, dist_zero_right]; linarith
  have hclose : ∀ᶠ i in atTop,
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (7 / 8),
        |u i x - v x| < ε * R / 4 := by
    have h := Metric.tendstoUniformlyOn_iff.mp hlim (ε * R / 4) (by positivity)
    simpa only [Real.dist_eq, abs_sub_comm] using h
  refine ⟨R / 4, by positivity, ?_⟩
  filter_upwards [hclose] with i hi
  let U : EuclideanSpace ℝ (Fin n) → ℝ := fun X => (u i (z + R • X) - u i z) / R
  have hUIH : IsInfinityHarmonic (Metric.ball 0 1) U :=
    rescale_infinityHarmonic (hu i) z hR (fun X hX => by
      have h := hsub X hX
      exact Metric.closedBall_subset_ball (by norm_num) h)
  have hUL : ∀ X ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∀ Y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        |U X - U Y| ≤ L * ‖X - Y‖ := rescale_lipschitz hR (hL i) hsub
  have hUflat : ∀ X ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      |U X - inner ℝ P X - 0| ≤ ε := by
    intro X hX
    have h1 := hi (z + R • X) (hsub X hX)
    have h2 := hi z hzclosed
    have h3 := hjflat X hX
    change |v (z + R • X) - v z - R * inner ℝ P X| ≤ (ε / 2) * R at h3
    have hnum : |u i (z + R • X) - u i z - R * inner ℝ P X| ≤ ε * R := by
      obtain ⟨h1a, h1b⟩ := abs_lt.mp h1
      obtain ⟨h2a, h2b⟩ := abs_lt.mp h2
      obtain ⟨h3a, h3b⟩ := abs_le.mp h3
      apply abs_le.mpr
      constructor <;> linarith
    have heq : U X - inner ℝ P X - 0 =
        (u i (z + R • X) - u i z - R * inner ℝ P X) / R := by
      dsimp [U]; field_simp; ring
    rw [heq, abs_div, abs_of_pos hR]
    exact (div_le_iff₀ hR).mpr hnum
  have hmid := hεthree U P 0 hUIH hUL hUflat
  intro x hx y hy
  let X := R⁻¹ • (x - z)
  let Y := R⁻¹ • (y - z)
  have hX : X ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4) := by
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_ball, dist_eq_norm] at hx
    dsimp [X]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    nlinarith [inv_pos.mpr hR, mul_inv_cancel₀ hR.ne']
  have hY : Y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4) := by
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_ball, dist_eq_norm] at hy
    dsimp [Y]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    nlinarith [inv_pos.mpr hR, mul_inv_cancel₀ hR.ne']
  have hx' : z + R • X = x := by simp [X, smul_smul, hR.ne']
  have hy' : z + R • Y = y := by simp [Y, smul_smul, hR.ne']
  have hxy' : z + R • ((1 / 2 : ℝ) • (X + Y)) = (1 / 2 : ℝ) • (x + y) := by
    rw [smul_comm R (1 / 2 : ℝ), smul_add]
    have hh : R • X = x - z := by simp [X, smul_smul, hR.ne']
    have hh' : R • Y = y - z := by simp [Y, smul_smul, hR.ne']
    rw [hh, hh']
    module
  have hmid' := hmid X hX Y hY
  have hnorm : ‖X - Y‖ = ‖x - y‖ / R := norm_rescale_sub hR x y z
  rw [hnorm] at hmid'
  have heq : U X + U Y - 2 * U ((1 / 2 : ℝ) • (X + Y)) =
      (u i x + u i y - 2 * u i ((1 / 2 : ℝ) • (x + y))) / R := by
    dsimp [U]
    rw [hx', hy', hxy']
    ring
  rw [heq, abs_div, abs_of_pos hR] at hmid'
  exact (div_le_div_iff_of_pos_right hR).mp (by simpa only [mul_div_assoc] using hmid')

end Submission.Obl.iharm_flatness_modulus
