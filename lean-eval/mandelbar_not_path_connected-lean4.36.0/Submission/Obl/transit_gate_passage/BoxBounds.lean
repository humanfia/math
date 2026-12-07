import Submission.Port.RealIrreducible
import Submission.Obl.transit_gate_passage.BaseCoordinates
import Submission.Obl.normalized_fatou_coordinates_five.Basic

-- v4.36 port: noncomputable section
noncomputable section


/-! Compact bounds for finite endpoint boxes in the approximate coordinates. -/

open Complex Filter Topology Metric

namespace Submission.Obl.transit_gate_passage

/-- The logarithmic correction is smaller than half the linear term outside a fixed disc. -/
theorem exists_log_correction_bound (β : ℝ) :
    ∃ N > 0, ∀ u : ℂ, N ≤ ‖u‖ → 1 ≤ ‖u‖ → |β| * ‖Complex.log u‖ ≤ ‖u‖ / 2 := by
  have he := Real.isLittleO_log_id_atTop.bound (by positivity : 0 < 1 / (4 * (|β| + 1)))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp he
  refine ⟨max 1 (max N (4 * (|β| + 1) * Real.pi)), by positivity, ?_⟩
  intro u hu hu1
  have hn : N ≤ ‖u‖ := (le_max_left N _).trans ((le_max_right 1 _).trans hu)
  have hp : 4 * (|β| + 1) * Real.pi ≤ ‖u‖ := (le_max_right N _).trans ((le_max_right 1 _).trans hu)
  have hlog := hN ‖u‖ hn
  simp only [Real.norm_eq_abs, id_eq, abs_of_nonneg (norm_nonneg u)] at hlog
  have hlog' : (4 * (|β| + 1)) * |Real.log ‖u‖| ≤ ‖u‖ := by
    have hpos : 0 < 4 * (|β| + 1) := by positivity
    have hh : |Real.log ‖u‖| ≤ ‖u‖ / (4 * (|β| + 1)) := by
      simpa only [one_div, mul_comm, div_eq_mul_inv, one_mul] using hlog
    simpa only [mul_comm] using (le_div_iff₀ hpos).mp hh
  have hb := Submission.Obl.normalized_fatou_coordinates_five.norm_log_le hu1
  have hm := mul_le_mul_of_nonneg_left hb (abs_nonneg β)
  have ha := le_abs_self (Real.log ‖u‖)
  have hprod := mul_le_mul_of_nonneg_left ha (abs_nonneg β)
  nlinarith [abs_nonneg β, abs_nonneg (Real.log ‖u‖), Real.pi_pos]

/-- A finite approximate-coordinate box bounds the inverse coordinate. -/
theorem exists_inverse_coordinate_bound (β M : ℝ) :
    ∃ R > 0, ∀ u : ℂ, 1 ≤ ‖u‖ →
      ‖u‖ ≤ M + |β| * ‖Complex.log u‖ → ‖u‖ ≤ R := by
  obtain ⟨N, hN, hb⟩ := exists_log_correction_bound β
  refine ⟨max N (2 * |M| + 1), lt_of_lt_of_le hN (le_max_left _ _), ?_⟩
  intro u hu hm
  by_cases hn : N ≤ ‖u‖
  · have hh := hb u hn hu
    have hM := le_abs_self M
    have hnorm : ‖u‖ ≤ 2 * |M| + 1 := by linarith
    exact hnorm.trans (le_max_right _ _)
  · exact (le_of_lt (lt_of_not_ge hn)).trans (le_max_left _ _)

/-- A bounded imaginary part of the approximate coordinate bounds the inverse-coordinate height. -/
theorem approx_im_bound {β H : ℝ} {u : ℂ}
    (hh : |(u - (β : ℂ) * Complex.log u).im| ≤ H) :
    |u.im| ≤ H + |β| * Real.pi := by
  have him : (u - (β : ℂ) * Complex.log u).im = u.im - β * Complex.arg u := by simp [Complex.log_im]
  rw [him] at hh
  have hb : |β * Complex.arg u| ≤ |β| * Real.pi := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi u) (abs_nonneg β)
  have ht := abs_add_le (u.im - β * Complex.arg u) (β * Complex.arg u)
  rw [sub_add_cancel] at ht
  linarith

/-- Deep positive approximate-coordinate boxes have a large positive inverse-coordinate real part. -/
theorem inverse_re_large_of_approx_re {β J D : ℝ} {u : ℂ}
    (hD : 0 < D) (hJ : 0 ≤ J) (hu0 : 0 ≤ u.re) (hu1 : 1 ≤ ‖u‖) (huim : |u.im| ≤ J)
    (hdeep : D + J + |β| * (Real.log (D + J) + Real.pi) + 1 ≤
      (u - (β : ℂ) * Complex.log u).re) : D < u.re := by
  by_contra hbad
  have hure : u.re ≤ D := le_of_not_gt hbad
  have hnorm : ‖u‖ ≤ D + J := by
    have hn := Complex.norm_le_abs_re_add_abs_im u
    rw [abs_of_nonneg hu0] at hn
    linarith
  have hlog : Real.log ‖u‖ ≤ Real.log (D + J) := Real.log_le_log (by linarith) hnorm
  have hn := Submission.Obl.normalized_fatou_coordinates_five.norm_log_le hu1
  have hb : ‖u - (β : ℂ) * Complex.log u‖ ≤ D + J + |β| * (Real.log (D + J) + Real.pi) := by
    apply (norm_sub_le _ _).trans
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [mul_le_mul_of_nonneg_left hlog (abs_nonneg β), mul_le_mul_of_nonneg_left hn (abs_nonneg β)]
  have hre := (Complex.re_le_norm _).trans hb
  linarith

/-- Geometry of inversion on a right-half-plane strip. -/
theorem negative_inverse_geometry {u : ℂ} {D J : ℝ}
    (hD : 0 < D) (hJ : 0 ≤ J) (hJD : J ≤ D)
    (hure : D ≤ u.re) (huim : |u.im| ≤ J) :
    (-1 / u).re < 0 ∧ ‖(-1 : ℂ) / u‖ ≤ 1 / D ∧
      |(-1 / u).im| ≤ 2 * J * (-1 / u).re ^ 2 := by
  have hur : 0 < u.re := hD.trans_le hure
  have hu0 : u ≠ 0 := by intro he; simp [he] at hur
  have hN : 0 < Complex.normSq u := Complex.normSq_pos.mpr hu0
  have hre : (-1 / u).re = -u.re / Complex.normSq u := by
    simp [neg_div, Complex.inv_re, one_div]
  have him : |(-1 / u).im| = |u.im| / Complex.normSq u := by
    simp [neg_div, Complex.inv_im, one_div, abs_div, abs_of_pos hN]
  refine ⟨by rw [hre]; exact div_neg_of_neg_of_pos (neg_neg_of_pos hur) hN, ?_, ?_⟩
  · rw [norm_div, norm_neg, norm_one]
    exact one_div_le_one_div_of_le hD (hure.trans (Complex.re_le_norm u))
  · have hy : |u.im| ≤ u.re := huim.trans (hJD.trans hure)
    have hy2 := mul_self_le_mul_self (abs_nonneg u.im) hy
    have hn : Complex.normSq u ≤ 2 * u.re ^ 2 := by
      rw [Complex.normSq_apply]
      nlinarith only [hy2, sq_abs u.im]
    have h₁ := mul_le_mul_of_nonneg_right huim hN.le
    have h₂ := mul_le_mul_of_nonneg_left hn hJ
    have hc : |u.im| * Complex.normSq u ≤ 2 * J * u.re ^ 2 := by nlinarith only [h₁, h₂]
    rw [him, hre, div_pow, neg_sq, ← mul_div_assoc,
      div_le_div_iff₀ hN (sq_pos_of_pos hN)]
    have hm := mul_le_mul_of_nonneg_right hc hN.le
    nlinarith only [hm]

private def inverseRectangle (D J R : ℝ) : Set ℂ :=
  {u | D ≤ u.re ∧ ‖u‖ ≤ R ∧ |u.im| ≤ J}

private theorem compact_inverseRectangle (D J R : ℝ) : IsCompact (inverseRectangle D J R) := by
  apply (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset
  · exact (isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le continuous_norm continuous_const).inter
        (isClosed_le Complex.continuous_im.abs continuous_const))
  · intro u hu
    exact mem_closedBall_zero_iff.mpr hu.2.1

/-- Compact incoming envelopes retain strict spatial margins, even after the box closure. -/
theorem incoming_box_compact (β H D : ℝ) (hH : 0 < H) (hD : 0 < D)
    (hJD : H + |β| * Real.pi ≤ D) :
    ∃ X : ℝ, ∀ xin ≥ X, ∃ K : Set ℂ, IsCompact K ∧
      (∀ v ∈ K, v.re < 0 ∧ ‖v‖ ≤ 1 / D ∧
        |v.im| ≤ 2 * (H + |β| * Real.pi) * v.re ^ 2) ∧
      ∀ v : ℂ, 1 + |(-1 / v).im| < (-1 / v).re →
        xin ≤ (baseIncoming β v).re → (baseIncoming β v).re ≤ xin + 2 →
        |(baseIncoming β v).im| ≤ H → v ∈ K := by
  let J := H + |β| * Real.pi
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  let X := D + J + |β| * (Real.log (D + J) + Real.pi) + 1
  refine ⟨X, ?_⟩
  intro xin hxin
  obtain ⟨R, hR, hRb⟩ := exists_inverse_coordinate_bound β (|xin| + 2 + H)
  let S := inverseRectangle D J R
  let K := (fun u : ℂ => -1 / u) '' S
  have hSu (u : ℂ) (hu : u ∈ S) : u ≠ 0 := by
    intro he
    have hr : D ≤ u.re := hu.1
    simp [he] at hr
    linarith
  have hcont : ContinuousOn (fun u : ℂ => -1 / u) S := by
    intro u hu
    exact (continuousAt_const.div continuousAt_id (hSu u hu)).continuousWithinAt
  refine ⟨K, (compact_inverseRectangle D J R).image_of_continuousOn hcont, ?_, ?_⟩
  · rintro v ⟨u, hu, rfl⟩
    exact negative_inverse_geometry hD hJ hJD hu.1 hu.2.2
  · intro v hregion hleft hright hheight
    let u : ℂ := -1 / v
    have hur : 0 ≤ u.re := by dsimp [u]; linarith [abs_nonneg (-1 / v).im]
    have hu1 : 1 ≤ ‖u‖ := by
      have hre := Complex.re_le_norm u
      dsimp [u] at hre ⊢
      linarith [abs_nonneg (-1 / v).im]
    have hui : |u.im| ≤ J := approx_im_bound hheight
    have hud : D < u.re := inverse_re_large_of_approx_re hD hJ hur hu1 hui (hxin.trans hleft)
    have hpsi : ‖baseIncoming β v‖ ≤ |xin| + 2 + H := by
      have hrabs : |(baseIncoming β v).re| ≤ |xin| + 2 := by
        apply abs_le.mpr
        constructor <;> linarith [le_abs_self xin, neg_abs_le xin]
      have hh := Complex.norm_le_abs_re_add_abs_im (baseIncoming β v)
      linarith
    have hb : ‖u‖ ≤ |xin| + 2 + H + |β| * ‖Complex.log u‖ := by
      have ht := norm_add_le (baseIncoming β v) ((β : ℂ) * Complex.log u)
      have he : baseIncoming β v + (β : ℂ) * Complex.log u = u := by simp [baseIncoming, u]
      rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs] at ht
      linarith
    have huR := hRb u hu1 hb
    refine ⟨u, ⟨hud.le, huR, hui⟩, ?_⟩
    simp [u, div_eq_mul_inv]

/-- Every finite outgoing window lies in a compact subset of the positive spatial half-plane. -/
theorem outgoing_box_compact (β H xout : ℝ) :
    ∃ K : Set ℂ, IsCompact K ∧ (∀ v ∈ K, 0 < v.re) ∧
      ∀ v : ℂ, 1 + |(-1 / v).im| < -(-1 / v).re →
        xout - 2 ≤ (baseOutgoing β v).re → (baseOutgoing β v).re ≤ xout + 4 →
        |(baseOutgoing β v).im| ≤ H → v ∈ K := by
  obtain ⟨R, hR, hRb⟩ := exists_inverse_coordinate_bound β (|xout| + 4 + H)
  let S : Set ℂ := closedBall 0 R ∩ {u : ℂ | 1 ≤ u.re}
  let K := (fun u : ℂ => 1 / u) '' S
  have hSu (u : ℂ) (hu : u ∈ S) : u ≠ 0 := by
    intro he
    have hr : 1 ≤ u.re := hu.2
    simp [he] at hr
    linarith
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) R).inter_right
    (isClosed_le continuous_const Complex.continuous_re) |>.image_of_continuousOn
      (fun u hu => (continuousAt_const.div continuousAt_id (hSu u hu)).continuousWithinAt)
  refine ⟨K, hK, ?_, ?_⟩
  · rintro v ⟨u, hu, rfl⟩
    simp only [one_div, Complex.inv_re]
    exact div_pos (lt_of_lt_of_le (by norm_num) hu.2) (Complex.normSq_pos.mpr (hSu u hu))
  · intro v hregion hleft hright hheight
    let u : ℂ := 1 / v
    have hreg : 1 + |u.im| < u.re := by simpa [u, neg_div] using hregion
    have hur : 1 ≤ u.re := by linarith [abs_nonneg u.im]
    have hu1 : 1 ≤ ‖u‖ := hur.trans (Complex.re_le_norm u)
    have hpsi : ‖baseOutgoing β v‖ ≤ |xout| + 4 + H := by
      have hrabs : |(baseOutgoing β v).re| ≤ |xout| + 4 := by
        apply abs_le.mpr
        constructor <;> linarith [le_abs_self xout, neg_abs_le xout]
      have hh := Complex.norm_le_abs_re_add_abs_im (baseOutgoing β v)
      linarith
    have hb : ‖u‖ ≤ |xout| + 4 + H + |β| * ‖Complex.log u‖ := by
      have ht := norm_add_le (baseOutgoing β v) ((β : ℂ) * Complex.log u)
      have he : baseOutgoing β v + (β : ℂ) * Complex.log u = -u := by
        simp [baseOutgoing, u, neg_div]
      rw [he, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs] at ht
      linarith
    refine ⟨u, ⟨mem_closedBall_zero_iff.mpr (hRb u hu1 hb), hur⟩, ?_⟩
    simp [u]

end Submission.Obl.transit_gate_passage
