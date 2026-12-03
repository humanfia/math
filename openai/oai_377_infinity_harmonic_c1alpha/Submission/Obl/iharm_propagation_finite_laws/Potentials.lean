import Mathlib

namespace Submission.Obl.iharm_propagation_finite_laws

open Real

noncomputable section

theorem sqrt_gap {t d : ℝ} (ht : 0 < t) (hd : 0 ≤ d) (hdt : d ≤ t) :
    d ^ 2 ≤ 8 * t * sqrt t * (sqrt t - (sqrt (t + d) + sqrt (t - d)) / 2) := by
  let u := sqrt (t + d)
  let w := sqrt (t - d)
  let s := sqrt t
  have hu : u ^ 2 = t + d := sq_sqrt (by linarith)
  have hw : w ^ 2 = t - d := sq_sqrt (by linarith)
  have hs : s ^ 2 = t := sq_sqrt ht.le
  have hu0 : 0 ≤ u := sqrt_nonneg _
  have hw0 : 0 ≤ w := sqrt_nonneg _
  have hs0 : 0 < s := sqrt_pos.mpr ht
  have huw : (u * w) ^ 2 = t ^ 2 - d ^ 2 := by rw [mul_pow, hu, hw]; ring
  have huw0 : 0 ≤ u * w := mul_nonneg hu0 hw0
  have huwle : u * w ≤ t := by nlinarith [sq_nonneg d]
  have hsum : u + w ≤ 2 * s := by nlinarith [sq_nonneg (u + w - 2 * s)]
  have hmul : (2 * s - u - w) * (2 * s + u + w) = 2 * (t - u * w) := by
    nlinarith only [hs, hu, hw]
  have he : (2 * s - u - w) * (2 * s + u + w) * (t + u * w) = 2 * d ^ 2 := by
    rw [hmul]
    nlinarith only [huw]
  have hb : (2 * s - u - w) * (2 * s + u + w) * (t + u * w) ≤
      (2 * s - u - w) * (4 * s) * (2 * t) := by
    have hd0 : 0 ≤ 2 * s - u - w := by linarith
    calc
      _ ≤ (2 * s - u - w) * (4 * s) * (t + u * w) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) hd0) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith)
        (mul_nonneg hd0 (by positivity))
  dsimp [u, w, s] at *
  nlinarith only [he, hb]

theorem time_log_sq_bound {t T : ℝ} (ht : 0 < t) (htT : t ≤ T) :
    t * (log t) ^ 2 ≤ 4 + T ^ 3 := by
  by_cases hsmall : t ≤ 1
  · have hs : 0 < sqrt t := sqrt_pos.mpr ht
    have hlog := log_le_sub_one_of_pos (inv_pos.mpr hs)
    rw [log_inv, log_sqrt ht.le] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hs.le
    have he : sqrt t * (sqrt t)⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
    have hlog0 : log t ≤ 0 := log_nonpos ht.le hsmall
    have hb : 0 ≤ -sqrt t * log t ∧ -sqrt t * log t ≤ 2 := by
      constructor
      · exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hs.le) hlog0
      · nlinarith only [hmul, he, hs.le]
    have hsq : (-sqrt t * log t) ^ 2 = t * (log t) ^ 2 := by
      rw [mul_pow, neg_sq, sq_sqrt ht.le]
    have hT : 0 ≤ T := ht.le.trans htT
    nlinarith [sq_nonneg (-sqrt t * log t - 1), pow_nonneg hT 3]
  · have ht1 : 1 ≤ t := le_of_lt (lt_of_not_ge hsmall)
    have hlog0 : 0 ≤ log t := log_nonneg ht1
    have hlog : log t ≤ t := (log_le_sub_one_of_pos ht).trans (by linarith)
    have hsq : (log t) ^ 2 ≤ t ^ 2 := by nlinarith
    calc
      t * (log t) ^ 2 ≤ t * t ^ 2 := mul_le_mul_of_nonneg_left hsq ht.le
      _ = t ^ 3 := by ring
      _ ≤ T ^ 3 := by gcongr
      _ ≤ 4 + T ^ 3 := by linarith

theorem log_sq_le_sqrt_gap {t d T : ℝ} (ht : 0 < t) (hd : 0 ≤ d)
    (hdt : d ≤ t) (htT : t ≤ T) :
    d ^ 2 * (log t) ^ 2 ≤ 8 * (4 + T ^ 3) * sqrt T *
      (sqrt t - (sqrt (t + d) + sqrt (t - d)) / 2) := by
  have hg := sqrt_gap ht hd hdt
  have hgap : 0 ≤ sqrt t - (sqrt (t + d) + sqrt (t - d)) / 2 := by
    have hs : 0 < 8 * t * sqrt t := by positivity
    exact nonneg_of_mul_nonneg_right ((sq_nonneg d).trans hg) hs
  have htlog := time_log_sq_bound ht htT
  have hT0 : 0 ≤ T := ht.le.trans htT
  have hT : 0 ≤ 4 + T ^ 3 := by positivity
  calc
    d ^ 2 * (log t) ^ 2 ≤
        (8 * t * sqrt t * (sqrt t - (sqrt (t + d) + sqrt (t - d)) / 2)) * (log t) ^ 2 :=
      mul_le_mul_of_nonneg_right hg (sq_nonneg _)
    _ = 8 * (t * (log t) ^ 2) * sqrt t *
        (sqrt t - (sqrt (t + d) + sqrt (t - d)) / 2) := by ring
    _ ≤ 8 * (4 + T ^ 3) * sqrt T *
        (sqrt t - (sqrt (t + d) + sqrt (t - d)) / 2) := by gcongr

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem norm_sq_two_le (u q : E) : ‖u‖ ^ 2 ≤ 2 * ‖q‖ ^ 2 + 2 * ‖u - q‖ ^ 2 := by
  have h : ‖u‖ ≤ ‖q‖ + ‖u - q‖ := by
    calc
      _ = ‖q + (u - q)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  have hs := pow_le_pow_left₀ (norm_nonneg u) h 2
  nlinarith only [hs, sq_nonneg (‖q‖ - ‖u - q‖)]

/-- A direct quadratic travel estimate; only the pre-step position needs a bound. -/
theorem spatial_sq_drift {R d : ℝ} (hd : 0 ≤ d) {x qp qm q : E} (hx : ‖x‖ ≤ R) :
    (‖x + d • qp‖ ^ 2 + ‖x - d • qm‖ ^ 2) / 2 ≤ ‖x‖ ^ 2 +
      2 * d ^ 2 * ‖q‖ ^ 2 + R * d ^ 2 +
      (R / 2 + d ^ 2) * (‖qp - q‖ ^ 2 + ‖qm - q‖ ^ 2) := by
  have hR : 0 ≤ R := (norm_nonneg x).trans hx
  have hp : inner ℝ x (qp - q) ≤ R * ‖qp - q‖ :=
    (real_inner_le_norm x _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have hm : -inner ℝ x (qm - q) ≤ R * ‖qm - q‖ := by
    calc
      _ ≤ |inner ℝ x (qm - q)| := neg_le_abs _
      _ ≤ ‖x‖ * ‖qm - q‖ := abs_real_inner_le_norm x _
      _ ≤ _ := mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  rw [inner_sub_right] at hp hm
  have hc : inner ℝ x qp - inner ℝ x qm ≤ R * (‖qp - q‖ + ‖qm - q‖) := by
    linarith
  have h1 := mul_le_mul_of_nonneg_left hc hd
  have h2 := mul_le_mul_of_nonneg_left (add_le_add (norm_sq_two_le qp q)
    (norm_sq_two_le qm q)) (sq_nonneg d)
  have hy : d * (‖qp - q‖ + ‖qm - q‖) ≤
      d ^ 2 + (‖qp - q‖ ^ 2 + ‖qm - q‖ ^ 2) / 2 := by
    nlinarith only [sq_nonneg (d - ‖qp - q‖), sq_nonneg (d - ‖qm - q‖)]
  have h3 := mul_le_mul_of_nonneg_left hy hR
  rw [norm_add_sq_real, norm_sub_sq_real, inner_smul_right, inner_smul_right,
    norm_smul, norm_smul, Real.norm_of_nonneg hd]
  nlinarith only [h1, h2, h3]

def potential (C R : ℝ) (x : E) (t : ℝ) : ℝ :=
  ‖x‖ ^ 2 + (R + 4 * C ^ 2 * (1 + log (R + 18)) ^ 4) * t * (32 - t) +
    524800 * C ^ 2 * sqrt t

def initialPotential (C R : ℝ) : ℝ :=
  31 * (R + 4 * C ^ 2 * (1 + log (R + 18)) ^ 4) + 524800 * C ^ 2

theorem potential_initial (C R : ℝ) : potential C R (0 : E) 1 = initialPotential C R := by
  simp [potential, initialPotential]
  ring

theorem norm_sq_le_potential {C R t : ℝ} {x : E} (hR : 0 ≤ R) (ht : 0 ≤ t)
    (ht16 : t ≤ 16) : ‖x‖ ^ 2 ≤ potential C R x t := by
  dsimp [potential]
  have h32 : 0 ≤ 32 - t := by linarith
  have h1 : 0 ≤ (R + 4 * C ^ 2 * (1 + log (R + 18)) ^ 4) * t * (32 - t) := by positivity
  have h2 : 0 ≤ 524800 * C ^ 2 * sqrt t := by positivity
  linarith

theorem potential_drift {C R d t : ℝ} {x qp qm q : E}
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (ht : 0 < t) (hdt : d ≤ t) (ht16 : t ≤ 16)
    (hx : ‖x‖ ≤ R)
    (hq : ‖q‖ ≤ C * ((1 + log (R + 18)) ^ 2 + |log t|)) :
    (potential C R (x + d • qp) (t + d) + potential C R (x - d • qm) (t - d)) / 2 ≤
      potential C R x t + (R + 1) * (‖qp - q‖ ^ 2 + ‖qm - q‖ ^ 2) := by
  have hx2 := spatial_sq_drift hd hx (qp := qp) (qm := qm) (q := q)
  have hlog := log_sq_le_sqrt_gap ht hd hdt ht16
  norm_num at hlog
  have hq0 : 0 ≤ C * ((1 + log (R + 18)) ^ 2 + |log t|) := (norm_nonneg q).trans hq
  have hq2 := pow_le_pow_left₀ (norm_nonneg q) hq 2
  have hqs : ‖q‖ ^ 2 ≤ 2 * C ^ 2 * ((1 + log (R + 18)) ^ 4 + (log t) ^ 2) := by
    have hs := mul_nonneg (sq_nonneg C)
      (sq_nonneg ((1 + log (R + 18)) ^ 2 - |log t|))
    have he := congrArg (fun u : ℝ => C ^ 2 * u) (sq_abs (log t))
    nlinarith only [hq2, hs, he]
  have hqmul := mul_le_mul_of_nonneg_left hqs (by positivity : 0 ≤ 2 * d ^ 2)
  have hlmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 4 * C ^ 2)
  have hR : 0 ≤ R := (norm_nonneg x).trans hx
  have hcoef : R / 2 + d ^ 2 ≤ R + 1 := by nlinarith
  have he := mul_le_mul_of_nonneg_right hcoef
    (by positivity : 0 ≤ ‖qp - q‖ ^ 2 + ‖qm - q‖ ^ 2)
  dsimp [potential]
  nlinarith only [hx2, hqmul, hlmul, he]

end

end Submission.Obl.iharm_propagation_finite_laws
