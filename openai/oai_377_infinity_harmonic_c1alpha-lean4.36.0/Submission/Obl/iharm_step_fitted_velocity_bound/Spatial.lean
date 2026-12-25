import Submission.Obl.iharm_fit_compactness.Scale
import Submission.Obl.iharm_final_fitted_limit.Frame

open scoped Topology

namespace Submission.Obl.iharm_step_fitted_velocity_bound

open Submission.Obl.iharm_fit_compactness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma horizontal_slope_bound {C0 G : ℝ} {u : E × ℝ → ℝ}
    (hg : ∀ K : ℝ, 2 ≤ K → ∀ (x : E) (t : ℝ), ‖x‖ ≤ K → |t| ≤ K →
      |u (x, t)| ≤ G * K * (1 + Real.log K) ^ 2)
    {K t : ℝ} {x p : E} {a : ℝ} (hK : 2 ≤ K) (hx : ‖x‖ ≤ K)
    (ht : |t| ≤ 2 * K) (hp : Fit C0 u x t K p a) :
    ‖p‖ ≤ C0 + 4 * G * (1 + Real.log (2 * K)) ^ 2 := by
  have hKp : 0 < K := by linarith
  have hb (h : E) (hh : ‖h‖ ≤ K) :
      |u (x + h, t)| ≤ G * (2 * K) * (1 + Real.log (2 * K)) ^ 2 := by
    apply hg (2 * K) (by linarith) (x + h) t
    · exact (norm_add_le _ _).trans (by linarith)
    · exact ht
  have hb0 : |u (x, t)| ≤ G * (2 * K) * (1 + Real.log (2 * K)) ^ 2 := by
    simpa using hb 0 (by simpa using hKp.le)
  apply norm_le_of_abs_inner_le hKp
  intro h hh
  have he := hp.horizontal hKp.le hh
  have hd := (abs_sub (u (x + h, t)) (u (x, t))).trans (add_le_add (hb h hh) hb0)
  calc
    |inner ℝ p h| = |(u (x + h, t) - u (x, t)) -
        (u (x + h, t) - u (x, t) - inner ℝ p h)| := by congr 1; ring
    _ ≤ |u (x + h, t) - u (x, t)| +
        |u (x + h, t) - u (x, t) - inner ℝ p h| := abs_sub _ _
    _ ≤ (C0 + 4 * G * (1 + Real.log (2 * K)) ^ 2) * K := by
      linarith only [hd, he]

lemma log_doubled_square {K : ℝ} (hK : 2 ≤ K) :
    (1 + Real.log (2 * K)) ^ 2 ≤
      (1 + Real.log 2) ^ 2 * (1 + Real.log K) ^ 2 := by
  have hKp : 0 < K := by linarith
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg (by linarith)
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hKp.ne']
  have he : 1 + (Real.log 2 + Real.log K) ≤ (1 + Real.log 2) * (1 + Real.log K) := by
    nlinarith only [mul_nonneg hlog2 hlogK]
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + (Real.log 2 + Real.log K)) he 2
  simpa only [mul_pow] using hh

/-- Spatial increments at their own scale have a logarithmic bound, uniformly in the box. -/
lemma spatial_increment_bound (C0 G : ℝ) (hC : 0 ≤ C0) (hG : 0 ≤ G) :
    ∃ D : ℝ, 0 < D ∧ ∀ u : E × ℝ → ℝ, Fits C0 u →
      (∀ K : ℝ, 2 ≤ K → ∀ (x : E) (t : ℝ), ‖x‖ ≤ K → |t| ≤ K →
        |u (x, t)| ≤ G * K * (1 + Real.log K) ^ 2) →
      ∀ K : ℝ, 2 ≤ K → ∀ (x : E) (t : ℝ), ‖x‖ ≤ K →
        0 < t → t ≤ 2 * K → ∀ h : E, ‖h‖ ≤ t →
        |u (x + h, t) - u (x, t)| ≤
          D * t * ((1 + Real.log K) ^ 2 + |Real.log t|) := by
  let B := comparisonConstant C0
  let H := 1 + Real.log 2
  let D := 2 * C0 + 4 * G * H ^ 2 + 2 * B + B / Real.log 2 + 1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB : 0 < B := comparisonConstant_pos hC
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D, hD, ?_⟩
  intro u hf hg K hK x t hx ht htK h hh
  have hKp : 0 < K := by linarith
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg (by linarith)
  have hL : 1 ≤ (1 + Real.log K) ^ 2 := by nlinarith only [hlogK, sq_nonneg (Real.log K)]
  have hlogL : Real.log K ≤ (1 + Real.log K) ^ 2 := by nlinarith only [hlogK, sq_nonneg (Real.log K)]
  obtain ⟨p, a, hp⟩ := hf x t t ht
  obtain ⟨q, b, hq⟩ := hf x t K hKp
  have hqn := horizontal_slope_bound hg hK hx (by simpa [abs_of_pos ht] using htK) hq
  have hq' : ‖q‖ ≤ C0 + 4 * G * H ^ 2 * (1 + Real.log K) ^ 2 := by
    apply hqn.trans
    dsimp [H]
    nlinarith only [mul_le_mul_of_nonneg_left (log_doubled_square hK) (by positivity : 0 ≤ 4 * G)]
  have hcompare := hf.scale_compare hC ht hKp hp hq
  have hlog : |Real.log K - Real.log t| ≤ Real.log K + |Real.log t| := by
    simpa only [abs_of_nonneg hlogK] using abs_sub (Real.log K) (Real.log t)
  have hpn : ‖p‖ ≤ ‖q‖ +
      (2 + (Real.log K + |Real.log t|) / Real.log 2) * B := by
    have hn := norm_sub_le_norm_sub_add_norm_sub p q (0 : E)
    simp only [sub_zero] at hn
    have hab := abs_nonneg (a - b)
    have hb := mul_le_mul_of_nonneg_right
      (add_le_add_left ((div_le_div_iff_of_pos_right hlog2).2 hlog) 2) hB.le
    dsimp [B] at hb ⊢
    linarith only [hn, hcompare, hab, hb]
  have hcoef : C0 + ‖p‖ ≤ D * ((1 + Real.log K) ^ 2 + |Real.log t|) := by
    have hdiv : 0 ≤ B / Real.log 2 := by positivity
    have hmain : (2 + (Real.log K + |Real.log t|) / Real.log 2) * B ≤
        (2 * B + B / Real.log 2) * (1 + Real.log K) ^ 2 +
          (B / Real.log 2) * |Real.log t| := by
      have h1 := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 2 * B)
      have h2 := mul_le_mul_of_nonneg_left hlogL hdiv
      rw [add_div]
      simp only [div_eq_mul_inv] at h2 ⊢
      nlinarith only [h1, h2]
    have hC0 := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 2 * C0)
    have hDn : B / Real.log 2 ≤ D := by
      have hn : 0 ≤ 2 * C0 + 4 * G * H ^ 2 + 2 * B + 1 := by positivity
      dsimp [D]
      linarith only [hn]
    have hDlog := mul_le_mul_of_nonneg_right hDn (abs_nonneg (Real.log t))
    dsimp [D]
    nlinarith only [hpn, hq', hmain, hC0, hDlog, hL]
  have he := hp.horizontal ht.le hh
  calc
    |u (x + h, t) - u (x, t)| =
        |(u (x + h, t) - u (x, t) - inner ℝ p h) + inner ℝ p h| := by congr 1; ring
    _ ≤ |u (x + h, t) - u (x, t) - inner ℝ p h| + |inner ℝ p h| := abs_add_le _ _
    _ ≤ C0 * t + ‖p‖ * ‖h‖ := add_le_add he (abs_real_inner_le_norm _ _)
    _ ≤ (C0 + ‖p‖) * t := by nlinarith only [mul_le_mul_of_nonneg_left hh (norm_nonneg p)]
    _ ≤ D * t * ((1 + Real.log K) ^ 2 + |Real.log t|) := by
      nlinarith only [mul_le_mul_of_nonneg_right hcoef ht.le]

end Submission.Obl.iharm_step_fitted_velocity_bound
