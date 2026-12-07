import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.RepellingContinuation

/-! A local image-disk estimate from the Cauchy estimate and contraction.
This is the analytic estimate used to bound logarithms of univalent maps. -/

open Complex Set Filter Topology Function Metric

namespace Submission.Obl.attachment_periodic_access_height

lemma closedBall_image_of_deriv_close {F : ℂ → ℂ} {a A : ℂ} {r : ℝ}
    (hr : 0 < r) (hA : A ≠ 0)
    (hF : ∀ w ∈ closedBall a r, DifferentiableAt ℂ F w)
    (hclose : ∀ w ∈ closedBall a r, ‖deriv F w - A‖ ≤ ‖A‖ / 2) :
    closedBall (F a) (‖A‖ * r / 2) ⊆ F '' closedBall a r := by
  intro y hy
  let G : ℂ → ℂ := fun w => w + A⁻¹ * (y - F w)
  have hgd : ∀ w ∈ closedBall a r, DifferentiableAt ℂ G w := fun w hw =>
    differentiableAt_id.add (((hF w hw).const_sub y).const_mul A⁻¹)
  have hgder : ∀ w ∈ closedBall a r, ‖deriv G w‖ ≤ 1 / 2 := by
    intro w hw
    have hh : deriv G w = 1 - deriv F w / A := by
      have hd := (hasDerivAt_id w).add (((hF w hw).hasDerivAt.const_sub y).const_mul A⁻¹)
      change HasDerivAt G (1 + A⁻¹ * -deriv F w) w at hd
      rw [hd.deriv]
      ring
    have hnA : 0 < ‖A‖ := norm_pos_iff.mpr hA
    rw [hh, show 1 - deriv F w / A = -(deriv F w - A) / A by field_simp; ring,
      norm_div, norm_neg, div_le_iff₀ hnA]
    simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul, mul_one] using hclose w hw
  have hglip (w : ℂ) (hw : w ∈ closedBall a r) (v : ℂ) (hv : v ∈ closedBall a r) :
      ‖G w - G v‖ ≤ (1 / 2 : ℝ) * ‖w - v‖ :=
    (convex_closedBall a r).norm_image_sub_le_of_norm_deriv_le hgd hgder hv hw
  have hga : ‖G a - a‖ ≤ r / 2 := by
    have hnA : 0 < ‖A‖ := norm_pos_iff.mpr hA
    dsimp only [G]
    rw [add_sub_cancel_left, norm_mul, norm_inv]
    rw [mem_closedBall, dist_eq_norm] at hy
    calc
      ‖A‖⁻¹ * ‖y - F a‖ ≤ ‖A‖⁻¹ * (‖A‖ * r / 2) :=
        mul_le_mul_of_nonneg_left hy (by positivity)
      _ = r / 2 := by field_simp
  have hmaps : ∀ w ∈ closedBall a r, G w ∈ closedBall a r := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm]
    have hh := hglip w hw a (mem_closedBall_self hr.le)
    rw [mem_closedBall, dist_eq_norm] at hw
    calc
      ‖G w - a‖ ≤ ‖G w - G a‖ + ‖G a - a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ r := by linarith
  obtain ⟨w, hw, hfix, _⟩ := exists_fixed_of_contracting (G := G) (by norm_num : (1 : ℝ) < 2)
    hmaps (by intro w hw v hv; linarith [hglip w hw v hv]) (mem_closedBall_self hr.le)
  refine ⟨w, hw, ?_⟩
  have hh : A⁻¹ * (y - F w) = 0 := by
    change w + A⁻¹ * (y - F w) = w at hfix
    linear_combination hfix
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (inv_ne_zero hA))).symm

/-- A quantitative, nonoptimal version of the local image-disk theorem. -/
lemma exists_closedBall_subset_image {F : ℂ → ℂ} {a : ℂ} {r : ℝ}
    (hr : 0 < r) (hF : DifferentiableOn ℂ F (ball a r)) :
    ∃ b ∈ ball a r,
      closedBall (F b) (r * ‖deriv F a‖ / 64) ⊆ F '' ball a r := by
  by_cases hz : deriv F a = 0
  · refine ⟨a, mem_ball_self hr, ?_⟩
    simpa [hz] using (show ({F a} : Set ℂ) ⊆ F '' ball a r from
      singleton_subset_iff.mpr (mem_image_of_mem F (mem_ball_self hr)))
  have hder := hF.deriv isOpen_ball
  have hsmall : closedBall a (r / 2) ⊆ ball a r :=
    closedBall_subset_ball (by linarith)
  have hc : ContinuousOn (fun w => (r / 2 - dist w a) * ‖deriv F w‖)
      (closedBall a (r / 2)) := by
    exact (continuous_const.sub (continuous_id.dist continuous_const)).continuousOn.mul
      (hder.continuousOn.mono hsmall).norm
  obtain ⟨b, hb, hmax⟩ := (isCompact_closedBall a (r / 2)).exists_isMaxOn
    ⟨a, mem_closedBall_self (by positivity)⟩ hc
  have hmax' := isMaxOn_iff.mp hmax
  have hweight : r / 2 * ‖deriv F a‖ ≤
      (r / 2 - dist b a) * ‖deriv F b‖ := by
    simpa only [dist_self, sub_zero] using hmax' a (mem_closedBall_self (by positivity))
  let δ : ℝ := r / 2 - dist b a
  let ρ : ℝ := δ / 2
  have hδ : 0 < δ := by
    have h1 : 0 < r / 2 * ‖deriv F a‖ := mul_pos (by positivity) (norm_pos_iff.mpr hz)
    have h2 : 0 ≤ r / 2 - dist b a := by rw [mem_closedBall] at hb; linarith
    dsimp only [δ]
    by_contra h
    have h3 : r / 2 - dist b a = 0 := le_antisymm (le_of_not_gt h) h2
    rw [h3, zero_mul] at hweight
    linarith
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hA : deriv F b ≠ 0 := by
    intro h
    rw [h, norm_zero, mul_zero] at hweight
    exact (mul_pos (by positivity : 0 < r / 2) (norm_pos_iff.mpr hz)).not_ge hweight
  have hρδ : ρ = δ / 2 := rfl
  have hδdist : δ + dist b a = r / 2 := by dsimp only [δ]; ring
  have hball : closedBall b ρ ⊆ closedBall a (r / 2) := by
    intro w hw
    rw [mem_closedBall] at hw ⊢
    have := dist_triangle w b a
    linarith
  have hbound : ∀ w ∈ closedBall b ρ, ‖deriv F w‖ ≤ 2 * ‖deriv F b‖ := by
    intro w hw
    have hm := hmax' w (hball hw)
    have hdist := dist_triangle w b a
    rw [mem_closedBall] at hw
    have hwgt : δ / 2 ≤ r / 2 - dist w a := by linarith
    have hn := mul_le_mul_of_nonneg_right hwgt (norm_nonneg (deriv F w))
    have hmul : δ * ‖deriv F w‖ ≤ δ * (2 * ‖deriv F b‖) := by
      dsimp only [δ] at hn ⊢
      nlinarith
    exact (mul_le_mul_iff_right₀ hδ).mp hmul
  have hsecond : ∀ w ∈ closedBall b (ρ / 2),
      ‖deriv (deriv F) w‖ ≤ 4 * ‖deriv F b‖ / ρ := by
    intro w hw
    have hin : closedBall w (ρ / 2) ⊆ closedBall b ρ := by
      intro v hv
      rw [mem_closedBall] at hw hv ⊢
      have := dist_triangle v w b
      linarith
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (by positivity : 0 < ρ / 2)
      (hder.diffContOnCl_ball (hin.trans (hball.trans hsmall)))
      (fun v hv => hbound v (hin (sphere_subset_closedBall hv)))
    convert hcauchy using 1 <;> ring
  have hdsmall : ∀ w ∈ closedBall b (ρ / 2), DifferentiableAt ℂ (deriv F) w := by
    intro w hw
    exact hder.differentiableAt (isOpen_ball.mem_nhds
      (hsmall (hball ((closedBall_subset_closedBall (by linarith)) hw))))
  have hclose : ∀ w ∈ closedBall b (ρ / 8),
      ‖deriv F w - deriv F b‖ ≤ ‖deriv F b‖ / 2 := by
    intro w hw
    have hw' : w ∈ closedBall b (ρ / 2) :=
      (closedBall_subset_closedBall (by linarith)) hw
    have hm := (convex_closedBall b (ρ / 2)).norm_image_sub_le_of_norm_deriv_le
      hdsmall hsecond (mem_closedBall_self (by positivity)) hw'
    rw [mem_closedBall, dist_eq_norm] at hw
    calc
      ‖deriv F w - deriv F b‖ ≤ (4 * ‖deriv F b‖ / ρ) * ‖w - b‖ := hm
      _ ≤ (4 * ‖deriv F b‖ / ρ) * (ρ / 8) :=
        mul_le_mul_of_nonneg_left hw (by positivity)
      _ = ‖deriv F b‖ / 2 := by field_simp; ring
  have hfinalball : closedBall b (ρ / 8) ⊆ ball a r :=
    (closedBall_subset_closedBall (by linarith)).trans (hball.trans hsmall)
  have himage := closedBall_image_of_deriv_close (by positivity : 0 < ρ / 8) hA
    (fun w hw => hF.differentiableAt (isOpen_ball.mem_nhds (hfinalball hw))) hclose
  refine ⟨b, hsmall hb, ?_⟩
  have hrad : r * ‖deriv F a‖ / 64 ≤ ‖deriv F b‖ * (ρ / 8) / 2 := by
    change r / 2 * ‖deriv F a‖ ≤ δ * ‖deriv F b‖ at hweight
    rw [hρδ]
    nlinarith
  exact (closedBall_subset_closedBall hrad).trans (himage.trans (image_mono hfinalball))

/-- The logarithm of an injective holomorphic map has a universal local derivative bound. -/
lemma norm_deriv_lt_of_exp_injOn {F : ℂ → ℂ} {a : ℂ} {r : ℝ}
    (hr : 0 < r) (hF : DifferentiableOn ℂ F (ball a r))
    (hinj : InjOn (fun w => Complex.exp (F w)) (ball a r)) :
    ‖deriv F a‖ < 128 * Real.pi / r := by
  obtain ⟨b, hb, hcover⟩ := exists_closedBall_subset_image hr hF
  have hrad : r * ‖deriv F a‖ / 64 < 2 * Real.pi := by
    by_contra hn
    have hn' : 2 * Real.pi ≤ r * ‖deriv F a‖ / 64 := le_of_not_gt hn
    have hmem : F b + 2 * (Real.pi : ℂ) * I ∈
        closedBall (F b) (r * ‖deriv F a‖ / 64) := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_mul]
      simpa [Real.pi_pos.le] using hn'
    obtain ⟨v, hv, hval⟩ := hcover hmem
    have hev : Complex.exp (F v) = Complex.exp (F b) := by
      rw [hval]
      exact Complex.exp_periodic (F b)
    have hvb : v = b := hinj hv hb hev
    rw [hvb] at hval
    have hzero : (2 : ℂ) * Real.pi * I = 0 := by linear_combination -hval
    have : (2 : ℝ) * Real.pi = 0 := by
      simpa using congrArg Complex.im hzero
    nlinarith [Real.pi_pos]
  rw [lt_div_iff₀ hr]
  nlinarith

end Submission.Obl.attachment_periodic_access_height
