import Submission.Lib.MonopoleVortices

/-! # Absorbing the first derivatives in a scaled interior estimate -/

namespace Submission.Obl.Weinstein__interiorSpinorGradients

open Submission.Lib.MonopoleVortices
open Set Metric

/-- Maximize distance to the boundary times the gradient. A local estimate on a ball
containing the doubled frame ellipsoid then yields a uniform bound on the unit box. -/
theorem weighted_interior_bound {N D : ℝ} (hN : 1 ≤ N) (hD : 1 ≤ D) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (s : ℝ) (G : BoxSpace → ℝ), 1 ≤ s →
      ContinuousOn G (closedBall 0 (3/2)) → (∀ p, 0 ≤ G p) →
      (∀ p ∈ ball 0 (3/2), ∀ h : ℝ, 0 < h → h*s ≤ 1 → 2*h*N ≤ 1/4 →
        closedBall p (2*h*N) ⊆ ball 0 (3/2) →
        (∀ x ∈ closedBall p (2*h*N), G x ≤ 2*G p) →
        h*G p ≤ D*(1+(h*s)*(h*(2*G p)))) →
      ∀ p ∈ box, G p ≤ C*s := by
  have n₀ : 0 < N := by linarith
  have d₀ : 0 < D := by linarith
  refine ⟨256*N*D^2, ?_, ?_⟩
  · have h := one_le_mul_of_one_le_of_one_le hN (one_le_pow₀ hD (n := 2))
    linarith
  intro s G hs hcont hG step
  let Q := closedBall (0 : BoxSpace) (3/2 : ℝ)
  let d := fun x : BoxSpace ↦ 3/2 - ‖x‖
  have sc : 0 < s := by linarith
  have dc : Continuous d := continuous_const.sub continuous_norm
  obtain ⟨x, hx, hmax⟩ := (isCompact_closedBall (0 : BoxSpace) (3/2)).exists_isMaxOn
    ⟨0, mem_closedBall_self (by norm_num)⟩ (dc.continuousOn.mul hcont)
  have maximal : ∀ y ∈ Q, d y * G y ≤ d x * G x := isMaxOn_iff.mp hmax
  have dx₀ : 0 ≤ d x := by simpa [d, mem_closedBall, dist_zero_right, sub_nonneg] using hx
  have dx₂ : d x ≤ 2 := by dsimp [d]; linarith [norm_nonneg x]
  have interior : d x * G x ≤ 128*N*D^2*s := by
    rcases dx₀.eq_or_lt with zero | dx
    · rw [← zero, zero_mul]; positivity
    let h := d x / (64*N*D*s)
    have hh : 0 < h := div_pos dx (by positivity)
    have scale : h*(64*N*D*s) = d x := div_mul_cancel₀ _ (by positivity)
    have space_bound : 64*(h*N) ≤ d x := by
      rw [← scale]
      have ds := one_le_mul_of_one_le_of_one_le hD hs
      nlinarith only [mul_le_mul_of_nonneg_left ds (by positivity : 0 ≤ 64*(h*N))]
    have scale_bound : 64*(D*h*s) ≤ d x := by
      rw [← scale]
      nlinarith only [mul_le_mul_of_nonneg_left hN (by positivity : 0 ≤ 64*(D*h*s))]
    have hs₁ : h*s ≤ 1 := by
      nlinarith only [scale_bound, dx₂, mul_le_mul_of_nonneg_right hD (mul_nonneg hh.le sc.le)]
    have hr : 2*h*N ≤ 1/4 := by linarith
    have margin (y : BoxSpace) (hy : y ∈ closedBall x (2*h*N)) : d x/2 ≤ d y := by
      have tri := dist_triangle y x 0
      simp only [dist_zero_right] at tri
      have hxy := mem_closedBall.mp hy
      dsimp [d] at space_bound dx ⊢
      linarith
    have inside : closedBall x (2*h*N) ⊆ ball 0 (3/2) := by
      intro y hy
      have m := margin y hy
      apply mem_ball_zero_iff.mpr
      dsimp [d] at m dx
      linarith
    have local_bound (y : BoxSpace) (hy : y ∈ closedBall x (2*h*N)) : G y ≤ 2*G x := by
      have H := maximal y (ball_subset_closedBall (inside hy))
      apply le_of_mul_le_mul_left (a := d x) _ dx
      linarith only [H, mul_le_mul_of_nonneg_right (margin y hy) (hG y)]
    have hx' : x ∈ ball 0 (3/2) := mem_ball_zero_iff.mpr (by simpa [d] using dx)
    have est := step x hx' h hh hs₁ hr inside local_bound
    have coeff : 2*(D*h*s) ≤ 1/2 := by linarith
    have absorb : h*G x ≤ 2*D := by
      nlinarith only [est, mul_le_mul_of_nonneg_right coeff (mul_nonneg hh.le (hG x))]
    rw [← scale]
    nlinarith only [mul_le_mul_of_nonneg_right absorb (by positivity : 0 ≤ 64*N*D*s)]
  intro p hp
  have pn : ‖p‖ < 1 := by
    rw [Prod.norm_def, max_lt_iff]
    exact ⟨abs_lt.mpr hp.1, mem_ball_zero_iff.mp hp.2⟩
  have pQ : p ∈ Q := mem_closedBall.mpr (by rw [dist_zero_right]; linarith)
  have dp : 1/2 ≤ d p := by dsimp [d]; linarith
  linarith only [maximal p pQ, interior, mul_le_mul_of_nonneg_right dp (hG p)]

end Submission.Obl.Weinstein__interiorSpinorGradients
