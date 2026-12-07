import Submission.Lib.ContactMonopole
import Submission.Obl.Weinstein__boundedEnergyMonopoleFields.TemporalGauge

namespace Submission.Obl.Weinstein__boundedEnergyMonopoleFields

open Submission.Lib.MonopoleVortices Submission.Lib.ContactMonopole
open Set MeasureTheory
open scoped ContDiff

theorem box_subset_wide : box ⊆ wideBox := by
  intro p hp
  have ht : ‖p.1‖ < 1 := abs_lt.mpr hp.1
  have hz : ‖p.2‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hp.2
  change dist p 0 < 2
  rw [dist_zero_right, Prod.norm_def]
  exact (max_lt ht hz).trans (by norm_num)

/-- Apply the primitive estimate in the pairing of a fixed critical point. -/
theorem pairing_power_bound {C D r e v : ℝ} (hC : 1 ≤ C)
    (hr : 1 ≤ r) (he : 1 ≤ e)
    (h : v ≤ C * e * (1 + D * (C * r) ^ (2 / 3 : ℝ) * (C * e) ^ (1 / 3 : ℝ))) :
    v ≤ (C * (1 + D * C)) * r ^ (2 / 3 : ℝ) * e ^ (4 / 3 : ℝ) := by
  have hC₀ := zero_le_one.trans hC
  have hCpow : C ^ (2 / 3 : ℝ) * C ^ (1 / 3 : ℝ) = C := by
    rw [← Real.rpow_add (zero_lt_one.trans_le hC)]
    norm_num
  have hepow : e ^ (4 / 3 : ℝ) = e * e ^ (1 / 3 : ℝ) := by
    rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add (zero_lt_one.trans_le he), Real.rpow_one]
  have hprod : 1 ≤ r ^ (2 / 3 : ℝ) * e ^ (1 / 3 : ℝ) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hr (by norm_num)) (Real.one_le_rpow he (by norm_num))
  calc
    v ≤ C * e * (1 + D * (C * r) ^ (2 / 3 : ℝ) * (C * e) ^ (1 / 3 : ℝ)) := h
    _ = C * e * (1 + D * C * (r ^ (2 / 3 : ℝ) * e ^ (1 / 3 : ℝ))) := by
      rw [Real.mul_rpow hC₀ (zero_le_one.trans hr), Real.mul_rpow hC₀ (zero_le_one.trans he)]
      linear_combination C * e * D * r ^ (2 / 3 : ℝ) * e ^ (1 / 3 : ℝ) * hCpow
    _ ≤ C * e * ((r ^ (2 / 3 : ℝ) * e ^ (1 / 3 : ℝ)) +
          D * C * (r ^ (2 / 3 : ℝ) * e ^ (1 / 3 : ℝ))) := by
      exact mul_le_mul_of_nonneg_left (add_le_add_left hprod _) (mul_nonneg hC₀ (zero_le_one.trans he))
    _ = _ := by rw [hepow]; ring

/-- Put the selected fields in temporal gauge after applying the interior derivative estimate. -/
theorem gauged_sequence {r : ℕ → ℝ} {τ K D B : ℝ} {q : BoxFrame} {u : ℕ → Field}
    (hr : ∀ n, 1 ≤ r n) (hK : 0 < K)
    (heq : ∀ n, FieldEquations τ q K (r n) (u n))
    (hgrad : ∀ n p, p ∈ box → ∀ v,
      ‖cov (u n).A (u n).α p v‖ ≤ D * Real.sqrt (r n) * ‖v‖ ∧
      ‖cov (u n).A (u n).β p v‖ ≤ D * ‖v‖)
    (henergy : ∀ n, r n * (∫ p in box, max 0 (1 - ‖(u n).α p‖ ^ 2)) ≤ B) :
    ∃ f : ℕ → BoxSpace → ℂ, (∀ n p, p ∈ box → ‖f n p‖ = ‖(u n).α p‖) ∧
      MonopoleBounds r τ f := by
  choose A g hA hg hgauge using fun n ↦ exists_temporalGauge (u n).A ((heq n).2.2.1.mono box_subset_wide)
  let f n := g n * (u n).α
  let b n := g n * (u n).β
  have hnorm (n : ℕ) (v : BoxSpace → ℂ) (p : BoxSpace) (hp : p ∈ box) :
      ‖(g n * v) p‖ = ‖v p‖ := by
    rw [Pi.mul_apply, norm_mul, (hgauge n p hp).1, one_mul]
  let L := max K (max D B)
  have hKL : K ≤ L := le_max_left ..
  have hDL : D ≤ L := (le_max_left D B).trans (le_max_right ..)
  have hBL : B ≤ L := (le_max_right D B).trans (le_max_right ..)
  refine ⟨f, (fun n ↦ hnorm n (u n).α), L, q.X, q.Y, b, A, hK.trans_le hKL,
    q.smoothX.mono box_subset_wide, q.smoothY.mono box_subset_wide,
    (fun p hp ↦ q.oriented p (box_subset_wide hp)), ?_, ?_⟩
  · intro n
    refine ⟨(hg n).mul ((heq n).1.mono box_subset_wide),
      (hg n).mul ((heq n).2.1.mono box_subset_wide), hA n, ?_⟩
    have hi : (∫ p in box, max 0 (1 - ‖f n p‖ ^ 2)) =
        ∫ p in box, max 0 (1 - ‖(u n).α p‖ ^ 2) := by
      apply setIntegral_congr_fun (measurableSet_Ioo.prod Metric.isOpen_ball.measurableSet)
      exact fun p hp ↦ by rw [hnorm n _ p hp]
    rw [hi]
    exact (henergy n).trans hBL
  intro n p hp
  let W : BoxSpace := (τ⁻¹, 0)
  obtain ⟨hgn, ht, hF, hcov⟩ := hgauge n p hp
  have hp' := box_subset_wide hp
  have hn := Metric.isOpen_ball.mem_nhds hp'
  have hα := hcov (u n).α (((heq n).1 p hp').contDiffAt hn |>.differentiableAt (by simp))
  have hβ := hcov (u n).β (((heq n).2.1 p hp').contDiffAt hn |>.differentiableAt (by simp))
  obtain ⟨hsize, hsmall, htop, hbot, hxy, hyw, hwx, _⟩ := (heq n).2.2.2 p hp'
  have h1 := hnorm n (u n).α p hp
  have h2 := hnorm n (u n).β p hp
  have hr₀ := zero_le_one.trans (hr n)
  refine ⟨ht _, h1.trans_le (hsize.trans (add_le_add_right (div_le_div_of_nonneg_right hKL hr₀) _)),
    h2.trans_le (hsmall.trans (div_le_div_of_nonneg_right hKL (Real.sqrt_nonneg _))), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    rw [hα, norm_mul, hgn, one_mul]
    exact (hgrad n p hp v).1.trans (by gcongr)
  · intro v
    rw [hβ, norm_mul, hgn, one_mul]
    exact (hgrad n p hp v).2.trans (by gcongr)
  · simp only [f, b, hα, hβ]
    rw [show Complex.I * (g n p * cov (u n).A (u n).α p W) - g n p * cov (u n).A (u n).β p (q.X p) +
        Complex.I * (g n p * cov (u n).A (u n).β p (q.Y p)) = g n p * diracTop τ q (u n) p by
          unfold diracTop; dsimp only [W]; ring, norm_mul, hgn, one_mul]
    exact htop.trans hKL
  · simp only [f, b, hα, hβ]
    rw [show g n p * cov (u n).A (u n).α p (q.X p) + Complex.I * (g n p * cov (u n).A (u n).α p (q.Y p)) -
        Complex.I * (g n p * cov (u n).A (u n).β p W) = g n p * diracBot τ q (u n) p by
          unfold diracBot; dsimp only [W]; ring, norm_mul, hgn, one_mul]
    exact hbot.trans hKL
  · rw [hF, h1, h2]
    exact hxy.trans hKL
  · rw [hF]
    exact hyw.trans (mul_le_mul_of_nonneg_right hKL (Real.sqrt_nonneg _))
  · rw [hF]
    exact hwx.trans (mul_le_mul_of_nonneg_right hKL (Real.sqrt_nonneg _))

end Submission.Obl.Weinstein__boundedEnergyMonopoleFields
