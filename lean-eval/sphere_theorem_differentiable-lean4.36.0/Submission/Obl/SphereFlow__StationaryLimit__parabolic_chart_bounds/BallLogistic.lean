import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.LocalLogistic

/-! Choosing a spatial cutoff for the local scalar maximum estimate. -/

open Set Filter Topology
open scoped ContDiff

namespace Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time
open Submission.Obl.SphereFlow__SurfaceParabolic__short_time.B1

theorem contDiffOn_principalL {Ω : Set R2} (hΩ : IsOpen Ω)
    {a : Fin 2 → Fin 2 → R2 → ℝ} {f : R2 → ℝ}
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) Ω) (hf : ContDiffOn ℝ ∞ f Ω) :
    ContDiffOn ℝ ∞ (principalL a f) Ω :=
  ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    (ha i j).mul (pd_contDiffOn hΩ (pd_contDiffOn hΩ hf (eb j)) (eb i))

theorem contDiffOn_principalG {Ω : Set R2} (hΩ : IsOpen Ω)
    {a : Fin 2 → Fin 2 → R2 → ℝ} {f g : R2 → ℝ}
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) (hg : ContDiffOn ℝ ∞ g Ω) :
    ContDiffOn ℝ ∞ (principalG a f g) Ω :=
  ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    ((ha i j).mul (pd_contDiffOn hΩ hf (eb i))).mul (pd_contDiffOn hΩ hg (eb j))

theorem principalG_sq_cutoff {χ : R2 → ℝ} {z : R2} (hχ : DifferentiableAt ℝ χ z)
    (a : Fin 2 → Fin 2 → R2 → ℝ) :
    principalG a (fun y => χ y ^ 2) (fun y => χ y ^ 2) z =
      4 * χ z ^ 2 * principalG a χ χ z := by
  have hi (i : Fin 2) : pd (eb i) (fun y => χ y ^ 2) z = 2 * χ z * pd (eb i) χ z :=
    fieldD_sq (fun _ => eb i) hχ
  simp only [principalG, hi, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- An interior ball bound for a logistic subsolution, uniform after any
positive waiting time. -/
theorem ball_logistic_bound {Ω : Set R2} (hΩ : IsOpen Ω) {z₀ : R2} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hRΩ : Metric.closedBall z₀ R ⊆ Ω)
    {a : Fin 2 → Fin 2 → R2 → ℝ} (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) Ω)
    (hsquare : ∀ z ∈ Ω, ∃ v w : R2, ∀ i j, a i j z = v i * v j + w i * w j)
    {C d E τ δ : ℝ} (hC : 0 ≤ C) (hd : 0 < d) (hE : 0 ≤ E)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) {e u : ℝ → R2 → ℝ}
    (hu : ContDiffOn ℝ ∞ (fun p : ℝ × R2 => u p.1 p.2) (Ioi τ ×ˢ Ω))
    (hupos : ∀ t > τ, ∀ z ∈ Metric.closedBall z₀ R, 0 ≤ u t z)
    (he : ∀ t > τ, ∀ z ∈ Metric.closedBall z₀ R, 0 ≤ e t z ∧ e t z ≤ E)
    (hevol : ∀ t > τ, ∀ z ∈ Metric.closedBall z₀ R,
      deriv (fun s => u s z) t - e t z * principalL a (u t) z ≤ C - d * u t z ^ 2) :
    ∃ B : ℝ, ∀ t : ℝ, τ + δ ≤ t → ∀ z ∈ Metric.closedBall z₀ r, u t z ≤ B := by
  let χ : ContDiffBump z₀ := ⟨r, R, hr, hrR⟩
  let η : R2 → ℝ := fun z => χ z ^ 2
  have hχ : ContDiff ℝ ∞ (χ : R2 → ℝ) := χ.contDiff
  have hη : ContDiff ℝ ∞ η := hχ.pow 2
  have hηrange : ∀ z ∈ Metric.closedBall z₀ R, 0 ≤ η z ∧ η z ≤ 1 := by
    intro z _
    have h0 := χ.nonneg (x := z)
    have h1 := χ.le_one (x := z)
    dsimp [η]
    constructor
    · positivity
    · nlinarith only [h0, h1]
  have hηsupport : Function.support η ⊆ interior (Metric.closedBall z₀ R) := by
    intro z hz
    have hχz : χ z ≠ 0 := by
      intro h
      apply hz
      simp only [η, h, zero_pow (by omega : 2 ≠ 0)]
    have hball : z ∈ Metric.ball z₀ R := by
      have hmem : z ∈ Function.support χ := hχz
      rw [χ.support_eq] at hmem
      exact hmem
    exact Metric.ball_subset_interior_closedBall hball
  obtain ⟨B₁, hB₁⟩ := (isCompact_closedBall z₀ R).exists_bound_of_continuousOn
    ((contDiffOn_principalL hΩ ha hη.contDiffOn).continuousOn.mono hRΩ)
  obtain ⟨B₂, hB₂⟩ := (isCompact_closedBall z₀ R).exists_bound_of_continuousOn
    ((contDiffOn_principalG hΩ ha hχ.contDiffOn hχ.contDiffOn).continuousOn.mono hRΩ)
  let B := max 0 B₁ + 4 * max 0 B₂
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hηL : ∀ z ∈ Metric.closedBall z₀ R, |principalL a η z| ≤ B := by
    intro z hz
    have h := hB₁ z hz
    rw [Real.norm_eq_abs] at h
    have h1 : B₁ ≤ max 0 B₁ := le_max_right _ _
    have h2 : 0 ≤ max 0 B₂ := le_max_left _ _
    dsimp [B]
    linarith
  have hηG : ∀ z ∈ Metric.closedBall z₀ R, principalG a η η z ≤ B * η z := by
    intro z hz
    have h := (le_abs_self (principalG a χ χ z)).trans (by
      simpa only [Real.norm_eq_abs] using hB₂ z hz)
    change principalG a (fun y => χ y ^ 2) (fun y => χ y ^ 2) z ≤ _
    rw [principalG_sq_cutoff (hχ.differentiable (by simp) z)]
    have hmul := mul_le_mul_of_nonneg_left (h.trans (le_max_right 0 B₂))
      (show 0 ≤ 4 * χ z ^ 2 by positivity)
    have h0 := mul_nonneg (le_max_left (0 : ℝ) B₁) (sq_nonneg (χ z))
    dsimp [B, η]
    nlinarith only [hmul, h0]
  obtain ⟨B₀, hB₀⟩ := local_logistic_bound hΩ (isCompact_closedBall z₀ R) hRΩ
    hη.contDiffOn hηrange hηsupport hsquare hB hC hd hE hδ hδ1 hηL hηG hu hupos he hevol
  refine ⟨B₀, ?_⟩
  intro t ht z hz
  have hzR : z ∈ Metric.closedBall z₀ R := Metric.closedBall_subset_closedBall hrR.le hz
  have h := hB₀ t ht z hzR
  have hηz : η z = 1 := by
    have hχz : χ z = 1 := χ.one_of_mem_closedBall hz
    simp only [η, hχz, one_pow]
  simpa only [hηz, one_mul] using h

end Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds
