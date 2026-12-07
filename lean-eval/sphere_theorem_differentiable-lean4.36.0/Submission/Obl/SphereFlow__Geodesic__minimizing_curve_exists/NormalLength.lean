import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.NormalRadius
import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.EuclideanLength

open Set Filter
open scoped ContDiff Topology

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
namespace CoordinateSpray.NormalNeighborhood

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {Γ : E → E →L[ℝ] E →L[ℝ] E}
  {U : Set E} {q : E} (N : NormalNeighborhood g Γ U q)

set_option maxHeartbeats 20000000 in
/-- The regularized radial potential has dual differential bounded by one, including at its
center. This avoids differentiating the nonsmooth distance function at the center. -/
theorem regularized_radius_fderiv_le
    (hg : ∀ z ∈ U, DifferentiableAt ℝ g z)
    (hcompat : ∀ z ∈ U, ∀ a b c,
      fderiv ℝ g z a b c = g z (Γ z a b) c + g z b (Γ z a c))
    (hsymm : ∀ z ∈ U, ∀ a b, g z a b = g z b a)
    (hpos : ∀ z ∈ U, ∀ v : E, v ≠ 0 → 0 < g z v v)
    {ε : ℝ} (hε : 0 < ε) {z : E} (hz : z ∈ N.chart.target) (w : E) :
    |fderiv ℝ (fun y => Real.sqrt (N.radiusSq y + ε ^ 2)) z w| ≤
      Real.sqrt (g z w w) := by
  have hq := N.target_subset N.center_mem
  have hS0 := N.radiusSq_nonneg (hpos q hq) z
  have hpositive : 0 < N.radiusSq z + ε ^ 2 := add_pos_of_nonneg_of_pos hS0 (sq_pos_of_pos hε)
  have hroot := Real.sqrt_pos.mpr hpositive
  have hder := (Real.hasDerivAt_sqrt hpositive.ne').comp_hasFDerivAt z
    ((N.radiusSq_hasFDerivAt (hsymm q hq) hz).add_const (ε ^ 2))
  change |fderiv ℝ ((fun r : ℝ => Real.sqrt r) ∘ fun y => N.radiusSq y + ε ^ 2) z w| ≤
    Real.sqrt (g z w w)
  rw [hder.fderiv]
  change |(1 / (2 * Real.sqrt (N.radiusSq z + ε ^ 2))) *
    (2 * g z (N.radialVelocity z) w)| ≤ Real.sqrt (g z w w)
  have he : (1 / (2 * Real.sqrt (N.radiusSq z + ε ^ 2))) *
      (2 * g z (N.radialVelocity z) w) =
      g z (N.radialVelocity z) w / Real.sqrt (N.radiusSq z + ε ^ 2) := by ring
  rw [he, abs_div, abs_of_pos hroot]
  apply (div_le_iff₀ hroot).mpr
  have hCS := quadratic_cauchy_schwarz (g z) (hsymm z (N.target_subset hz))
    (hpos z (N.target_subset hz)) (N.radialVelocity z) w
  rw [N.radialVelocity_energy hg hcompat hz] at hCS
  calc
    |g z (N.radialVelocity z) w| ≤ Real.sqrt (N.radiusSq z) * Real.sqrt (g z w w) := hCS
    _ ≤ Real.sqrt (N.radiusSq z + ε ^ 2) * Real.sqrt (g z w w) :=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε)))
        (Real.sqrt_nonneg _)
    _ = _ := mul_comm _ _

/-- Radial distance is bounded by the length of every C1 competitor that stays in the normal
neighborhood. -/
theorem radius_le_length
    (hg : ContDiffOn ℝ ∞ g U) (hU : IsOpen U)
    (hcompat : ∀ z ∈ U, ∀ a b c,
      fderiv ℝ g z a b c = g z (Γ z a b) c + g z b (Γ z a c))
    (hsymm : ∀ z ∈ U, ∀ a b, g z a b = g z b a)
    (hpos : ∀ z ∈ U, ∀ v : E, v ≠ 0 → 0 < g z v v)
    {σ : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hσ : ContDiffOn ℝ 1 σ (Icc a b))
    (himage : MapsTo σ (Icc a b) N.chart.target) (hstart : σ a = q) :
    N.radius (σ b) ≤ ∫ t in a..b, Real.sqrt (g (σ t) (deriv σ t) (deriv σ t)) := by
  have hq := N.target_subset N.center_mem
  have hgd (z : E) (hz : z ∈ U) : DifferentiableAt ℝ g z :=
    (hg.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  apply le_of_forall_pos_le_add
  intro ε hε
  let F : E → ℝ := fun z => Real.sqrt (N.radiusSq z + ε ^ 2)
  have hF : ContDiffOn ℝ 1 F N.chart.target := by
    intro z hz
    have hpositive : 0 < N.radiusSq z + ε ^ 2 :=
      add_pos_of_nonneg_of_pos (N.radiusSq_nonneg (hpos q hq) z) (sq_pos_of_pos hε)
    have hFsmooth : ContDiffAt ℝ ∞ F z :=
      (Real.contDiffAt_sqrt hpositive.ne').comp z
        ((N.radiusSq_smooth.contDiffAt (N.chart.open_target.mem_nhds hz)).add contDiffAt_const)
    exact hFsmooth.contDiffWithinAt.of_le (by simp)
  have h := CoordinateLength.scalar_sub_le_length N.chart.open_target
    (hg.continuousOn.mono N.target_subset) hF
    (fun z hz w => N.regularized_radius_fderiv_le hgd hcompat hsymm hpos hε hz w)
    hab hσ himage
  have hFa : F (σ a) = ε := by
    simp only [F, hstart, N.radiusSq_center, zero_add, Real.sqrt_sq hε.le]
  rw [hFa] at h
  have hmono : N.radius (σ b) ≤ F (σ b) :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
  have hle := (le_abs_self (F (σ b) - ε)).trans h
  linarith

end CoordinateSpray.NormalNeighborhood
end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
