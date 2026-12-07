import Submission.Lib.IHarmRescaling
import Submission.Lib.IHarmRegularityTail

/-!
# Geometry of the physical cylinder fits in Proposition 3.6
-/

namespace Submission.Obl.iharm_normalized_physical_fits

open Submission.Lib.IHarmRescaling

open Submission.Lib.IHarmRescaling

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The error estimate on the cylinder; the unit and positive slope conditions are separate. -/
def CylFit (U : E → ℝ) (z : E) (H η : ℝ) (N : E) (c : ℝ) : Prop :=
  ∀ Z : E, |inner ℝ N (Z - z)| ≤ H →
    ‖Z - z - inner ℝ N (Z - z) • N‖ ≤ Real.sqrt η * H →
    |U Z - U z - c * inner ℝ N (Z - z)| ≤ η * H

lemma cylFit_ball {U : E → ℝ} {z N h : E} {H η c : ℝ}
    (hN : ‖N‖ = 1) (hη : 0 ≤ η) (hη1 : η ≤ 1) (hH : 0 ≤ H)
    (hfit : CylFit U z H η N c) (hh : ‖h‖ ≤ Real.sqrt η * H) :
    |U (z + h) - U z - c * inner ℝ N h| ≤ η * H := by
  have hN0 : N ≠ 0 := by intro h; simpa [h] using hN
  have hcyl := Submission.Lib.IHarmRegularityTail.ball_increment_in_cylinder
    (P := N) hN0 hη hη1 hH hh
  simp only [hN, inv_one, one_smul] at hcyl
  simpa only [add_sub_cancel_left, real_inner_comm h N] using
    hfit (z + h) (by simpa only [add_sub_cancel_left, real_inner_comm N h] using hcyl.1)
      (by simpa only [add_sub_cancel_left, real_inner_comm N h] using hcyl.2)

/-- The perpendicular displacement is bounded by the residual from any axial translate. -/
lemma norm_perp_le_sub_axis {N h : E} (hN : ‖N‖ = 1) (s : ℝ) :
    ‖h - inner ℝ N h • N‖ ≤ ‖h - s • N‖ := by
  have heq : h - inner ℝ N h • N =
      (h - s • N) - inner ℝ (h - s • N) N • N := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hN]
    rw [real_inner_comm h N]
    simp only [one_pow, mul_one, sub_smul, one_smul]
    module
  rw [heq]
  exact Submission.Lib.IHarmRegularityTail.norm_orthogonal_component_le hN _

/-- Evaluating at an axial endpoint bounds the fitted slope using the local Lipschitz bound. -/
lemma cylFit_slope_upper {U : E → ℝ} {z N : E} {H η c L : ℝ}
    (hN : ‖N‖ = 1) (hH : 0 < H) (hfit : CylFit U z H η N c)
    (hlip : ∀ h : E, ‖h‖ ≤ H → |U (z + h) - U z| ≤ L * ‖h‖) :
    c ≤ L + η := by
  have hnorm : ‖H • N‖ = H := by simp [norm_smul, hN, abs_of_pos hH]
  have hinner : inner ℝ N (H • N) = H := by rw [inner_smul_right, real_inner_self_eq_norm_sq, hN]; ring
  have hf := hfit (z + H • N)
  simp only [add_sub_cancel_left, hinner, sub_self, norm_zero] at hf
  have he := hf (by simp [abs_of_pos hH]) (mul_nonneg (Real.sqrt_nonneg _) hH.le)
  have hl := hlip (H • N) (by rw [hnorm])
  rw [hnorm] at hl
  have he' := (abs_le.mp he).1
  have hl' := (abs_le.mp hl).2
  nlinarith

/-- The exact increment in one unit direction prevents the fitted slope from vanishing. -/
lemma cylFit_slope_lower {U : E → ℝ} {z N e : E} {H η c : ℝ}
    (hN : ‖N‖ = 1) (he : ‖e‖ = 1) (hH : 0 < H) (hη : 0 < η) (hη1 : η ≤ 1)
    (hc : 0 ≤ c) (hfit : CylFit U z H η N c)
    (hinc : ∀ s : ℝ, U (z + s • e) = U z + s) :
    1 - Real.sqrt η ≤ c := by
  let s := Real.sqrt η * H
  have hs : 0 < s := mul_pos (Real.sqrt_pos.2 hη) hH
  have hs_norm : ‖s • e‖ = s := by simp [norm_smul, he, abs_of_pos hs]
  have hf := cylFit_ball hN hη.le hη1 hH.le hfit
    (h := s • e) (by rw [hs_norm])
  rw [hinc, add_sub_cancel_left, inner_smul_right] at hf
  have hinner : inner ℝ N e ≤ 1 := by
    calc
      inner ℝ N e ≤ ‖N‖ * ‖e‖ := real_inner_le_norm _ _
      _ = 1 := by rw [hN, he, mul_one]
  have hcinner : c * inner ℝ N e ≤ c := by nlinarith
  have hsq : Real.sqrt η * s = η * H := by
    dsimp [s]
    nlinarith [Real.sq_sqrt hη.le]
  have hf' := (abs_le.mp hf).2
  have heq : c * (s * inner ℝ N e) = s * (c * inner ℝ N e) := by ring
  rw [heq, ← hsq] at hf'
  nlinarith

/-- Bounds which can be applied uniformly to all sufficiently small fits. -/
lemma cylFit_slope_bounds {U : E → ℝ} {z N e : E} {H η c L : ℝ}
    (hN : ‖N‖ = 1) (he : ‖e‖ = 1) (hH : 0 < H) (hη : 0 < η) (hη4 : η ≤ 1 / 4)
    (hc : 0 ≤ c) (hfit : CylFit U z H η N c)
    (hinc : ∀ s : ℝ, U (z + s • e) = U z + s)
    (hlip : ∀ h : E, ‖h‖ ≤ H → |U (z + h) - U z| ≤ L * ‖h‖) :
    1 / 2 ≤ c ∧ c ≤ L + 1 := by
  have hη1 : η ≤ 1 := by linarith
  have hs : Real.sqrt η ≤ 1 / 2 := by
    nlinarith [Real.sq_sqrt hη.le, Real.sqrt_nonneg η]
  constructor
  · have h := cylFit_slope_lower hN he hH hη hη1 hc hfit hinc
    linarith
  · have h := cylFit_slope_upper hN hH hfit hlip
    linarith

end Submission.Obl.iharm_normalized_physical_fits
