import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NativeOriginalFrames

/-!
Whole ORIGINAL packets have physical diameter comparable to their clock.
One actual assigned bounded-velocity line controls the moving center; raw
polynomial/center coefficient heights do not enter this localization.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open Submission.Lib.K4ChartLifting

noncomputable section

section Original

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {N L κ₁ δ₀ σ : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 N L ω ν E B f κ₁ m s δ₀ Mp Dp σ)

include hp in
/-- An ACTUAL bounded line in the assignment bounds the original chart speed.
The clock and frame-entry factors cancel exactly. -/
theorem original_center_velocity_bound (b : Fin p.C) (l : Trajectory)
    (hl : l ∈ p.assigned b) {K : ℝ} (hvel : ‖planarVelocity l‖ ≤ K) :
    ‖p.velocity b‖ ≤ K + 2 * p.κ ^ 2 := by
  have hc := hp.chart b
  have hκ : 0 ≤ p.κ := zero_le_one.trans hp.one_le_slack
  have hT : (0 : ℝ) < (2 : ℝ) ^ p.T (p.lev b) := by positivity
  have hv := Submission.Lib.K4XInterface.gchart_velocity hc hl
  change ‖Matrix.toEuclideanLin (p.frame b)⁻¹
    (planarVelocity l - p.velocity b)‖ ≤ 2 * p.κ * (2 : ℝ) ^ p.T (p.lev b) at hv
  have hdiff : ‖planarVelocity l - p.velocity b‖ ≤ 2 * p.κ ^ 2 := by
    calc
      _ = ‖Matrix.toEuclideanLin (p.frame b)
          (Matrix.toEuclideanLin (p.frame b)⁻¹ (planarVelocity l - p.velocity b))‖ := by
        rw [Submission.Lib.K4XInterface.toEuclideanLin_inv_cancel (p.frame b) hc.1]
      _ ≤ (∑ i : Fin 2, ∑ j : Fin 2, |p.frame b i j|) *
          ‖Matrix.toEuclideanLin (p.frame b)⁻¹ (planarVelocity l - p.velocity b)‖ :=
        norm_toEuclideanLin_le _ _
      _ ≤ (p.κ / (2 : ℝ) ^ p.T (p.lev b)) *
          (2 * p.κ * (2 : ℝ) ^ p.T (p.lev b)) :=
        mul_le_mul hc.2.2.2.1 hv (norm_nonneg _) (by positivity)
      _ = _ := by field_simp; <;> ring
  calc
    _ = ‖planarVelocity l - (planarVelocity l - p.velocity b)‖ := by congr 1; abel
    _ ≤ ‖planarVelocity l‖ + ‖planarVelocity l - p.velocity b‖ := norm_sub_le _ _
    _ ≤ K + 2 * p.κ ^ 2 := add_le_add hvel hdiff

include hp in
/-- Every pair of points of the ENTIRE original assigned packet is close,
once one genuine assigned line has the problem's bounded velocity. -/
theorem original_packet_physical_diameter (b : Fin p.C) (anchor : Trajectory)
    (hanchor : anchor ∈ p.assigned b) {K : ℝ} (hvel : ‖planarVelocity anchor‖ ≤ K)
    (z z' : Incidence) (hz : z ∈ p.packet b) (hz' : z' ∈ p.packet b) :
    ∀ i : Fin 3, |point z.1 z.2 i.castSucc - point z'.1 z'.2 i.castSucc| ≤
      originalClockLength p b * (K + 4 * p.κ ^ 2 + 1) := by
  have hc := hp.chart b
  have hκ : 0 ≤ p.κ := zero_le_one.trans hp.one_le_slack
  have hK : 0 ≤ K := (norm_nonneg _).trans hvel
  have hq : 0 < originalClockLength p b := originalClockLength_pos p b
  have hu := original_center_velocity_bound hp b anchor hanchor hvel
  have ht : |z.2 - z'.2| ≤ originalClockLength p b := by
    have hend : ((p.bin b : ℝ) + 1) / (2 : ℝ) ^ p.T (p.lev b) -
        (p.bin b : ℝ) / (2 : ℝ) ^ p.T (p.lev b) = originalClockLength p b := by
      dsimp [originalClockLength]
      ring
    exact abs_le.mpr ⟨by linarith [hz.2.1, hz'.2.2], by linarith [hz.2.2, hz'.2.1]⟩
  let Z := Matrix.toEuclideanLin (p.frame b)⁻¹
    (planarPoint z.1 z.2 - p.center b - z.2 • p.velocity b)
  let Z' := Matrix.toEuclideanLin (p.frame b)⁻¹
    (planarPoint z'.1 z'.2 - p.center b - z'.2 • p.velocity b)
  have hZ : ‖Z‖ ≤ p.κ := (((hc.2.2.2.2.2.2.2.2.2.1 z.1 hz.1).2.2 z.2 hz.2).1)
  have hZ' : ‖Z'‖ ≤ p.κ := (((hc.2.2.2.2.2.2.2.2.2.1 z'.1 hz'.1).2.2 z'.2 hz'.2).1)
  have hrep : planarPoint z.1 z.2 - planarPoint z'.1 z'.2 =
      (z.2 - z'.2) • p.velocity b + Matrix.toEuclideanLin (p.frame b) (Z - Z') := by
    dsimp [Z, Z']
    rw [map_sub, Submission.Lib.K4XInterface.toEuclideanLin_inv_cancel (p.frame b) hc.1,
      Submission.Lib.K4XInterface.toEuclideanLin_inv_cancel (p.frame b) hc.1, sub_smul]
    abel
  have hnorm : ‖planarPoint z.1 z.2 - planarPoint z'.1 z'.2‖ ≤
      originalClockLength p b * (K + 4 * p.κ ^ 2) := by
    rw [hrep]
    calc
      _ ≤ ‖(z.2 - z'.2) • p.velocity b‖ + ‖Matrix.toEuclideanLin (p.frame b) (Z - Z')‖ :=
        norm_add_le _ _
      _ ≤ |z.2 - z'.2| * ‖p.velocity b‖ +
          (∑ i : Fin 2, ∑ j : Fin 2, |p.frame b i j|) * ‖Z - Z'‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add le_rfl (norm_toEuclideanLin_le _ _)
      _ ≤ originalClockLength p b * (K + 2 * p.κ ^ 2) +
          (p.κ / (2 : ℝ) ^ p.T (p.lev b)) * (2 * p.κ) := by
        apply add_le_add
        · exact mul_le_mul ht hu (norm_nonneg _) hq.le
        · exact mul_le_mul hc.2.2.2.1 ((norm_sub_le _ _).trans (by linarith))
            (norm_nonneg _) (by positivity)
      _ = _ := by dsimp [originalClockLength]; ring
  have hlarge : originalClockLength p b * (K + 4 * p.κ ^ 2) ≤
      originalClockLength p b * (K + 4 * p.κ ^ 2 + 1) := by nlinarith
  intro i
  fin_cases i
  · exact ht.trans (by nlinarith [sq_nonneg p.κ])
  · exact (plane_abs_le_norm (planarPoint z.1 z.2 - planarPoint z'.1 z'.2) 0).trans
      (hnorm.trans hlarge)
  · exact (plane_abs_le_norm (planarPoint z.1 z.2 - planarPoint z'.1 z'.2) 1).trans
      (hnorm.trans hlarge)

end Original
end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
