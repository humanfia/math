import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.PinchingRegion
import Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder.Compactness

open Set Metric

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay

open Submission.Obl.SphereFlow__PIC2__shifted_cone_step
open Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder (form dot)

theorem roundCoefficient_round {n : ℕ} (hn : 2 ≤ n) :
    roundCoefficient (round n) = 1 := by
  rw [roundCoefficient, Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse.scal_round]
  exact div_self (ne_of_gt (round_denominator_pos hn))

theorem scalarFree_round {n : ℕ} (hn : 2 ≤ n) : scalarFree (round n) = 0 := by
  simp only [scalarFree, roundCoefficient_round hn, one_smul, sub_self]

theorem exists_powerPinching_radius {n : ℕ} (hn : 3 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ R : CurvatureArray n, Alg R → ‖R - round n‖ < δ →
      R ∈ powerPinchingSet n ε := by
  let U : Set (CurvatureArray n) := {R | 1 < 2 * roundCoefficient R ∧
    defectEnergy R < ε ^ 2 * (2 * roundCoefficient R) ^ pinchingExponent n}
  have hc := (continuous_roundCoefficient n).const_mul 2
  have hU : IsOpen U := by
    rw [show U = {R | 1 < 2 * roundCoefficient R} ∩
      {R | defectEnergy R < ε ^ 2 * (2 * roundCoefficient R) ^ pinchingExponent n} from
        Set.setOf_and]
    exact (isOpen_lt (continuous_const (y := (1 : ℝ))) hc).inter
      (isOpen_lt (continuous_defectEnergy n)
        ((hc.rpow_const (fun _ => Or.inr (pinchingExponent_bounds hn).1.le)).const_mul (ε ^ 2)))
  have hround : round n ∈ U := by
    dsimp [U]
    rw [roundCoefficient_round (by omega), defectEnergy, scalarFree_round (by omega)]
    simp only [tensorPair, Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_one]
    constructor
    · norm_num
    · positivity
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hround)
  refine ⟨δ, hδ, fun R hR hdist => ?_⟩
  have hmem := hsub (show R ∈ ball (round n) δ by simpa only [mem_ball, dist_eq_norm] using hdist)
  exact ⟨hR, hmem.1.le, hmem.2.le⟩

/-- The norm of an algebraic curvature tensor is controlled by its sectional
evaluations. The constant is dimension-dependent and uniform over the tensor. -/
theorem exists_sectional_norm_constant (n : ℕ) :
    ∃ B > 0, ∀ (R : CurvatureArray n) (η : ℝ), Alg R → 0 < η →
      (∀ u v : Fin n → ℝ, dot u u = 1 → dot v v = 1 → dot u v = 0 →
        |form R u v u v| ≤ η) → ‖R‖ ≤ B * η := by
  obtain ⟨B, hB, hbound⟩ :=
    (Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder.bounded_of_sectional_bounds
      n (-1) 1).exists_pos_norm_le
  refine ⟨B, hB, fun R η hR hη hsec => ?_⟩
  have hscaled : ‖η⁻¹ • R‖ ≤ B := by
    apply hbound
    refine ⟨hR.smul _, fun u v hu hv huv => ?_⟩
    apply abs_le.mp
    rw [Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder.form_smul,
      abs_mul, abs_of_pos (inv_pos.mpr hη)]
    exact (mul_le_mul_of_nonneg_left (hsec u v hu hv huv) (inv_nonneg.mpr hη.le)).trans_eq
      (inv_mul_cancel₀ (ne_of_gt hη))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hη)] at hscaled
  calc
    ‖R‖ = η * (η⁻¹ * ‖R‖) := by rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hη), one_mul]
    _ ≤ η * B := mul_le_mul_of_nonneg_left hscaled hη.le
    _ = B * η := mul_comm _ _

/-- Sufficiently small sectional deviation from one puts every algebraic
curvature tensor in the ODE-invariant power-pinching region. -/
theorem exists_initial_powerPinching_tolerance {n : ℕ} (hn : 3 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ R : CurvatureArray n, Alg R →
      (∀ u v : Fin n → ℝ, dot u u = 1 → dot v v = 1 → dot u v = 0 →
        |form R u v u v - 1| ≤ η) → R ∈ powerPinchingSet n ε := by
  obtain ⟨δ, hδ, hball⟩ := exists_powerPinching_radius hn hε
  obtain ⟨B, hB, hbound⟩ := exists_sectional_norm_constant n
  let η := min (1 / 2 : ℝ) (δ / (2 * B))
  have hη : 0 < η := lt_min (by norm_num) (div_pos hδ (mul_pos (by norm_num) hB))
  refine ⟨η, hη, lt_of_le_of_lt (min_le_left _ _) (by norm_num), fun R hR hsec => ?_⟩
  apply hball R hR
  have hdiff : ∀ u v : Fin n → ℝ, dot u u = 1 → dot v v = 1 → dot u v = 0 →
      |form (R - round n) u v u v| ≤ η := by
    intro u v hu hv huv
    have hform : form (R - round n) u v u v = form R u v u v - 1 := by
      have hr : Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder.round n = round n := rfl
      have hh := Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder.sectional_shift
        R (-1) u v hu hv huv
      rw [hr, neg_one_smul, ← sub_eq_add_neg] at hh
      exact hh
    rw [hform]
    exact hsec u v hu hv huv
  have hnorm := hbound (R - round n) η (hR.sub alg_round) hη hdiff
  have hηle : η ≤ δ / (2 * B) := min_le_right _ _
  have hBη : B * η ≤ δ / 2 := by
    have h := (le_div_iff₀ (mul_pos (by norm_num) hB)).mp hηle
    linarith
  exact hnorm.trans_lt (hBη.trans_lt (by linarith))

end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
