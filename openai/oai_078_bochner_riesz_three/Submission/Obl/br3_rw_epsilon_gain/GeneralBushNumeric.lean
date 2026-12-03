-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/GeneralBushNumeric.lean.
-- Original source attributions are retained below.
import Submission.Obl.br3_rw_epsilon_gain.GeneralBushUpper

namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush

/-- The local-potential factor in the geometric counting formulas. -/
theorem energy_factor {r R θ s X : ℝ} (hr : 0 < r) (hR : 0 < R) :
    (X / r ^ θ) * R ^ θ * (R / 2) ^ (-s) / (1 - (1 / 2 : ℝ) ^ (θ - s)) =
      X * r ^ (-θ) * R ^ (θ - s) * Submission.Lib.BR3Incidence.energyConstant θ s := by
  have hprod : R ^ θ * R ^ (-s) = R ^ (θ - s) := by rw [← Real.rpow_add hR]; congr 1
  have hsplit : (R / 2) ^ (-s) = R ^ (-s) * (1 / 2 : ℝ) ^ (-s) := by
    rw [show R / 2 = R * (1 / 2 : ℝ) by ring,
      Real.mul_rpow hR.le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [hsplit, ← hprod, Real.rpow_neg hr.le]
  unfold Submission.Lib.BR3Incidence.energyConstant
  ring

/-- The point-row upper bound has radius exponent `θ-s`, including its
diagonal contribution. -/
theorem upper_numeric {r R s θ X : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hX : 1 ≤ X) (hs : 0 ≤ s) (hsθ : s < θ) (hθ : θ ≤ 1) :
    X * (8 / r) ^ θ *
      (4 * X * (X * (2 / r) ^ s + 2 * X * (52 : ℝ) ^ s *
        ((X / r ^ θ) * R ^ θ * (R / 2) ^ (-s) /
          (1 - (1 / 2 : ℝ) ^ (θ - s))))) ≤
      10000 * (1 + Submission.Lib.BR3Incidence.energyConstant θ s) *
        X ^ 4 * r ^ (-(2 * θ)) * R ^ (θ - s) := by
  have hR : 0 < R := hr.trans_le hrR
  have hX0 : 0 ≤ X := by linarith
  have hs1 : s ≤ 1 := hsθ.le.trans hθ
  let E := Submission.Lib.BR3Incidence.energyConstant θ s
  have hE : 0 < E := Submission.Lib.BR3Incidence.energyConstant_pos hsθ
  let u := r ^ (-θ)
  let v := r ^ (-s)
  let G := R ^ (θ - s)
  let A := X ^ 4 * r ^ (-(2 * θ)) * G
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hquot (a z : ℝ) (ha : 1 ≤ a) (hz : z ≤ 1) :
      (a / r) ^ z ≤ a * r ^ (-z) := by
    have ha0 : 0 ≤ a := by linarith
    calc
      _ = a ^ z * r ^ (-z) := by
        rw [Real.div_rpow ha0 hr.le, Real.rpow_neg hr.le]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ha hz)
        (Real.rpow_nonneg hr.le _)
  have h8 : (8 / r) ^ θ ≤ 8 * u := hquot 8 θ (by norm_num) hθ
  have h2 : (2 / r) ^ s ≤ 2 * v := hquot 2 s (by norm_num) hs1
  have h52 : (52 : ℝ) ^ s ≤ 52 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 52) hs1
  have hX34 : X ^ 3 ≤ X ^ 4 := pow_le_pow_right₀ hX (by norm_num)
  have hu2 : u * u = r ^ (-(2 * θ)) := by
    dsimp [u]
    rw [← Real.rpow_add hr]
    congr 1
    ring
  have huv : u * v ≤ r ^ (-(2 * θ)) * G := by
    have heq : u * v = r ^ (-(2 * θ)) * r ^ (θ - s) := by
      dsimp [u, v]
      rw [← Real.rpow_add hr, ← Real.rpow_add hr]
      congr 1
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hr.le hrR (by linarith)) (Real.rpow_nonneg hr.le _)
  rw [energy_factor hr hR]
  change X * (8 / r) ^ θ *
    (4 * X * (X * (2 / r) ^ s + 2 * X * (52 : ℝ) ^ s * (X * u * G * E))) ≤ _
  calc
    _ ≤ X * (8 * u) * (4 * X * (X * (2 * v) + 2 * X * 52 * (X * u * G * E))) := by
      gcongr
    _ = 64 * X ^ 3 * (u * v) + 3328 * X ^ 4 * (u * u) * G * E := by ring
    _ ≤ 64 * X ^ 4 * (r ^ (-(2 * θ)) * G) +
        3328 * X ^ 4 * (r ^ (-(2 * θ))) * G * E := by
      rw [hu2]
      gcongr
    _ = 64 * A + 3328 * A * E := by dsimp [A]; ring
    _ ≤ 10000 * (1 + E) * A := by nlinarith [mul_nonneg hA hE.le]
    _ = _ := by dsimp [A, G, E]; ring

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush
