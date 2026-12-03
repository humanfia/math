-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Scalar/Compare.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Scalar/Compare.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.Narrow.Scalar.Costs

/-!
# Stability of the continuum cost

Own code of session x0827 (o209). `contCost` changes by at most `4 κ + 14 ρ + μ` when:

* its eight point values move by at most `κ`;
* its ten coordinates move by at most `ρ`;
* the fine coefficient drops by at most `μ`.

This is how a continuum scheme transfers to a nearby finite profile.
-/

namespace Submission.Obl.br3_ren_wang.Narrow.Scalar

theorem mul_sub_mul_le_abs {k x y : ℝ} (hk : |k| ≤ 1) : k * x - k * y ≤ |x - y| := by
  have h1 : k * x - k * y = k * (x - y) := by ring
  rw [h1]
  calc k * (x - y) ≤ |k * (x - y)| := le_abs_self _
    _ = |k| * |x - y| := abs_mul _ _
    _ ≤ 1 * |x - y| := mul_le_mul_of_nonneg_right hk (abs_nonneg _)
    _ = |x - y| := one_mul _

/-- The continuum cost is stable under small changes of the profile, the coordinates and the fine
coefficient. -/
theorem contCost_ge_of_close (H₁ H₂ : ℝ → ℝ) {kO kC kF₁ kF₂ : ℝ}
    {a₁ c₁ oP₁ oQ₁ u₁ v₁ p₁ q₁ r₁ z₁ a₂ c₂ oP₂ oQ₂ u₂ v₂ p₂ q₂ r₂ z₂ κ ρ μ : ℝ}
    (hkO : |kO| ≤ 1) (hkC : |kC| ≤ 1) (hkF₂ : |kF₂| ≤ 1)
    (e1 : |H₁ oP₁ - H₂ oP₂| ≤ κ) (e2 : |H₁ oQ₁ - H₂ oQ₂| ≤ κ) (e3 : |H₁ 0 - H₂ 0| ≤ κ)
    (e4 : |H₁ (a₁ + p₁) - H₂ (a₂ + p₂)| ≤ κ) (e5 : |H₁ (a₁ + q₁) - H₂ (a₂ + q₂)| ≤ κ)
    (e6 : |H₁ (a₁ + r₁) - H₂ (a₂ + r₂)| ≤ κ) (e7 : |H₁ (a₁ + z₁) - H₂ (a₂ + z₂)| ≤ κ)
    (e8 : |H₁ a₁ - H₂ a₂| ≤ κ)
    (da : |a₁ - a₂| ≤ ρ) (_dc : |c₁ - c₂| ≤ ρ) (doP : |oP₁ - oP₂| ≤ ρ) (doQ : |oQ₁ - oQ₂| ≤ ρ)
    (du : |u₁ - u₂| ≤ ρ) (dv : |v₁ - v₂| ≤ ρ) (dp : |p₁ - p₂| ≤ ρ) (dq : |q₁ - q₂| ≤ ρ)
    (dr : |r₁ - r₂| ≤ ρ) (dz : |z₁ - z₂| ≤ ρ)
    (hμ : 0 ≤ μ) (hkF : kF₂ - kF₁ ≤ μ) (hvu0 : 0 ≤ v₁ - u₁) (hvu1 : v₁ - u₁ ≤ 1) :
    contCost H₂ kO kC kF₂ a₂ c₂ oP₂ oQ₂ u₂ v₂ p₂ q₂ r₂ z₂ - (4 * κ + 14 * ρ + μ) ≤
      contCost H₁ kO kC kF₁ a₁ c₁ oP₁ oQ₁ u₁ v₁ p₁ q₁ r₁ z₁ := by
  have tO := mul_sub_mul_le_abs (x := oQ₂ - oP₂) (y := oQ₁ - oP₁) hkO
  have tC := mul_sub_mul_le_abs (x := q₂ - p₂ + (z₂ - r₂)) (y := q₁ - p₁ + (z₁ - r₁)) hkC
  have tF := mul_sub_mul_le_abs (x := v₂ - u₂) (y := v₁ - u₁) hkF₂
  have hmuF : (kF₂ - kF₁) * (v₁ - u₁) ≤ μ := by
    calc (kF₂ - kF₁) * (v₁ - u₁) ≤ μ * (v₁ - u₁) := mul_le_mul_of_nonneg_right hkF hvu0
      _ ≤ μ * 1 := mul_le_mul_of_nonneg_left hvu1 hμ
      _ = μ := mul_one μ
  have hsplit : kF₂ * (v₂ - u₂) - kF₁ * (v₁ - u₁) =
      (kF₂ * (v₂ - u₂) - kF₂ * (v₁ - u₁)) + (kF₂ - kF₁) * (v₁ - u₁) := by ring
  have aO : |oQ₂ - oP₂ - (oQ₁ - oP₁)| ≤ 2 * ρ := by
    have := abs_sub_le (oQ₂ - oP₂) (oQ₁ - oP₁) (oQ₁ - oP₁)
    rw [abs_le] at doP doQ ⊢; constructor <;> linarith
  have aC : |q₂ - p₂ + (z₂ - r₂) - (q₁ - p₁ + (z₁ - r₁))| ≤ 4 * ρ := by
    rw [abs_le] at dp dq dr dz ⊢; constructor <;> linarith
  have aF : |v₂ - u₂ - (v₁ - u₁)| ≤ 2 * ρ := by
    rw [abs_le] at du dv ⊢; constructor <;> linarith
  unfold contCost
  rw [abs_le] at e1 e2 e3 e4 e5 e6 e7 e8 da doP doQ du dv dp dq dr dz
  linarith [tO.trans aO, tC.trans aC, tF.trans aF]

/-- Stability with possibly different inner and fine coefficients. Here `kC₂ - kC₁ ≤ μC` and
`kF₂ - kF₁ ≤ μF`, and the inner cut spans of the first cost lie in `[0, 1]`. -/
theorem contCost_ge_of_close' (H₁ H₂ : ℝ → ℝ) {kO kC₁ kC₂ kF₁ kF₂ : ℝ}
    {a₁ c₁ oP₁ oQ₁ u₁ v₁ p₁ q₁ r₁ z₁ a₂ c₂ oP₂ oQ₂ u₂ v₂ p₂ q₂ r₂ z₂ κ ρ μC μF : ℝ}
    (hkO : |kO| ≤ 1) (hkC₂ : |kC₂| ≤ 1) (hkF₂ : |kF₂| ≤ 1)
    (e1 : |H₁ oP₁ - H₂ oP₂| ≤ κ) (e2 : |H₁ oQ₁ - H₂ oQ₂| ≤ κ) (e3 : |H₁ 0 - H₂ 0| ≤ κ)
    (e4 : |H₁ (a₁ + p₁) - H₂ (a₂ + p₂)| ≤ κ) (e5 : |H₁ (a₁ + q₁) - H₂ (a₂ + q₂)| ≤ κ)
    (e6 : |H₁ (a₁ + r₁) - H₂ (a₂ + r₂)| ≤ κ) (e7 : |H₁ (a₁ + z₁) - H₂ (a₂ + z₂)| ≤ κ)
    (e8 : |H₁ a₁ - H₂ a₂| ≤ κ)
    (da : |a₁ - a₂| ≤ ρ) (_dc : |c₁ - c₂| ≤ ρ) (doP : |oP₁ - oP₂| ≤ ρ) (doQ : |oQ₁ - oQ₂| ≤ ρ)
    (du : |u₁ - u₂| ≤ ρ) (dv : |v₁ - v₂| ≤ ρ) (dp : |p₁ - p₂| ≤ ρ) (dq : |q₁ - q₂| ≤ ρ)
    (dr : |r₁ - r₂| ≤ ρ) (dz : |z₁ - z₂| ≤ ρ)
    (hμC : 0 ≤ μC) (hkC : kC₂ - kC₁ ≤ μC) (hqp0 : 0 ≤ q₁ - p₁ + (z₁ - r₁))
    (hqp1 : q₁ - p₁ + (z₁ - r₁) ≤ 2)
    (hμF : 0 ≤ μF) (hkF : kF₂ - kF₁ ≤ μF) (hvu0 : 0 ≤ v₁ - u₁) (hvu1 : v₁ - u₁ ≤ 1) :
    contCost H₂ kO kC₂ kF₂ a₂ c₂ oP₂ oQ₂ u₂ v₂ p₂ q₂ r₂ z₂ - (4 * κ + 14 * ρ + μC + μF) ≤
      contCost H₁ kO kC₁ kF₁ a₁ c₁ oP₁ oQ₁ u₁ v₁ p₁ q₁ r₁ z₁ := by
  have tO := mul_sub_mul_le_abs (x := oQ₂ - oP₂) (y := oQ₁ - oP₁) hkO
  have tC := mul_sub_mul_le_abs (x := q₂ - p₂ + (z₂ - r₂)) (y := q₁ - p₁ + (z₁ - r₁)) hkC₂
  have tF := mul_sub_mul_le_abs (x := v₂ - u₂) (y := v₁ - u₁) hkF₂
  have hmuF : (kF₂ - kF₁) * (v₁ - u₁) ≤ μF := by
    calc (kF₂ - kF₁) * (v₁ - u₁) ≤ μF * (v₁ - u₁) := mul_le_mul_of_nonneg_right hkF hvu0
      _ ≤ μF * 1 := mul_le_mul_of_nonneg_left hvu1 hμF
      _ = μF := mul_one μF
  have hmuC : (kC₂ - kC₁) * (q₁ - p₁ + (z₁ - r₁)) ≤ 2 * μC := by
    calc (kC₂ - kC₁) * (q₁ - p₁ + (z₁ - r₁)) ≤ μC * (q₁ - p₁ + (z₁ - r₁)) :=
          mul_le_mul_of_nonneg_right hkC hqp0
      _ ≤ μC * 2 := mul_le_mul_of_nonneg_left hqp1 hμC
      _ = 2 * μC := mul_comm _ _
  have aO : |oQ₂ - oP₂ - (oQ₁ - oP₁)| ≤ 2 * ρ := by
    rw [abs_le] at doP doQ ⊢; constructor <;> linarith
  have aC : |q₂ - p₂ + (z₂ - r₂) - (q₁ - p₁ + (z₁ - r₁))| ≤ 4 * ρ := by
    rw [abs_le] at dp dq dr dz ⊢; constructor <;> linarith
  have aF : |v₂ - u₂ - (v₁ - u₁)| ≤ 2 * ρ := by
    rw [abs_le] at du dv ⊢; constructor <;> linarith
  have sC : kC₂ * (q₂ - p₂ + (z₂ - r₂)) - kC₁ * (q₁ - p₁ + (z₁ - r₁)) =
      (kC₂ * (q₂ - p₂ + (z₂ - r₂)) - kC₂ * (q₁ - p₁ + (z₁ - r₁))) +
        (kC₂ - kC₁) * (q₁ - p₁ + (z₁ - r₁)) := by ring
  have sF : kF₂ * (v₂ - u₂) - kF₁ * (v₁ - u₁) =
      (kF₂ * (v₂ - u₂) - kF₂ * (v₁ - u₁)) + (kF₂ - kF₁) * (v₁ - u₁) := by ring
  unfold contCost
  rw [abs_le] at e1 e2 e3 e4 e5 e6 e7 e8 da doP doQ du dv dp dq dr dz
  linarith [tO.trans aO, tC.trans aC, tF.trans aF]

end Submission.Obl.br3_ren_wang.Narrow.Scalar
