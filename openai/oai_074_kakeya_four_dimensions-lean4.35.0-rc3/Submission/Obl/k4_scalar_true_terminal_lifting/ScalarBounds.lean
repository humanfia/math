import Submission.Obl.k4_scalar_true_terminal_lifting.ScalarComposition

namespace Submission.Obl.k4_scalar_true_terminal_lifting

/-- Parent and child subpower bounds control both composed affine parameters,
including the inverse parent duration in the new slope. -/
theorem composedCenterSlope_bound
    {κ t₀ dt u₀ v₀ J₀ u₁ v₁ : ℝ} (hκ : 2 ≤ κ)
    (hdt : 0 < dt) (hdt1 : dt ≤ 1) (ht₀ : 0 ≤ t₀) (ht₁ : t₀ ≤ 1)
    (hJ₀ : 0 ≤ J₀) (hwidth : J₀ ≤ κ * dt)
    (hparent : |u₀| + |v₀| ≤ κ) (hchild : |u₁| + |v₁| ≤ κ ^ 2) :
    |composedCenter t₀ dt u₀ J₀ u₁ v₁| + |composedSlope dt v₀ J₀ v₁| ≤ κ ^ 5 := by
  have hκ0 : 0 ≤ κ := by linarith
  have hJup : J₀ ≤ κ := hwidth.trans (by nlinarith)
  have hb : |J₀ * v₁ / dt| ≤ κ * |v₁| := by
    rw [abs_div, abs_mul, abs_of_nonneg hJ₀, abs_of_pos hdt]
    calc
      J₀ * |v₁| / dt ≤ (κ * dt) * |v₁| / dt :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hwidth (abs_nonneg _)) hdt.le
      _ = _ := by field_simp
  have hc : composedCenter t₀ dt u₀ J₀ u₁ v₁ =
      u₀ + J₀ * u₁ - t₀ * (J₀ * v₁ / dt) := by
    simp only [composedCenter, div_eq_mul_inv]
    ring
  have hcenter : |composedCenter t₀ dt u₀ J₀ u₁ v₁| ≤
      |u₀| + J₀ * |u₁| + t₀ * |J₀ * v₁ / dt| := by
    rw [hc]
    calc
      _ ≤ (|u₀| + |J₀ * u₁|) + |t₀ * (J₀ * v₁ / dt)| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg hJ₀, abs_of_nonneg ht₀]
  have hslope : |composedSlope dt v₀ J₀ v₁| ≤ |v₀| + |J₀ * v₁ / dt| :=
    abs_add_le _ _
  have hu := mul_le_mul_of_nonneg_right hJup (abs_nonneg u₁)
  have htb : (t₀ + 1) * |J₀ * v₁ / dt| ≤ 2 * (κ * |v₁|) :=
    mul_le_mul (by linarith) hb (abs_nonneg _) (by norm_num)
  have hcκ : κ * (|u₁| + |v₁|) ≤ κ ^ 3 := by
    convert mul_le_mul_of_nonneg_left hchild hκ0 using 1
    ring
  have hsum : |composedCenter t₀ dt u₀ J₀ u₁ v₁| +
      |composedSlope dt v₀ J₀ v₁| ≤ κ + 2 * κ ^ 3 := by
    nlinarith [mul_nonneg hκ0 (abs_nonneg u₁)]
  have hk2 : 4 ≤ κ ^ 2 := by nlinarith
  have hk3 : κ ≤ κ ^ 3 := by
    nlinarith [mul_nonneg hκ0 (show 0 ≤ κ ^ 2 - 1 by linarith)]
  have hk5 : 4 * κ ^ 3 ≤ κ ^ 5 := by
    nlinarith [mul_nonneg (show 0 ≤ κ ^ 2 - 4 by linarith) (pow_nonneg hκ0 3)]
  exact hsum.trans (by nlinarith)

/-- The composed width is controlled by the sum of dyadic depths and the
three small powers spent by the parent and the pruned child. -/
theorem composed_width_bound {κ J₀ J₁ : ℝ} {T U : ℕ}
    (hκ : 0 ≤ κ) (hJ₁ : 0 ≤ J₁)
    (h₀ : J₀ ≤ κ / (2 : ℝ) ^ T) (h₁ : J₁ ≤ κ ^ 2 / (2 : ℝ) ^ U) :
    J₀ * J₁ ≤ κ ^ 3 / (2 : ℝ) ^ (T + U) := by
  apply (mul_le_mul h₀ h₁ hJ₁ (by positivity)).trans_eq
  rw [pow_add]
  ring

end Submission.Obl.k4_scalar_true_terminal_lifting
