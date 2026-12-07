import Mathlib

namespace Submission.Obl.br3_affine_block_law_closure_rules

/-- Moving the base point by h changes a bounded chord slope by O(h/alpha). -/
theorem chord_slope_change {h α u t w x y : ℝ}
    (hh : 0 < h) (hα : 0 < α) (hsmall : 2 * h ≤ α)
    (hu : α ≤ |u|) (ht : |t| ≤ 1) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hw : w * (u - h * x) = t * u - h * y) : |w - t| ≤ 4 * h / α := by
  have htx : |t * x - y| ≤ 2 := by
    calc
      _ ≤ |t * x| + |y| := abs_sub _ _
      _ = |t| * |x| + |y| := by rw [abs_mul]
      _ ≤ 1 * 1 + 1 := add_le_add
        (mul_le_mul ht hx (abs_nonneg x) (by norm_num)) hy
      _ = 2 := by norm_num
  have hden : α / 2 ≤ |u - h * x| := by
    have htri : |u| ≤ |u - h * x| + h := by
      calc
        |u| = |(u - h * x) + h * x| := by congr 1; ring
        _ ≤ |u - h * x| + |h * x| := abs_add_le _ _
        _ = |u - h * x| + h * |x| := by rw [abs_mul, abs_of_pos hh]
        _ ≤ |u - h * x| + h * 1 := add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hx hh.le)
        _ = _ := by ring
    linarith
  have hid : (w - t) * (u - h * x) = h * (t * x - y) := by nlinarith only [hw]
  have hmul : |w - t| * |u - h * x| = h * |t * x - y| := by
    rw [← abs_mul, hid, abs_mul, abs_of_pos hh]
  have hlow := mul_le_mul_of_nonneg_left hden (abs_nonneg (w - t))
  have hup := mul_le_mul_of_nonneg_left htx hh.le
  rw [← hmul] at hup
  apply (le_div_iff₀ hα).mpr
  nlinarith only [hlow, hup]

/-- The chord direction grid gives a scalar linear projection of the rescaled child.
The error is smaller than the child scale when h is chosen after that scale. -/
theorem chord_direction_linearization {h α δ u t w c x y : ℝ}
    (hh : 0 < h) (hα : 0 < α) (hδ : 0 ≤ δ) (hsmall : 2 * h ≤ α)
    (hu : α ≤ |u|) (hu1 : |u| ≤ 1) (ht : |t| ≤ 1)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hw : w * (u - h * x) = t * u - h * y) (hwc : |w - c| ≤ h * δ) :
    |y - t * x - (t - c) * u / h| ≤ δ + 4 * h / α := by
  have hwt := chord_slope_change hh hα hsmall hu ht hx hy hw
  have hid : y - t * x - (t - c) * u / h = (c - w) * u / h + (w - t) * x := by
    apply mul_right_cancel₀ hh.ne'
    field_simp
    nlinarith only [hw]
  have hfirst : |c - w| * |u| / h ≤ δ := by
    apply (div_le_iff₀ hh).mpr
    have hc : |c - w| ≤ h * δ := by simpa only [abs_sub_comm] using hwc
    have h := mul_le_mul hc hu1 (abs_nonneg u) (mul_nonneg hh.le hδ)
    nlinarith only [h]
  have hsecond : |w - t| * |x| ≤ 4 * h / α :=
    (mul_le_mul_of_nonneg_left hx (abs_nonneg (w - t))).trans (by simpa using hwt)
  calc
    _ = |(c - w) * u / h + (w - t) * x| := congrArg abs hid
    _ ≤ |(c - w) * u / h| + |(w - t) * x| := abs_add_le _ _
    _ = |c - w| * |u| / h + |w - t| * |x| := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos hh]
    _ ≤ _ := add_le_add hfirst hsecond

/-- Two separated slopes control both coordinates from the two projection errors. -/
theorem two_slope_coordinates {t₀ t₁ x y α ε : ℝ}
    (hα : 0 < α) (hsep : α ≤ |t₀ - t₁|) (ht : |t₀| ≤ 1)
    (h0 : |y - t₀ * x| ≤ ε) (h1 : |y - t₁ * x| ≤ ε) :
    |x| ≤ 2 * ε / α ∧ |y| ≤ ε + 2 * ε / α := by
  have hprod : |t₀ - t₁| * |x| ≤ 2 * ε := by
    calc
      _ = |(y - t₁ * x) - (y - t₀ * x)| := by rw [← abs_mul]; congr 1; ring
      _ ≤ |y - t₁ * x| + |y - t₀ * x| := abs_sub _ _
      _ ≤ ε + ε := add_le_add h1 h0
      _ = 2 * ε := by ring
  have hx : |x| ≤ 2 * ε / α := by
    apply (le_div_iff₀ hα).mpr
    calc
      |x| * α = α * |x| := mul_comm _ _
      _ ≤ |t₀ - t₁| * |x| := mul_le_mul_of_nonneg_right hsep (abs_nonneg x)
      _ ≤ _ := hprod
  refine ⟨hx, ?_⟩
  calc
    |y| = |(y - t₀ * x) + t₀ * x| := by congr 1; ring
    _ ≤ |y - t₀ * x| + |t₀ * x| := abs_add_le _ _
    _ = |y - t₀ * x| + |t₀| * |x| := by rw [abs_mul]
    _ ≤ ε + 1 * (2 * ε / α) := add_le_add h0
      (mul_le_mul ht hx (abs_nonneg x) (by norm_num))
    _ = _ := by ring

end Submission.Obl.br3_affine_block_law_closure_rules
