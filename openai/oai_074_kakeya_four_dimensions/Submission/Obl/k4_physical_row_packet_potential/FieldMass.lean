import Submission.Obl.k4_physical_row_packet_potential.GlueNumerics

set_option autoImplicit false

namespace Submission.Obl.k4_physical_row_packet_potential.Glue

/-- The long-line deletion in the Cartesian field estimate leaves the
original reference floor required by the enlarged physical packet. -/
theorem field_mass_floor (M : ℕ) (C : ℝ) (e : ℕ) (hC : 1 ≤ C)
    {K ref m0 m : ℝ} (hK : 2 ≤ K) (hm : 0 ≤ m)
    (hfloor : ref / (2 * K) ≤ m0)
    (hfield : m0 ≤ Ccomb C e K * (m + 3 * eta C e K * ref)) :
    ref / Kf M C e K ≤ m := by
  have hK0 : 0 < K := by linarith
  have hC0 : 0 < C := by linarith
  have hc : 0 < c0 := by norm_num [c0]
  have hcHalf : (1 / 2 : ℝ) ≤ c0 := by norm_num [c0]
  have hAt : 0 < AT C e K := by unfold AT Kint; positivity
  have hcc : 0 < Ccomb C e K := by unfold Ccomb; positivity
  have hkf : 0 < Kf M C e K := by unfold Kf; positivity
  have hbudget : 4 * K * Ccomb C e K ≤ Kf M C e K := by
    have hM : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
    have hc4 : (4 : ℝ) ≤ 8 * (3 * (M : ℝ) + 1) * c0 := by
      nlinarith [mul_nonneg hM hc.le]
    have hcoef : (4 : ℝ) / c0 ≤ 8 * (3 * (M : ℝ) + 1) :=
      (div_le_iff₀ hc).mpr hc4
    calc
      _ = (4 / c0) * K ^ 4 * AT C e K := by unfold Ccomb; ring
      _ ≤ (8 * (3 * (M : ℝ) + 1)) * K ^ 4 * AT C e K := by
        gcongr
      _ = _ := rfl
  have hloss : Ccomb C e K * (m + 3 * eta C e K * ref) =
      Ccomb C e K * m + ref / (4 * K) := by
    unfold eta
    field_simp
    ring
  rw [hloss] at hfield
  have hquarter : ref / (4 * K) ≤ Ccomb C e K * m := by
    have heq : ref / (2 * K) = 2 * (ref / (4 * K)) := by ring
    rw [heq] at hfloor
    linarith
  apply (div_le_iff₀ hkf).mpr
  calc
    ref = (4 * K) * (ref / (4 * K)) := by field_simp
    _ ≤ (4 * K) * (Ccomb C e K * m) := mul_le_mul_of_nonneg_left hquarter (by positivity)
    _ = (4 * K * Ccomb C e K) * m := by ring
    _ ≤ Kf M C e K * m := mul_le_mul_of_nonneg_right hbudget hm
    _ = m * Kf M C e K := mul_comm _ _

/-- The same mass floor in the frozen packet's extended-real measure
units. The supplied finite masses remain the original ones. -/
theorem field_mass_floor_ennreal (M : ℕ) (C : ℝ) (e : ℕ) (hC : 1 ≤ C)
    {K : ℝ} (hK : 2 ≤ K) {ref m0 m : ENNReal}
    (href : ref ≠ ⊤) (hm0 : m0 ≠ ⊤) (hm : m ≠ ⊤)
    (hfloor : ref / ENNReal.ofReal (2 * K) ≤ m0)
    (hfield : m0.toReal ≤ Ccomb C e K * (m.toReal + 3 * eta C e K * ref.toReal)) :
    ref / ENNReal.ofReal (Kf M C e K) ≤ m := by
  have hK0 : 0 < K := by linarith
  have hC0 : 0 < C := by linarith
  have hkf : 0 < Kf M C e K := by unfold Kf AT Kint; positivity
  have hf := ENNReal.toReal_mono hm0 hfloor
  rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * K)] at hf
  have hreal := field_mass_floor M C e hC hK ENNReal.toReal_nonneg hf hfield
  calc
    _ = ENNReal.ofReal (ref.toReal / Kf M C e K) := by
      rw [ENNReal.ofReal_div_of_pos hkf, ENNReal.ofReal_toReal href]
    _ ≤ ENNReal.ofReal m.toReal := ENNReal.ofReal_le_ofReal hreal
    _ = m := ENNReal.ofReal_toReal hm

end Submission.Obl.k4_physical_row_packet_potential.Glue
