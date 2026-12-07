import Mathlib

open Set

namespace Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds

/-- A compact maximum argument interpolates a small tensor norm with bounded
higher derivatives. The parameter is the square root of the smallness scale. -/
theorem elliptic_interpolation {M : Type*} [TopologicalSpace M] [CompactSpace M]
    (u v Lu Lv : M → ℝ) {ε B A K : ℝ} (hε : 0 < ε)
    (hu : Continuous u) (hv : Continuous v)
    (hub : ∀ x, 0 ≤ u x ∧ u x ≤ B*ε^2)
    (hLu : ∀ x, 2*v x-A*ε ≤ Lu x) (hLv : ∀ x, -K ≤ Lv x)
    (hmax : ∀ x, (∀ y, v y+ε⁻¹*u y ≤ v x+ε⁻¹*u x) →
      Lv x+ε⁻¹*Lu x ≤ 0) :
    ∀ y, v y ≤ ((K+A)/2+B)*ε := by
  intro y
  letI : Nonempty M := ⟨y⟩
  obtain ⟨x,-,hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (hv.add (continuous_const.mul hu)).continuousOn
  have hx' : ∀ z, v z+ε⁻¹*u z ≤ v x+ε⁻¹*u x :=
    fun z => (isMaxOn_iff.mp hx) z (mem_univ z)
  have hl := mul_le_mul_of_nonneg_left (hmax x hx') hε.le
  have hid : ε*(Lv x+ε⁻¹*Lu x) = ε*Lv x+Lu x := by
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
  rw [hid, mul_zero] at hl
  have hvl := mul_le_mul_of_nonneg_left (hLv x) hε.le
  have hux := mul_le_mul_of_nonneg_left (hub x).2 (inv_nonneg.mpr hε.le)
  have hbi : ε⁻¹*(B*ε^2) = B*ε := by field_simp
  rw [hbi] at hux
  have huy : 0 ≤ ε⁻¹*u y := mul_nonneg (inv_nonneg.mpr hε.le) (hub y).1
  have hxy := hx' y
  have hlu := hLu x
  nlinarith

end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
