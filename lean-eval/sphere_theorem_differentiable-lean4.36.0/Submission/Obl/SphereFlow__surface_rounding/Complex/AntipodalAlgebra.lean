import Mathlib
open scoped ComplexConjugate

namespace Submission.Obl.SphereFlow__surface_rounding.Complex

/-- An involution `z ↦ c / conj z` without finite nonzero fixed points has negative real `c`. -/
theorem anti_involution_coefficient_neg {c : ℂ} (hc : c ≠ 0)
    (hinv : c / conj c = 1)
    (hfix : ∀ z : ℂ, z ≠ 0 → c / conj z ≠ z) :
    ∃ r : ℝ, 0 < r ∧ c = ((-(r ^ 2) : ℝ) : ℂ) := by
  have hcconj : c = conj c := (div_eq_one_iff_eq (by simpa using hc)).mp hinv
  have him : c.im = 0 := by
    have h := congrArg Complex.im hcconj
    simp only [Complex.conj_im] at h
    linarith
  have hre : c = (c.re : ℂ) := by
    apply Complex.ext <;> simp [him]
  have hneg : c.re < 0 := by
    by_contra h
    have ha : 0 ≤ c.re := not_lt.mp h
    have ha0 : c.re ≠ 0 := by
      intro h0
      apply hc
      rw [hre, h0, Complex.ofReal_zero]
    have hapos : 0 < c.re := lt_of_le_of_ne ha ha0.symm
    have hr : 0 < Real.sqrt c.re := Real.sqrt_pos.mpr hapos
    have hr0 : (Real.sqrt c.re : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    apply hfix (Real.sqrt c.re : ℂ) hr0
    rw [Complex.conj_ofReal]
    apply (div_eq_iff hr0).mpr
    rw [hre, ← Complex.ofReal_mul]
    congr 1
    simp only [Complex.ofReal_re]
    nlinarith [Real.sq_sqrt ha]
  refine ⟨Real.sqrt (-c.re), Real.sqrt_pos.mpr (neg_pos.mpr hneg), ?_⟩
  rw [Real.sq_sqrt (neg_nonneg.mpr hneg.le), neg_neg]
  exact hre

/-- Rescaling by the positive square root conjugates a fixed-point-free anti-involution to
`z ↦ -1 / conj z`, the antipodal map in stereographic coordinates. -/
theorem rescale_anti_involution {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hc : c = ((-(r ^ 2) : ℝ) : ℂ)) (z : ℂ) :
    (c / conj z) / (r : ℂ) = -1 / conj (z / (r : ℂ)) := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  by_cases hz : z = 0
  · subst z
    simp
  have hcz : conj z ≠ 0 := by simpa using hz
  rw [hc, map_div₀, Complex.conj_ofReal]
  push_cast
  field_simp

end Submission.Obl.SphereFlow__surface_rounding.Complex
