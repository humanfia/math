/- Adapted from: here:o250
Session x0877; original source Submission/Obl/k4_horizontal_wide_interval_return/FieldCoordinates.lean. -/
import Mathlib

namespace Submission.Lib.K4CommonFieldCore

/-- Express an affine grid field in the original time/position coordinates
whose two grid directions are `(1,u)` and `(1,v)`. -/
noncomputable def originalFieldCoefficients
    (β : Fin 3 → ℝ) (u v t₀ z₀ : ℝ) : Fin 3 → ℝ :=
  ![β 0 - (β 2 * u - β 1 * v) / (u-v) * t₀ - (β 1-β 2) / (u-v) * z₀,
    (β 2 * u - β 1 * v) / (u-v), (β 1-β 2) / (u-v)]

theorem originalFieldCoefficients_eval (β : Fin 3 → ℝ) {u v : ℝ}
    (huv : u ≠ v) (t₀ z₀ r s : ℝ) :
    let C := originalFieldCoefficients β u v t₀ z₀
    C 0 + C 1 * (t₀+r+s) + C 2 * (z₀+u*r+v*s) = β 0+β 1*r+β 2*s := by
  dsimp [originalFieldCoefficients]
  field_simp [sub_ne_zero.mpr huv]
  ring

theorem originalFieldCoefficients_bound (β : Fin 3 → ℝ)
    {u v t₀ z₀ K γ : ℝ} (hK : 1 ≤ K) (hγ : 0 < γ)
    (hgap : γ ≤ |u-v|) (hβ : ∀ i, |β i| ≤ K)
    (hu : |u| ≤ K) (hv : |v| ≤ K) (ht₀ : |t₀| ≤ K) (hz₀ : |z₀| ≤ K) :
    ∀ i, |originalFieldCoefficients β u v t₀ z₀ i| ≤ K+4*K^3/γ := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hK2 : K ≤ K^2 := by nlinarith
  have hK3 : K^2 ≤ K^3 := by
    nlinarith [mul_nonneg (sq_nonneg K) (sub_nonneg.mpr hK)]
  have hquot (a B : ℝ) (hB : 0 ≤ B) (ha : |a| ≤ B) :
      |a/(u-v)| ≤ B/γ := by
    rw [abs_div]
    exact (div_le_div_of_nonneg_right ha (abs_nonneg _)).trans
      (div_le_div_of_nonneg_left hB hγ hgap)
  have h₁ : |(β 2*u-β 1*v)/(u-v)| ≤ 2*K^2/γ := by
    apply hquot _ _ (by positivity)
    calc |β 2*u-β 1*v| ≤ |β 2*u|+|β 1*v| := abs_sub _ _
      _ ≤ K*K+K*K := by simp only [abs_mul]; gcongr; exact hβ 2; exact hβ 1
      _ = 2*K^2 := by ring
  have h₂ : |(β 1-β 2)/(u-v)| ≤ 2*K/γ :=
    hquot _ _ (by positivity) ((abs_sub _ _).trans (by linarith [hβ 1,hβ 2]))
  have hb₁ : 2*K^2/γ ≤ K+4*K^3/γ := by
    calc 2*K^2/γ ≤ 4*K^3/γ :=
          div_le_div_of_nonneg_right (by nlinarith) hγ.le
      _ ≤ K+4*K^3/γ := le_add_of_nonneg_left hK0
  have hb₂ : 2*K/γ ≤ K+4*K^3/γ := by
    exact (div_le_div_of_nonneg_right (by nlinarith : 2*K ≤ 2*K^2) hγ.le).trans hb₁
  intro i
  fin_cases i <;> simp only [originalFieldCoefficients]
  · calc |β 0 - (β 2*u-β 1*v)/(u-v)*t₀ - (β 1-β 2)/(u-v)*z₀|
        ≤ |β 0| + |(β 2*u-β 1*v)/(u-v)*t₀| + |(β 1-β 2)/(u-v)*z₀| :=
          (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ K + (2*K^2/γ)*K + (2*K/γ)*K := by
        simp only [abs_mul]
        exact add_le_add (add_le_add (hβ 0)
          (mul_le_mul h₁ ht₀ (abs_nonneg _) (by positivity)))
          (mul_le_mul h₂ hz₀ (abs_nonneg _) (by positivity))
      _ = K+(2*K^3+2*K^2)/γ := by ring
      _ ≤ K+4*K^3/γ := by gcongr; nlinarith only [hK3]
  · exact h₁.trans hb₁
  · exact h₂.trans hb₂

end Submission.Lib.K4CommonFieldCore
