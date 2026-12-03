import Mathlib

/-! Scalar cancellation for the actual original-window capacity. The physical
clock cube and world weight cancel only after their genuine lower floors and
upper volume bounds have been installed. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open scoped ENNReal

theorem window_count_of_weighted_capacity
    {N κ θ ω q C fine coarse τ error : ℝ} {count : ℕ}
    (hN : 0 < N) (hκ : 0 ≤ κ) (hθ : 0 < θ) (hω : 0 < ω) (hq : 0 < q)
    (hC : 0 ≤ C)
    (hcapacity : ENNReal.ofReal θ *
      ((ENNReal.ofReal ω * ENNReal.ofReal (N ^ (-fine - 2 * error) * q ^ 3)) *
        (count : ENNReal)) ≤
      (ENNReal.ofReal κ) ^ 2 * ((ENNReal.ofReal ω *
        ENNReal.ofReal (N ^ (-coarse + τ))) * 3 * ENNReal.ofReal (C * q ^ 3))) :
    (count : ℝ) ≤ (3 * κ ^ 2 * C / θ) * N ^ (fine - coarse + τ + 2 * error) := by
  have hf : 0 ≤ N ^ (-fine - 2 * error) * q ^ 3 := by positivity
  have hc : 0 ≤ N ^ (-coarse + τ) := by positivity
  have hv : 0 ≤ C * q ^ 3 := by positivity
  have hr := ENNReal.toReal_mono (by finiteness) hcapacity
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hθ.le, ENNReal.toReal_ofReal hω.le,
    ENNReal.toReal_ofReal hκ, ENNReal.toReal_ofReal hf,
    ENNReal.toReal_ofReal hc, ENNReal.toReal_ofReal hv,
    ENNReal.toReal_natCast, ENNReal.toReal_ofNat] at hr
  have hden : 0 < θ * (ω * (N ^ (-fine - 2 * error) * q ^ 3)) := by positivity
  have hpowers : N ^ (fine - coarse + τ + 2 * error) * N ^ (-fine - 2 * error) =
      N ^ (-coarse + τ) := by
    rw [← Real.rpow_add hN]
    congr 1
    ring
  have hid : ((3 * κ ^ 2 * C / θ) * N ^ (fine - coarse + τ + 2 * error)) *
      (θ * (ω * (N ^ (-fine - 2 * error) * q ^ 3))) =
        κ ^ 2 * ((ω * N ^ (-coarse + τ)) * 3 * (C * q ^ 3)) := by
    calc
      _ = 3 * κ ^ 2 * C * ω * q ^ 3 *
          (N ^ (fine - coarse + τ + 2 * error) * N ^ (-fine - 2 * error)) := by
        field_simp [hθ.ne']
        <;> ring
      _ = _ := by rw [hpowers]; ring
  apply (mul_le_mul_iff_right₀ hden).mp
  convert hr.trans_eq hid.symm using 1 <;> ring

theorem profile_increment_le {f : ℝ → ℝ} {d₁ δ₀ L fine coarse : ℝ}
    (hprofile : ∀ r, 0 ≤ r → r ≤ L → |f r - f 0 - d₁ * r| ≤ δ₀ * L)
    (hcoarse0 : 0 ≤ coarse) (hcoarseL : coarse ≤ L)
    (hfine0 : 0 ≤ fine) (hfineL : fine ≤ L) :
    f fine - f coarse ≤ d₁ * (fine - coarse) + 2 * δ₀ * L := by
  have hc := abs_le.mp (hprofile coarse hcoarse0 hcoarseL)
  have hf := abs_le.mp (hprofile fine hfine0 hfineL)
  linarith

/-- The same cancellation for an arbitrary already-counted base support.
Its full numerical fiber factor is incorporated in C. -/
theorem count_of_weighted_capacity
    {N κ θ ω q C fine coarse τ error : ℝ} {count : ℕ}
    (hN : 0 < N) (hκ : 0 ≤ κ) (hθ : 0 < θ) (hω : 0 < ω) (hq : 0 < q)
    (hC : 0 ≤ C)
    (hcapacity : ENNReal.ofReal θ *
      ((ENNReal.ofReal ω * ENNReal.ofReal (N ^ (-fine - 2 * error) * q ^ 3)) *
        (count : ENNReal)) ≤
      (ENNReal.ofReal κ) ^ 2 * ((ENNReal.ofReal ω *
        ENNReal.ofReal (N ^ (-coarse + τ))) * ENNReal.ofReal (C * q ^ 3))) :
    (count : ℝ) ≤ (κ ^ 2 * C / θ) * N ^ (fine - coarse + τ + 2 * error) := by
  have hthree : (3 : ENNReal) * ENNReal.ofReal ((C / 3) * q ^ 3) =
      ENNReal.ofReal (C * q ^ 3) := by
    rw [show (3 : ENNReal) = ENNReal.ofReal (3 : ℝ) by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  have hcap : ENNReal.ofReal θ *
      ((ENNReal.ofReal ω * ENNReal.ofReal (N ^ (-fine - 2 * error) * q ^ 3)) *
        (count : ENNReal)) ≤
      (ENNReal.ofReal κ) ^ 2 * ((ENNReal.ofReal ω *
        ENNReal.ofReal (N ^ (-coarse + τ))) * 3 * ENNReal.ofReal ((C / 3) * q ^ 3)) := by
    rw [mul_assoc _ 3 _, hthree]
    exact hcapacity
  have h := window_count_of_weighted_capacity hN hκ hθ hω hq
    (show 0 ≤ C / 3 by positivity) hcap
  convert h using 1 <;> ring

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
