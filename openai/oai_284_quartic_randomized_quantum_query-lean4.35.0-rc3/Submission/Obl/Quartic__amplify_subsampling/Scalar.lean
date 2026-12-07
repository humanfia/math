import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic

namespace Submission.Obl.Quartic__amplify_subsampling

/-- A scalar multiplying every successful mass cannot increase the conditional law. -/
theorem scalar_subsampling {p b k : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b)
    (hb0 : p = 0 → b = 0) (hk : k * p ≤ 1) : k * b ≤ b / p := by
  rcases eq_or_lt_of_le hp with h | h
  · have hp0 : p = 0 := h.symm
    simp [hp0, hb0 hp0]
  · apply (le_div_iff₀ h).2
    calc
      k * b * p = (k * p) * b := by ring
      _ ≤ 1 * b := mul_le_mul_of_nonneg_right hk hb
      _ = b := one_mul b

/-- A fixed constant times `T` repetitions beats the desired reciprocal failure bound. -/
theorem repeated_failure_bound {f : ℝ} (hf : 0 ≤ f) (hf' : f ≤ 7 / 8)
    (T : ℕ) (hT : 1 ≤ T) : f ^ (10000 * T) ≤ 1 / (1000 * (T : ℝ)) := by
  have hb := one_add_mul_le_pow (a := (1 / 7 : ℝ)) (by norm_num) (10000 * T)
  have hp : f ^ (10000 * T) ≤ (7 / 8 : ℝ) ^ (10000 * T) :=
    pow_le_pow_left₀ hf hf' _
  have ht : (0 : ℝ) < T := by exact_mod_cast hT
  have hd : 0 < 1 + (10000 * T : ℕ) * (1 / 7 : ℝ) := by positivity
  calc
    f ^ (10000 * T) ≤ (7 / 8 : ℝ) ^ (10000 * T) := hp
    _ = 1 / ((1 + (1 / 7 : ℝ)) ^ (10000 * T)) := by
      rw [← one_div_pow]; norm_num
    _ ≤ 1 / (1 + (10000 * T : ℕ) * (1 / 7 : ℝ)) :=
      one_div_le_one_div_of_le hd hb
    _ ≤ 1 / (1000 * (T : ℝ)) := by
      apply one_div_le_one_div_of_le (by positivity)
      push_cast
      linarith

/-- Grover's two coefficient recurrences are the usual planar rotation, without division. -/
theorem grover_recurrence_trig (θ : ℝ) (a b : ℕ → ℂ)
    (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (ha : ∀ t, a (t + 1) = (1 - 2 * (Real.sin θ : ℂ) ^ 2) * a t +
      2 * (1 - (Real.sin θ : ℂ) ^ 2) * b t)
    (hb : ∀ t, b (t + 1) = -2 * (Real.sin θ : ℂ) ^ 2 * a t +
      (1 - 2 * (Real.sin θ : ℂ) ^ 2) * b t) :
    ∀ t, a t * (Real.sin θ : ℂ) = (Real.sin ((2 * (t : ℝ) + 1) * θ) : ℂ) ∧
      b t * (Real.cos θ : ℂ) = (Real.cos ((2 * (t : ℝ) + 1) * θ) : ℂ) := by
  have hsq : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  have hdouble : (Real.cos (2 * θ) : ℂ) = 1 - 2 * (Real.sin θ : ℂ) ^ 2 := by
    have hr : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
      rw [Real.cos_two_mul']
      nlinarith [Real.sin_sq_add_cos_sq θ]
    exact_mod_cast hr
  have hsdouble : (Real.sin (2 * θ) : ℂ) =
      2 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) := by
    exact_mod_cast Real.sin_two_mul θ
  intro t
  induction t with
  | zero => simp [ha0, hb0]
  | succ t ih =>
    have hangle : (2 * ((t + 1 : ℕ) : ℝ) + 1) * θ =
        (2 * (t : ℝ) + 1) * θ + 2 * θ := by push_cast; ring
    constructor
    · rw [ha]
      calc
        _ = (1 - 2 * (Real.sin θ : ℂ) ^ 2) * (a t * (Real.sin θ : ℂ)) +
            (2 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ)) *
              (b t * (Real.cos θ : ℂ)) := by
          linear_combination -2 * b t * (Real.sin θ : ℂ) * hsq
        _ = _ := by
          rw [ih.1, ih.2, ← hdouble, ← hsdouble, hangle, Real.sin_add]
          push_cast
          ring
    · rw [hb]
      calc
        _ = -(2 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ)) *
              (a t * (Real.sin θ : ℂ)) +
            (1 - 2 * (Real.sin θ : ℂ) ^ 2) * (b t * (Real.cos θ : ℂ)) := by ring
        _ = _ := by
          rw [ih.1, ih.2, ← hdouble, ← hsdouble, hangle, Real.cos_add]
          push_cast
          ring

end Submission.Obl.Quartic__amplify_subsampling
