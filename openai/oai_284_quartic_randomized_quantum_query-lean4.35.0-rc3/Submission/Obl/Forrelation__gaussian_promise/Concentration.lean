import Mathlib

namespace Submission.Obl.Forrelation__gaussian_promise

open Filter
open scoped Topology

/-- A finite weighted version of the one-sided second-moment bound. -/
theorem threshold_mass_lower_bound {α : Type*} [Fintype α]
    (μ X : α → ℝ) (θ m gap η : ℝ)
    (hμ : ∀ a, 0 ≤ μ a) (hsum : ∑ a, μ a = 1)
    (hgap : 0 < gap) (hmean : θ + gap ≤ m)
    (hsecond : (∑ a, μ a * (X a - m) ^ 2) ≤ η * gap ^ 2) :
    1 - η ≤ ∑ a, if θ ≤ X a then μ a else 0 := by
  classical
  have hbad : (∑ a, if θ ≤ X a then 0 else μ a) * gap ^ 2 ≤
      ∑ a, μ a * (X a - m) ^ 2 := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro a _
    split_ifs with ha
    · simpa using mul_nonneg (hμ a) (sq_nonneg (X a - m))
    · have hdist : gap ≤ m - X a := by linarith [lt_of_not_ge ha]
      have hsq : gap ^ 2 ≤ (X a - m) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left hsq (hμ a)
  have hbadle : (∑ a, if θ ≤ X a then 0 else μ a) ≤ η :=
    le_of_mul_le_mul_right (hbad.trans hsecond) (sq_pos_of_pos hgap)
  have hpartition : (∑ a, if θ ≤ X a then μ a else 0) +
      (∑ a, if θ ≤ X a then 0 else μ a) = 1 := by
    rw [← Finset.sum_add_distrib, ← hsum]
    apply Finset.sum_congr rfl
    intro a _
    split_ifs <;> simp
  linarith

/-- Expanding the central second moment for a normalized real-valued finite law. -/
theorem centered_second_moment_eq {α : Type*} [Fintype α]
    (μ X : α → ℝ) (hsum : ∑ a, μ a = 1) :
    (∑ a, μ a * (X a - ∑ b, μ b * X b) ^ 2) =
      (∑ a, μ a * X a ^ 2) - (∑ a, μ a * X a) ^ 2 := by
  let m := ∑ a, μ a * X a
  change (∑ a, μ a * (X a - m) ^ 2) = (∑ a, μ a * X a ^ 2) - m ^ 2
  calc
    (∑ a, μ a * (X a - m) ^ 2) =
        (∑ a, μ a * X a ^ 2) - 2 * m * (∑ a, μ a * X a) +
          m ^ 2 * (∑ a, μ a) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = (∑ a, μ a * X a ^ 2) - m ^ 2 := by rw [hsum]; dsimp [m]; ring

/-- A fixed positive gap and a vanishing central second moment give the required
99 percent bound, even when the finite sample space grows with the index. -/
theorem eventually_threshold_mass {α : ℕ → Type*} [∀ t, Fintype (α t)]
    (μ X : (t : ℕ) → α t → ℝ) (θ gap : ℝ)
    (hμ : ∀ t a, 0 ≤ μ t a) (hsum : ∀ t, ∑ a, μ t a = 1)
    (hgap : 0 < gap)
    (hmean : ∀ᶠ t in atTop, θ + gap ≤ ∑ a, μ t a * X t a)
    (hvariance : Tendsto (fun t => ∑ a, μ t a *
      (X t a - ∑ b, μ t b * X t b) ^ 2) atTop (𝓝 0)) :
    ∃ t0 : ℕ, ∀ t : ℕ, t0 ≤ t →
      (99 / 100 : ℝ) ≤ ∑ a, if θ ≤ X t a then μ t a else 0 := by
  classical
  have hε : 0 < (1 / 100 : ℝ) * gap ^ 2 :=
    mul_pos (by norm_num) (sq_pos_of_pos hgap)
  have hsmall := hvariance.eventually (gt_mem_nhds hε)
  apply eventually_atTop.1
  filter_upwards [hmean, hsmall] with t htmean htsmall
  have h := threshold_mass_lower_bound (μ t) (X t) θ
    (∑ a, μ t a * X t a) gap (1 / 100) (hμ t) (hsum t) hgap htmean htsmall.le
  linarith

/-- The positive branch of the promise is exactly a threshold event. -/
theorem promise_true_iff (x θ ε : ℝ) :
    (if θ ≤ x then some true else if |x| ≤ ε then some false else none) = some true ↔
      θ ≤ x := by
  split_ifs <;> simp_all

/-- A convenient rational signal lower bound already strictly exceeds the
frozen Forrelation promise threshold at every order. -/
theorem promise_threshold_lt_signal (k : ℕ) :
    1 / (2 : ℝ) ^ (5 * (k + 2)) < 1 / (16 : ℝ) ^ (k + 1) := by
  rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul]
  apply one_div_lt_one_div_of_lt (pow_pos (by norm_num) _)
  exact pow_lt_pow_right₀ (by norm_num) (by omega)

/-- The final concentration argument uses only a mean lower bound, the exact
normalization, and a vanishing central second moment. -/
theorem eventually_promise_mass_of_moments {α : ℕ → Type*} [∀ t, Fintype (α t)]
    (μ X : (t : ℕ) → α t → ℝ) (θ ε s : ℝ)
    (hμ : ∀ t a, 0 ≤ μ t a) (hsum : ∀ t, ∑ a, μ t a = 1)
    (hsep : θ < s) (hmean : ∀ t, s ≤ ∑ a, μ t a * X t a)
    (hvariance : Tendsto (fun t => ∑ a, μ t a *
      (X t a - ∑ b, μ t b * X t b) ^ 2) atTop (𝓝 0)) :
    ∃ t0 : ℕ, ∀ t : ℕ, t0 ≤ t → (99 / 100 : ℝ) ≤
      ∑ a, if (if θ ≤ X t a then some true
        else if |X t a| ≤ ε then some false else none) = some true then μ t a else 0 := by
  classical
  have hm : ∀ᶠ t in atTop, θ + (s - θ) ≤ ∑ a, μ t a * X t a :=
    .of_forall (fun t => by linarith [hmean t])
  simpa only [promise_true_iff] using
    eventually_threshold_mass μ X θ (s - θ) hμ hsum (sub_pos.mpr hsep) hm hvariance

end Submission.Obl.Forrelation__gaussian_promise
