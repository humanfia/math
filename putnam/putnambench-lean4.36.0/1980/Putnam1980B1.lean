import Mathlib

open Real
open Filter
open scoped Topology

abbrev putnam_1980_b1_solution : Set ℝ := {c : ℝ | c ≥ 1 / 2}
-- {c : ℝ | c ≥ 1 / 2}

lemma putnam_1980_b1_cosh_lower (x : ℝ) : 1 + x ^ 2 / 2 ≤ cosh x := by
  let y : ℝ := |x| / 2
  have hy_nonneg : 0 ≤ y := by
    dsimp [y]
    positivity
  have hy_le_sinh : y ≤ sinh y := (self_le_sinh_iff).2 hy_nonneg
  have hy_sq_le : y ^ 2 ≤ (sinh y) ^ 2 := pow_le_pow_left₀ hy_nonneg hy_le_sinh 2
  calc
    1 + x ^ 2 / 2 = 1 + 2 * y ^ 2 := by
      dsimp [y]
      rw [← sq_abs x]
      ring
    _ ≤ 1 + 2 * (sinh y) ^ 2 := by
      nlinarith
    _ = cosh x := by
      calc
        1 + 2 * (sinh y) ^ 2 = (1 + (sinh y) ^ 2) + (sinh y) ^ 2 := by ring
        _ = (cosh y) ^ 2 + (sinh y) ^ 2 := by rw [← cosh_sq']
        _ = cosh (2 * y) := by rw [cosh_two_mul]
        _ = cosh |x| := by
          congr 1
          dsimp [y]
          ring
        _ = cosh x := by rw [cosh_abs]

/--
For which real numbers $c$ is $(e^x+e^{-x})/2 \leq e^{cx^2}$ for all real $x$?
-/
theorem putnam_1980_b1
(c : ℝ)
: (∀ x : ℝ, (exp x + exp (-x)) / 2 ≤ exp (c * x ^ 2)) ↔ c ∈ putnam_1980_b1_solution :=
by
  constructor
  · intro h
    have hsmall :
        ∀ᶠ t in 𝓝[>] (0 : ℝ), (fun _ : ℝ => (1 / 2 : ℝ)) t ≤
          (fun t : ℝ => (exp (c * t) - 1) / t) t := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have htpos : 0 < t := ht
      have hineq : 1 + t / 2 ≤ exp (c * t) := by
        calc
          1 + t / 2 = 1 + (sqrt t) ^ 2 / 2 := by rw [sq_sqrt htpos.le]
          _ ≤ cosh (sqrt t) := putnam_1980_b1_cosh_lower (sqrt t)
          _ = (exp (sqrt t) + exp (-(sqrt t))) / 2 := cosh_eq (sqrt t)
          _ ≤ exp (c * (sqrt t) ^ 2) := h (sqrt t)
          _ = exp (c * t) := by rw [sq_sqrt htpos.le]
      have hsub : t / 2 ≤ exp (c * t) - 1 := by linarith
      have hdiv : (1 / 2 : ℝ) ≤ (exp (c * t) - 1) / t := by
        have hdiv' : (t / 2) / t ≤ (exp (c * t) - 1) / t :=
          div_le_div_of_nonneg_right hsub htpos.le
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, htpos.ne'] using hdiv'
      simpa [one_div] using hdiv
    have hderiv : HasDerivAt (fun t : ℝ => exp (c * t)) c 0 := by
      simpa using ((hasDerivAt_const_mul (x := (0 : ℝ)) c).exp)
    have hlim : Tendsto (fun t : ℝ => (exp (c * t) - 1) / t) (𝓝[>] (0 : ℝ)) (𝓝 c) := by
      simpa [div_eq_inv_mul, mul_comm, mul_left_comm, mul_assoc] using
        hderiv.tendsto_slope_zero_right
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim hsmall
  · intro hc x
    have hc' : (1 / 2 : ℝ) ≤ c := by
      simpa [putnam_1980_b1_solution] using hc
    calc
      (exp x + exp (-x)) / 2 = cosh x := by rw [← cosh_eq x]
      _ ≤ exp (x ^ 2 / 2) := cosh_le_exp_half_sq x
      _ ≤ exp (c * x ^ 2) := by
        apply exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_right hc' (sq_nonneg x)]
