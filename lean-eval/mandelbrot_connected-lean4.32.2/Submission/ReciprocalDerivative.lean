import Submission.Transversality

namespace Submission.ReciprocalDerivative

open Helpers OrbitPolynomial Transversality

/-- The product of the orbit multipliers from the first nonzero orbit point
through the `n`th one. -/
def orbitMultiplier (c : ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 => 2 * orbit c (n + 1) * orbitMultiplier c n

/-- The normalized reciprocal sum obtained by dividing the orbit derivative
recurrence by the accumulated orbit multiplier. -/
noncomputable def reciprocalDerivativeSum (c : ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 =>
      reciprocalDerivativeSum c n + (orbitMultiplier c (n + 1))⁻¹

theorem orbitMultiplier_ne_zero {c : ℂ} {n : ℕ}
    (horbit : ∀ k : ℕ, k ≤ n → orbit c (k + 1) ≠ 0) :
    orbitMultiplier c n ≠ 0 := by
  induction n with
  | zero =>
      simp [orbitMultiplier]
  | succ n ih =>
      rw [orbitMultiplier]
      exact mul_ne_zero
        (mul_ne_zero (by norm_num) (horbit n (by omega)))
        (ih fun k hk ↦ horbit k (by omega))

/-- Exact product-times-reciprocal-sum formula for the parameter derivative of
the critical orbit. -/
theorem orbitDerivative_succ_eq_multiplier_mul_sum {c : ℂ} {n : ℕ}
    (horbit : ∀ k : ℕ, k ≤ n → orbit c (k + 1) ≠ 0) :
    orbitDerivative c (n + 1) =
      orbitMultiplier c n * reciprocalDerivativeSum c n := by
  induction n with
  | zero =>
      simp [orbitDerivative_succ, orbitMultiplier, reciprocalDerivativeSum]
  | succ n ih =>
      have horbit_previous :
          ∀ k : ℕ, k ≤ n → orbit c (k + 1) ≠ 0 :=
        fun k hk ↦ horbit k (by omega)
      have hmultiplier :
          orbitMultiplier c (n + 1) ≠ 0 :=
        orbitMultiplier_ne_zero horbit
      calc
        orbitDerivative c (n + 2) =
            2 * orbit c (n + 1) *
                (orbitMultiplier c n * reciprocalDerivativeSum c n) + 1 := by
              rw [orbitDerivative_succ, ih horbit_previous]
        _ = orbitMultiplier c (n + 1) *
                reciprocalDerivativeSum c n + 1 := by
              rw [orbitMultiplier]
              ring
        _ = orbitMultiplier c (n + 1) *
                (reciprocalDerivativeSum c n +
                  (orbitMultiplier c (n + 1))⁻¹) := by
              rw [mul_add, mul_inv_cancel₀ hmultiplier]
        _ = orbitMultiplier c (n + 1) *
                reciprocalDerivativeSum c (n + 1) := by
              rw [reciprocalDerivativeSum]

/-- If a later orbit point has escaped, none of the preceding nonzero-index
orbit points can vanish: such a zero would make the parameter periodic and
hence keep every iterate inside the radius-two disk. -/
theorem orbit_ne_zero_before_later_escape {c : ℂ} {n : ℕ}
    (hescape : 2 < ‖orbit c (n + 1)‖) :
    ∀ k : ℕ, k ≤ n → orbit c (k + 1) ≠ 0 := by
  intro k hk hzero
  have hroot : (orbitPolynomial (k + 1)).eval c = 0 := by
    simpa only [eval_orbitPolynomial] using hzero
  have hmem :=
    mem_mandelbrot_of_eval_orbitPolynomial_succ_eq_zero hroot
  have hbound := (Helpers.mem_mandelbrot_iff c).mp hmem (n + 1)
  linarith

/-- At an escaping critical parameter, the normalized reciprocal sum must
vanish.  This isolates the remaining transversality problem as a finite
noncancellation statement. -/
theorem reciprocalDerivativeSum_eq_zero_of_escape_of_derivative_zero
    {c : ℂ} {n : ℕ}
    (hescape : 2 < ‖orbit c (n + 1)‖)
    (hcritical : orbitDerivative c (n + 1) = 0) :
    reciprocalDerivativeSum c n = 0 := by
  have horbit := orbit_ne_zero_before_later_escape hescape
  have hfactorization :=
    orbitDerivative_succ_eq_multiplier_mul_sum horbit
  rw [hcritical] at hfactorization
  exact
    (mul_eq_zero.mp hfactorization.symm).resolve_left
      (orbitMultiplier_ne_zero horbit)

/-- If every nonzero orbit point up to a given stage has norm at least one,
the accumulated multiplier grows at least geometrically. -/
theorem two_pow_le_norm_orbitMultiplier {c : ℂ} {n : ℕ}
    (horbit : ∀ k : ℕ, k ≤ n → 1 ≤ ‖orbit c (k + 1)‖) :
    (2 : ℝ) ^ n ≤ ‖orbitMultiplier c n‖ := by
  induction n with
  | zero =>
      simp [orbitMultiplier]
  | succ n ih =>
      have horbit_previous :
          ∀ k : ℕ, k ≤ n → 1 ≤ ‖orbit c (k + 1)‖ :=
        fun k hk ↦ horbit k (by omega)
      have hcurrent : 1 ≤ ‖orbit c (n + 1)‖ :=
        horbit n (by omega)
      have htwo : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
      rw [orbitMultiplier, norm_mul, norm_mul, htwo, pow_succ]
      calc
        (2 : ℝ) ^ n * 2 ≤ ‖orbitMultiplier c n‖ * 2 := by
          gcongr
          exact ih horbit_previous
        _ ≤ 2 * ‖orbit c (n + 1)‖ * ‖orbitMultiplier c n‖ := by
          have hmultiplier_nonneg :
              0 ≤ ‖orbitMultiplier c n‖ := norm_nonneg _
          have hscaled :
              ‖orbitMultiplier c n‖ ≤
                ‖orbit c (n + 1)‖ * ‖orbitMultiplier c n‖ :=
            by
              simpa only [one_mul] using
                mul_le_mul_of_nonneg_right hcurrent hmultiplier_nonneg
          nlinarith

/-- Under the same unit-lower-bound hypothesis, the reciprocal correction to
the leading term `1` is bounded by the corresponding finite geometric sum. -/
theorem norm_reciprocalDerivativeSum_sub_one_le {c : ℂ} {n : ℕ}
    (horbit : ∀ k : ℕ, k ≤ n → 1 ≤ ‖orbit c (k + 1)‖) :
    ‖reciprocalDerivativeSum c n - 1‖ ≤
      1 - ((2 : ℝ) ^ n)⁻¹ := by
  induction n with
  | zero =>
      simp [reciprocalDerivativeSum]
  | succ n ih =>
      have horbit_previous :
          ∀ k : ℕ, k ≤ n → 1 ≤ ‖orbit c (k + 1)‖ :=
        fun k hk ↦ horbit k (by omega)
      have hmultiplier :=
        two_pow_le_norm_orbitMultiplier horbit
      have hinverse :
          ‖(orbitMultiplier c (n + 1))⁻¹‖ ≤
            ((2 : ℝ) ^ (n + 1))⁻¹ := by
        rw [norm_inv]
        exact inv_anti₀ (by positivity) hmultiplier
      calc
        ‖reciprocalDerivativeSum c (n + 1) - 1‖ =
            ‖(reciprocalDerivativeSum c n - 1) +
              (orbitMultiplier c (n + 1))⁻¹‖ := by
                rw [reciprocalDerivativeSum]
                congr 1
                ring
        _ ≤ ‖reciprocalDerivativeSum c n - 1‖ +
              ‖(orbitMultiplier c (n + 1))⁻¹‖ :=
            norm_add_le _ _
        _ ≤ (1 - ((2 : ℝ) ^ n)⁻¹) +
              ((2 : ℝ) ^ (n + 1))⁻¹ :=
            add_le_add (ih horbit_previous) hinverse
        _ = 1 - ((2 : ℝ) ^ (n + 1))⁻¹ := by
            rw [pow_succ, mul_inv_rev]
            norm_num
            ring

/-- In particular, a reciprocal derivative sum cannot cancel while all of
the orbit factors occurring in it stay outside the open unit disk. -/
theorem reciprocalDerivativeSum_ne_zero_of_one_le_orbit
    {c : ℂ} {n : ℕ}
    (horbit : ∀ k : ℕ, k ≤ n → 1 ≤ ‖orbit c (k + 1)‖) :
    reciprocalDerivativeSum c n ≠ 0 := by
  intro hzero
  have hbound :=
    norm_reciprocalDerivativeSum_sub_one_le horbit
  rw [hzero, zero_sub, norm_neg, norm_one] at hbound
  have hpositive : 0 < ((2 : ℝ) ^ n)⁻¹ := by
    positivity
  linarith

/-- Adding one orbit factor of norm at least one shrinks the inverse
multiplier by at least a factor of two. -/
theorem norm_orbitMultiplier_inv_succ_le_half {c : ℂ} {n : ℕ}
    (horbit : 1 ≤ ‖orbit c (n + 1)‖) :
    ‖(orbitMultiplier c (n + 1))⁻¹‖ ≤
      (1 / 2 : ℝ) * ‖(orbitMultiplier c n)⁻¹‖ := by
  by_cases hmultiplier : orbitMultiplier c n = 0
  · simp [orbitMultiplier, hmultiplier]
  · have hmultiplier_pos : 0 < ‖orbitMultiplier c n‖ :=
      norm_pos_iff.mpr hmultiplier
    have hdenominator :
        2 * ‖orbitMultiplier c n‖ ≤
          2 * ‖orbit c (n + 1)‖ * ‖orbitMultiplier c n‖ := by
      calc
        2 * ‖orbitMultiplier c n‖ =
            2 * 1 * ‖orbitMultiplier c n‖ := by ring
        _ ≤ 2 * ‖orbit c (n + 1)‖ * ‖orbitMultiplier c n‖ := by
          gcongr
    have htwo : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
    calc
      ‖(orbitMultiplier c (n + 1))⁻¹‖ =
          (2 * ‖orbit c (n + 1)‖ *
            ‖orbitMultiplier c n‖)⁻¹ := by
              rw [norm_inv, orbitMultiplier, norm_mul, norm_mul, htwo]
      _ ≤ (2 * ‖orbitMultiplier c n‖)⁻¹ :=
        inv_anti₀ (by positivity) hdenominator
      _ = (1 / 2 : ℝ) * ‖(orbitMultiplier c n)⁻¹‖ := by
        rw [mul_inv_rev, norm_inv]
        norm_num
        exact mul_comm _ _

/-- A consecutive tail whose orbit factors all have norm at least one has an
inverse multiplier bounded by the corresponding power of two. -/
theorem norm_orbitMultiplier_inv_add_le {c : ℂ} {j r : ℕ}
    (htail : ∀ q : ℕ, q < r →
      1 ≤ ‖orbit c (j + q + 1)‖) :
    ‖(orbitMultiplier c (j + r))⁻¹‖ ≤
      ((2 : ℝ) ^ r)⁻¹ * ‖(orbitMultiplier c j)⁻¹‖ := by
  revert htail
  induction r with
  | zero =>
      intro _
      simp
  | succ r ih =>
      intro htail
      have hprevious :
          ‖(orbitMultiplier c (j + r))⁻¹‖ ≤
            ((2 : ℝ) ^ r)⁻¹ * ‖(orbitMultiplier c j)⁻¹‖ :=
        ih fun q hq ↦ htail q (by omega)
      have hstep :=
        norm_orbitMultiplier_inv_succ_le_half
          (c := c) (n := j + r) (htail r (by omega))
      calc
        ‖(orbitMultiplier c (j + (r + 1)))⁻¹‖ ≤
            (1 / 2 : ℝ) *
              ‖(orbitMultiplier c (j + r))⁻¹‖ := by
                simpa only [Nat.add_assoc] using hstep
        _ ≤ (1 / 2 : ℝ) *
              (((2 : ℝ) ^ r)⁻¹ *
                ‖(orbitMultiplier c j)⁻¹‖) := by
              gcongr
        _ = ((2 : ℝ) ^ (r + 1))⁻¹ *
              ‖(orbitMultiplier c j)⁻¹‖ := by
            rw [pow_succ, mul_inv_rev]
            norm_num
            ring

/-- After an index `j`, a unit-lower-bounded orbit tail changes the normalized
derivative sum by strictly less than one inverse multiplier. -/
theorem norm_reciprocalDerivativeSum_add_sub_le {c : ℂ} {j r : ℕ}
    (htail : ∀ q : ℕ, q < r →
      1 ≤ ‖orbit c (j + q + 1)‖) :
    ‖reciprocalDerivativeSum c (j + r) -
        reciprocalDerivativeSum c j‖ ≤
      (1 - ((2 : ℝ) ^ r)⁻¹) *
        ‖(orbitMultiplier c j)⁻¹‖ := by
  revert htail
  induction r with
  | zero =>
      intro _
      simp
  | succ r ih =>
      intro htail
      have hprevious :
          ‖reciprocalDerivativeSum c (j + r) -
              reciprocalDerivativeSum c j‖ ≤
            (1 - ((2 : ℝ) ^ r)⁻¹) *
              ‖(orbitMultiplier c j)⁻¹‖ :=
        ih fun q hq ↦ htail q (by omega)
      have hinverse :
          ‖(orbitMultiplier c (j + (r + 1)))⁻¹‖ ≤
            ((2 : ℝ) ^ (r + 1))⁻¹ *
              ‖(orbitMultiplier c j)⁻¹‖ :=
        norm_orbitMultiplier_inv_add_le htail
      calc
        ‖reciprocalDerivativeSum c (j + (r + 1)) -
            reciprocalDerivativeSum c j‖ =
            ‖(reciprocalDerivativeSum c (j + r) -
                reciprocalDerivativeSum c j) +
              (orbitMultiplier c (j + (r + 1)))⁻¹‖ := by
                rw [show j + (r + 1) = (j + r) + 1 by omega,
                  reciprocalDerivativeSum]
                congr 1
                ring
        _ ≤ ‖reciprocalDerivativeSum c (j + r) -
                reciprocalDerivativeSum c j‖ +
              ‖(orbitMultiplier c (j + (r + 1)))⁻¹‖ :=
            norm_add_le _ _
        _ ≤ (1 - ((2 : ℝ) ^ r)⁻¹) *
                ‖(orbitMultiplier c j)⁻¹‖ +
              ((2 : ℝ) ^ (r + 1))⁻¹ *
                ‖(orbitMultiplier c j)⁻¹‖ :=
            add_le_add hprevious hinverse
        _ = (1 - ((2 : ℝ) ^ (r + 1))⁻¹) *
              ‖(orbitMultiplier c j)⁻¹‖ := by
            rw [pow_succ, mul_inv_rev]
            norm_num
            ring

/-- If the derivative has norm at least one immediately before a
unit-lower-bounded orbit tail, that tail cannot cancel the normalized
derivative sum. -/
theorem reciprocalDerivativeSum_ne_zero_of_tail
    {c : ℂ} {n j : ℕ}
    (hescape : 2 < ‖orbit c (n + 1)‖)
    (hjn : j ≤ n)
    (htail : ∀ k : ℕ, j < k → k ≤ n → 1 ≤ ‖orbit c k‖)
    (hderivative : 1 ≤ ‖orbitDerivative c (j + 1)‖) :
    reciprocalDerivativeSum c n ≠ 0 := by
  intro hzero
  have horbit := orbit_ne_zero_before_later_escape hescape
  have horbit_j :
      ∀ k : ℕ, k ≤ j → orbit c (k + 1) ≠ 0 :=
    fun k hk ↦ horbit k (hk.trans hjn)
  have hmultiplier : orbitMultiplier c j ≠ 0 :=
    orbitMultiplier_ne_zero horbit_j
  have hfactorization :=
    orbitDerivative_succ_eq_multiplier_mul_sum horbit_j
  have hmultiplier_pos : 0 < ‖orbitMultiplier c j‖ :=
    norm_pos_iff.mpr hmultiplier
  have hlower :
      ‖(orbitMultiplier c j)⁻¹‖ ≤
        ‖reciprocalDerivativeSum c j‖ := by
    rw [norm_inv]
    apply (inv_le_iff_one_le_mul₀' hmultiplier_pos).2
    calc
      1 ≤ ‖orbitDerivative c (j + 1)‖ := hderivative
      _ = ‖orbitMultiplier c j‖ *
          ‖reciprocalDerivativeSum c j‖ := by
            rw [hfactorization, norm_mul]
  have htail' :
      ∀ q : ℕ, q < n - j →
        1 ≤ ‖orbit c (j + q + 1)‖ := by
    intro q hq
    exact htail (j + q + 1) (by omega) (by omega)
  have hupper :=
    norm_reciprocalDerivativeSum_add_sub_le htail'
  rw [Nat.add_sub_of_le hjn, hzero, zero_sub, norm_neg] at hupper
  have hinverse_pos : 0 < ‖(orbitMultiplier c j)⁻¹‖ :=
    norm_pos_iff.mpr (inv_ne_zero hmultiplier)
  have hpower_pos : 0 < ((2 : ℝ) ^ (n - j))⁻¹ := by
    positivity
  have hstrict :
      (1 - ((2 : ℝ) ^ (n - j))⁻¹) *
          ‖(orbitMultiplier c j)⁻¹‖ <
        ‖(orbitMultiplier c j)⁻¹‖ := by
    nlinarith [mul_pos hpower_pos hinverse_pos]
  exact (not_lt_of_ge hlower) (hupper.trans_lt hstrict)

/-- Every finite orbit prefix has a last index in the open unit disk.  Index
zero supplies nonemptiness, and maximality gives a unit lower bound for every
subsequent orbit point in the prefix. -/
theorem exists_last_subunit_index (c : ℂ) (n : ℕ) :
    ∃ j : ℕ, j ≤ n ∧ ‖orbit c j‖ < 1 ∧
      ∀ k : ℕ, j < k → k ≤ n → 1 ≤ ‖orbit c k‖ := by
  let hex : ∃ r : ℕ, r ≤ n ∧ ‖orbit c (n - r)‖ < 1 :=
    ⟨n, le_rfl, by simp [Helpers.orbit_zero]⟩
  let r := Nat.find hex
  have hr : r ≤ n ∧ ‖orbit c (n - r)‖ < 1 :=
    Nat.find_spec hex
  refine ⟨n - r, Nat.sub_le _ _, hr.2, ?_⟩
  intro k hjk hkn
  apply le_of_not_gt
  intro hk
  have hqr : n - k < r := by
    omega
  have hnot := Nat.find_min hex hqr
  apply hnot
  constructor
  · exact Nat.sub_le _ _
  · have hindex : n - (n - k) = k := by omega
    rw [hindex]
    exact hk

/-- Reversing the affine derivative recurrence across orbit points of norm at
least one keeps the derivative strictly inside the unit disk when the later
derivative vanishes. -/
theorem orbitDerivative_norm_lt_one_of_later_zero_of_one_le
    {c : ℂ} {i q : ℕ}
    (horbit : ∀ r : ℕ, r < q → 1 ≤ ‖orbit c (i + r)‖)
    (hzero : orbitDerivative c (i + q) = 0) :
    ‖orbitDerivative c i‖ < 1 := by
  induction q generalizing i with
  | zero =>
      have hzero' : orbitDerivative c i = 0 := by
        simpa using hzero
      simp [hzero']
  | succ q ih =>
      have hi : 1 ≤ ‖orbit c i‖ := by
        simpa using horbit 0 (by omega)
      have hnext : ‖orbitDerivative c (i + 1)‖ < 1 := by
        apply ih
        · intro r hr
          simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
            horbit (r + 1) (by omega)
        · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
            hzero
      have hrecurrence :
          (2 : ℝ) * ‖orbit c i‖ * ‖orbitDerivative c i‖ ≤
            ‖orbitDerivative c (i + 1)‖ + 1 := by
        calc
          (2 : ℝ) * ‖orbit c i‖ * ‖orbitDerivative c i‖ =
              ‖(2 : ℂ) * orbit c i * orbitDerivative c i‖ := by
            simp only [norm_mul]
            norm_num
          _ = ‖orbitDerivative c (i + 1) - 1‖ := by
            rw [Transversality.orbitDerivative_succ]
            congr 1
            ring
          _ ≤ ‖orbitDerivative c (i + 1)‖ + ‖(1 : ℂ)‖ :=
            norm_sub_le _ _
          _ = ‖orbitDerivative c (i + 1)‖ + 1 := by
            rw [norm_one]
      have hscale :
          2 * ‖orbitDerivative c i‖ ≤
            2 * ‖orbit c i‖ * ‖orbitDerivative c i‖ := by
        nlinarith [mul_nonneg
          (sub_nonneg.mpr hi) (norm_nonneg (orbitDerivative c i))]
      linarith

/-- At a last subunit visit, a terminal zero derivative therefore forces the
derivative immediately after the visit to have norm strictly below one. -/
theorem orbitDerivative_after_last_subunit_norm_lt_one
    {c : ℂ} {n j : ℕ}
    (hjn : j ≤ n)
    (htail : ∀ k : ℕ, j < k → k ≤ n → 1 ≤ ‖orbit c k‖)
    (hzero : orbitDerivative c (n + 1) = 0) :
    ‖orbitDerivative c (j + 1)‖ < 1 := by
  apply orbitDerivative_norm_lt_one_of_later_zero_of_one_le
      (i := j + 1) (q := n - j)
  · intro r hr
    exact htail (j + 1 + r) (by omega) (by omega)
  · have hindex : j + 1 + (n - j) = n + 1 := by
      calc
        j + 1 + (n - j) = j + (n - j) + 1 := by omega
        _ = n + 1 := by rw [Nat.add_sub_of_le hjn]
    simpa only [hindex] using hzero

/-- At the first nonzero orbit index, leaving the open unit disk already
forces the required derivative anchor. -/
theorem one_le_norm_orbitDerivative_two_of_orbit_one_lt_one
    (c : ℂ)
    (hsubunit : ‖orbit c 1‖ < 1)
    (hnext : 1 ≤ ‖orbit c 2‖) :
    1 ≤ ‖orbitDerivative c 2‖ := by
  have hc : ‖c‖ < 1 := by
    simpa [Helpers.orbit_succ] using hsubunit
  have horbit_two : orbit c 2 = c * (c + 1) := by
    rw [show (2 : ℕ) = 1 + 1 by omega, Helpers.orbit_succ]
    simp [Helpers.orbit_succ]
    ring
  have hproduct : 1 ≤ ‖c‖ * ‖c + 1‖ := by
    rw [horbit_two, norm_mul] at hnext
    exact hnext
  have hc_nonneg : 0 ≤ ‖c‖ := norm_nonneg c
  have hplus : 1 < ‖c + 1‖ := by
    by_contra h
    have hplus_le : ‖c + 1‖ ≤ 1 := le_of_not_gt h
    have hproduct_lt : ‖c‖ * ‖c + 1‖ < 1 := by
      calc
        ‖c‖ * ‖c + 1‖ ≤ ‖c‖ * 1 :=
          mul_le_mul_of_nonneg_left hplus_le hc_nonneg
        _ < 1 := by simpa using hc
    exact (not_lt_of_ge hproduct) hproduct_lt
  have hplus_sq : 1 < ‖c + 1‖ ^ 2 := by
    nlinarith [sq_nonneg (‖c + 1‖ - 1)]
  have hplus_identity :
      ‖c + 1‖ ^ 2 = ‖c‖ ^ 2 + 2 * c.re + 1 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
      Complex.add_im]
    norm_num
    ring
  have hderivative_identity :
      ‖2 * c + 1‖ ^ 2 = 4 * ‖c‖ ^ 2 + 4 * c.re + 1 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im]
    norm_num
    ring
  have hderivative_sq : 1 ≤ ‖2 * c + 1‖ ^ 2 := by
    rw [hderivative_identity]
    rw [hplus_identity] at hplus_sq
    nlinarith [sq_nonneg ‖c‖]
  have hderivative : orbitDerivative c 2 = 2 * c + 1 := by
    rw [show (2 : ℕ) = 1 + 1 by omega,
      Transversality.orbitDerivative_succ]
    simp [Transversality.orbitDerivative_succ, Helpers.orbit_succ]
  rw [hderivative]
  exact
    (sq_le_sq₀ (by norm_num) (norm_nonneg (2 * c + 1))).mp
      (by simpa using hderivative_sq)

/-- If the derivative immediately after an orbit point lies in the open unit
disk, the orbit-value/derivative product at that point lies in the strict
left half-plane.  This records the phase information discarded by the
corresponding norm estimate. -/
theorem re_orbit_mul_orbitDerivative_neg_of_succ_norm_lt_one
    {c : ℂ} {j : ℕ}
    (hsmall : ‖orbitDerivative c (j + 1)‖ < 1) :
    (orbit c j * orbitDerivative c j).re < 0 := by
  have hre :
      (orbitDerivative c (j + 1)).re < 1 :=
    lt_of_le_of_lt (Complex.re_le_norm _) hsmall
  rw [Transversality.orbitDerivative_succ] at hre
  have hreal :
      ((2 : ℂ) * orbit c j * orbitDerivative c j + 1).re =
        2 * (orbit c j * orbitDerivative c j).re + 1 := by
    norm_num [Complex.add_re, Complex.mul_re]
    ring
  rw [hreal] at hre
  linarith

/-- It is enough to prove that the normalized reciprocal sum never cancels
at an escaping iterate.  This is the finite form of the external-coordinate
derivative input in the Douady--Hubbard argument. -/
theorem mandelbrot_connected_of_reciprocalDerivativeSum_ne_zero
    (hnoncancel : ∀ c : ℂ, ∀ n : ℕ,
      2 < ‖orbit c (n + 1)‖ →
        reciprocalDerivativeSum c n ≠ 0) :
    IsConnected
      LeanEval.ComplexAnalysis.MandelbrotProblem.Mandelbrot := by
  apply Transversality.mandelbrot_connected_of_orbit_transversality
  intro c n _ hcritical
  by_contra hbound
  have hescape : 2 < ‖orbit c n‖ := lt_of_not_ge hbound
  cases n with
  | zero =>
      norm_num [Helpers.orbit_zero] at hescape
  | succ n =>
      exact
        hnoncancel c n hescape
          (reciprocalDerivativeSum_eq_zero_of_escape_of_derivative_zero
            hescape hcritical)

/-- Since the real critical-parameter slice is already bounded, reciprocal-sum
noncancellation is only needed for nonreal parameters. -/
theorem mandelbrot_connected_of_nonreal_reciprocalDerivativeSum_ne_zero
    (hnoncancel : ∀ c : ℂ, ∀ n : ℕ, c.im ≠ 0 →
      2 < ‖orbit c (n + 1)‖ →
        reciprocalDerivativeSum c n ≠ 0) :
    IsConnected
      LeanEval.ComplexAnalysis.MandelbrotProblem.Mandelbrot := by
  apply Transversality.mandelbrot_connected_of_nonreal_criticalValue_le
  intro n c him hcritical
  rw [eval_orbitPolynomial]
  by_contra hbound
  have hescape : 2 < ‖orbit c (n + 1)‖ := lt_of_not_ge hbound
  have hderivative : orbitDerivative c (n + 1) = 0 := by
    simpa only [← Transversality.eval_derivative_orbitPolynomial] using
      hcritical
  exact
    hnoncancel c n him hescape
      (reciprocalDerivativeSum_eq_zero_of_escape_of_derivative_zero
        hescape hderivative)

/-- The all-stage input can consequently be restricted to orbit prefixes that
actually enter the open unit disk. -/
theorem mandelbrot_connected_of_subunit_reentry_noncancellation
    (hsubunit : ∀ c : ℂ, ∀ n : ℕ,
      2 < ‖orbit c (n + 1)‖ →
      (∃ k : ℕ, k ≤ n ∧ ‖orbit c (k + 1)‖ < 1) →
        reciprocalDerivativeSum c n ≠ 0) :
    IsConnected
      LeanEval.ComplexAnalysis.MandelbrotProblem.Mandelbrot := by
  apply mandelbrot_connected_of_reciprocalDerivativeSum_ne_zero
  intro c n hescape
  by_cases hentry :
      ∃ k : ℕ, k ≤ n ∧ ‖orbit c (k + 1)‖ < 1
  · exact hsubunit c n hescape hentry
  · apply reciprocalDerivativeSum_ne_zero_of_one_le_orbit
    intro k hk
    exact le_of_not_gt fun hlt ↦ hentry ⟨k, hk, hlt⟩

/-- The remaining family-specific input can be stated at one canonical orbit
index: the final visit to the open unit disk before the escaping prefix ends.
At that index a derivative lower bound of one dominates the entire geometric
tail. -/
theorem mandelbrot_connected_of_lastSubunitDerivative
    (hlast : ∀ c : ℂ, ∀ n j : ℕ,
      j ≤ n →
      ‖orbit c j‖ < 1 →
      (∀ k : ℕ, j < k → k ≤ n → 1 ≤ ‖orbit c k‖) →
      2 < ‖orbit c (n + 1)‖ →
        1 ≤ ‖orbitDerivative c (j + 1)‖) :
    IsConnected
      LeanEval.ComplexAnalysis.MandelbrotProblem.Mandelbrot := by
  apply mandelbrot_connected_of_reciprocalDerivativeSum_ne_zero
  intro c n hescape
  rcases exists_last_subunit_index c n with
    ⟨j, hjn, hsubunit, htail⟩
  exact reciprocalDerivativeSum_ne_zero_of_tail
    hescape hjn htail
      (hlast c n j hjn hsubunit htail hescape)

/-- The last-subunit derivative obligation is elementary at indices zero and
one, so the all-stage theorem only needs it from index two onward. -/
theorem mandelbrot_connected_of_lastSubunitDerivative_two
    (hlast : ∀ c : ℂ, ∀ n j : ℕ,
      2 ≤ j →
      j ≤ n →
      ‖orbit c j‖ < 1 →
      (∀ k : ℕ, j < k → k ≤ n → 1 ≤ ‖orbit c k‖) →
      2 < ‖orbit c (n + 1)‖ →
        1 ≤ ‖orbitDerivative c (j + 1)‖) :
    IsConnected
      LeanEval.ComplexAnalysis.MandelbrotProblem.Mandelbrot := by
  apply mandelbrot_connected_of_lastSubunitDerivative
  intro c n j hjn hsubunit htail hescape
  by_cases hj : j ≤ 1
  · have hj_cases : j = 0 ∨ j = 1 := by omega
    rcases hj_cases with rfl | rfl
    · simp [Transversality.orbitDerivative_succ]
    · apply one_le_norm_orbitDerivative_two_of_orbit_one_lt_one
        c hsubunit
      by_cases hn : n = 1
      · subst n
        norm_num at hescape ⊢
        linarith
      · exact htail 2 (by omega) (by omega)
  · exact hlast c n j (by omega) hjn hsubunit htail hescape

/-- Combining the checked real slice with the elementary first two subunit
indices leaves only nonreal parameters and last subunit indices at least two. -/
theorem mandelbrot_connected_of_nonreal_lastSubunitDerivative_two
    (hlast : ∀ c : ℂ, ∀ n j : ℕ,
      c.im ≠ 0 →
      2 ≤ j →
      j ≤ n →
      ‖orbit c j‖ < 1 →
      (∀ k : ℕ, j < k → k ≤ n → 1 ≤ ‖orbit c k‖) →
      2 < ‖orbit c (n + 1)‖ →
        1 ≤ ‖orbitDerivative c (j + 1)‖) :
    IsConnected
      LeanEval.ComplexAnalysis.MandelbrotProblem.Mandelbrot := by
  apply mandelbrot_connected_of_nonreal_reciprocalDerivativeSum_ne_zero
  intro c n him hescape
  rcases exists_last_subunit_index c n with
    ⟨j, hjn, hsubunit, htail⟩
  apply reciprocalDerivativeSum_ne_zero_of_tail
    hescape hjn htail
  by_cases hj : j ≤ 1
  · have hj_cases : j = 0 ∨ j = 1 := by omega
    rcases hj_cases with rfl | rfl
    · simp [Transversality.orbitDerivative_succ]
    · apply one_le_norm_orbitDerivative_two_of_orbit_one_lt_one
        c hsubunit
      by_cases hn : n = 1
      · subst n
        norm_num at hescape ⊢
        linarith
      · exact htail 2 (by omega) (by omega)
  · exact hlast c n j him (by omega) hjn hsubunit htail hescape

/-- In the application to critical values, the final derivative is known to
vanish.  Retaining that hypothesis makes the remaining last-subunit estimate
strictly weaker than the unconditional derivative bound above while still
implying the exact Mandelbrot theorem. -/
theorem mandelbrot_connected_of_nonreal_lastSubunitCritical_two
    (hlast : ∀ c : ℂ, ∀ n j : ℕ,
      c.im ≠ 0 →
      (1 / 4 : ℝ) < ‖c‖ →
      ‖c‖ ≤ 2 →
      2 ≤ j →
      j ≤ n →
      ‖orbit c j‖ < 1 →
      (∀ k : ℕ, j < k → k ≤ n → 1 ≤ ‖orbit c k‖) →
      2 < ‖orbit c (n + 1)‖ →
      orbitDerivative c (n + 1) = 0 →
        1 ≤ ‖orbitDerivative c (j + 1)‖) :
    IsConnected
      LeanEval.ComplexAnalysis.MandelbrotProblem.Mandelbrot := by
  apply mandelbrot_connected_of_nonreal_reciprocalDerivativeSum_ne_zero
  intro c n him hescape hsum
  have horbit := orbit_ne_zero_before_later_escape hescape
  have hcritical : orbitDerivative c (n + 1) = 0 := by
    rw [orbitDerivative_succ_eq_multiplier_mul_sum horbit, hsum, mul_zero]
  have hpolycritical :
      (orbitPolynomial (n + 1)).derivative.eval c = 0 := by
    simpa only [eval_derivative_orbitPolynomial] using hcritical
  have hparameter : ‖c‖ ≤ 2 :=
    CriticalValues.norm_criticalParameter_orbitPolynomial_succ_le_two
      n c hpolycritical
  have hquarter : (1 / 4 : ℝ) < ‖c‖ :=
    Helpers.quarter_lt_norm_parameter_of_orbit_two_lt hescape
  rcases exists_last_subunit_index c n with
    ⟨j, hjn, hsubunit, htail⟩
  have hderivative :
      1 ≤ ‖orbitDerivative c (j + 1)‖ := by
    by_cases hj : j ≤ 1
    · have hj_cases : j = 0 ∨ j = 1 := by omega
      rcases hj_cases with rfl | rfl
      · simp [Transversality.orbitDerivative_succ]
      · apply one_le_norm_orbitDerivative_two_of_orbit_one_lt_one
          c hsubunit
        by_cases hn : n = 1
        · subst n
          norm_num at hescape ⊢
          linarith
        · exact htail 2 (by omega) (by omega)
    · exact
        hlast c n j him hquarter hparameter (by omega) hjn hsubunit
          htail hescape hcritical
  exact
    (reciprocalDerivativeSum_ne_zero_of_tail
      hescape hjn htail hderivative) hsum

/-- Equivalently, it suffices to show that leaving the unit disk with
derivative norm less than one forces another subunit return before an eventual
escape.  Applying this at the final subunit visit yields the canonical
derivative anchor above. -/
theorem mandelbrot_connected_of_subunit_return
    (hreturn : ∀ c : ℂ, ∀ n j : ℕ,
      j ≤ n →
      ‖orbit c j‖ < 1 →
      ‖orbitDerivative c (j + 1)‖ < 1 →
      2 < ‖orbit c (n + 1)‖ →
      ∃ k : ℕ, j < k ∧ k ≤ n ∧ ‖orbit c k‖ < 1) :
    IsConnected
      LeanEval.ComplexAnalysis.MandelbrotProblem.Mandelbrot := by
  apply mandelbrot_connected_of_lastSubunitDerivative
  intro c n j hjn hsubunit htail hescape
  apply le_of_not_gt
  intro hderivative
  rcases hreturn c n j hjn hsubunit hderivative hescape with
    ⟨k, hjk, hkn, hk⟩
  exact (not_lt_of_ge (htail k hjk hkn)) hk

/-- Fully restricted return formulation: only a nonreal last subunit visit
from index two onward remains. -/
theorem mandelbrot_connected_of_nonreal_subunit_return_two
    (hreturn : ∀ c : ℂ, ∀ n j : ℕ,
      c.im ≠ 0 →
      2 ≤ j →
      j ≤ n →
      ‖orbit c j‖ < 1 →
      ‖orbitDerivative c (j + 1)‖ < 1 →
      2 < ‖orbit c (n + 1)‖ →
      ∃ k : ℕ, j < k ∧ k ≤ n ∧ ‖orbit c k‖ < 1) :
    IsConnected
      LeanEval.ComplexAnalysis.MandelbrotProblem.Mandelbrot := by
  apply mandelbrot_connected_of_nonreal_lastSubunitDerivative_two
  intro c n j him hjtwo hjn hsubunit htail hescape
  apply le_of_not_gt
  intro hderivative
  rcases hreturn c n j him hjtwo hjn hsubunit hderivative hescape with
    ⟨k, hjk, hkn, hk⟩
  exact (not_lt_of_ge (htail k hjk hkn)) hk

/-- It is enough to find, after every subunit re-entry, an index whose
derivative has norm at least one and after which the orbit stays outside the
open unit disk until escape.  The preceding tail estimate then supplies the
required strict noncancellation. -/
theorem mandelbrot_connected_of_subunit_tail_anchor
    (hanchor : ∀ c : ℂ, ∀ n : ℕ,
      2 < ‖orbit c (n + 1)‖ →
      (∃ k : ℕ, k ≤ n ∧ ‖orbit c (k + 1)‖ < 1) →
      ∃ j : ℕ, j ≤ n ∧
        (∀ k : ℕ, j < k → k ≤ n → 1 ≤ ‖orbit c k‖) ∧
        1 ≤ ‖orbitDerivative c (j + 1)‖) :
    IsConnected
      LeanEval.ComplexAnalysis.MandelbrotProblem.Mandelbrot := by
  apply mandelbrot_connected_of_subunit_reentry_noncancellation
  intro c n hescape hentry
  rcases hanchor c n hescape hentry with
    ⟨j, hjn, htail, hderivative⟩
  exact reciprocalDerivativeSum_ne_zero_of_tail
    hescape hjn htail hderivative

end Submission.ReciprocalDerivative
