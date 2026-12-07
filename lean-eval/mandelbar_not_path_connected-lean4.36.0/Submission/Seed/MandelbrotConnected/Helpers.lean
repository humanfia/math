import Submission.Port.RealIrreducible
import Submission.Seed.MandelbrotConnected.Defs

-- v4.36 port: noncomputable section
noncomputable section


open Function
open Submission.Seed.MandelbrotConnected.MandelbrotProblem

namespace Submission.Seed.MandelbrotConnected.Helpers

/-- The critical orbit, named for convenient rewriting. -/
def orbit (c : ℂ) (n : ℕ) : ℂ := (Tc c)^[n] 0

@[simp]
theorem orbit_zero (c : ℂ) : orbit c 0 = 0 := by
  simp [orbit]

@[simp]
theorem orbit_succ (c : ℂ) (n : ℕ) : orbit c (n + 1) = orbit c n ^ 2 + c := by
  simp [orbit, Function.iterate_succ_apply', Tc]

@[simp]
theorem orbit_zero_parameter (n : ℕ) : orbit 0 n = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

theorem zero_mem_mandelbrot : (0 : ℂ) ∈ Mandelbrot := by
  change ∃ M : ℝ, ∀ n : ℕ, ‖orbit 0 n‖ ≤ M
  exact ⟨0, fun n ↦ by simp⟩

/-- The radius-one-quarter parameter disk is trapped in the radius-one-half
dynamical disk.  This elementary invariant gives a uniform lower bound on the
size of every parameter whose critical orbit escapes. -/
theorem orbit_norm_le_half_of_norm_parameter_le_quarter {c : ℂ}
    (hc : ‖c‖ ≤ (1 / 4 : ℝ)) :
    ∀ n : ℕ, ‖orbit c n‖ ≤ (1 / 2 : ℝ) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [orbit_succ]
      calc
        ‖orbit c n ^ 2 + c‖ ≤ ‖orbit c n ^ 2‖ + ‖c‖ :=
          norm_add_le _ _
        _ = ‖orbit c n‖ ^ 2 + ‖c‖ := by rw [norm_pow]
        _ ≤ (1 / 2 : ℝ) ^ 2 + (1 / 4 : ℝ) := by gcongr
        _ = (1 / 2 : ℝ) := by norm_num

theorem quarter_lt_norm_parameter_of_orbit_two_lt {c : ℂ} {n : ℕ}
    (hescape : 2 < ‖orbit c n‖) :
    (1 / 4 : ℝ) < ‖c‖ := by
  by_contra hc
  have hsmall : ‖c‖ ≤ (1 / 4 : ℝ) := le_of_not_gt hc
  have hbound :=
    orbit_norm_le_half_of_norm_parameter_le_quarter hsmall n
  linarith

theorem norm_sq_sub_norm_le_norm_Tc (c z : ℂ) :
    ‖z‖ ^ 2 - ‖c‖ ≤ ‖Tc c z‖ := by
  calc
    ‖z‖ ^ 2 - ‖c‖ = ‖z ^ 2‖ - ‖c‖ := by rw [norm_pow]
    _ ≤ ‖z ^ 2 + c‖ := norm_sub_le_norm_add _ _
    _ = ‖Tc c z‖ := by rfl

/-- Once an orbit point lies outside both the radius-two disk and the parameter
disk, the next orbit point has strictly larger norm. -/
theorem norm_lt_norm_Tc {c z : ℂ} (h₂ : 2 < ‖z‖) (hc : ‖c‖ ≤ ‖z‖) :
    ‖z‖ < ‖Tc c z‖ := by
  have hsq : ‖z‖ + ‖c‖ < ‖z‖ ^ 2 := by
    nlinarith [norm_nonneg c]
  calc
    ‖z‖ < ‖z‖ ^ 2 - ‖c‖ := by linarith
    _ ≤ ‖Tc c z‖ := norm_sq_sub_norm_le_norm_Tc c z

theorem norm_parameter_le_orbit_of_two_lt {c : ℂ} (hc : 2 < ‖c‖) :
    ∀ n : ℕ, 1 ≤ n → ‖c‖ ≤ ‖orbit c n‖ := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
      cases n with
      | zero => simp
      | succ n =>
          have hprev : ‖c‖ ≤ ‖orbit c (n + 1)‖ := ih (by omega)
          have hnext :=
            norm_lt_norm_Tc (c := c) (z := orbit c (n + 1)) (hc.trans_le hprev) hprev
          simpa only [Nat.succ_eq_add_one, orbit_succ, Tc] using hprev.trans hnext.le

theorem norm_parameter_le_orbit_of_orbit_two_lt {c : ℂ} {n : ℕ}
    (hn : 2 < ‖orbit c n‖) : ‖c‖ ≤ ‖orbit c n‖ := by
  by_cases hc : ‖c‖ ≤ 2
  · exact hc.trans hn.le
  · apply norm_parameter_le_orbit_of_two_lt (lt_of_not_ge hc) n
    exact Nat.one_le_iff_ne_zero.mpr fun hn0 ↦ by
      subst n
      norm_num at hn

/-- An orbit that crosses radius two grows at least linearly thereafter. -/
theorem orbit_linear_escape {c : ℂ} {n : ℕ} (hn : 2 < ‖orbit c n‖) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ k : ℕ, ‖orbit c n‖ + (k : ℝ) * δ ≤ ‖orbit c (n + k)‖ := by
  let a := ‖orbit c n‖
  let δ := a * (a - 2)
  have ha : 2 < a := hn
  have hc : ‖c‖ ≤ a := norm_parameter_le_orbit_of_orbit_two_lt hn
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  refine ⟨δ, hδ, fun k ↦ ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
      have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      have hcur : a ≤ ‖orbit c (n + k)‖ := by
        nlinarith
      have hprod :
          0 ≤ (‖orbit c (n + k)‖ - a) *
            (‖orbit c (n + k)‖ + a - 1) := by
        apply mul_nonneg
        · linarith
        · nlinarith [norm_nonneg (orbit c (n + k))]
      have hinc :
          ‖orbit c (n + k)‖ + δ ≤
            ‖orbit c (n + k)‖ ^ 2 - ‖c‖ := by
        dsimp [δ]
        nlinarith [hprod]
      calc
        a + (↑(k + 1) : ℝ) * δ =
            (a + (k : ℝ) * δ) + δ := by
              push_cast
              ring
        _ ≤ ‖orbit c (n + k)‖ + δ := by linarith
        _ ≤ ‖orbit c (n + k)‖ ^ 2 - ‖c‖ := hinc
        _ ≤ ‖Tc c (orbit c (n + k))‖ :=
          norm_sq_sub_norm_le_norm_Tc c (orbit c (n + k))
        _ = ‖orbit c (n + (k + 1))‖ := by
          rw [← Nat.add_assoc, orbit_succ, Tc]

theorem orbit_norm_le_two_of_bounded {c : ℂ}
    (hbounded : ∃ M : ℝ, ∀ n : ℕ, ‖orbit c n‖ ≤ M) (n : ℕ) :
    ‖orbit c n‖ ≤ 2 := by
  rcases hbounded with ⟨M, hM⟩
  by_contra hn
  have hn' : 2 < ‖orbit c n‖ := lt_of_not_ge hn
  rcases orbit_linear_escape hn' with ⟨δ, hδ, hgrow⟩
  obtain ⟨k : ℕ, hk⟩ :=
    exists_nat_gt ((M - ‖orbit c n‖) / δ)
  have hlarge : M < ‖orbit c n‖ + (k : ℝ) * δ := by
    have hk' : M - ‖orbit c n‖ < (k : ℝ) * δ :=
      (div_lt_iff₀ hδ).mp hk
    linarith
  exact (not_lt_of_ge (hM (n + k))) (hlarge.trans_le (hgrow k))

theorem mem_mandelbrot_iff (c : ℂ) :
    c ∈ Mandelbrot ↔ ∀ n : ℕ, ‖orbit c n‖ ≤ 2 := by
  change (∃ M : ℝ, ∀ n : ℕ, ‖orbit c n‖ ≤ M) ↔ _
  constructor
  · exact fun h n ↦ orbit_norm_le_two_of_bounded h n
  · exact fun h ↦ ⟨2, h⟩

/-- The critical orbit restricted to real parameters. -/
def realOrbit (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => realOrbit x n ^ 2 + x

@[simp]
theorem realOrbit_zero (x : ℝ) : realOrbit x 0 = 0 := rfl

@[simp]
theorem realOrbit_succ (x : ℝ) (n : ℕ) :
    realOrbit x (n + 1) = realOrbit x n ^ 2 + x := rfl

theorem orbit_ofReal (x : ℝ) :
    ∀ n : ℕ, orbit (x : ℂ) n = (realOrbit x n : ℂ)
  | 0 => by simp
  | n + 1 => by
      rw [orbit_succ, realOrbit_succ, orbit_ofReal x n]
      norm_cast

theorem realOrbit_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    ∀ n : ℕ, 0 ≤ realOrbit x n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [realOrbit_succ]
      nlinarith [sq_nonneg (realOrbit x n)]

/-- Parameter derivative of the real critical orbit. -/
def realOrbitDerivative (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => 2 * realOrbit x n * realOrbitDerivative x n + 1

@[simp]
theorem realOrbitDerivative_zero (x : ℝ) :
    realOrbitDerivative x 0 = 0 := rfl

@[simp]
theorem realOrbitDerivative_succ (x : ℝ) (n : ℕ) :
    realOrbitDerivative x (n + 1) =
      2 * realOrbit x n * realOrbitDerivative x n + 1 := rfl

theorem realOrbitDerivative_pos_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    ∀ n : ℕ, 0 < realOrbitDerivative x (n + 1) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [realOrbitDerivative_succ]
      have horbit := realOrbit_nonneg_of_nonneg hx (n + 1)
      nlinarith [mul_nonneg horbit ih.le]

/-- For `-2 ≤ x ≤ 0`, the real critical orbit after its initial zero stays in
the interval `[x, x² + x]`. -/
theorem realOrbit_mem_interval_of_nonpos {x : ℝ}
    (hlower : -2 ≤ x) (hupper : x ≤ 0) :
    ∀ n : ℕ,
      x ≤ realOrbit x (n + 1) ∧
        realOrbit x (n + 1) ≤ x ^ 2 + x := by
  have hu_neg : x ^ 2 + x ≤ -x := by
    have hprod :=
      mul_nonpos_of_nonpos_of_nonneg hupper (by linarith : 0 ≤ x + 2)
    nlinarith
  intro n
  induction n with
  | zero =>
      simp only [realOrbit_succ, realOrbit_zero, zero_pow (by norm_num : 2 ≠ 0),
        zero_add]
      constructor
      · exact le_rfl
      · nlinarith [sq_nonneg x]
  | succ n ih =>
      let z := realOrbit x (n + 1)
      have hzlower : x ≤ z := by simpa only [z] using ih.1
      have hzupper : z ≤ -x := by
        dsimp [z]
        exact ih.2.trans hu_neg
      have hprod :=
        mul_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.mpr hzlower) (by linarith : z + x ≤ 0)
      change x ≤ z ^ 2 + x ∧ z ^ 2 + x ≤ x ^ 2 + x
      constructor
      · nlinarith [sq_nonneg z]
      · nlinarith

theorem orbit_norm_le_two_of_real_parameter {x : ℝ}
    (hlower : -2 ≤ x) (hupper : x ≤ 1 / 4) :
    ∀ n : ℕ, ‖orbit (x : ℂ) n‖ ≤ 2 := by
  intro n
  by_cases hx : x ≤ 0
  · cases n with
    | zero => simp
    | succ n =>
        have hinter :=
          realOrbit_mem_interval_of_nonpos hlower hx n
        have hu_neg : x ^ 2 + x ≤ -x := by
          have hprod :=
            mul_nonpos_of_nonpos_of_nonneg hx (by linarith : 0 ≤ x + 2)
          nlinarith
        have habs : |realOrbit x (n + 1)| ≤ -x := by
          rw [abs_le]
          constructor
          · simpa only [neg_neg] using hinter.1
          · exact hinter.2.trans hu_neg
        rw [orbit_ofReal, Complex.norm_real, Real.norm_eq_abs]
        linarith
  · have hx0 : 0 ≤ x := le_of_not_ge hx
    have hnorm : ‖(x : ℂ)‖ ≤ (1 / 4 : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]
      exact hupper
    have hhalf :=
      orbit_norm_le_half_of_norm_parameter_le_quarter hnorm n
    linarith

theorem ofReal_mem_mandelbrot {x : ℝ}
    (hlower : -2 ≤ x) (hupper : x ≤ 1 / 4) :
    (x : ℂ) ∈ Mandelbrot := by
  exact (mem_mandelbrot_iff (x : ℂ)).2
    (orbit_norm_le_two_of_real_parameter hlower hupper)

/-- The `n`th closed escape-time approximant. -/
def escapeSet (n : ℕ) : Set ℂ := {c | ‖orbit c n‖ ≤ 2}

theorem mandelbrot_eq_iInter_escapeSet :
    Mandelbrot = ⋂ n : ℕ, escapeSet n := by
  ext c
  simp [mem_mandelbrot_iff, escapeSet]

theorem continuous_orbit : ∀ n : ℕ, Continuous fun c : ℂ ↦ orbit c n
  | 0 => by
      simpa [orbit] using
        (continuous_const : Continuous fun _ : ℂ ↦ (0 : ℂ))
  | n + 1 => by
      simp only [orbit_succ]
      change Continuous
        ((fun c : ℂ ↦ orbit c n ^ 2) + fun c : ℂ ↦ c)
      exact ((continuous_orbit n).pow 2).add continuous_id

theorem isClosed_escapeSet (n : ℕ) : IsClosed (escapeSet n) := by
  exact isClosed_le (continuous_orbit n).norm continuous_const

theorem isClosed_mandelbrot : IsClosed Mandelbrot := by
  rw [mandelbrot_eq_iInter_escapeSet]
  exact isClosed_iInter isClosed_escapeSet

theorem mandelbrot_subset_closedBall :
    Mandelbrot ⊆ Metric.closedBall (0 : ℂ) 2 := by
  intro c hc
  have h := (mem_mandelbrot_iff c).mp hc 1
  simpa [Metric.mem_closedBall, dist_eq_norm] using h

theorem isCompact_mandelbrot : IsCompact Mandelbrot := by
  rw [Metric.isCompact_iff_isClosed_bounded]
  exact
    ⟨isClosed_mandelbrot,
      Metric.isBounded_closedBall.subset mandelbrot_subset_closedBall⟩

end Submission.Seed.MandelbrotConnected.Helpers
