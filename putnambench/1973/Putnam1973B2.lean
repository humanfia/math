import Mathlib

open Nat Set MeasureTheory Topology Filter

private def RatComplex (w : ℂ) : Prop := ∃ a b : ℚ, w.re = a ∧ w.im = b

private lemma RatComplex.mul {w v : ℂ} (hw : RatComplex w) (hv : RatComplex v) :
    RatComplex (w * v) := by
  rcases hw with ⟨a, b, hwa, hwb⟩
  rcases hv with ⟨c, d, hvc, hvd⟩
  refine ⟨a * c - b * d, a * d + b * c, ?_, ?_⟩
  · simp [Complex.mul_re, hwa, hwb, hvc, hvd]
  · simp [Complex.mul_im, hwa, hwb, hvc, hvd]

private lemma RatComplex.one : RatComplex (1 : ℂ) :=
  ⟨1, 0, by simp, by simp⟩

private lemma RatComplex.inv_of_norm_one {w : ℂ} (hw : RatComplex w) (hwnorm : ‖w‖ = 1) :
    RatComplex w⁻¹ := by
  rcases hw with ⟨a, b, hwa, hwb⟩
  have hnormSq : Complex.normSq w = 1 := by
    rw [Complex.normSq_eq_norm_sq, hwnorm]
    norm_num
  have hden : (a : ℝ) * (a : ℝ) + (b : ℝ) * (b : ℝ) = 1 := by
    simpa [Complex.normSq_apply, hwa, hwb] using hnormSq
  refine ⟨a, -b, ?_, ?_⟩
  · rw [Complex.inv_re]
    simp [Complex.normSq_apply, hwa, hwb, hden]
  · rw [Complex.inv_im]
    simp [Complex.normSq_apply, hwa, hwb, hden]

private lemma RatComplex.pow_nat {w : ℂ} (hw : RatComplex w) :
    ∀ k : ℕ, RatComplex (w ^ k)
  | 0 => by simpa using RatComplex.one
  | k + 1 => by
      simpa [pow_succ] using RatComplex.mul (RatComplex.pow_nat hw k) hw

private lemma RatComplex.zpow_of_norm_one {z : ℂ} (hz : RatComplex z) (hznorm : ‖z‖ = 1) :
    ∀ n : ℤ, RatComplex (z ^ n) := by
  intro n
  cases n with
  | ofNat m =>
      simpa [zpow_natCast] using RatComplex.pow_nat hz m
  | negSucc m =>
      have hp : RatComplex (z ^ (m + 1)) := RatComplex.pow_nat hz (m + 1)
      have hpnorm : ‖z ^ (m + 1)‖ = 1 := by
        rw [norm_pow, hznorm]
        simp
      simpa [zpow_negSucc] using RatComplex.inv_of_norm_one hp hpnorm

private lemma complex_norm_sq_sub_one_of_norm_one (w : ℂ) (hw : ‖w‖ = 1) :
    ‖w ^ 2 - 1‖ = |2 * w.im| := by
  have hnormSq : Complex.normSq w = 1 := by
    rw [Complex.normSq_eq_norm_sq, hw]
    norm_num
  have hcoords : w.re * w.re + w.im * w.im = 1 := by
    simpa [Complex.normSq_apply] using hnormSq
  have hsquares : ‖w ^ 2 - 1‖ ^ 2 = (2 * w.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    rw [Complex.normSq_apply]
    simp [pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im]
    nlinarith
  have habs : |‖w ^ 2 - 1‖| = |2 * w.im| := by
    exact (sq_eq_sq_iff_abs_eq_abs _ _).mp hsquares
  simpa [abs_of_nonneg (norm_nonneg _)] using habs

/--
Let $z = x+iy$ be a complex number with $x$ and $y$ rational and with $\| z \| = 1$. Show thaat the number $\| z^{2n} - 1 \|$ is rational for every integer $n$.
-/
theorem putnam_1973_b2
(z : ℂ)
(hzrat : ∃ q1 q2 : ℚ, z.re = q1 ∧ z.im = q2)
(hznorm : ‖z‖ = 1)
: ∀ n : ℤ, ∃ q : ℚ, ‖z^(2*n) - 1‖ = q :=
by
  intro n
  have hz0 : z ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hznorm
    norm_num at hznorm
  have hpow : z ^ (2 * n) = (z ^ n) ^ 2 := by
    rw [show 2 * n = n + n by ring, zpow_add₀ hz0, pow_two]
  have hwnorm : ‖z ^ n‖ = 1 := by
    rw [norm_zpow, hznorm]
    simp
  have hwrat : RatComplex (z ^ n) := RatComplex.zpow_of_norm_one hzrat hznorm n
  rcases hwrat with ⟨_, b, _, hwb⟩
  refine ⟨|2 * b|, ?_⟩
  rw [hpow]
  rw [complex_norm_sq_sub_one_of_norm_one (z ^ n) hwnorm, hwb]
  simp
