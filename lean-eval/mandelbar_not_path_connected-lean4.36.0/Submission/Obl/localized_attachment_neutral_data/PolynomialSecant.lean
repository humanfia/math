import Submission.Port.RealIrreducible
import Mathlib

/-!
# Continuous polynomial secants and their quadratic defect

For a polynomial `p`, the difference `p'(x) p'(y) - secant(x,y)^2` is divisible
by `(x-y)^2`. The quotient extends continuously to the diagonal, with value
`p'(y) p'''(y)/6 - (p''(y)/2)^2`.
-/

open Function Polynomial

namespace Submission.Obl.localized_attachment_neutral_data

noncomputable def polynomialTail (p : ℂ[X]) (n : ℕ) (y x : ℂ) : ℂ :=
  (divX^[n] (taylor y p)).eval (x - y)

lemma coeff_iterate_divX (p : ℂ[X]) (n k : ℕ) :
    (divX^[n] p).coeff k = p.coeff (k + n) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
      rw [iterate_succ_apply', coeff_divX, ih]
      congr 1
      omega

lemma polynomialTail_diagonal (p : ℂ[X]) (n : ℕ) (y : ℂ) :
    polynomialTail p n y y = (taylor y p).coeff n := by
  rw [polynomialTail, sub_self, ← Polynomial.coeff_zero_eq_eval_zero, coeff_iterate_divX, zero_add]

lemma polynomialTail_zero (p : ℂ[X]) (y x : ℂ) : polynomialTail p 0 y x = p.eval x := by
  simp [polynomialTail, taylor_eval]

lemma polynomialTail_step (p : ℂ[X]) (n : ℕ) (y x : ℂ) :
    polynomialTail p n y x = (taylor y p).coeff n + (x - y) * polynomialTail p (n + 1) y x := by
  have h := congrArg (Polynomial.eval (x - y)) (X_mul_divX_add (divX^[n] (taylor y p)))
  simp only [eval_add, eval_mul, eval_X, eval_C, coeff_iterate_divX, zero_add] at h
  simpa [polynomialTail, iterate_succ_apply', add_comm] using h.symm

lemma taylor_derivative_eq (p : ℂ[X]) (y : ℂ) :
    taylor y p.derivative = (taylor y p).derivative := by
  simp [taylor_apply, derivative_comp]

lemma taylor_derivative_coeff (p : ℂ[X]) (y : ℂ) (n : ℕ) :
    (taylor y p.derivative).coeff n = (n + 1 : ℂ) * (taylor y p).coeff (n + 1) := by
  rw [taylor_derivative_eq, coeff_derivative]
  push_cast
  ring

noncomputable def polynomialSecant (p : ℂ[X]) (x y : ℂ) : ℂ := polynomialTail p 1 y x

lemma polynomialSecant_mul_sub (p : ℂ[X]) (x y : ℂ) :
    (x - y) * polynomialSecant p x y = p.eval x - p.eval y := by
  have h := polynomialTail_step p 0 y x
  rw [polynomialTail_zero, taylor_coeff_zero] at h
  change p.eval x = p.eval y + (x - y) * polynomialSecant p x y at h
  linear_combination -h

lemma polynomialSecant_diagonal (p : ℂ[X]) (y : ℂ) :
    polynomialSecant p y y = p.derivative.eval y := by
  rw [polynomialSecant, polynomialTail_diagonal, taylor_coeff_one]

/-- The continuous quotient of the secant-square defect by `(x-y)^2`. -/
noncomputable def polynomialSecantDefect (p : ℂ[X]) (x y : ℂ) : ℂ :=
  let a := p.derivative.eval y
  let b := (taylor y p).coeff 2
  let d := (taylor y p).coeff 3
  let r := polynomialTail p 4 y x
  let s := polynomialTail p.derivative 3 y x
  a * d - b ^ 2 + (x - y) * (a * s - 2 * a * r - 2 * b * d) -
    (x - y) ^ 2 * (d ^ 2 + 2 * b * r) - 2 * d * r * (x - y) ^ 3 - r ^ 2 * (x - y) ^ 4

lemma polynomialSecantDefect_diagonal (p : ℂ[X]) (y : ℂ) :
    polynomialSecantDefect p y y = p.derivative.eval y * (taylor y p).coeff 3 -
      (taylor y p).coeff 2 ^ 2 := by
  simp [polynomialSecantDefect]

lemma polynomialSecantDefect_identity (p : ℂ[X]) (x y : ℂ) :
    p.derivative.eval x * p.derivative.eval y = polynomialSecant p x y ^ 2 +
      (x - y) ^ 2 * polynomialSecantDefect p x y := by
  have hs : polynomialSecant p x y = p.derivative.eval y + (x - y) *
      ((taylor y p).coeff 2 + (x - y) *
        ((taylor y p).coeff 3 + (x - y) * polynomialTail p 4 y x)) := by
    rw [polynomialSecant, polynomialTail_step p 1, taylor_coeff_one,
      polynomialTail_step p 2, polynomialTail_step p 3]
  have hd : p.derivative.eval x = p.derivative.eval y + (x - y) *
      (2 * (taylor y p).coeff 2 + (x - y) *
        (3 * (taylor y p).coeff 3 + (x - y) * polynomialTail p.derivative 3 y x)) := by
    rw [← polynomialTail_zero p.derivative y x, polynomialTail_step p.derivative 0,
      taylor_coeff_zero, polynomialTail_step p.derivative 1,
      polynomialTail_step p.derivative 2]
    norm_num only [taylor_derivative_coeff]
  rw [hs, hd]
  unfold polynomialSecantDefect
  ring

/-- Fixed degree bounds make evaluation continuous for a family with continuous coefficients. -/
lemma continuous_polynomial_family_eval {A : Type*} [TopologicalSpace A]
    (P : A → ℂ[X]) (N : ℕ) (hN : ∀ a, (P a).natDegree < N)
    (hP : ∀ k, Continuous (fun a => (P a).coeff k)) {w : A → ℂ} (hw : Continuous w) :
    Continuous (fun a => (P a).eval (w a)) := by
  have he : (fun a => (P a).eval (w a)) =
      fun a => ∑ k ∈ Finset.range N, (P a).coeff k * (w a) ^ k := by
    funext a
    exact (P a).eval_eq_sum_range' (hN a) (w a)
  rw [he]
  exact continuous_finsetSum _ (fun k _ => (hP k).mul (hw.pow k))

lemma continuous_polynomial_family_derivative_coeff {A : Type*} [TopologicalSpace A]
    (P : A → ℂ[X]) (hP : ∀ k, Continuous (fun a => (P a).coeff k)) (k : ℕ) :
    Continuous (fun a => (P a).derivative.coeff k) := by
  simp only [coeff_derivative]
  exact (hP (k + 1)).mul continuous_const

lemma continuous_polynomial_family_taylor_coeff {A : Type*} [TopologicalSpace A]
    (P : A → ℂ[X]) (N : ℕ) (hN : ∀ a, (P a).natDegree < N)
    (hP : ∀ k, Continuous (fun a => (P a).coeff k)) {w : A → ℂ} (hw : Continuous w) (k : ℕ) :
    Continuous (fun a => (taylor (w a) (P a)).coeff k) := by
  simp only [taylor_coeff]
  apply continuous_polynomial_family_eval (fun a => hasseDeriv k (P a)) N
    (fun a => (natDegree_hasseDeriv_le _ _).trans_lt ((Nat.sub_le _ _).trans_lt (hN a)))
    (fun n => ?_) hw
  simp only [hasseDeriv_coeff]
  exact continuous_const.mul (hP (n + k))

lemma natDegree_iterate_divX_le (p : ℂ[X]) (n : ℕ) :
    (divX^[n] p).natDegree ≤ p.natDegree := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply']; exact natDegree_divX_le.trans ih

lemma continuous_polynomialTail {A : Type*} [TopologicalSpace A]
    (P : A → ℂ[X]) (N : ℕ) (hN : ∀ a, (P a).natDegree < N)
    (hP : ∀ k, Continuous (fun a => (P a).coeff k)) {x y : A → ℂ}
    (hx : Continuous x) (hy : Continuous y) (n : ℕ) :
    Continuous (fun a => polynomialTail (P a) n (y a) (x a)) := by
  apply continuous_polynomial_family_eval (fun a => divX^[n] (taylor (y a) (P a))) N
    (fun a => (natDegree_iterate_divX_le _ _).trans_lt ?_) (fun k => ?_) (hx.sub hy)
  · simpa only [natDegree_taylor] using hN a
  · simp only [coeff_iterate_divX]
    exact continuous_polynomial_family_taylor_coeff P N hN hP hy (k + n)

lemma continuous_polynomialSecant {A : Type*} [TopologicalSpace A]
    (P : A → ℂ[X]) (N : ℕ) (hN : ∀ a, (P a).natDegree < N)
    (hP : ∀ k, Continuous (fun a => (P a).coeff k)) {x y : A → ℂ}
    (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun a => polynomialSecant (P a) (x a) (y a)) :=
  continuous_polynomialTail P N hN hP hx hy 1

lemma continuous_polynomialSecantDefect {A : Type*} [TopologicalSpace A]
    (P : A → ℂ[X]) (N : ℕ) (hN : ∀ a, (P a).natDegree < N)
    (hP : ∀ k, Continuous (fun a => (P a).coeff k)) {x y : A → ℂ}
    (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun a => polynomialSecantDefect (P a) (x a) (y a)) := by
  have hNd : ∀ a, (P a).derivative.natDegree < N :=
    fun a => (natDegree_derivative_le _).trans_lt ((Nat.sub_le _ _).trans_lt (hN a))
  have hPd := continuous_polynomial_family_derivative_coeff P hP
  have ha := continuous_polynomial_family_eval (fun a => (P a).derivative) N hNd hPd hy
  have hb := continuous_polynomial_family_taylor_coeff P N hN hP hy 2
  have hd := continuous_polynomial_family_taylor_coeff P N hN hP hy 3
  have hr := continuous_polynomialTail P N hN hP hx hy 4
  have hs := continuous_polynomialTail (fun a => (P a).derivative) N hNd hPd hx hy 3
  exact (((ha.mul hd).sub (hb.pow 2)).add
    ((hx.sub hy).mul (((ha.mul hs).sub ((continuous_const.mul ha).mul hr)).sub
      ((continuous_const.mul hb).mul hd)))).sub
      (((hx.sub hy).pow 2).mul ((hd.pow 2).add ((continuous_const.mul hb).mul hr))) |>.sub
      (((continuous_const.mul hd).mul hr).mul ((hx.sub hy).pow 3)) |>.sub
      ((hr.pow 2).mul ((hx.sub hy).pow 4))

end Submission.Obl.localized_attachment_neutral_data
