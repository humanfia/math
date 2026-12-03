import Mathlib

open Polynomial Real Complex Matrix Filter Topology Multiset
open scoped Topology

noncomputable section

private def putnam_1975_b5_complexFunction : ℂ → ℂ :=
  fun z => Complex.exp (Complex.exp z)

private def putnam_1975_b5_realFunction : ℝ → ℝ :=
  fun x => Real.exp (Real.exp x)

private lemma putnam_1975_b5_complexFunction_re_ofReal (x : ℝ) :
    (putnam_1975_b5_complexFunction (x : ℂ)).re = putnam_1975_b5_realFunction x := by
  unfold putnam_1975_b5_complexFunction putnam_1975_b5_realFunction
  have h1 : Complex.exp (x : ℂ) = (Real.exp x : ℂ) := (Complex.ofReal_exp x).symm
  rw [h1]
  exact Complex.exp_ofReal_re (Real.exp x)

private lemma putnam_1975_b5_complex_contDiff :
    ContDiff ℂ ⊤ putnam_1975_b5_complexFunction := by
  unfold putnam_1975_b5_complexFunction
  fun_prop

private lemma putnam_1975_b5_real_contDiff :
    ContDiff ℝ ⊤ putnam_1975_b5_realFunction := by
  unfold putnam_1975_b5_realFunction
  fun_prop

private lemma putnam_1975_b5_real_iteratedDeriv_eq_re (n : ℕ) : ∀ x : ℝ,
    iteratedDeriv n putnam_1975_b5_realFunction x =
      (iteratedDeriv n putnam_1975_b5_complexFunction (x : ℂ)).re := by
  induction n with
  | zero =>
      intro x
      simp only [iteratedDeriv_zero]
      exact (putnam_1975_b5_complexFunction_re_ofReal x).symm
  | succ n ih =>
      intro x
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      have hfun : iteratedDeriv n putnam_1975_b5_realFunction =
          fun y : ℝ => (iteratedDeriv n putnam_1975_b5_complexFunction (y : ℂ)).re := by
        funext y
        exact ih y
      rw [hfun]
      have hd : HasDerivAt (iteratedDeriv n putnam_1975_b5_complexFunction)
          (deriv (iteratedDeriv n putnam_1975_b5_complexFunction) (x : ℂ)) (x : ℂ) :=
        ((ContDiff.differentiable_iteratedDeriv n putnam_1975_b5_complex_contDiff (by simp))
          (x : ℂ)).hasDerivAt
      simpa using hd.real_of_complex.deriv

private lemma putnam_1975_b5_taylor_hasSum :
    HasSum (fun n : ℕ => iteratedDeriv n putnam_1975_b5_realFunction 0 / Nat.factorial n)
      (Real.exp (Real.exp 1)) := by
  have hdiff : Differentiable ℂ putnam_1975_b5_complexFunction :=
    putnam_1975_b5_complex_contDiff.differentiable (by simp)
  have hc := Complex.hasSum_taylorSeries_of_entire (f := putnam_1975_b5_complexFunction)
    hdiff (0 : ℂ) (1 : ℂ)
  have hre := Complex.hasSum_re hc
  convert hre using 1
  · ext n
    simp only [sub_zero, one_pow, smul_eq_mul, one_mul]
    rw [putnam_1975_b5_real_iteratedDeriv_eq_re n 0]
    rw [div_eq_mul_inv]
    have hfac : ((Nat.factorial n : ℂ)⁻¹).re = ((Nat.factorial n : ℝ)⁻¹) := by simp
    have him : ((Nat.factorial n : ℂ)⁻¹).im = 0 := by simp
    rw [Complex.mul_re, hfac, him]
    norm_num
    ring
  · change Real.exp (Real.exp 1) = (Complex.exp (Complex.exp (1 : ℂ))).re
    exact (putnam_1975_b5_complexFunction_re_ofReal 1).symm

private lemma putnam_1975_b5_rec_on_pos
(f : ℕ → ℝ → ℝ)
(h0 : ∀ x : ℝ, f 0 x = (Real.exp 1)^x)
(hf : ∀ n : ℕ, ∀ x : ℝ, f (n + 1) x = x * (deriv (f n) x)) :
  ∀ n : ℕ, ∀ x : ℝ, 0 < x →
    f n x = iteratedDeriv n putnam_1975_b5_realFunction (Real.log x) := by
  intro n
  induction n with
  | zero =>
      intro x hx
      rw [h0 x, Real.exp_one_rpow]
      simp [putnam_1975_b5_realFunction, Real.exp_log hx]
  | succ n ih =>
      intro x hx
      have hlocal : f n =ᶠ[𝓝 x]
          fun y : ℝ => iteratedDeriv n putnam_1975_b5_realFunction (Real.log y) :=
        (lt_mem_nhds hx).mono fun y hy => ih y hy
      have hderiv_eq : deriv (f n) x =
          deriv (fun y : ℝ => iteratedDeriv n putnam_1975_b5_realFunction (Real.log y)) x :=
        hlocal.deriv_eq
      have hdg : HasDerivAt (iteratedDeriv n putnam_1975_b5_realFunction)
          (iteratedDeriv (n + 1) putnam_1975_b5_realFunction (Real.log x)) (Real.log x) := by
        rw [iteratedDeriv_succ]
        exact ((ContDiff.differentiable_iteratedDeriv n putnam_1975_b5_real_contDiff (by simp))
          (Real.log x)).hasDerivAt
      have hcomp : HasDerivAt
          (fun y : ℝ => iteratedDeriv n putnam_1975_b5_realFunction (Real.log y))
          (iteratedDeriv (n + 1) putnam_1975_b5_realFunction (Real.log x) * x⁻¹) x :=
        hdg.comp x (Real.hasDerivAt_log hx.ne')
      rw [hf n x, hderiv_eq, hcomp.deriv]
      field_simp [hx.ne']

/--
Let $f_0(x) = e^x$ and $f_{n+1}(x) = xf'_n(x)$ for all $n \ge 0$. Prove that $$\sum_{n=0}^{\infty} \frac{f_n(1)}{n!} = e^e.$$
-/
theorem putnam_1975_b5
(e : ℝ)
(he : e = Real.exp 1)
(f : ℕ → ℝ → ℝ)
(h0 : ∀ x : ℝ, f 0 x = e^x)
(hf : ∀ n : ℕ, ∀ x : ℝ, f (n + 1) x = x * (deriv (f n) x))
: ∑' n : ℕ, (f n 1)/(Nat.factorial n) = e^e :=
by
  subst e
  have hrec := putnam_1975_b5_rec_on_pos f h0 hf
  have hs : HasSum (fun n : ℕ => f n 1 / Nat.factorial n) (Real.exp (Real.exp 1)) := by
    exact HasSum.congr_fun putnam_1975_b5_taylor_hasSum fun n => by
      rw [hrec n 1 zero_lt_one, Real.log_one]
  rw [hs.tsum_eq]
  exact (Real.exp_one_rpow (Real.exp 1)).symm

end
