import Mathlib

open Metric Set EuclideanGeometry

private lemma putnam_1970_a1_complex_re_pow_odd_eq_zero {z : ℂ} (hz : z.re = 0) (k : ℕ) :
    (z ^ (2 * k + 1)).re = 0 := by
  induction k with
  | zero => simpa using hz
  | succ k ih =>
      have hz2im : (z ^ 2).im = 0 := by
        simp [pow_two, Complex.mul_im, hz]
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]
      simp [Complex.mul_re, ih, hz2im]

/--
Prove that, for all $a > 0$ and $b > 0$, the power series of $e^{ax} \cos (bx)$ with respect to $x$ has either zero or infinitely many zero coefficients.
-/
theorem putnam_1970_a1
(a b : ℝ)
(ha : a > 0)
(hb : b > 0)
(f : ℝ → ℝ)
(f_def : f = fun x : ℝ => Real.exp (a*x) * Real.cos (b*x))
(p : ℕ → ℝ)
(hp : ∃ c : ℝ, c > 0 ∧ ∀ x ∈ ball 0 c, ∑' n : ℕ, (p n)*x^n = f x)
(S : Set ℕ)
(S_def : S = {n : ℕ | p n = 0})
: S = ∅ ∨ ¬Finite S :=
by
  classical
  let u : ℂ := (a : ℂ) + b * Complex.I
  let q : ℕ → ℝ := fun n : ℕ => ((u ^ n / (n.factorial : ℂ)).re)
  have hp_series : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ p) 0 := by
    rw [hasFPowerSeriesAt_iff]
    rcases hp with ⟨c, hcpos, hpball⟩
    let r : ℝ := min c (Real.pi / (2 * b))
    have hrpos : 0 < r := by
      dsimp [r]
      exact lt_min hcpos (by positivity)
    rw [Metric.eventually_nhds_iff]
    refine ⟨r, hrpos, ?_⟩
    intro x hx
    have hxc : x ∈ ball (0 : ℝ) c := by
      rw [mem_ball]
      exact lt_of_lt_of_le hx (min_le_left _ _)
    have hxsmall : |x| < Real.pi / (2 * b) := by
      have hx' : dist x 0 < Real.pi / (2 * b) := lt_of_lt_of_le hx (min_le_right _ _)
      simpa [Real.dist_eq] using hx'
    have hbx_abs : |b * x| < Real.pi / 2 := by
      have hmul := mul_lt_mul_of_pos_left hxsmall hb
      have hcalc : b * (Real.pi / (2 * b)) = Real.pi / 2 := by field_simp [hb.ne']
      simpa [abs_mul, abs_of_pos hb, hcalc] using hmul
    have hcospos : 0 < Real.cos (b * x) := by
      exact Real.cos_pos_of_mem_Ioo (abs_lt.mp hbx_abs)
    have hfx_ne : f x ≠ 0 := by
      rw [f_def]
      exact mul_ne_zero (Real.exp_pos _).ne' hcospos.ne'
    have htsum : ∑' n : ℕ, p n * x ^ n = f x := hpball x hxc
    have hsumm : Summable (fun n : ℕ => p n * x ^ n) := by
      by_cases hxzero : x = 0
      · subst x
        refine summable_of_ne_finset_zero (s := {0}) ?_
        intro n hn
        simp at hn
        simp [hn]
      · by_contra hnot
        have hzero : (∑' n : ℕ, p n * x ^ n) = 0 := tsum_eq_zero_of_not_summable hnot
        exact hfx_ne (by simpa [hzero] using htsum.symm)
    have hsum_px : HasSum (fun n : ℕ => p n * x ^ n) (f (0 + x)) := by
      have := (Summable.hasSum_iff hsumm).2 htsum
      simpa using this
    convert hsum_px using 1
    · ext n
      simp [FormalMultilinearSeries.coeff_ofScalars, mul_comm]
  have hq_series : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ q) 0 := by
    rw [hasFPowerSeriesAt_iff]
    refine Filter.Eventually.of_forall fun x => ?_
    have hcx : HasSum (fun n : ℕ => (u * (x : ℂ)) ^ n / (n.factorial : ℂ))
        (Complex.exp (u * (x : ℂ))) := by
      simpa [Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp (u * (x : ℂ))
    have hre := hcx.map Complex.reCLM Complex.reCLM.continuous
    convert hre using 1
    · ext n
      simp [FormalMultilinearSeries.coeff_ofScalars, q, u, mul_pow, ← Complex.ofReal_pow]
      ring
    · rw [f_def]
      simp [u, Complex.exp_re]
  have hseries_eq :
      FormalMultilinearSeries.ofScalars ℝ p = FormalMultilinearSeries.ofScalars ℝ q :=
    hp_series.eq_formalMultilinearSeries hq_series
  have hpq : ∀ n : ℕ, p n = q n := by
    intro n
    have := congrArg (fun P : FormalMultilinearSeries ℝ ℝ ℝ => P.coeff n) hseries_eq
    simpa [FormalMultilinearSeries.coeff_ofScalars] using this
  by_cases hSempty : S = ∅
  · exact Or.inl hSempty
  · right
    rcases Set.nonempty_iff_ne_empty.mpr hSempty with ⟨n, hnS⟩
    have hpn : p n = 0 := by simpa [S_def] using hnS
    have hqzero : q n = 0 := by simpa [hpq n] using hpn
    have hn_ne : n ≠ 0 := by
      intro hn0
      subst n
      norm_num [q] at hqzero
    have hnre : (u ^ n).re = 0 := by
      have hfac : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      simpa [q, Complex.div_re, hfac] using hqzero
    have hmem : ∀ k : ℕ, ((2 * k + 1) * n) ∈ S := by
      intro k
      have hmre : (u ^ ((2 * k + 1) * n)).re = 0 := by
        rw [mul_comm, pow_mul]
        exact putnam_1970_a1_complex_re_pow_odd_eq_zero hnre k
      have hqm : q ((2 * k + 1) * n) = 0 := by
        simp [q, Complex.div_re, hmre]
      rw [S_def]
      simpa [hpq ((2 * k + 1) * n)] using hqm
    have hinj : Function.Injective (fun k : ℕ => (2 * k + 1) * n) := by
      intro k l hkl
      have hcancel : 2 * k + 1 = 2 * l + 1 :=
        Nat.mul_right_cancel (Nat.pos_of_ne_zero hn_ne) hkl
      omega
    exact Set.infinite_of_injective_forall_mem hinj hmem
