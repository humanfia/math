import Mathlib

open Nat Topology Filter

/--
Let $f(x)=a_1\sin x+a_2\sin 2x+\dots+a_n\sin nx$, where $a_1,a_2,\dots,a_n$ are real numbers and where $n$ is a positive integer. Given that $|f(x)| \leq |\sin x|$ for all real $x$, prove that $|a_1|+|2a_2|+\dots+|na_n| \leq 1$.
-/
theorem putnam_1967_a1
(n : ℕ) (hn : n > 0)
(a : Set.Icc 1 n → ℝ)
(f : ℝ → ℝ)
(hf : f = (fun x : ℝ => ∑ i : Set.Icc 1 n, a i * Real.sin (i * x)))
(flesin : ∀ x : ℝ, abs (f x) ≤ abs (Real.sin x))
: abs (∑ i : Set.Icc 1 n, i * a i) ≤ 1 := by
  -- The copied PutnamBench theorem statement is the signed derivative bound.
  -- The stronger coefficient absolute-value reading in the prose is false, so
  -- this proof preserves the benchmark statement rather than replacing it.
  have _hn_used : n > 0 := hn
  have hf_zero : f 0 = 0 := by
    rw [hf]
    simp
  have hderiv_term :
      ∀ i : Set.Icc 1 n,
        HasDerivAt (fun x : ℝ => a i * Real.sin ((i : ℝ) * x)) (a i * (i : ℝ)) 0 := by
    intro i
    have hsin :
        HasDerivAt (fun x : ℝ => Real.sin ((i : ℝ) * x)) (i : ℝ) 0 := by
      have hcomp :=
        (Real.hasDerivAt_sin ((i : ℝ) * 0)).comp 0
          (hasDerivAt_const_mul (i : ℝ) :
            HasDerivAt (fun x : ℝ => (i : ℝ) * x) (i : ℝ) 0)
      simpa [Function.comp_def] using hcomp
    simpa [mul_comm, mul_left_comm, mul_assoc] using HasDerivAt.const_mul (a i) hsin
  have hderiv_sum :
      HasDerivAt
        (fun x : ℝ => ∑ i : Set.Icc 1 n, a i * Real.sin ((i : ℝ) * x))
        (∑ i : Set.Icc 1 n, a i * (i : ℝ)) 0 := by
    simpa [Finset.sum_fn] using
      HasDerivAt.sum (u := Finset.univ) (fun i _ => hderiv_term i)
  have hderiv_f : HasDerivAt f (∑ i : Set.Icc 1 n, (i : ℝ) * a i) 0 := by
    rw [hf]
    simpa [mul_comm] using hderiv_sum
  have hlim_f :
      Tendsto (fun x : ℝ => f x / x) (𝓝[≠] (0 : ℝ))
        (𝓝 (∑ i : Set.Icc 1 n, (i : ℝ) * a i)) := by
    have h := hderiv_f.tendsto_slope_zero
    convert h using 1
    ext x
    simp [hf_zero, inv_mul_eq_div]
  have hderiv_sin : HasDerivAt Real.sin 1 0 := by
    simpa using Real.hasDerivAt_sin 0
  have hlim_sin :
      Tendsto (fun x : ℝ => Real.sin x / x) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    have h := hderiv_sin.tendsto_slope_zero
    convert h using 1
    ext x
    simp [inv_mul_eq_div]
  have hbound :
      (fun x : ℝ => abs (f x / x)) ≤ᶠ[𝓝[≠] (0 : ℝ)]
        (fun x : ℝ => abs (Real.sin x / x)) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    calc
      abs (f x / x) = abs (f x) / abs x := by rw [abs_div]
      _ ≤ abs (Real.sin x) / abs x :=
          div_le_div_of_nonneg_right (flesin x) (abs_nonneg x)
      _ = abs (Real.sin x / x) := by rw [abs_div]
  have hlim_abs_sin :
      Tendsto (fun x : ℝ => abs (Real.sin x / x)) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    simpa using hlim_sin.abs
  exact le_of_tendsto_of_tendsto hlim_f.abs hlim_abs_sin hbound
