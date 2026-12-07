import Mathlib

open MeasureTheory Set

private lemma putnam_1970_b2_eval_eq (H : Polynomial ℝ) (hH : H.degree ≤ 3) (x : ℝ) :
    H.eval x = H.coeff 0 + H.coeff 1 * x + H.coeff 2 * x ^ 2 + H.coeff 3 * x ^ 3 := by
  have hnat : H.natDegree < 4 := by
    have hle : H.natDegree ≤ 3 := Polynomial.natDegree_le_of_degree_le hH
    omega
  have hpoly := H.as_sum_range_C_mul_X_pow' hnat
  have heval := congrArg (fun P : Polynomial ℝ => P.eval x) hpoly
  simpa [Finset.sum_range_succ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow, pow_succ, pow_zero, pow_one, one_mul, mul_one,
    zero_add, add_zero] using heval

private lemma putnam_1970_b2_average_cubic (T a b c d : ℝ) (hT : T > 0) :
    ((a + b * (-T / Real.sqrt 3) + c * (-T / Real.sqrt 3) ^ 2 + d * (-T / Real.sqrt 3) ^ 3) +
      (a + b * (T / Real.sqrt 3) + c * (T / Real.sqrt 3) ^ 2 + d * (T / Real.sqrt 3) ^ 3)) / 2 =
      ⨍ t in Set.Icc (-T) T, a + b * t + c * t ^ 2 + d * t ^ 3 := by
  have hquad :
      ((a + b * (-T / Real.sqrt 3) + c * (-T / Real.sqrt 3) ^ 2 +
            d * (-T / Real.sqrt 3) ^ 3) +
        (a + b * (T / Real.sqrt 3) + c * (T / Real.sqrt 3) ^ 2 +
            d * (T / Real.sqrt 3) ^ 3)) / 2 =
        a + c * T ^ 2 / 3 := by
    ring_nf
    have hsqrt_ne : Real.sqrt 3 ≠ 0 := by positivity
    have hsqrt_sq : (Real.sqrt 3) ^ 2 = 3 := by
      rw [Real.sq_sqrt]
      norm_num
    field_simp [hsqrt_ne]
    rw [hsqrt_sq]
    ring
  rw [hquad]
  have hInt :
      (∫ t in (-T)..T, a + b * t + c * t ^ 2 + d * t ^ 3) =
        2 * T * a + (2 / 3) * c * T ^ 3 := by
    have h0 : IntervalIntegrable (fun t : ℝ => a) volume (-T) T := by
      exact (by continuity : Continuous (fun t : ℝ => a)).intervalIntegrable _ _
    have h1 : IntervalIntegrable (fun t : ℝ => b * t) volume (-T) T := by
      exact (by continuity : Continuous (fun t : ℝ => b * t)).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun t : ℝ => c * t ^ 2) volume (-T) T := by
      exact (by continuity : Continuous (fun t : ℝ => c * t ^ 2)).intervalIntegrable _ _
    have h3 : IntervalIntegrable (fun t : ℝ => d * t ^ 3) volume (-T) T := by
      exact (by continuity : Continuous (fun t : ℝ => d * t ^ 3)).intervalIntegrable _ _
    calc
      (∫ t in (-T)..T, a + b * t + c * t ^ 2 + d * t ^ 3)
          = (∫ t in (-T)..T, a) + (∫ t in (-T)..T, b * t) +
              (∫ t in (-T)..T, c * t ^ 2) + (∫ t in (-T)..T, d * t ^ 3) := by
            rw [show (fun t : ℝ => a + b * t + c * t ^ 2 + d * t ^ 3) =
                (fun t : ℝ => (a + b * t) + (c * t ^ 2 + d * t ^ 3)) by
              funext t
              ring]
            rw [intervalIntegral.integral_add (h0.add h1) (h2.add h3)]
            rw [intervalIntegral.integral_add h0 h1, intervalIntegral.integral_add h2 h3]
            ring
      _ = 2 * T * a + (2 / 3) * c * T ^ 3 := by
            rw [intervalIntegral.integral_const]
            rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
              intervalIntegral.integral_const_mul]
            rw [integral_id, integral_pow, integral_pow]
            simp [smul_eq_mul]
            ring
  rw [setAverage_eq]
  have hvol : volume.real (Set.Icc (-T) T) = 2 * T := by
    rw [measureReal_def, Real.volume_Icc]
    have hnonneg : 0 ≤ T - (-T) := by linarith
    rw [ENNReal.toReal_ofReal hnonneg]
    ring
  rw [hvol]
  rw [integral_Icc_eq_integral_Ioc]
  have hle : -T ≤ T := by linarith
  rw [← intervalIntegral.integral_of_le
    (f := fun t : ℝ => a + b * t + c * t ^ 2 + d * t ^ 3) hle]
  rw [hInt]
  simp [smul_eq_mul]
  field_simp [hT.ne']

/--
Let $H$ be a polynomial of degree at most $3$ and $T$ be a positive real number. Show that the average value of $H(t)$ over the interval $[-T, T]$ equals the average of $H\left(-\frac{T}{\sqrt{3}}\right)$ and $H\left(\frac{T}{\sqrt{3}}\right)$.
-/
theorem putnam_1970_b2
(T : ℝ)
(H : Polynomial ℝ)
(hT : T > 0)
(hH : H.degree ≤ 3)
: (H.eval (-T / Real.sqrt 3) + H.eval (T / Real.sqrt 3))/2 = ⨍ t in Set.Icc (-T) T, H.eval t :=
by
  let a := H.coeff 0
  let b := H.coeff 1
  let c := H.coeff 2
  let d := H.coeff 3
  rw [putnam_1970_b2_eval_eq H hH (-T / Real.sqrt 3),
    putnam_1970_b2_eval_eq H hH (T / Real.sqrt 3)]
  have havg :
      (⨍ t in Set.Icc (-T) T, H.eval t) =
        ⨍ t in Set.Icc (-T) T, a + b * t + c * t ^ 2 + d * t ^ 3 := by
    apply setAverage_congr_fun measurableSet_Icc
    filter_upwards with t ht
    dsimp [a, b, c, d]
    exact putnam_1970_b2_eval_eq H hH t
  rw [havg]
  exact putnam_1970_b2_average_cubic T a b c d hT
