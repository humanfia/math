import Mathlib

open Filter Topology Metric
open scoped BigOperators Matrix

noncomputable abbrev putnam_1999_b5_solution : ℕ → ℝ := fun n => 1 - (n : ℝ) ^ 2 / 4
-- fun n => 1 - n^2/4

private lemma putnam_1999_b5_zeta_primitive
    (n : ℕ) (hn : 3 ≤ n) (theta : ℝ)
    (htheta : theta = 2 * Real.pi / n) :
    IsPrimitiveRoot (Complex.exp ((theta : ℂ) * Complex.I)) n := by
  have hn0 : n ≠ 0 := by omega
  rw [htheta]
  convert Complex.isPrimitiveRoot_exp n hn0 using 2
  norm_num
  field_simp [show (n : ℂ) ≠ 0 by exact_mod_cast hn0]

private lemma putnam_1999_b5_zeta_sq_sum {n : ℕ} {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (hn : 3 ≤ n) :
    (∑ i : Fin n, (ζ ^ (i.1 + 1)) ^ 2) = 0 := by
  have hpow : (ζ ^ 2) ^ n = 1 := by
    rw [← pow_mul, mul_comm 2 n, pow_mul]
    simp [hζ.pow_eq_one]
  have hne : ζ ^ 2 ≠ 1 := by
    intro h
    have hdvd : n ∣ 2 := (hζ.pow_eq_one_iff_dvd 2).mp h
    have hnle : n ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hsum : (∑ i ∈ Finset.range n, (ζ ^ 2) ^ i) = 0 := by
    have hgeom := geom_sum_eq (K := ℂ) hne n
    rw [hgeom, hpow, sub_self, zero_div]
  calc
    (∑ i : Fin n, (ζ ^ (i.1 + 1)) ^ 2) =
        ∑ i ∈ Finset.range n, (ζ ^ (i + 1)) ^ 2 := by
      exact Fin.sum_univ_eq_sum_range (fun i => (ζ ^ (i + 1)) ^ 2) n
    _ = (∑ i ∈ Finset.range n, (ζ ^ 2) ^ i) * (ζ ^ 2) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      calc
        (ζ ^ (i + 1)) ^ 2 = ζ ^ ((i + 1) * 2) := by rw [← pow_mul]
        _ = ζ ^ (2 * i + 2) := by congr 1; omega
        _ = ζ ^ (2 * i) * ζ ^ 2 := by rw [pow_add]
        _ = (ζ ^ 2) ^ i * ζ ^ 2 := by rw [pow_mul]
    _ = 0 := by simp [hsum]

private lemma putnam_1999_b5_zeta_sq_re (theta : ℝ) {n : ℕ} (i : Fin n) :
    (((Complex.exp ((theta : ℂ) * Complex.I)) ^ (i.1 + 1)) ^ 2).re =
      Real.cos (2 * ((i.1 + 1 : ℝ) * theta)) := by
  rw [← Complex.exp_nat_mul]
  have harg : (↑(i.1 + 1) : ℂ) * ((theta : ℂ) * Complex.I) =
      (((i.1 + 1 : ℝ) * theta : ℝ) : ℂ) * Complex.I := by
    norm_num
    ring
  rw [harg, ← Complex.exp_nat_mul]
  have harg2 : (↑(2 : ℕ) : ℂ) *
        ((((i.1 + 1 : ℝ) * theta : ℝ) : ℂ) * Complex.I) =
      ((2 * ((i.1 + 1 : ℝ) * theta) : ℝ) : ℂ) * Complex.I := by
    norm_num
    ring
  rw [harg2, Complex.exp_ofReal_mul_I_re]

private lemma putnam_1999_b5_zeta_sq_im (theta : ℝ) {n : ℕ} (i : Fin n) :
    (((Complex.exp ((theta : ℂ) * Complex.I)) ^ (i.1 + 1)) ^ 2).im =
      Real.sin (2 * ((i.1 + 1 : ℝ) * theta)) := by
  rw [← Complex.exp_nat_mul]
  have harg : (↑(i.1 + 1) : ℂ) * ((theta : ℂ) * Complex.I) =
      (((i.1 + 1 : ℝ) * theta : ℝ) : ℂ) * Complex.I := by
    norm_num
    ring
  rw [harg, ← Complex.exp_nat_mul]
  have harg2 : (↑(2 : ℕ) : ℂ) *
        ((((i.1 + 1 : ℝ) * theta : ℝ) : ℂ) * Complex.I) =
      ((2 * ((i.1 + 1 : ℝ) * theta) : ℝ) : ℂ) * Complex.I := by
    norm_num
    ring
  rw [harg2, Complex.exp_ofReal_mul_I_im]

private lemma putnam_1999_b5_cos_two_sum
    (n : ℕ) (hn : 3 ≤ n) (theta : ℝ)
    (htheta : theta = 2 * Real.pi / n) :
    (∑ i : Fin n, Real.cos (2 * ((i.1 + 1 : ℝ) * theta))) = 0 := by
  have hζ := putnam_1999_b5_zeta_primitive n hn theta htheta
  have hsum := putnam_1999_b5_zeta_sq_sum hζ hn
  simpa [putnam_1999_b5_zeta_sq_re] using congrArg Complex.re hsum

private lemma putnam_1999_b5_sin_two_sum
    (n : ℕ) (hn : 3 ≤ n) (theta : ℝ)
    (htheta : theta = 2 * Real.pi / n) :
    (∑ i : Fin n, Real.sin (2 * ((i.1 + 1 : ℝ) * theta))) = 0 := by
  have hζ := putnam_1999_b5_zeta_primitive n hn theta htheta
  have hsum := putnam_1999_b5_zeta_sq_sum hζ hn
  simpa [putnam_1999_b5_zeta_sq_im] using congrArg Complex.im hsum

private lemma putnam_1999_b5_cos_sq_sum
    (n : ℕ) (hn : 3 ≤ n) (theta : ℝ)
    (htheta : theta = 2 * Real.pi / n) :
    (∑ i : Fin n, Real.cos ((i.1 + 1 : ℝ) * theta) ^ 2) = (n : ℝ) / 2 := by
  have hcos2 := putnam_1999_b5_cos_two_sum n hn theta htheta
  calc
    (∑ i : Fin n, Real.cos ((i.1 + 1 : ℝ) * theta) ^ 2)
        = ∑ i : Fin n, (1 / 2 + Real.cos (2 * ((i.1 + 1 : ℝ) * theta)) / 2) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Real.cos_sq]
    _ = (n : ℝ) / 2 := by
      rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, hcos2]
      simp

private lemma putnam_1999_b5_sin_sq_sum
    (n : ℕ) (hn : 3 ≤ n) (theta : ℝ)
    (htheta : theta = 2 * Real.pi / n) :
    (∑ i : Fin n, Real.sin ((i.1 + 1 : ℝ) * theta) ^ 2) = (n : ℝ) / 2 := by
  have hcos2 := putnam_1999_b5_cos_two_sum n hn theta htheta
  calc
    (∑ i : Fin n, Real.sin ((i.1 + 1 : ℝ) * theta) ^ 2)
        = ∑ i : Fin n, (1 / 2 - Real.cos (2 * ((i.1 + 1 : ℝ) * theta)) / 2) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Real.sin_sq_eq_half_sub]
    _ = (n : ℝ) / 2 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, hcos2]
      simp

private lemma putnam_1999_b5_cossin_sum
    (n : ℕ) (hn : 3 ≤ n) (theta : ℝ)
    (htheta : theta = 2 * Real.pi / n) :
    (∑ i : Fin n, Real.cos ((i.1 + 1 : ℝ) * theta) *
      Real.sin ((i.1 + 1 : ℝ) * theta)) = 0 := by
  have hsin2 := putnam_1999_b5_sin_two_sum n hn theta htheta
  calc
    (∑ i : Fin n, Real.cos ((i.1 + 1 : ℝ) * theta) *
      Real.sin ((i.1 + 1 : ℝ) * theta))
        = ∑ i : Fin n, Real.sin (2 * ((i.1 + 1 : ℝ) * theta)) / 2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Real.sin_two_mul]
      ring
    _ = 0 := by
      rw [← Finset.sum_div, hsin2]
      simp

/--
For an integer $n\geq 3$, let $\theta=2\pi/n$.  Evaluate the determinant of the $n\times n$ matrix $I+A$, where $I$ is the $n\times n$ identity matrix and $A=(a_{jk})$ has entries $a_{jk}=\cos(j\theta+k\theta)$ for all $j,k$.
-/
theorem putnam_1999_b5
  (n : ℕ)
  (hn : n ≥ 3)
  (theta : ℝ)
  (htheta : theta = 2 * Real.pi / n)
  (A : Matrix (Fin n) (Fin n) ℝ)
  (hA : A = fun j k => Real.cos ((j.1 + 1) * theta + (k.1 + 1) * theta)) :
  (1 + A).det = putnam_1999_b5_solution n :=
by
  let c : Fin n → ℝ := fun i => Real.cos ((i.1 + 1 : ℝ) * theta)
  let s : Fin n → ℝ := fun i => Real.sin ((i.1 + 1 : ℝ) * theta)
  let U : Matrix (Fin n) (Fin 2) ℝ := fun i a => ![c i, -s i] a
  let V : Matrix (Fin 2) (Fin n) ℝ := fun a j => ![c j, s j] a
  have hn' : 3 ≤ n := hn
  have hcos_sq := putnam_1999_b5_cos_sq_sum n hn' theta htheta
  have hsin_sq := putnam_1999_b5_sin_sq_sum n hn' theta htheta
  have hcossin := putnam_1999_b5_cossin_sum n hn' theta htheta
  have hAuv : A = U * V := by
    ext i j
    rw [hA, Matrix.mul_apply, Fin.sum_univ_two]
    simp [U, V, c, s, Real.cos_add]
    ring
  have hVU : V * U = !![(n : ℝ) / 2, 0; 0, -((n : ℝ) / 2)] := by
    have hsincos :
        (∑ i : Fin n, Real.sin ((i.1 + 1 : ℝ) * theta) *
          Real.cos ((i.1 + 1 : ℝ) * theta)) = 0 := by
      simpa [mul_comm] using hcossin
    ext a b
    rw [Matrix.mul_apply]
    fin_cases a <;> fin_cases b
    · simpa [Matrix.mul_apply, U, V, c, s, pow_two] using! hcos_sq
    · simp [Matrix.mul_apply, U, V, c, s, hcossin, Finset.sum_neg_distrib]
    · simp [Matrix.mul_apply, U, V, c, s, hsincos]
    · simpa [Matrix.mul_apply, U, V, c, s, hsin_sq, Finset.sum_neg_distrib, pow_two] using! hsin_sq
  calc
    (1 + A).det = (1 + U * V).det := by rw [hAuv]
    _ = (1 + V * U).det := Matrix.det_one_add_mul_comm U V
    _ = (1 + (!![(n : ℝ) / 2, 0; 0, -((n : ℝ) / 2)] : Matrix (Fin 2) (Fin 2) ℝ)).det := by
      rw [hVU]
    _ = putnam_1999_b5_solution n := by
      rw [Matrix.det_fin_two]
      simp [putnam_1999_b5_solution]
      ring
