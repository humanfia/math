import Mathlib

open EuclideanGeometry Topology Filter Complex

private lemma putnam_1965_a6_conjugate_recip {m : ℝ} (hm : 1 < m) :
    m⁻¹ + (m / (m - 1))⁻¹ = 1 := by
  have hm_ne : m ≠ 0 := by linarith
  have hden : m - 1 ≠ 0 := by linarith
  field_simp [hm_ne, hden]
  ring

private lemma putnam_1965_a6_conjugate_mul {m : ℝ} (hm : 1 < m) :
    (m - 1) * (m / (m - 1)) = m := by
  have hden : m - 1 ≠ 0 := by linarith
  field_simp [hden]

private lemma putnam_1965_a6_n_eq {m n : ℝ} (hm : 1 < m)
    (hrecip : m⁻¹ + n⁻¹ = 1) :
    n = m / (m - 1) := by
  have hm_ne : m ≠ 0 := by linarith
  have hden : m - 1 ≠ 0 := by linarith
  have hn_ne : n ≠ 0 := by
    intro hn
    rw [hn, inv_zero, add_zero] at hrecip
    have hinv_lt : m⁻¹ < 1 := inv_lt_one_of_one_lt₀ hm
    linarith
  field_simp [hm_ne, hn_ne, hden] at hrecip ⊢
  linarith

private lemma putnam_1965_a6_n_sub_mul_sub {m n : ℝ} (hm : 1 < m)
    (hrecip : m⁻¹ + n⁻¹ = 1) :
    (n - 1) * (m - 1) = 1 := by
  rw [putnam_1965_a6_n_eq hm hrecip]
  have hden : m - 1 ≠ 0 := by linarith
  field_simp [hden]
  ring

private lemma putnam_1965_a6_n_sub_mul_m {m n : ℝ} (hm : 1 < m)
    (hrecip : m⁻¹ + n⁻¹ = 1) :
    (n - 1) * m = n := by
  rw [putnam_1965_a6_n_eq hm hrecip]
  have hden : m - 1 ≠ 0 := by linarith
  field_simp [hden]
  ring

private lemma putnam_1965_a6_mul_rpow_sub {a n : ℝ} (ha : 0 < a) :
    a * a ^ (n - 1) = a ^ n := by
  calc
    a * a ^ (n - 1) = a ^ (1 : ℝ) * a ^ (n - 1) := by
      rw [Real.rpow_one]
    _ = a ^ ((1 : ℝ) + (n - 1)) := by
      rw [← Real.rpow_add ha 1 (n - 1)]
    _ = a ^ n := by ring_nf

private lemma putnam_1965_a6_rpow_mul_eq {a b c d : ℝ} (ha : 0 < a)
    (hbc : b * c = d) :
    (a ^ b) ^ c = a ^ d := by
  calc
    (a ^ b) ^ c = a ^ (b * c) := by
      exact (Real.rpow_mul ha.le b c).symm
    _ = a ^ d := by rw [hbc]

private lemma putnam_1965_a6_rpow_mul_eq_self {a b c : ℝ} (ha : 0 < a)
    (hbc : b * c = 1) :
    (a ^ b) ^ c = a := by
  calc
    (a ^ b) ^ c = a ^ (1 : ℝ) := putnam_1965_a6_rpow_mul_eq ha hbc
    _ = a := by rw [Real.rpow_one]

/--
Prove that the line $ux + vy = 1$ (where $u \ge 0$ and $v \ge 0$) will lie tangent to the curve $x^m + y^m = 1$ (where $m > 1$) if and only if $u^n + v^n = 1$ for some $n$ such that $m^{-1} + n^{-1} = 1$.
-/
theorem putnam_1965_a6
    (u v m : ℝ)
    (hu : 0 < u)
    (hv : 0 < v)
    (hm : 1 < m) :
    (∃ᵉ (x > 0) (y > 0),
      u * x + v * y = 1 ∧
      x ^ m + y ^ m = 1 ∧
      u = x ^ (m - 1) ∧
      v = y ^ (m - 1)) ↔
    ∃ n, u ^ n + v ^ n = 1 ∧ m⁻¹ + n⁻¹ = 1 :=
  by
  constructor
  · intro h
    rcases h with ⟨x, hx, y, hy, _hline, hcurve, hu_eq, hv_eq⟩
    refine ⟨m / (m - 1), ?_, putnam_1965_a6_conjugate_recip hm⟩
    have hmul : (m - 1) * (m / (m - 1)) = m :=
      putnam_1965_a6_conjugate_mul hm
    have hu_pow : u ^ (m / (m - 1)) = x ^ m := by
      rw [hu_eq]
      exact putnam_1965_a6_rpow_mul_eq hx hmul
    have hv_pow : v ^ (m / (m - 1)) = y ^ m := by
      rw [hv_eq]
      exact putnam_1965_a6_rpow_mul_eq hy hmul
    calc
      u ^ (m / (m - 1)) + v ^ (m / (m - 1)) = x ^ m + y ^ m := by
        rw [hu_pow, hv_pow]
      _ = 1 := hcurve
  · rintro ⟨n, hsum, hrecip⟩
    have hnm : (n - 1) * m = n :=
      putnam_1965_a6_n_sub_mul_m hm hrecip
    have hnsub : (n - 1) * (m - 1) = 1 :=
      putnam_1965_a6_n_sub_mul_sub hm hrecip
    have hu_mul : u * u ^ (n - 1) = u ^ n := putnam_1965_a6_mul_rpow_sub hu
    have hv_mul : v * v ^ (n - 1) = v ^ n := putnam_1965_a6_mul_rpow_sub hv
    have hu_curve : (u ^ (n - 1)) ^ m = u ^ n :=
      putnam_1965_a6_rpow_mul_eq hu hnm
    have hv_curve : (v ^ (n - 1)) ^ m = v ^ n :=
      putnam_1965_a6_rpow_mul_eq hv hnm
    have hu_tangent : (u ^ (n - 1)) ^ (m - 1) = u :=
      putnam_1965_a6_rpow_mul_eq_self hu hnsub
    have hv_tangent : (v ^ (n - 1)) ^ (m - 1) = v :=
      putnam_1965_a6_rpow_mul_eq_self hv hnsub
    refine ⟨u ^ (n - 1), Real.rpow_pos_of_pos hu _, v ^ (n - 1),
      Real.rpow_pos_of_pos hv _, ?_, ?_, hu_tangent.symm, hv_tangent.symm⟩
    · calc
        u * u ^ (n - 1) + v * v ^ (n - 1) = u ^ n + v ^ n := by
          rw [hu_mul, hv_mul]
        _ = 1 := hsum
    · calc
        (u ^ (n - 1)) ^ m + (v ^ (n - 1)) ^ m = u ^ n + v ^ n := by
          rw [hu_curve, hv_curve]
        _ = 1 := hsum
