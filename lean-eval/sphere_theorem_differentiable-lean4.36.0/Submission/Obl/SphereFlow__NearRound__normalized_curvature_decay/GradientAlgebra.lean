import Mathlib

open Finset

namespace Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay

/-- Contracted Bianchi for the tracefree part of a differentiated Ricci tensor. -/
theorem tracefree_derivative_divergence {n : ℕ} (hn : 3 ≤ n)
    (A B : Fin n → Fin n → Fin n → ℝ) (s : Fin n → ℝ)
    (hB : ∀ i j k, B i j k = A i j k - s i / n * (if j = k then 1 else 0))
    (hdiv : ∀ k, ∑ i, A i i k = s k / 2) :
    ∀ k, s k = (2 * n / (n - 2 : ℝ)) * ∑ i, B i i k := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn2 : (n : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  intro k
  have hsum : ∑ i, B i i k = s k / 2 - s k / n := by
    simp only [hB, sum_sub_distrib, mul_ite, mul_one, mul_zero]
    simp [hdiv]
  rw [hsum]
  field_simp
  <;> ring

/-- A dimension-dependent bound for the scalar gradient from the tracefree derivative.
The coarse factor `36*n` is valid in every dimension at least three. -/
theorem tracefree_bianchi_gradient_bound {n : ℕ} (hn : 3 ≤ n)
    (B : Fin n → Fin n → Fin n → ℝ) (s : Fin n → ℝ)
    (hdiv : ∀ k, s k = (2 * n / (n - 2 : ℝ)) * ∑ i, B i i k) :
    (∑ k, s k ^ 2) ≤ (36 * n : ℝ) * ∑ i, ∑ j, ∑ k, B i j k ^ 2 := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hcoeff0 : 0 ≤ 2 * n / (n - 2 : ℝ) := div_nonneg (by positivity) (by linarith)
  have hcoeff : 2 * n / (n - 2 : ℝ) ≤ 6 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hcoeff2 : (2 * n / (n - 2 : ℝ)) ^ 2 ≤ 36 := by nlinarith
  have hrow (k : Fin n) : s k ^ 2 ≤ (36 * n : ℝ) * ∑ i, B i i k ^ 2 := by
    have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n))
      (fun _ => (1 : ℝ)) (fun i => B i i k)
    simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    rw [hdiv k, mul_pow]
    calc
      _ ≤ 36 * (∑ i, B i i k) ^ 2 := mul_le_mul_of_nonneg_right hcoeff2 (sq_nonneg _)
      _ ≤ _ := by nlinarith
  calc
    (∑ k, s k ^ 2) ≤ ∑ k, (36 * n : ℝ) * ∑ i, B i i k ^ 2 := sum_le_sum fun k _ => hrow k
    _ = (36 * n : ℝ) * ∑ i, ∑ k, B i i k ^ 2 := by rw [← mul_sum, sum_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum fun i _ => single_le_sum
        (fun j _ => sum_nonneg fun k _ => sq_nonneg _) (mem_univ i)

/-- Orthogonal splitting of the Ricci derivative into scalar and tracefree parts. -/
theorem ricci_derivative_norm_decomposition {n : ℕ} (hn : 0 < n)
    (A B : Fin n → Fin n → Fin n → ℝ) (s : Fin n → ℝ)
    (hB : ∀ i j k, B i j k = A i j k - s i / n * (if j = k then 1 else 0))
    (htrace : ∀ i, ∑ j, A i j j = s i) :
    (∑ i, ∑ j, ∑ k, A i j k ^ 2) =
      (∑ i, ∑ j, ∑ k, B i j k ^ 2) + (∑ i, s i ^ 2) / n := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hrow (i : Fin n) : (∑ j, ∑ k, B i j k ^ 2) =
      (∑ j, ∑ k, A i j k ^ 2) - s i ^ 2 / n := by
    simp_rw [hB, sub_sq]
    simp only [sum_add_distrib, sum_sub_distrib]
    have hcross : (∑ j, ∑ k, 2 * A i j k * (s i / n * (if j = k then 1 else 0))) =
        2 * s i / n * s i := by
      simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]
      simp only [mul_div_assoc]
      rw [← sum_mul, ← mul_sum, htrace]
      ring
    have hdiag : (∑ j : Fin n, ∑ k : Fin n, (s i / n * (if j = k then 1 else 0)) ^ 2) =
        s i ^ 2 / n := by
      simp only [mul_ite, mul_one, mul_zero, ite_pow, zero_pow (by decide : 2 ≠ 0),
        sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [hcross, hdiag]
    ring
  simp_rw [hrow]
  rw [sum_sub_distrib, sum_div]
  ring

/-- Cauchy--Schwarz for the product term in the Laplacian of a scalar times a tensor norm. -/
theorem scalar_tensor_mixed_bound {n : ℕ} {ι : Type*} [Fintype ι]
    (B : ι → ℝ) (A : Fin n → ι → ℝ) (s : Fin n → ℝ) :
    (4 * ∑ i, s i * ∑ j, B j * A i j) ^ 2 ≤
      16 * (∑ i, s i ^ 2) * (∑ j, B j ^ 2) * (∑ i, ∑ j, A i j ^ 2) := by
  let q : Fin n → ℝ := fun i => ∑ j, B j * A i j
  have hrows : (∑ i, q i ^ 2) ≤ (∑ j, B j ^ 2) * ∑ i, ∑ j, A i j ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => sum_mul_sq_le_sq_mul_sq univ B (A i)
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n)) s q
  have hscale := mul_le_mul_of_nonneg_left hrows
    (sum_nonneg fun i (_ : i ∈ (univ : Finset (Fin n))) => sq_nonneg (s i))
  dsimp [q] at hcs hscale
  nlinarith

/-- The scalar-gradient Bochner term is controlled by the tracefree Ricci derivative. -/
theorem scalar_gradient_evolution_bound {n : ℕ} (hn : 1 ≤ n)
    {S G H D N V e : ℝ}
    (hS : 0 ≤ S) (hD : 0 ≤ D) (hH : 0 ≤ H)
    (hN : N ≤ S ^ 2) (hG : 0 ≤ G) (htrace : G ≤ n * D)
    (hdecomp : D = H + G / n) (hbianchi : G ≤ (36 * n : ℝ) * H)
    (hcross : V ^ 2 ≤ 64 * G * N * D) (he : e ≤ V) :
    e ≤ (296 * n : ℝ) * S * H := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hGN : G * N ≤ n * D * S ^ 2 :=
    (mul_le_mul_of_nonneg_left hN hG).trans
      (mul_le_mul_of_nonneg_right htrace (sq_nonneg S))
  have hsq : V ^ 2 ≤ ((8 * n : ℝ) * S * D) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hGN (show 0 ≤ 64 * D by positivity)
    have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right hn2 (show 0 ≤ 64 * S ^ 2 * D ^ 2 by positivity)
    nlinarith
  have hV : V ≤ (8 * n : ℝ) * S * D := (le_abs_self V).trans
    ((sq_le_sq₀ (abs_nonneg V) (by positivity)).mp (by simpa using hsq))
  have hD' : D ≤ 37 * H := by
    have hdiv : G / n ≤ 36 * H := (div_le_iff₀ hn0).mpr (by nlinarith [hbianchi])
    linarith
  have hscale := mul_le_mul_of_nonneg_left hD' (show 0 ≤ (8 * n : ℝ) * S by positivity)
  nlinarith

end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
