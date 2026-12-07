import Mathlib

/-!
# Norm estimates for the scalar gradient in dimension three

These are finite-dimensional consequences of the trace and contracted Bianchi identities.
The tensors are written in an orthonormal frame, so their squared norms are finite sums.
-/

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness

open Finset

/-- Subtracting one third of the scalar derivative makes the differentiated Ricci tensor
tracefree. Its divergence is one sixth of the scalar derivative. -/
theorem tracefree_derivative_divergence
    (A B : Fin 3 → Fin 3 → Fin 3 → ℝ) (s : Fin 3 → ℝ)
    (hB : ∀ i j k, B i j k = A i j k - s i / 3 * (if j = k then 1 else 0))
    (hdiv : ∀ k, ∑ i, A i i k = s k / 2) :
    ∀ k, s k = 6 * ∑ i, B i i k := by
  intro k
  have hsum : ∑ i, B i i k = (∑ i, A i i k) - s k / 3 := by
    simp only [hB, sum_sub_distrib, mul_ite, mul_one, mul_zero]
    simp
  rw [hsum, hdiv k]
  ring

/-- Contracted Bianchi controls the full scalar gradient by the covariant derivative
of traceless Ricci, with a dimension-three constant. -/
theorem tracefree_bianchi_gradient_bound
    (B : Fin 3 → Fin 3 → Fin 3 → ℝ) (s : Fin 3 → ℝ)
    (hdiv : ∀ k, s k = 6 * ∑ i, B i i k) :
    (∑ k, s k ^ 2) ≤ 108 * ∑ i, ∑ j, ∑ k, B i j k ^ 2 := by
  have hrow (k : Fin 3) : s k ^ 2 ≤ 108 * ∑ i, B i i k ^ 2 := by
    have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin 3))
      (fun _ => (1 : ℝ)) (fun i => B i i k)
    simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat, mul_one] at hcs
    rw [hdiv k]
    nlinarith
  calc
    (∑ k, s k ^ 2) ≤ ∑ k, 108 * ∑ i, B i i k ^ 2 := sum_le_sum fun k _ => hrow k
    _ = 108 * ∑ i, ∑ k, B i i k ^ 2 := by rw [← mul_sum, sum_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum
      intro i _
      exact single_le_sum (fun j _ => sum_nonneg fun k _ => sq_nonneg _) (mem_univ i)

/-- Orthogonal splitting of the covariant derivative into tracefree and trace parts. -/
theorem ricci_derivative_norm_decomposition
    (A B : Fin 3 → Fin 3 → Fin 3 → ℝ) (s : Fin 3 → ℝ)
    (hB : ∀ i j k, B i j k = A i j k - s i / 3 * (if j = k then 1 else 0))
    (htrace : ∀ i, ∑ j, A i j j = s i) :
    (∑ i, ∑ j, ∑ k, A i j k ^ 2) =
      (∑ i, ∑ j, ∑ k, B i j k ^ 2) + (∑ i, s i ^ 2) / 3 := by
  have hrow (i : Fin 3) : (∑ j, ∑ k, A i j k ^ 2) =
      (∑ j, ∑ k, B i j k ^ 2) + s i ^ 2 / 3 := by
    have ht := htrace i
    simp only [Fin.sum_univ_three] at ht
    simp [hB, Fin.sum_univ_three]
    rw [← ht]
    ring
  simp_rw [hrow]
  rw [sum_add_distrib, sum_div]

/-- The mixed derivative in the Laplacian of `S * |Ric°|²` satisfies the required
Cauchy-Schwarz bound. -/
theorem scalar_tracefree_mixed_bound
    {n : ℕ} (B : Fin n → Fin n → ℝ) (A : Fin n → Fin n → Fin n → ℝ)
    (s : Fin n → ℝ) :
    (4 * ∑ i, s i * ∑ j, ∑ k, B j k * A i j k) ^ 2 ≤
      16 * (∑ i, s i ^ 2) * (∑ j, ∑ k, B j k ^ 2) *
        (∑ i, ∑ j, ∑ k, A i j k ^ 2) := by
  let q : Fin n → ℝ := fun i => ∑ j, ∑ k, B j k * A i j k
  have hrow (i : Fin n) : q i ^ 2 ≤
      (∑ j, ∑ k, B j k ^ 2) * ∑ j, ∑ k, A i j k ^ 2 := by
    have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n × Fin n))
      (fun p => B p.1 p.2) (fun p => A i p.1 p.2)
    simpa only [Fintype.sum_prod_type] using h
  have hrows : (∑ i, q i ^ 2) ≤
      (∑ j, ∑ k, B j k ^ 2) * ∑ i, ∑ j, ∑ k, A i j k ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => hrow i
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n)) s q
  have hscale := mul_le_mul_of_nonneg_left hrows
    (sum_nonneg (fun i (_ : i ∈ (univ : Finset (Fin n))) => sq_nonneg (s i)))
  dsimp [q] at hcs hscale
  nlinarith

/-- A rough Bochner bound and the tracefree derivative decomposition give the numerical
gradient evolution coefficient used by `hamilton_gradient_estimate`. -/
theorem scalar_gradient_evolution_bound {S G H D N V e : ℝ}
    (hS : 0 ≤ S) (hD : 0 ≤ D)
    (hN : N ≤ S ^ 2) (hG : 0 ≤ G) (htrace : G ≤ 3 * D)
    (hdecomp : D = H + G / 3) (hbianchi : G ≤ 108 * H)
    (hcross : V ^ 2 ≤ 64 * G * N * D) (he : e ≤ V) :
    e ≤ 592 * S * H := by
  have hGN : G * N ≤ 3 * D * S ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hN hG
    have h2 := mul_le_mul_of_nonneg_right htrace (sq_nonneg S)
    exact h1.trans h2
  have hsq : V ^ 2 ≤ (16 * S * D) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hGN (show 0 ≤ 64 * D by positivity)
    have h2 : 0 ≤ S ^ 2 * D ^ 2 := by positivity
    nlinarith
  have hV : V ≤ 16 * S * D := le_abs_self V |>.trans
    ((sq_le_sq₀ (abs_nonneg V) (by positivity)).mp (by simpa using hsq))
  have hD' : D ≤ 37 * H := by linarith
  have hscale := mul_le_mul_of_nonneg_left hD' (show 0 ≤ 16 * S by positivity)
  nlinarith

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
