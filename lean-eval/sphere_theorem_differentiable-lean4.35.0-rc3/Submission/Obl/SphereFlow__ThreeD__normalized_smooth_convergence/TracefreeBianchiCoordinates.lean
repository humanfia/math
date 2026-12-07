import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.TracefreeEnergy
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.CoordinateRicciEvolution

/-!
# Tracefree Bianchi estimates in coordinates

Only the value of the metric at the evaluation point is orthonormal. The
coordinate frame need not be orthonormal on a neighbourhood.
-/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- The tracefree part of a Ricci tensor in dimension three. -/
noncomputable def tracefreeTensor (g Rc : Fin 3 → Fin 3 → R) (S : R) : Fin 3 → Fin 3 → R :=
  Rc - (1/3:ℝ) • (fun i j => S * g i j)

theorem covDerivativeTwo_tracefree (d : Fin 3 → Derivation ℝ R R)
    (Γ : Fin 3 → Fin 3 → Fin 3 → R) (g Rc : Fin 3 → Fin 3 → R) (S : R)
    (hmet : ∀ m i j, d m (g i j) = ∑ k, (Γ k m i * g k j + g i k * Γ k m j))
    (m i j : Fin 3) :
    covDerivativeTwo d Γ (tracefreeTensor g Rc S) m i j =
      covDerivativeTwo d Γ Rc m i j - (1/3:ℝ) • (d m S * g i j) := by
  simp only [tracefreeTensor, covDerivativeTwo_sub, covDerivativeTwo_smul,
    covDerivativeTwo_mul, covDerivativeTwo_metric d Γ g hmet, mul_zero, add_zero]

theorem tensorGradientSquare_eval (d : Fin 3 → Derivation ℝ R R)
    (Γ : Fin 3 → Fin 3 → Fin 3 → R) (P A : Fin 3 → Fin 3 → R)
    (φ : R →ₐ[ℝ] ℝ) (hP : ∀ i j, φ (P i j) = if i = j then 1 else 0) :
    φ (tensorGradientSquare d Γ P A) =
      ∑ m, ∑ i, ∑ j, φ (covDerivativeTwo d Γ A m i j)^2 := by
  simp only [tensorGradientSquare, bundlePair, prolongedMetric, Fintype.sum_prod_type,
    map_sum, map_mul, hP, ite_mul, mul_ite, one_mul, zero_mul, mul_zero,
    sum_ite_eq, mem_univ, ite_true, sum_ite_irrel, sum_const_zero,
    ← covDerivativeTwo_eq, sq]

/-- Bianchi in a basis orthonormal only at the point of evaluation. -/
theorem tracefree_scalar_gradient_identity_at
    (d : Fin 3 → Derivation ℝ R R) (Γ : Fin 3 → Fin 3 → Fin 3 → R)
    (g P Rc : Fin 3 → Fin 3 → R) (S : R)
    (hmet : ∀ m i j, d m (g i j) = ∑ k, (Γ k m i * g k j + g i k * Γ k m j))
    (hB : ∀ k, (2:ℝ) • (∑ i, ∑ l, P i l * covDerivativeTwo d Γ Rc i l k) = d k S)
    (φ : R →ₐ[ℝ] ℝ)
    (hg : ∀ i j, φ (g i j) = if i = j then 1 else 0)
    (hP : ∀ i j, φ (P i j) = if i = j then 1 else 0) (m : Fin 3) :
    φ (d m S) = 6 * ∑ i, φ (covDerivativeTwo d Γ (tracefreeTensor g Rc S) i i m) := by
  have hb := congrArg φ (hB m)
  simp only [map_smul, smul_eq_mul, map_sum, map_mul, hP, ite_mul,
    one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true] at hb
  have ht : (∑ i, φ (covDerivativeTwo d Γ (tracefreeTensor g Rc S) i i m)) =
      (∑ i, φ (covDerivativeTwo d Γ Rc i i m)) - φ (d m S)/3 := by
    simp only [covDerivativeTwo_tracefree d Γ g Rc S hmet, map_sub, map_smul,
      smul_eq_mul, map_mul, hg, mul_ite, mul_one, mul_zero, sum_sub_distrib,
      sum_ite_eq', mem_univ, ite_true]
    ring
  linarith

/-- The finite-array Cauchy--Schwarz estimate for tracefree Bianchi. -/
theorem scalar_gradient_sq_le_of_divergence (B : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (s : Fin 3 → ℝ) (hs : ∀ k, s k = 6 * ∑ i, B i i k) :
    (∑ k, s k^2) ≤ 108 * ∑ i, ∑ j, ∑ k, B i j k^2 := by
  have hk (k : Fin 3) : s k^2 ≤ 108 * ∑ i, B i i k^2 := by
    rw [hs]
    have hh := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => B i i k)
    norm_num at hh
    nlinarith
  have hdiag : (∑ k, ∑ i, B i i k^2) ≤ ∑ i, ∑ j, ∑ k, B i j k^2 := by
    rw [sum_comm]
    apply sum_le_sum
    intro i _
    exact single_le_sum (f := fun j => ∑ k, B i j k^2)
      (fun _ _ => by positivity) (mem_univ i)
  calc
    _ ≤ ∑ k, 108 * ∑ i, B i i k^2 := sum_le_sum fun k _ => hk k
    _ = 108 * ∑ k, ∑ i, B i i k^2 := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hdiag (by norm_num)

/-- Scalar and Ricci first derivatives are bounded by the tracefree derivative
norm, without a smoothly orthonormal local frame. -/
theorem tracefree_first_derivative_bounds_at
    (d : Fin 3 → Derivation ℝ R R) (Γ : Fin 3 → Fin 3 → Fin 3 → R)
    (g P Rc : Fin 3 → Fin 3 → R) (S : R)
    (hmet : ∀ m i j, d m (g i j) = ∑ k, (Γ k m i * g k j + g i k * Γ k m j))
    (hB : ∀ k, (2:ℝ) • (∑ i, ∑ l, P i l * covDerivativeTwo d Γ Rc i l k) = d k S)
    (φ : R →ₐ[ℝ] ℝ)
    (hg : ∀ i j, φ (g i j) = if i = j then 1 else 0)
    (hP : ∀ i j, φ (P i j) = if i = j then 1 else 0) :
    let V := φ (tensorGradientSquare d Γ P (tracefreeTensor g Rc S))
    (∀ m, |φ (d m S)| ≤ 18 * Real.sqrt V) ∧
      (∀ m i j, |φ (covDerivativeTwo d Γ Rc m i j)| ≤ 7 * Real.sqrt V) ∧
      (∑ m, φ (d m S)^2) ≤ 108*V := by
  dsimp only
  let A := tracefreeTensor g Rc S
  have hA (m i j : Fin 3) : |φ (covDerivativeTwo d Γ A m i j)| ≤
      Real.sqrt (φ (tensorGradientSquare d Γ P A)) := by
    rw [tensorGradientSquare_eval d Γ P A φ hP]
    simpa only [arraySqNorm, Fintype.sum_prod_type] using
      abs_array_component_le_sqrt
        (fun p : Fin 3 × (Fin 3 × Fin 3) => φ (covDerivativeTwo d Γ A p.1 p.2.1 p.2.2)) (m,(i,j))
  have hs (m : Fin 3) : φ (d m S) = 6 * ∑ i, φ (covDerivativeTwo d Γ A i i m) :=
    tracefree_scalar_gradient_identity_at d Γ g P Rc S hmet hB φ hg hP m
  have hsbound (m : Fin 3) : |φ (d m S)| ≤ 18 * Real.sqrt (φ (tensorGradientSquare d Γ P A)) := by
    rw [hs, abs_mul]
    have hh := abs_sum_le_card_bound (fun i => φ (covDerivativeTwo d Γ A i i m))
      (Real.sqrt (φ (tensorGradientSquare d Γ P A))) (fun i => hA i i m)
    norm_num at hh ⊢
    nlinarith
  refine ⟨hsbound, ?_, ?_⟩
  · intro m i j
    have ht := congrArg φ (covDerivativeTwo_tracefree d Γ g Rc S hmet m i j)
    simp only [map_sub, map_smul, smul_eq_mul, map_mul] at ht
    have he : φ (covDerivativeTwo d Γ Rc m i j) =
        φ (covDerivativeTwo d Γ A m i j) + (1/3:ℝ) * φ (d m S) * φ (g i j) := by
      change φ (covDerivativeTwo d Γ A m i j) = _ at ht
      linarith
    rw [he]
    apply (abs_add_le _ _).trans
    have hg1 : |φ (g i j)| ≤ 1 := by rw [hg]; split_ifs <;> norm_num
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/3)]
    have hm := mul_le_mul (hsbound m) hg1 (abs_nonneg _) (by positivity)
    have ha := hA m i j
    nlinarith
  · rw [tensorGradientSquare_eval d Γ P A φ hP]
    exact scalar_gradient_sq_le_of_divergence
      (fun m i j => φ (covDerivativeTwo d Γ A m i j)) (fun m => φ (d m S)) hs

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
