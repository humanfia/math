import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.TracefreeBianchiCoordinates

/-! The contracted Bianchi identity before evaluation in an orthonormal basis. -/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

variable {R : Type*} [CommRing R] [Algebra ℝ R]

theorem tracefree_scalar_gradient_identity
    (d : Fin 3 → Derivation ℝ R R) (Γ : Fin 3 → Fin 3 → Fin 3 → R)
    (g P Rc : Fin 3 → Fin 3 → R) (S : R)
    (hPg : ∀ i j, ∑ k, P i k * g k j = if i = j then 1 else 0)
    (hmet : ∀ m i j, d m (g i j) = ∑ k, (Γ k m i * g k j + g i k * Γ k m j))
    (hB : ∀ k, (2:ℝ) • (∑ i, ∑ l, P i l * covDerivativeTwo d Γ Rc i l k) = d k S)
    (m : Fin 3) :
    d m S = (6:ℝ) • ∑ i, ∑ l, P i l * covDerivativeTwo d Γ (tracefreeTensor g Rc S) i l m := by
  have hc : (∑ i, ∑ l, P i l * (d i S * g l m)) = d m S := by
    calc
      _ = ∑ i, d i S * ∑ l, P i l * g l m := by
        simp only [mul_sum]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ = _ := by simp only [hPg, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  have ht : (∑ i, ∑ l, P i l * covDerivativeTwo d Γ (tracefreeTensor g Rc S) i l m) =
      (∑ i, ∑ l, P i l * covDerivativeTwo d Γ Rc i l m) - (1/3:ℝ) • d m S := by
    simp only [covDerivativeTwo_tracefree d Γ g Rc S hmet, mul_sub, mul_smul_comm,
      sum_sub_distrib, ← smul_sum, hc]
  rw [ht, ← hB m]
  module

theorem ricci_derivative_of_tracefree
    (d : Fin 3 → Derivation ℝ R R) (Γ : Fin 3 → Fin 3 → Fin 3 → R)
    (g P Rc : Fin 3 → Fin 3 → R) (S : R)
    (hPg : ∀ i j, ∑ k, P i k * g k j = if i = j then 1 else 0)
    (hmet : ∀ m i j, d m (g i j) = ∑ k, (Γ k m i * g k j + g i k * Γ k m j))
    (hB : ∀ k, (2:ℝ) • (∑ i, ∑ l, P i l * covDerivativeTwo d Γ Rc i l k) = d k S)
    (m i j : Fin 3) :
    covDerivativeTwo d Γ Rc m i j =
      covDerivativeTwo d Γ (tracefreeTensor g Rc S) m i j +
        (2:ℝ) • (g i j * ∑ a, ∑ b, P a b *
          covDerivativeTwo d Γ (tracefreeTensor g Rc S) a b m) := by
  have ht := covDerivativeTwo_tracefree d Γ g Rc S hmet m i j
  rw [tracefree_scalar_gradient_identity d Γ g P Rc S hPg hmet hB m,
    smul_mul_assoc, smul_smul, mul_comm _ (g i j)] at ht
  norm_num at ht
  rw [ht]
  module

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
