import Submission.Port.RealIrreducible
import Submission.Obl.localized_attachment_neutral_data.PolynomialTaylorBounds
import Submission.Obl.localized_attachment_neutral_data.NeutralTwoCycle
-- v4.36 port: heartbeats
set_option maxHeartbeats 4000000

open Set Polynomial
open scoped BigOperators ComplexConjugate

namespace Submission.Obl.localized_attachment_neutral_data

lemma polynomial_derivative_expansion_of_second_variation {P : ℂ[X]}
    {S : Set ℂ} {p q A : ℂ} {m V : ℝ}
    (hS : Convex ℝ S) (hp : p ∈ S) (hq : q ∈ S)
    (hA : m + V ≤ ‖A‖)
    (hV : ∀ z ∈ S, ‖P.derivative.derivative.eval z - A‖ ≤ V) :
    m * ‖p - q‖ ≤ ‖P.derivative.eval p - P.derivative.eval q‖ := by
  have he : ‖(P.derivative.eval p - A * p) - (P.derivative.eval q - A * q)‖ ≤
      V * ‖p - q‖ :=
    hS.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ => ((P.derivative.hasDerivAt z).sub
        ((hasDerivAt_id z).const_mul A)).hasDerivWithinAt)
      (by simpa only [mul_one] using hV) hq hp
  have hn : ‖A * (p - q)‖ - ‖P.derivative.eval p - P.derivative.eval q‖ ≤
      ‖(P.derivative.eval p - A * p) - (P.derivative.eval q - A * q)‖ := by
    calc
      _ ≤ ‖A * (p - q) - (P.derivative.eval p - P.derivative.eval q)‖ := norm_sub_norm_le _ _
      _ = _ := by rw [norm_sub_rev]; congr 1; ring
  rw [norm_mul] at hn
  nlinarith [mul_le_mul_of_nonneg_right hA (norm_nonneg (p - q))]

/-- Derivative bounds on a disk exclude a distinct neutral antiholomorphic two-cycle. -/
theorem polynomial_neutral_two_cycle_eq_of_derivative_bounds {P : ℂ[X]}
    {p q A : ℂ} {R m V M : ℝ} (hp : ‖p‖ ≤ R) (hq : ‖q‖ ≤ R)
    (hm : 0 < m) (hM : 0 ≤ M)
    (hPp : P.eval p = conj q) (hPq : P.eval q = conj p)
    (hneutral : P.derivative.eval p * conj (P.derivative.eval q) = 1)
    (hA : m + V ≤ ‖A‖)
    (hV : ∀ z : ℂ, ‖z‖ ≤ R → ‖P.derivative.derivative.eval z - A‖ ≤ V)
    (hthird : ∀ z : ℂ, ‖z‖ ≤ R → ‖P.derivative.derivative.derivative.eval z‖ ≤ M)
    (hgap : 4 * (M / 6) + 4 * (M / 6) ^ 2 * R ^ 2 < m ^ 2) : p = q := by
  by_cases heq : p = q
  · exact heq
  have hpS : p ∈ Metric.closedBall (0 : ℂ) R := by simpa using hp
  have hqS : q ∈ Metric.closedBall (0 : ℂ) R := by simpa using hq
  exact antiholomorphic_two_cycle_eq_of_estimates
    (P := P.eval) (d := P.derivative.eval) hp hq hm (by positivity)
    hPp hPq hneutral
    (polynomial_derivative_expansion_of_second_variation (convex_closedBall _ _)
      hpS hqS hA (fun z hz => hV z (by simpa using hz)))
    (polynomial_secant_trapezoid_bound_sharp (convex_closedBall _ _) hpS hqS heq
      (fun z hz => hthird z (by simpa using hz))) hgap

lemma polynomial_norm_eval_le_coeff_majorant {P : ℂ[X]} {N : ℕ}
    {a : ℕ → ℝ} {z : ℂ} {R : ℝ} (hdeg : P.natDegree < N) (hR : 0 ≤ R)
    (hz : ‖z‖ ≤ R) (ha : ∀ j < N, ‖P.coeff j‖ ≤ a j) :
    ‖P.eval z‖ ≤ ∑ j ∈ Finset.range N, a j * R ^ j := by
  rw [P.eval_eq_sum_range' hdeg]
  calc
    _ ≤ ∑ j ∈ Finset.range N, ‖P.coeff j * z ^ j‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_mul, norm_pow]
      exact mul_le_mul (ha j (Finset.mem_range.mp hj)) (by gcongr)
        (by positivity) ((norm_nonneg _).trans (ha j (Finset.mem_range.mp hj)))

lemma polynomial_third_norm_le_coeff_majorant {P : ℂ[X]} {N : ℕ}
    {a : ℕ → ℝ} {z : ℂ} {R : ℝ} (hdeg : P.natDegree < N) (hR : 0 ≤ R)
    (hz : ‖z‖ ≤ R) (ha : ∀ j < N + 3, ‖P.coeff j‖ ≤ a j) :
    ‖P.derivative.derivative.derivative.eval z‖ ≤
      ∑ j ∈ Finset.range N, a (j + 3) * ((j : ℝ) + 3) * ((j : ℝ) + 2) *
        ((j : ℝ) + 1) * R ^ j := by
  have hd₁ := P.natDegree_derivative_le
  have hd₂ := P.derivative.natDegree_derivative_le
  have hd₃ := P.derivative.derivative.natDegree_derivative_le
  apply polynomial_norm_eval_le_coeff_majorant (by omega) hR hz
  intro j hj
  have hn (k : ℕ) : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
    rw [← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
  simp only [coeff_derivative, norm_mul, hn]
  simp only [Nat.add_assoc, Nat.reduceAdd, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  have haj := ha (j + 3) (by omega)
  convert! mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right haj (by positivity : 0 ≤ (j : ℝ) + 3))
      (by positivity : 0 ≤ (j : ℝ) + 2))
    (by positivity : 0 ≤ (j : ℝ) + 1) using 1 <;> ring

lemma polynomial_second_variation_le_coeff_majorant {P : ℂ[X]} {N : ℕ}
    {a : ℕ → ℝ} {z : ℂ} {R : ℝ} (hdeg : P.natDegree < N) (hR : 0 ≤ R)
    (hz : ‖z‖ ≤ R) (ha : ∀ j < N + 2, ‖P.coeff j‖ ≤ a j) :
    ‖P.derivative.derivative.eval z - P.derivative.derivative.eval 0‖ ≤
      ∑ j ∈ Finset.range N,
        (if j = 0 then 0 else a (j + 2) * ((j : ℝ) + 2) * ((j : ℝ) + 1)) * R ^ j := by
  let Q := P.derivative.derivative - C (P.derivative.derivative.eval 0)
  have hQeval : Q.eval z = P.derivative.derivative.eval z - P.derivative.derivative.eval 0 := by
    simp [Q]
  rw [← hQeval]
  have hd₁ := P.natDegree_derivative_le
  have hd₂ := P.derivative.natDegree_derivative_le
  have hQdeg : Q.natDegree < N := by
    have hd := natDegree_sub_le P.derivative.derivative (C (P.derivative.derivative.eval 0))
    simp only [natDegree_C] at hd
    dsimp only [Q]
    omega
  apply polynomial_norm_eval_le_coeff_majorant hQdeg hR hz
  intro j hj
  by_cases hj0 : j = 0
  · subst j
    simp [Q, coeff_zero_eq_eval_zero]
  · simp only [Q, coeff_sub, coeff_C, if_neg hj0, sub_zero]
    have hn (k : ℕ) : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
      rw [← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
    simp only [coeff_derivative, norm_mul, hn]
    simp only [Nat.add_assoc, Nat.reduceAdd, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    have haj := ha (j + 2) (by omega)
    convert! mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right haj (by positivity : 0 ≤ (j : ℝ) + 2))
      (by positivity : 0 ≤ (j : ℝ) + 1) using 1 <;> ring

end Submission.Obl.localized_attachment_neutral_data
