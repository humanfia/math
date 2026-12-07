import Submission.Obl.Forrelation__gaussian_chain_differential.Walsh
import Submission.Obl.Quartic__forrelation_integer_program.Chain

set_option autoImplicit false

namespace Submission.Obl.Forrelation__gaussian_chain_differential

noncomputable section

open Submission.Obl.Quartic__forrelation_integer_program

variable {I : Type*} [Fintype I]

/-- Coordinatewise multiplication by numbers in [-1,1] contracts squared norm. -/
theorem sum_sq_mul_le (a v : I → ℝ) (ha : ∀ i, |a i| ≤ 1) :
    (∑ i, (a i * v i) ^ 2) ≤ ∑ i, v i ^ 2 := by
  apply Finset.sum_le_sum
  intro i _
  have hi : a i ^ 2 ≤ 1 := by
    have hb := (sq_le_sq₀ (abs_nonneg (a i)) (by norm_num : (0 : ℝ) ≤ 1)).2 (ha i)
    simpa only [sq_abs, one_pow] using hb
  nlinarith [sq_nonneg (v i), mul_le_mul_of_nonneg_right hi (sq_nonneg (v i))]

/-- A chain of norm-preserving kernels and bounded diagonal factors is a contraction. -/
theorem chain_sum_sq_le (H : I → I → ℝ)
    (hH : ∀ v : I → ℝ, (∑ i, (∑ j, H i j * v j) ^ 2) = ∑ i, v i ^ 2)
    (r : ℕ) (z : Fin (r + 1) → I → ℝ) (hz : ∀ h i, |z h i| ≤ 1) :
    (∑ i, (WeightedChain.vector H r z i) ^ 2) ≤ (Fintype.card I : ℝ) := by
  induction r with
  | zero =>
      simpa only [WeightedChain.vector, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one, one_pow] using
        (sum_sq_mul_le (z 0) (fun _ => 1) (hz 0))
  | succ r ih =>
      calc
        _ ≤ ∑ i, (∑ j, H i j * WeightedChain.vector H r (fun h => z h.succ) j) ^ 2 :=
          sum_sq_mul_le (z 0) _ (hz 0)
        _ = _ := hH _
        _ ≤ _ := ih (fun h => z h.succ) (fun h => hz h.succ)

/-- The Walsh-specialized diagonal chain has squared norm at most its dimension. -/
theorem walsh_chain_sum_sq_le (t r : ℕ)
    (z : Fin (r + 1) → Fin (4 ^ t) → ℝ) (hz : ∀ h i, |z h i| ≤ 1) :
    (∑ i, (WeightedChain.vector (walsh t) r z i) ^ 2) ≤ (4 : ℝ) ^ t := by
  simpa using chain_sum_sq_le (walsh t)
    (fun v => by simpa only [walsh_symm] using walsh_sum_sq t v) r z hz

/-- Averaging the coordinates of a bounded diagonal chain has absolute value at most one. -/
theorem chain_average_abs_le_one (H : I → I → ℝ)
    (hH : ∀ v : I → ℝ, (∑ i, (∑ j, H i j * v j) ^ 2) = ∑ i, v i ^ 2)
    (r : ℕ) (z : Fin (r + 1) → I → ℝ) (hz : ∀ h i, |z h i| ≤ 1) :
    |(∑ i, WeightedChain.vector H r z i) / (Fintype.card I : ℝ)| ≤ 1 := by
  have hc : 0 ≤ (Fintype.card I : ℝ) := by positivity
  have hsq := chain_sum_sq_le H hH r z hz
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : I => (1 : ℝ)) (WeightedChain.vector H r z)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at hcs
  have habs : |∑ i, WeightedChain.vector H r z i| ≤ (Fintype.card I : ℝ) := by
    nlinarith [sq_abs (∑ i, WeightedChain.vector H r z i),
      abs_nonneg (∑ i, WeightedChain.vector H r z i), mul_le_mul_of_nonneg_left hsq hc]
  rw [abs_div, abs_of_nonneg hc]
  exact div_le_one_of_le₀ habs hc

end

end Submission.Obl.Forrelation__gaussian_chain_differential
