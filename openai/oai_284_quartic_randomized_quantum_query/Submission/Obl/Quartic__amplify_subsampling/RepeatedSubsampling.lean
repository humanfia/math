import Submission.Obl.Quartic__amplify_subsampling.FirstSuccess
import Submission.Obl.Quartic__amplify_subsampling.Scalar

namespace Submission.Obl.Quartic__amplify_subsampling

/-- Repeating a normalized trial with a common successful factor preserves subsampling. -/
theorem firstSuccess_subsampling {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (v : α → ℝ) (hv : ∀ a, 0 ≤ v a) (htotal : (∑ a, v a) = 1)
    (sample : α → Option ι) (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) (k : ℝ)
    (hlabel : ∀ i, (∑ a, if sample a = some i then v a else 0) = k * b i)
    (R : ℕ) (i : ι) :
    (∑ s : Fin R → α, if firstSuccess sample R s = some i then ∏ j, v (s j) else 0) ≤
      b i / (∑ j, b j) := by
  classical
  let f := ∑ a, if sample a = none then v a else 0
  have hf : 0 ≤ f := Finset.sum_nonneg (fun a _ => by split_ifs <;> simp_all)
  have hp : 0 ≤ ∑ j, b j := Finset.sum_nonneg (fun j _ => hb j)
  have hpartition : f + k * (∑ j, b j) = 1 := by
    have h := option_mass_partition v sample
    simp_rw [hlabel, ← Finset.mul_sum] at h
    simpa [f, htotal] using h
  have hcoef : (k * repeatFactor f R) * (∑ j, b j) ≤ 1 := by
    have h := repeatFactor_total f R
    have hpow := pow_nonneg hf R
    have heq : (k * repeatFactor f R) * (∑ j, b j) =
        (1 - f) * repeatFactor f R := by
      linear_combination repeatFactor f R * hpartition
    rw [heq, h]
    linarith
  rw [firstSuccess_some_mass v htotal sample R i, hlabel]
  have hb0 : (∑ j, b j) = 0 → b i = 0 := by
    intro hz
    have hle : b i ≤ ∑ j, b j := Finset.single_le_sum (fun j _ => hb j) (Finset.mem_univ i)
    linarith [hb i]
  have h := scalar_subsampling hp (hb i) hb0 hcoef
  calc
    _ = (k * repeatFactor f R) * b i := by dsimp [f]; ring
    _ ≤ _ := h

/-- A trial with success at least one eighth reaches the required final failure bound. -/
theorem firstSuccess_failure_bound {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (v : α → ℝ) (hv : ∀ a, 0 ≤ v a) (htotal : (∑ a, v a) = 1)
    (sample : α → Option ι)
    (hsuccess : 1 / 8 ≤ ∑ i, ∑ a, if sample a = some i then v a else 0)
    (T : ℕ) (hT : 1 ≤ T) :
    (∑ s : Fin (10000 * T) → α,
      if firstSuccess sample (10000 * T) s = none then ∏ j, v (s j) else 0) ≤
        1 / (1000 * (T : ℝ)) := by
  classical
  rw [firstSuccess_none_mass]
  apply repeated_failure_bound
  · exact Finset.sum_nonneg (fun a _ => by split_ifs <;> simp_all)
  · have h := option_mass_partition v sample
    rw [htotal] at h
    linarith
  · exact hT

end Submission.Obl.Quartic__amplify_subsampling
