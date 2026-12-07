import Submission.Obl.Quartic__amplify_subsampling.Readout
import Mathlib.Algebra.BigOperators.Fin

namespace Submission.Obl.Quartic__amplify_subsampling

/-- The first successful readout in a tuple of independent trials. -/
def firstSuccess {α ι : Type*} (sample : α → Option ι) :
    (R : ℕ) → (Fin R → α) → Option ι
  | 0, _ => none
  | R + 1, s => match sample (s 0) with
      | none => firstSuccess sample R (Fin.tail s)
      | some i => some i

/-- The finite geometric factor for first-success probabilities. -/
noncomputable def repeatFactor (f : ℝ) : ℕ → ℝ
  | 0 => 0
  | R + 1 => 1 + f * repeatFactor f R

theorem repeatFactor_nonneg {f : ℝ} (hf : 0 ≤ f) (R : ℕ) :
    0 ≤ repeatFactor f R := by
  induction R with
  | zero => rfl
  | succ R ih => simp only [repeatFactor]; positivity

theorem repeatFactor_total (f : ℝ) (R : ℕ) :
    (1 - f) * repeatFactor f R = 1 - f ^ R := by
  induction R with
  | zero => simp [repeatFactor]
  | succ R ih =>
    simp only [repeatFactor, pow_succ]
    linear_combination f * ih

theorem sum_tuple_succ {α : Type*} [Fintype α] (R : ℕ)
    (F : (Fin (R + 1) → α) → ℝ) :
    (∑ s, F s) = ∑ a : α, ∑ s : Fin R → α, F (Fin.cons a s) := by
  rw [← (Fin.consEquiv (fun _ : Fin (R + 1) => α)).sum_comp F]
  exact Fintype.sum_prod_type _

theorem product_mass_total {α : Type*} [Fintype α] (v : α → ℝ)
    (hv : (∑ a, v a) = 1) (R : ℕ) :
    (∑ s : Fin R → α, ∏ j, v (s j)) = 1 := by
  classical
  rw [← Fintype.prod_sum]
  simp [hv]

/-- All trials failing has the exact product probability. -/
theorem firstSuccess_none_mass {α ι : Type*} [Fintype α] [DecidableEq ι]
    (v : α → ℝ) (sample : α → Option ι) (R : ℕ) :
    (∑ s : Fin R → α, if firstSuccess sample R s = none then ∏ j, v (s j) else 0) =
      (∑ a, if sample a = none then v a else 0) ^ R := by
  classical
  induction R with
  | zero => simp [firstSuccess]
  | succ R ih =>
    rw [sum_tuple_succ]
    have hcell : ∀ a : α,
        (∑ s : Fin R → α, if firstSuccess sample (R + 1) (Fin.cons a s) = none then
          ∏ j, v ((Fin.cons a s : Fin (R + 1) → α) j) else 0) =
          (if sample a = none then v a else 0) *
            (∑ s : Fin R → α, if firstSuccess sample R s = none then ∏ j, v (s j) else 0) := by
      intro a
      cases h : sample a with
      | none => simp [firstSuccess, h, Fin.prod_univ_succ, Finset.mul_sum, mul_ite]
      | some i => simp [firstSuccess, h]
    simp_rw [hcell, ih]
    rw [← Finset.sum_mul, pow_succ']

/-- First-success selection preserves every successful label by a common geometric factor. -/
theorem firstSuccess_some_mass {α ι : Type*} [Fintype α] [DecidableEq ι]
    (v : α → ℝ) (hv : (∑ a, v a) = 1) (sample : α → Option ι) (R : ℕ) (i : ι) :
    (∑ s : Fin R → α, if firstSuccess sample R s = some i then ∏ j, v (s j) else 0) =
      (∑ a, if sample a = some i then v a else 0) *
        repeatFactor (∑ a, if sample a = none then v a else 0) R := by
  classical
  induction R with
  | zero => simp [firstSuccess, repeatFactor]
  | succ R ih =>
    rw [sum_tuple_succ]
    have hcell : ∀ a : α,
        (∑ s : Fin R → α, if firstSuccess sample (R + 1) (Fin.cons a s) = some i then
          ∏ j, v ((Fin.cons a s : Fin (R + 1) → α) j) else 0) =
          (if sample a = some i then v a else 0) +
          (if sample a = none then v a else 0) *
            (∑ s : Fin R → α, if firstSuccess sample R s = some i then ∏ j, v (s j) else 0) := by
      intro a
      cases h : sample a with
      | none => simp [firstSuccess, h, Fin.prod_univ_succ, Finset.mul_sum, mul_ite]
      | some j =>
        by_cases hij : j = i
        · simp [firstSuccess, h, hij, Fin.prod_univ_succ, ← Finset.mul_sum,
            product_mass_total v hv R]
        · simp [firstSuccess, h, hij]
    simp_rw [hcell, ih]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    simp only [repeatFactor]
    ring

end Submission.Obl.Quartic__amplify_subsampling
