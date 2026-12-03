import Submission.Obl.br3_affine_block_law_closure_rules.GroupProducts

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Lib.BR3FiniteCore

namespace ReferenceResampling

variable {R S V C : Type*} [Fintype R] [Fintype S] [Fintype V] [DecidableEq C]

/-- Transfer a current cell/label table onto a named point population,
using the named conditional population inside each cell. -/
noncomputable def law (μ : R → ℝ) (F : R → C) (p : S → V → ℝ) (G : S → C)
    (r : R) (v : V) : ℝ :=
  μ r * fiberIn (fun a => p a v) univ G (F r) / fiberIn μ univ F (F r)

theorem nonneg (μ : R → ℝ) (F : R → C) (p : S → V → ℝ) (G : S → C)
    (hμ : ∀ r, 0 ≤ μ r) (hp : ∀ a v, 0 ≤ p a v) (r : R) (v : V) :
    0 ≤ law μ F p G r v :=
  div_nonneg (mul_nonneg (hμ r) (fiberIn_nonneg (fun a => hp a v) _ _ _))
    (fiberIn_nonneg hμ _ _ _)

theorem label_marginal (μ : R → ℝ) (F : R → C) (p : S → V → ℝ) (G : S → C)
    (hp : ∀ a v, 0 ≤ p a v)
    (hsupp : ∀ a v, 0 < p a v → 0 < fiberIn μ univ F (G a)) (v : V) :
    ∑ r, law μ F p G r v = ∑ a, p a v := by
  classical
  simp only [law, fiberIn, sum_filter]
  simp_rw [mul_sum, sum_div]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  by_cases ha : p a v = 0
  · simp only [ha, ite_self, mul_zero, zero_div, sum_const_zero]
  · have hm := hsupp a v (lt_of_le_of_ne (hp a v) (Ne.symm ha))
    change (∑ r, μ r * (if G a = F r then p a v else 0) /
      (∑ r', if F r' = F r then μ r' else 0)) = p a v
    calc
      _ = (∑ r, if F r = G a then μ r else 0) * p a v /
          (∑ r', if F r' = G a then μ r' else 0) := by
        rw [sum_mul, sum_div]
        apply sum_congr rfl
        intro r _
        by_cases he : F r = G a
        · simp only [he, ite_true]
        · simp only [he, Ne.symm he, ite_false, mul_zero, zero_mul, zero_div]
      _ = p a v := by
        have hm' : 0 < ∑ r, if F r = G a then μ r else 0 := by
          simpa only [fiberIn, sum_filter] using hm
        exact mul_div_cancel_left₀ (p a v) hm'.ne'

theorem total (μ : R → ℝ) (F : R → C) (p : S → V → ℝ) (G : S → C)
    (hp : ∀ a v, 0 ≤ p a v) (hp1 : ∑ a, ∑ v, p a v = 1)
    (hsupp : ∀ a v, 0 < p a v → 0 < fiberIn μ univ F (G a)) :
    ∑ r, ∑ v, law μ F p G r v = 1 := by
  rw [sum_comm]
  simp_rw [label_marginal μ F p G hp hsupp]
  rw [sum_comm, hp1]

theorem product_bound (μ : R → ℝ) (F : R → C) (p : S → V → ℝ) (G : S → C)
    (hμ : ∀ r, 0 ≤ μ r) {K : ℝ} (hK : 0 ≤ K) (ν : V → ℝ) (hν : ∀ v, 0 ≤ ν v)
    (hcell : ∀ c v, fiberIn (fun a => p a v) univ G c ≤
      K * fiberIn μ univ F c * ν v) (r : R) (v : V) :
    law μ F p G r v ≤ K * μ r * ν v := by
  have hm := fiberIn_nonneg hμ univ F (F r)
  by_cases hz : fiberIn μ univ F (F r) = 0
  · simp only [law, hz, div_zero]
    exact mul_nonneg (mul_nonneg hK (hμ r)) (hν v)
  · have hmpos := lt_of_le_of_ne hm (Ne.symm hz)
    apply (div_le_iff₀ hmpos).mpr
    have h := mul_le_mul_of_nonneg_left (hcell (F r) v) (hμ r)
    convert h using 1 <;> ring

theorem positive_witness (μ : R → ℝ) (F : R → C) (p : S → V → ℝ) (G : S → C)
    (hp : ∀ a v, 0 ≤ p a v) {r : R} {v : V} (h : 0 < law μ F p G r v) :
    ∃ a, 0 < p a v ∧ G a = F r := by
  classical
  have hpos : 0 < fiberIn (fun a => p a v) univ G (F r) := by
    by_contra! hn
    have hz := le_antisymm hn (fiberIn_nonneg (fun a => hp a v) _ _ _)
    simp only [law, hz, mul_zero, zero_div, lt_self_iff_false] at h
  obtain ⟨a, ha, hpa⟩ := (sum_pos_iff_of_nonneg (fun a _ => hp a v)).mp hpos
  exact ⟨a, hpa, (mem_filter.mp ha).2⟩

end ReferenceResampling
end Submission.Obl.br3_affine_block_law_closure_rules
