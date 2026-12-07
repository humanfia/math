import Submission.Obl.br3_affine_block_law_closure_rules.GroupProducts

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Lib.BR3FiniteCore

/-- Two normalized populations have an occupied parent whose current
mass is at least its original mass. No parent count is charged. -/
theorem exists_reference_heavy_parent {Ω C : Type*} [Fintype Ω] [DecidableEq C]
    (μ q : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (hq : ∀ ω, 0 ≤ q ω)
    (hμ1 : ∑ ω, μ ω = 1) (hq1 : ∑ ω, q ω = 1) (parent : Ω → C) :
    ∃ ω, 0 < fiberIn q univ parent (parent ω) ∧
      fiberIn μ univ parent (parent ω) ≤ fiberIn q univ parent (parent ω) := by
  classical
  let B := univ.image parent
  have hsum (p : Ω → ℝ) : (∑ c ∈ B, fiberIn p univ parent c) = ∑ ω, p ω := by
    rw [sum_fiberIn_values]
    have hf : univ.filter (fun ω => parent ω ∈ B) = univ :=
      filter_true_of_mem (fun ω _ => mem_image_of_mem parent (mem_univ ω))
    rw [hf]
  by_contra! hnone
  have hstrict (c : C) (hc : c ∈ B) (hqc : 0 < fiberIn q univ parent c) :
      fiberIn q univ parent c < fiberIn μ univ parent c := by
    obtain ⟨ω, _, rfl⟩ := mem_image.mp hc
    exact hnone ω hqc
  have hle (c : C) (hc : c ∈ B) : fiberIn q univ parent c ≤ fiberIn μ univ parent c := by
    by_cases hqc : 0 < fiberIn q univ parent c
    · exact (hstrict c hc hqc).le
    · exact (not_lt.mp hqc).trans (fiberIn_nonneg hμ _ _ _)
  have hpos : 0 < ∑ c ∈ B, fiberIn q univ parent c := by rw [hsum, hq1]; norm_num
  obtain ⟨c, hc, hqc⟩ := (sum_pos_iff_of_nonneg (fun c _ => fiberIn_nonneg hq _ _ _)).mp hpos
  have hlt := sum_lt_sum hle ⟨c, hc, hstrict c hc hqc⟩
  rw [hsum, hsum, hq1, hμ1] at hlt
  exact lt_irrefl _ hlt

/-- A reference-heavy parent preserves the original point--label product
constant when both the graph and the point comparison are conditioned. -/
theorem parent_product_le {P V : Type*}
    (p : P → V → ℝ) (μ : P → ℝ) (ν : V → ℝ)
    (hμ : ∀ a, 0 ≤ μ a) (hν : ∀ k, 0 ≤ ν k) {K Q M : ℝ}
    (hK : 0 ≤ K) (hM : 0 < M) (hMQ : M ≤ Q)
    (hprod : ∀ a k, p a k ≤ K * μ a * ν k) (a : P) (k : V) :
    p a k / Q ≤ K * (μ a / M) * ν k := by
  have hQ : 0 < Q := hM.trans_le hMQ
  calc
    _ ≤ (K * μ a * ν k) / Q := div_le_div_of_nonneg_right (hprod a k) hQ.le
    _ ≤ (K * μ a * ν k) / M := div_le_div_of_nonneg_left
      (mul_nonneg (mul_nonneg hK (hμ a)) (hν k)) hM hMQ
    _ = _ := by ring

/-- The same cancellation preserves domination by the original law
conditioned on that parent, for averaging original full-pin atoms. -/
theorem parent_domination_le {Ω : Type*} (p q : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    {K Q M : ℝ} (hK : 0 ≤ K) (hM : 0 < M) (hMQ : M ≤ Q)
    (hdom : ∀ ω, q ω ≤ K * p ω) (ω : Ω) : q ω / Q ≤ K * (p ω / M) := by
  have hQ : 0 < Q := hM.trans_le hMQ
  calc
    _ ≤ (K * p ω) / Q := div_le_div_of_nonneg_right (hdom ω) hQ.le
    _ ≤ (K * p ω) / M := div_le_div_of_nonneg_left (mul_nonneg hK (hp ω)) hM hMQ
    _ = _ := by ring

end Submission.Obl.br3_affine_block_law_closure_rules
