import Submission.Obl.br3_affine_block_law_closure_rules.GroupProducts

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Lib.BR3FiniteCore

/-- Original atom bounds on the retained support control an event of the
new law by its occupied bin count. No original row mass is inverted. -/
theorem event_mass_of_bin_cap {Ω C : Type*} [Fintype Ω] [DecidableEq C]
    (p q : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω)
    (code : Ω → C) (S : Finset Ω) {K N U : ℝ} (hK : 0 ≤ K) (hU : 0 ≤ U)
    (hdom : ∀ ω, q ω ≤ K * p ω)
    (hcap : ∀ ω ∈ S, 0 < q ω → fiberIn p univ code (code ω) ≤ U)
    (hcount : (((S.filter (fun ω => 0 < q ω)).image code).card : ℝ) ≤ N) :
    ∑ ω ∈ S, q ω ≤ K * N * U := by
  classical
  let E := S.filter (fun ω => 0 < q ω)
  let B := E.image code
  have heq : ∑ ω ∈ S, q ω = ∑ ω ∈ E, q ω := by
    rw [sum_filter]
    apply sum_congr rfl
    intro ω _
    by_cases hω : 0 < q ω
    · simp only [ite_eq_left hω]
    · have hz : q ω = 0 := le_antisymm (not_lt.mp hω) (hq ω)
      simp [hz]
  have hmass : ∑ ω ∈ E, p ω ≤ ((B.card : ℕ) : ℝ) * U := by
    calc
      _ ≤ ∑ c ∈ B, fiberIn p univ code c := by
        rw [sum_fiberIn_values]
        apply sum_le_sum_of_subset_of_nonneg
        · intro ω hω
          exact mem_filter.mpr ⟨mem_univ ω, mem_image_of_mem code hω⟩
        · intro ω _ _
          exact hp ω
      _ ≤ ∑ _c ∈ B, U := by
        apply sum_le_sum
        intro c hc
        obtain ⟨ω, hω, rfl⟩ := mem_image.mp hc
        exact hcap ω (mem_filter.mp hω).1 (mem_filter.mp hω).2
      _ = _ := by simp
  rw [heq]
  calc
    _ ≤ K * ∑ ω ∈ E, p ω := by
      rw [mul_sum]
      exact sum_le_sum (fun ω _ => hdom ω)
    _ ≤ K * ((B.card : ℝ) * U) := mul_le_mul_of_nonneg_left hmass hK
    _ ≤ K * (N * U) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hcount hU) hK
    _ = K * N * U := by ring

/-- Average original full-pin caps before normalizing a typical spatial
parent. Its original mass cancels against the retention floor. -/
theorem averaged_original_bin_cap {P V C : Type*} [Fintype P] [Fintype V] [DecidableEq C]
    (p q : P → V → ℝ) (hp : ∀ a k, 0 ≤ p a k) (hq : ∀ a k, 0 ≤ q a k)
    (μ : P → ℝ) (hμ : ∀ a, 0 ≤ μ a) (T : Finset P) (code : P → V → C)
    (event : V → Prop) [DecidablePred event]
    {K N U η : ℝ} (hK : 0 ≤ K) (hN : 0 ≤ N) (hU : 0 ≤ U) (hη : 0 < η)
    (hdom : ∀ a k, q a k ≤ K * p a k)
    (hcap : ∀ a ∈ T, ∀ k, event k → 0 < q a k →
      fiberIn (p a) univ (code a) (code a k) ≤ U * μ a)
    (hcount : ∀ a ∈ T, (((univ.filter (fun k => event k ∧ 0 < q a k)).image (code a)).card : ℝ) ≤ N)
    (hQ : 0 < ∑ a ∈ T, ∑ k, q a k)
    (hret : η * (∑ a ∈ T, μ a) ≤ ∑ a ∈ T, ∑ k, q a k) :
    (∑ a ∈ T, ∑ k ∈ univ.filter event, q a k) / (∑ a ∈ T, ∑ k, q a k) ≤
      (K * N * U) / η := by
  classical
  have hrow (a : P) (ha : a ∈ T) : ∑ k ∈ univ.filter event, q a k ≤ K * N * (U * μ a) := by
    apply event_mass_of_bin_cap (p a) (q a) (hp a) (hq a) (code a) (univ.filter event)
      hK (mul_nonneg hU (hμ a)) (hdom a)
    · intro k hk hqk
      exact hcap a ha k (mem_filter.mp hk).2 hqk
    · simpa only [filter_filter, mem_univ, true_and] using hcount a ha
  have hmass : (∑ a ∈ T, ∑ k ∈ univ.filter event, q a k) ≤ (K * N * U) * ∑ a ∈ T, μ a := by
    calc
      _ ≤ ∑ a ∈ T, K * N * (U * μ a) := sum_le_sum (fun a ha => hrow a ha)
      _ = _ := by simp only [← mul_assoc, ← mul_sum]
  apply (div_le_div_iff₀ hQ hη).mpr
  have h₁ := mul_le_mul_of_nonneg_right hmass hη.le
  have h₂ := mul_le_mul_of_nonneg_left hret (mul_nonneg (mul_nonneg hK hN) hU)
  nlinarith only [h₁, h₂]

end Submission.Obl.br3_affine_block_law_closure_rules
