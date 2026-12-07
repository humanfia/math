import Submission.Obl.br3_isotropic_uniform_rate_gap.Replicas

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Obl.br3_isotropic_uniform_rate_gap

/-- A single column likelihood trim replaces the named label comparison
by the actual retained label marginal. The point comparison stays fixed. -/
theorem exists_column_core {P V : Type*} [Fintype P] [Fintype V]
    (p : P → V → ℝ) (hp : ∀ x v, 0 ≤ p x v) (hp1 : ∑ x, ∑ v, p x v = 1)
    (μ : P → ℝ) (hμ : ∀ x, 0 ≤ μ x) (ν : V → ℝ) (hν : ∀ v, 0 ≤ ν v)
    (hν1 : ∑ v, ν v = 1) {K : ℝ} (hK : 0 ≤ K)
    (hpair : ∀ x v, p x v ≤ K * μ x * ν v) :
    ∃ q : P → V → ℝ,
      (∀ x v, 0 ≤ q x v) ∧ (∑ x, ∑ v, q x v) = 1 ∧
      (∀ x v, q x v ≤ 2 * p x v) ∧
      (∀ x v, 0 < q x v → 0 < p x v) ∧
      ∀ x v, q x v ≤ (4 * K) * μ x * (∑ y, q y v) := by
  classical
  let r := fun v => ∑ x, p x v
  have hr (v : V) : 0 ≤ r v := sum_nonneg (fun x _ => hp x v)
  have hr1 : ∑ v, r v = 1 := by
    change ∑ v, ∑ x, p x v = 1
    rw [sum_comm]
    exact hp1
  let B := univ.filter (fun v => 4 * r v < ν v)
  let G := univ.filter (fun v => ν v ≤ 4 * r v)
  let M := ∑ v ∈ G, r v
  have hbad : ∑ v ∈ B, r v ≤ 1 / 4 := by
    apply small_likelihood_mass r ν (by norm_num : (0 : ℝ) < 4) hν1 B
      (fun v hv => ?_) hν
    apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    have h := (mem_filter.mp hv).2
    nlinarith
  have hsplit : M + ∑ v ∈ B, r v = 1 := by
    have h := sum_filter_add_sum_filter_not univ (fun v => ν v ≤ 4 * r v) r
    simpa only [not_le, G, B, M, hr1] using h
  have hMlower : 3 / 4 ≤ M := by linarith
  have hM : 0 < M := by linarith
  let q := fun x v => if v ∈ G then p x v / M else 0
  have hq (x : P) (v : V) : 0 ≤ q x v := by
    dsimp [q]
    split_ifs
    · exact div_nonneg (hp x v) hM.le
    · exact le_rfl
  have hcol (v : V) : ∑ x, q x v = if v ∈ G then r v / M else 0 := by
    by_cases hv : v ∈ G
    · simp only [q, ite_eq_left hv, ← sum_div, r]
    · simp only [q, ite_eq_right hv, sum_const_zero]
  have hq1 : ∑ x, ∑ v, q x v = 1 := by
    rw [sum_comm]
    simp_rw [hcol]
    rw [← sum_filter, ← sum_div]
    simpa [M] using div_self hM.ne'
  have hdom (x : P) (v : V) : q x v ≤ 2 * p x v := by
    by_cases hv : v ∈ G
    · simp only [q, ite_eq_left hv]
      apply (div_le_iff₀ hM).mpr
      nlinarith [hp x v]
    · simp only [q, ite_eq_right hv]
      exact mul_nonneg (by norm_num) (hp x v)
  refine ⟨q, hq, hq1, hdom, ?_, ?_⟩
  · intro x v hv
    exact pos_of_mul_pos_right (hv.trans_le (hdom x v)) (by norm_num : (0 : ℝ) ≤ 2)
  · intro x v
    by_cases hv : v ∈ G
    · have href := (mem_filter.mp hv).2
      rw [hcol]
      simp only [q, ite_eq_left hv]
      calc
        _ ≤ (K * μ x * ν v) / M := div_le_div_of_nonneg_right (hpair x v) hM.le
        _ ≤ (K * μ x * (4 * r v)) / M := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left href (mul_nonneg hK (hμ x))) hM.le
        _ = (4 * K) * μ x * (r v / M) := by ring
    · rw [hcol]
      simp only [q, ite_eq_right hv, mul_zero, le_refl]

/-- The transposed version restores the actual point marginal before
independent label replicas are sampled. -/
theorem exists_row_core {P V : Type*} [Fintype P] [Fintype V]
    (p : P → V → ℝ) (hp : ∀ x v, 0 ≤ p x v) (hp1 : ∑ x, ∑ v, p x v = 1)
    (μ : P → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    (ν : V → ℝ) (hν : ∀ v, 0 ≤ ν v) {K : ℝ} (hK : 0 ≤ K)
    (hpair : ∀ x v, p x v ≤ K * μ x * ν v) :
    ∃ q : P → V → ℝ,
      (∀ x v, 0 ≤ q x v) ∧ (∑ x, ∑ v, q x v) = 1 ∧
      (∀ x v, q x v ≤ 2 * p x v) ∧
      (∀ x v, 0 < q x v → 0 < p x v) ∧
      ∀ x v, q x v ≤ (4 * K) * (∑ w, q x w) * ν v := by
  obtain ⟨q, hq, hq1, hdom, hsupp, hprod⟩ := exists_column_core
    (fun v x => p x v) (fun v x => hp x v) (by rw [sum_comm]; exact hp1)
    ν hν μ hμ hμ1 hK (fun v x => by simpa only [mul_right_comm] using hpair x v)
  refine ⟨fun x v => q v x, (fun x v => hq v x), ?_, (fun x v => hdom v x),
    (fun x v => hsupp v x), ?_⟩
  · rw [sum_comm]
    exact hq1
  · intro x v
    simpa only [mul_right_comm] using hprod v x

end Submission.Obl.br3_affine_block_law_closure_rules
