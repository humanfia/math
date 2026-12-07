import ChallengeDeps

namespace Submission.Helpers

open LeanEval.NumberTheory.ThueSiegelRothProblem

theorem exists_integerPolynomial_of_irrational_algebraic
    (x : ℝ) (h_irr : Irrational x) (h_alg : IsAlgebraic ℤ x) :
    ∃ f : Polynomial ℤ, f ≠ 0 ∧ Polynomial.aeval x f = 0 ∧ 2 ≤ f.natDegree := by
  obtain ⟨f, hf_ne, hf_root⟩ := h_alg
  exact ⟨f, hf_ne, hf_root,
    one_lt_natDegree_of_irrational_root x f h_irr hf_ne hf_root⟩

private theorem exists_pos_le_one_lt_of_finite
    {α : Type*} {s : Set α} {f : α → ℝ} (hs : s.Finite)
    (hf : ∀ a ∈ s, 0 < f a) :
    ∃ C : ℝ, 0 < C ∧ C ≤ 1 ∧ ∀ a ∈ s, C < f a := by
  classical
  induction s, hs using Set.Finite.induction_on with
  | empty =>
      refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
      simp
  | @insert a s ha hs ih =>
      have hfa : 0 < f a := hf a (Set.mem_insert a s)
      have hfs : ∀ b ∈ s, 0 < f b := by
        intro b hb
        exact hf b (Set.mem_insert_of_mem a hb)
      obtain ⟨C, hC_pos, hC_one, hC_lt⟩ := ih hfs
      refine ⟨min (C / 2) (f a / 2), ?_, ?_, ?_⟩
      · exact lt_min (by linarith) (by linarith)
      · calc
          min (C / 2) (f a / 2) ≤ C / 2 := min_le_left _ _
          _ ≤ C := by linarith
          _ ≤ 1 := hC_one
      · intro b hb
        rcases hb with (hba | hb)
        · have hlt : min (C / 2) (f a / 2) < f a := by
            calc
              min (C / 2) (f a / 2) ≤ f a / 2 := min_le_right _ _
              _ < f a := by linarith
          simpa [hba] using hlt
        · calc
            min (C / 2) (f a / 2) ≤ C / 2 := min_le_left _ _
            _ < C := by linarith
            _ < f b := hC_lt b hb

theorem isDiophantine_of_finite_approximation_pairs
    (x : ℝ) (h_irr : Irrational x)
    (h_finite : ∀ ε : ℝ, 0 < ε →
      Set.Finite {z : ℤ × ℤ | 0 < z.2 ∧
        |x - (z.1 : ℝ) / (z.2 : ℝ)| ≤
          1 / (z.2 : ℝ) ^ ((2 : ℝ) + ε)}) :
    IsDiophantine x := by
  rw [IsDiophantine]
  intro ε hε
  let exceptional : Set (ℤ × ℤ) := {z | 0 < z.2 ∧
    |x - (z.1 : ℝ) / (z.2 : ℝ)| ≤
      1 / (z.2 : ℝ) ^ ((2 : ℝ) + ε)}
  have exceptional_finite : exceptional.Finite := by
    simpa [exceptional] using h_finite ε hε
  have scaled_error_pos : ∀ z ∈ exceptional,
      0 < (z.2 : ℝ) ^ ((2 : ℝ) + ε) *
        |x - (z.1 : ℝ) / (z.2 : ℝ)| := by
    intro z hz
    have hz' : 0 < z.2 ∧
        |x - (z.1 : ℝ) / (z.2 : ℝ)| ≤
          1 / (z.2 : ℝ) ^ ((2 : ℝ) + ε) := by
      simpa [exceptional] using hz
    have hq_real : 0 < (z.2 : ℝ) := by
      exact_mod_cast hz'.1
    have hpow_pos : 0 < (z.2 : ℝ) ^ ((2 : ℝ) + ε) :=
      Real.rpow_pos_of_pos hq_real _
    have herror_pos : 0 < |x - (z.1 : ℝ) / (z.2 : ℝ)| :=
      abs_pos.mpr (sub_ne_zero.mpr (h_irr.ne_rational z.1 z.2))
    exact mul_pos hpow_pos herror_pos
  obtain ⟨C, hC_pos, hC_one, hC_exceptional⟩ :=
    exists_pos_le_one_lt_of_finite exceptional_finite scaled_error_pos
  refine ⟨C, hC_pos, ?_⟩
  intro p q hq
  have hq_real : 0 < (q : ℝ) := by
    exact_mod_cast hq
  have hpow_pos : 0 < (q : ℝ) ^ ((2 : ℝ) + ε) :=
    Real.rpow_pos_of_pos hq_real _
  by_cases hpq : (p, q) ∈ exceptional
  · apply (div_lt_iff₀ hpow_pos).2
    simpa [mul_comm] using hC_exceptional (p, q) hpq
  · have hnot_le : ¬ |x - (p : ℝ) / (q : ℝ)| ≤
        1 / (q : ℝ) ^ ((2 : ℝ) + ε) := by
      intro herror
      apply hpq
      exact ⟨hq, herror⟩
    have hone_lt : 1 / (q : ℝ) ^ ((2 : ℝ) + ε) <
        |x - (p : ℝ) / (q : ℝ)| := lt_of_not_ge hnot_le
    exact lt_of_le_of_lt
      ((div_le_div_iff_of_pos_right hpow_pos).2 hC_one) hone_lt

end Submission.Helpers
