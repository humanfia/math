import Submission.Obl.Quartic__amplify_subsampling.TrialAnalysis

namespace Submission.Obl.Quartic__amplify_subsampling

/-- A uniform tag encodes the half choice between zero iterations and a bounded length. -/
def trialLength {M : ℕ} (j : Bool × Fin M) : ℕ := if j.1 then j.2.val else 0

noncomputable def trialAmplitude (M : ℕ) : ℂ := (Real.sqrt (1 / (2 * (M : ℝ))) : ℝ)

theorem trialAmplitude_normSq (M : ℕ) :
    Complex.normSq (trialAmplitude M) = 1 / (2 * (M : ℝ)) := by
  rw [trialAmplitude, Complex.normSq_ofReal, Real.mul_self_sqrt (by positivity)]

theorem trialAmplitude_normalized {M : ℕ} (hM : 0 < M) :
    (∑ _j : Bool × Fin M, Complex.normSq (trialAmplitude M)) = 1 := by
  rw [trialAmplitude_normSq]
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hM)
  simp [Fintype.card_prod]
  field_simp

theorem trial_weighted_factor {M : ℕ} (hM : 0 < M) (a : ℕ → ℂ) (ha0 : a 0 = 1) :
    (∑ j : Bool × Fin M, Complex.normSq (trialAmplitude M) *
      Complex.normSq (a (trialLength j))) = mixedFactor M a := by
  rw [Fintype.sum_prod_type]
  simp only [trialLength, trialAmplitude_normSq, Fintype.sum_bool, Bool.false_eq_true,
    ↓reduceIte, ha0, Complex.normSq_one, mul_one]
  rw [← Finset.mul_sum]
  simp_rw [show (∑ i : Fin M, Complex.normSq (a i.val)) =
    ∑ l ∈ Finset.range M, Complex.normSq (a l) from
      Fin.sum_univ_eq_sum_range (fun l : ℕ => Complex.normSq (a l)) M]
  unfold mixedFactor
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hM)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

theorem trialLength_cost_bound {M c : ℕ} (j : Bool × Fin M) :
    (2 * trialLength j + 1) * c ≤ 2 * M * c := by
  have hM : 0 < M := Nat.pos_of_ne_zero (Fin.neZero j.2).out
  have hj : trialLength j < M := by
    unfold trialLength
    split_ifs
    · exact j.2.isLt
    · exact hM
  exact Nat.mul_le_mul_right c (by omega)

end Submission.Obl.Quartic__amplify_subsampling
