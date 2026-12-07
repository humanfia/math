import Submission.Obl.Quartic__amplify_subsampling.Scalar
import Submission.Obl.Quartic__amplify_subsampling.Averaging

namespace Submission.Obl.Quartic__amplify_subsampling

/-- A half mixture of no amplification and uniform bounded Grover amplification. -/
noncomputable def mixedFactor (M : ℕ) (a : ℕ → ℂ) : ℝ :=
  1 / 2 + (∑ l ∈ Finset.range M, Complex.normSq (a l)) / (2 * (M : ℝ))

theorem mixedFactor_nonneg (M : ℕ) (a : ℕ → ℂ) : 0 ≤ mixedFactor M a := by
  unfold mixedFactor
  have : 0 ≤ ∑ l ∈ Finset.range M, Complex.normSq (a l) :=
    Finset.sum_nonneg (fun l _ => Complex.normSq_nonneg _)
  positivity

theorem recurrence_success_mass (θ : ℝ) (a b : ℕ → ℂ)
    (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (ha : ∀ t, a (t + 1) = (1 - 2 * (Real.sin θ : ℂ) ^ 2) * a t +
      2 * (1 - (Real.sin θ : ℂ) ^ 2) * b t)
    (hb : ∀ t, b (t + 1) = -2 * (Real.sin θ : ℂ) ^ 2 * a t +
      (1 - 2 * (Real.sin θ : ℂ) ^ 2) * b t) (t : ℕ) :
    Complex.normSq (a t) * Real.sin θ ^ 2 =
      Real.sin ((2 * (t : ℝ) + 1) * θ) ^ 2 := by
  have h := congrArg Complex.normSq ((grover_recurrence_trig θ a b ha0 hb0 ha hb t).1)
  simpa only [Complex.normSq_mul, Complex.normSq_ofReal, pow_two] using h

/-- Uniformly bounded Grover lengths have constant success above the threshold. -/
theorem mixed_success_lower {m : ℕ} (hm : 2 ≤ m) {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hthreshold : 1 / (2 * (m : ℝ)) ≤ p)
    (a b : ℕ → ℂ) (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (ha : ∀ t, a (t + 1) = (1 - 2 * (p : ℂ)) * a t + 2 * (1 - (p : ℂ)) * b t)
    (hb : ∀ t, b (t + 1) = -2 * (p : ℂ) * a t + (1 - 2 * (p : ℂ)) * b t) :
    1 / 8 ≤ mixedFactor (Nat.ceil (Real.sqrt (m : ℝ))) a * p := by
  let M := Nat.ceil (Real.sqrt (m : ℝ))
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hM : (0 : ℝ) < M := lt_of_lt_of_le (Real.sqrt_pos.2 hm0) (Nat.le_ceil _)
  have hsum0 : 0 ≤ ∑ l ∈ Finset.range M, Complex.normSq (a l) :=
    Finset.sum_nonneg (fun l _ => Complex.normSq_nonneg _)
  have hnon : 0 ≤ (∑ l ∈ Finset.range M, Complex.normSq (a l)) /
      (2 * (M : ℝ)) * p := by positivity
  by_cases hlarge : 1 / 2 ≤ p
  · unfold mixedFactor
    dsimp [M] at hnon
    nlinarith
  · have hsmall : p ≤ 1 / 2 := le_of_lt (lt_of_not_ge hlarge)
    obtain ⟨θ, hθ, hs, hc⟩ := exists_success_angle hp hp'
    have hpC : (p : ℂ) = (Real.sin θ : ℂ) ^ 2 := by exact_mod_cast hθ.symm
    have hmass : ∀ t, Complex.normSq (a t) * p =
        Real.sin ((2 * (t : ℝ) + 1) * θ) ^ 2 := by
      intro t
      rw [← hθ]
      exact recurrence_success_mass θ a b ha0 hb0 (by simpa [hpC] using ha)
        (by simpa [hpC] using hb) t
    have hcover := grover_angle_coverage hm hs hc (by simpa [hθ] using hthreshold)
      (by simpa [hθ] using hsmall)
    have havg := grover_average_lower θ M hcover.1 hcover.2
    have hsum : (∑ l ∈ Finset.range M, Complex.normSq (a l)) * p =
        ∑ l ∈ Finset.range M, Real.sin ((2 * (l : ℝ) + 1) * θ) ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun l _ => hmass l)
    have hquot : 1 / 8 ≤ (∑ l ∈ Finset.range M, Complex.normSq (a l)) /
        (2 * (M : ℝ)) * p := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 2 * (M : ℝ))]
      rw [hsum]
      linarith
    change 1 / 8 ≤ (1 / 2 + (∑ l ∈ Finset.range M, Complex.normSq (a l)) /
      (2 * (M : ℝ))) * p
    nlinarith

end Submission.Obl.Quartic__amplify_subsampling
