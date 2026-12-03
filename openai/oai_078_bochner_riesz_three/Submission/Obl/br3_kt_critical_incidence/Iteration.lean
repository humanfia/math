import Mathlib

namespace Submission.Obl.br3_kt_critical_incidence

/-- A linear high error and a contracting low error give an arbitrarily small
power loss after finitely many geometric enlargements of the width. -/
theorem high_low_iteration_on {S : Set ℝ} {F : ℝ → ℝ} {δ A K ε a b M : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hA : 0 ≤ A) (hK : 1 < K)
    (hε : 0 ≤ ε) (ha : 0 ≤ a) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (hhigh : 2 * a ≤ M) (hterminal : K * b ≤ M)
    (hcontract : A / K * K ^ (1 - ε) ≤ 1 / 2)
    (hδS : δ ∈ S)
    (hclosed : ∀ R ∈ S, δ ≤ R → K * R ≤ 1 → K * R ∈ S)
    (hrec : ∀ R ∈ S, δ ≤ R → K * R ≤ 1 →
      F R ≤ a * R + (A / K) * F (K * R))
    (hbound : ∀ R ∈ S, F R ≤ b) :
    F δ ≤ M * δ ^ (1 - ε) := by
  have hK0 : 0 < K := by linarith
  have hstep (n : ℕ) : ∀ R : ℝ, R ∈ S → δ ≤ R →
      1 ≤ K * (K ^ n * R) → K ^ n * R ≤ 1 → F R ≤ M * R ^ (1 - ε) := by
    induction n with
    | zero =>
        intro R hRS hδR hlow hR1
        simp only [pow_zero, one_mul] at hlow hR1
        have hR : 0 < R := hδ.trans_le hδR
        have hp : R ≤ R ^ (1 - ε) := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_ge hR hR1 (by linarith : 1 - ε ≤ 1)
        calc
          F R ≤ b := hbound R hRS
          _ ≤ b * (K * R) := le_mul_of_one_le_right hb hlow
          _ = (K * b) * R := by ring
          _ ≤ M * R := mul_le_mul_of_nonneg_right hterminal hR.le
          _ ≤ _ := mul_le_mul_of_nonneg_left hp hM
    | succ n ih =>
        intro R hRS hδR hlow hR1
        have hR : 0 < R := hδ.trans_le hδR
        have hKR : 0 < K * R := mul_pos hK0 hR
        have hKn : 1 ≤ K ^ n := one_le_pow₀ hK.le
        have hKR1 : K * R ≤ 1 := by
          calc
            K * R ≤ K ^ n * (K * R) := le_mul_of_one_le_left hKR.le hKn
            _ = K ^ (n + 1) * R := by rw [pow_succ]; ring
            _ ≤ 1 := hR1
        have hRone : R ≤ 1 := by nlinarith
        have hδKR : δ ≤ K * R := hδR.trans (le_mul_of_one_le_left hR.le hK.le)
        have hlow' : 1 ≤ K * (K ^ n * (K * R)) := by
          convert hlow using 1 <;> rw [pow_succ] <;> ring
        have hR1' : K ^ n * (K * R) ≤ 1 := by
          convert hR1 using 1 <;> rw [pow_succ] <;> ring
        have hi := ih (K * R) (hclosed R hRS hδR hKR1) hδKR hlow' hR1'
        have hp : R ≤ R ^ (1 - ε) := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_ge hR hRone (by linarith : 1 - ε ≤ 1)
        have hh : a * R ≤ (M / 2) * R ^ (1 - ε) :=
          (mul_le_mul_of_nonneg_left hp ha).trans
            (mul_le_mul_of_nonneg_right (by linarith : a ≤ M / 2)
              (Real.rpow_nonneg hR.le _))
        have hl : (A / K) * (M * (K * R) ^ (1 - ε)) ≤
            (M / 2) * R ^ (1 - ε) := by
          rw [Real.mul_rpow hK0.le hR.le]
          calc
            _ = (A / K * K ^ (1 - ε)) * (M * R ^ (1 - ε)) := by ring
            _ ≤ (1 / 2) * (M * R ^ (1 - ε)) :=
              mul_le_mul_of_nonneg_right hcontract (by positivity)
            _ = _ := by ring
        calc
          F R ≤ a * R + (A / K) * F (K * R) := hrec R hRS hδR hKR1
          _ ≤ a * R + (A / K) * (M * (K * R) ^ (1 - ε)) :=
            add_le_add_right (mul_le_mul_of_nonneg_left hi (by positivity)) _
          _ ≤ (M / 2) * R ^ (1 - ε) + (M / 2) * R ^ (1 - ε) := add_le_add hh hl
          _ = _ := by ring
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near ((one_le_div hδ).mpr hδ1) hK
  apply hstep n δ hδS le_rfl
  · rw [pow_succ] at hn'
    have hh := (div_lt_iff₀ hδ).mp hn'
    nlinarith
  · exact (le_div_iff₀ hδ).mp hn

/-- The geometric iteration without restricting the set of allowed widths. -/
theorem high_low_iteration {F : ℝ → ℝ} {δ A K ε a b M : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hA : 0 ≤ A) (hK : 1 < K)
    (hε : 0 ≤ ε) (ha : 0 ≤ a) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (hhigh : 2 * a ≤ M) (hterminal : K * b ≤ M)
    (hcontract : A / K * K ^ (1 - ε) ≤ 1 / 2)
    (hrec : ∀ R : ℝ, δ ≤ R → K * R ≤ 1 →
      F R ≤ a * R + (A / K) * F (K * R))
    (hbound : ∀ R : ℝ, F R ≤ b) :
    F δ ≤ M * δ ^ (1 - ε) := by
  exact high_low_iteration_on (S := Set.univ) hδ hδ1 hA hK hε ha hb hM
    hhigh hterminal hcontract (Set.mem_univ _) (fun _ _ _ _ => Set.mem_univ _)
    (fun R _ => hrec R) (fun R _ => hbound R)

/-- Only the geometric widths are needed for the recurrence. -/
theorem high_low_iteration_on_powers {F : ℝ → ℝ} {δ A K ε a b M : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hA : 0 ≤ A) (hK : 1 < K)
    (hε : 0 ≤ ε) (ha : 0 ≤ a) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (hhigh : 2 * a ≤ M) (hterminal : K * b ≤ M)
    (hcontract : A / K * K ^ (1 - ε) ≤ 1 / 2)
    (hrec : ∀ j : ℕ, K * (K ^ j * δ) ≤ 1 →
      F (K ^ j * δ) ≤ a * (K ^ j * δ) + (A / K) * F (K * (K ^ j * δ)))
    (hbound : ∀ R : ℝ, F R ≤ b) :
    F δ ≤ M * δ ^ (1 - ε) := by
  let S : Set ℝ := {R | ∃ j : ℕ, R = K ^ j * δ}
  apply high_low_iteration_on (S := S) hδ hδ1 hA hK hε ha hb hM
    hhigh hterminal hcontract
  · exact ⟨0, by simp⟩
  · rintro R ⟨j, rfl⟩ _ _
    exact ⟨j + 1, by rw [pow_succ]; ring⟩
  · rintro R ⟨j, rfl⟩ _ hKR
    exact hrec j hKR
  · exact fun R _ => hbound R

end Submission.Obl.br3_kt_critical_incidence
