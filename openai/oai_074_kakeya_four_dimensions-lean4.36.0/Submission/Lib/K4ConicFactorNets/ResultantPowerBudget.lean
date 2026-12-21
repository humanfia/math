/- Adapted from: here:o267
   Session x1028, commit 44cb49b0, Submission/Obl/k4_original_potential_reference_completion/ResultantPowerBudget.lean.
   General conic-factor library export; the proofs are our own. -/
import Mathlib

namespace Submission.Lib.K4ConicFactorNets.ConicFactors

noncomputable section

/-- Convert control of the linear-in-Y difference into control of the
entire conic difference. All exponents stay fixed and coefficient-sized
parameters are charged explicitly. -/
theorem exists_resultant_power_budget (K : ℝ) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A alpha b c R : ℝ),
      1 ≤ A → 0 ≤ alpha → alpha ≤ 102400*A^8 →
      0 ≤ b → b ≤ A → 0 ≤ c → c ≤ A → 0 ≤ R →
      alpha*b^24 ≤ K*A^92*R → c^2 ≤ 80*R+2400*A^2*b →
      alpha*(max b c)^48 ≤ C*A^140*R := by
  let U : ℝ := 2^23*80^24*102400
  let V : ℝ := 2^23*2400^24*K
  let C : ℝ := 102400+K+U+V
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro A alpha b c R hA halpha halphaMax hb hbA hc hcA hR hlinear hconstant
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hAR : 0 ≤ A^140*R := mul_nonneg (pow_nonneg hA0 _) hR
  have h102 : 102400 ≤ C := by dsimp only [C]; linarith only [hK,hU,hV]
  have hKC : K ≤ C := by dsimp only [C]; linarith only [hU,hV]
  have hUVC : U+V ≤ C := by dsimp only [C]; linarith only [hK]
  have hmaxA : max b c ≤ A := max_le hbA hcA
  by_cases hR1 : R ≤ 1
  · have hRpow : R^24 ≤ R := by
      have hh := pow_le_pow_of_le_one hR hR1 (show 1 ≤ 24 by norm_num)
      simpa using hh
    have hbpow : b^48 ≤ A^24*b^24 := by
      have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hbA 24) (pow_nonneg hb 24)
      simpa only [← pow_add] using hh
    have hbnd : alpha*b^48 ≤ K*A^140*R := by
      calc
        _ ≤ alpha*(A^24*b^24) := mul_le_mul_of_nonneg_left hbpow halpha
        _ = A^24*(alpha*b^24) := by ring
        _ ≤ A^24*(K*A^92*R) := mul_le_mul_of_nonneg_left hlinear (pow_nonneg hA0 _)
        _ = K*A^116*R := by ring
        _ ≤ K*A^140*R := by
          apply mul_le_mul_of_nonneg_right _ hR
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA (by omega)) hK.le
    have hcpow : c^48 ≤ (2 : ℝ)^23*((80*R)^24+(2400*A^2*b)^24) := by
      have hh := pow_le_pow_left₀ (sq_nonneg c) hconstant 24
      have hh' : c^48 ≤ (80*R+2400*A^2*b)^24 := by simpa only [← pow_mul] using hh
      exact hh'.trans (by simpa using (add_pow_le
        (by positivity : 0 ≤ 80*R) (by positivity : 0 ≤ 2400*A^2*b) 24))
    have ht0 : alpha*R^24 ≤ 102400*A^8*R :=
      (mul_le_mul_of_nonneg_left hRpow halpha).trans
        (mul_le_mul_of_nonneg_right halphaMax hR)
    have hcbnd : alpha*c^48 ≤ (U+V)*A^140*R := by
      calc
        _ ≤ alpha*((2 : ℝ)^23*((80*R)^24+(2400*A^2*b)^24)) :=
          mul_le_mul_of_nonneg_left hcpow halpha
        _ = (2 : ℝ)^23*80^24*(alpha*R^24)+
            (2 : ℝ)^23*2400^24*A^48*(alpha*b^24) := by ring
        _ ≤ (2 : ℝ)^23*80^24*(102400*A^8*R)+
            (2 : ℝ)^23*2400^24*A^48*(K*A^92*R) := by
          gcongr
        _ = U*A^8*R+V*A^140*R := by dsimp only [U,V]; ring
        _ ≤ U*A^140*R+V*A^140*R := by
          apply add_le_add _ le_rfl
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA (by omega)) hU) hR
        _ = _ := by ring
    rcases le_total b c with hbc | hcb
    · rw [max_eq_right hbc]
      exact hcbnd.trans (by nlinarith only [mul_le_mul_of_nonneg_right hUVC hAR])
    · rw [max_eq_left hcb]
      exact hbnd.trans (by nlinarith only [mul_le_mul_of_nonneg_right hKC hAR])
  · have hR1' : 1 ≤ R := le_of_not_ge hR1
    calc
      _ ≤ (102400*A^8)*A^48 := mul_le_mul halphaMax (pow_le_pow_left₀ (le_max_of_le_left hb) hmaxA 48)
        (pow_nonneg (le_max_of_le_left hb) _) (by positivity)
      _ = 102400*A^56 := by ring
      _ ≤ 102400*A^140 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA (by omega)) (by norm_num)
      _ ≤ 102400*A^140*R := le_mul_of_one_le_right (by positivity) hR1'
      _ ≤ C*A^140*R := by nlinarith only [mul_le_mul_of_nonneg_right h102 hAR]

end

end Submission.Lib.K4ConicFactorNets.ConicFactors
