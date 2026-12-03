/- Adapted from: here:o267
   Session x1028, commit 44cb49b0, Submission/Obl/k4_original_potential_reference_completion/QuadraticResultant.lean.
   General conic-factor library export; the proofs are our own. -/
import Submission.Lib.K4ConicFactorNets.PolynomialSquareStability

namespace Submission.Lib.K4ConicFactorNets.ConicFactors

noncomputable section

open Polynomial

/-- Resultant of `Y²+b(X)Y+c(X)` and its linear difference `B(X)Y+C(X)`. -/
def conicResultant (b c B C : Polynomial ℝ) : Polynomial ℝ := C^2-b*B*C+c*B^2

def conicDiscriminant (b c : Polynomial ℝ) : Polynomial ℝ := b^2-Polynomial.C 4*c

def completedLinearDifference (b B C : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.C 2*C-b*B

lemma completed_resultant_identity (b c B C : Polynomial ℝ) :
    (completedLinearDifference b B C)^2-conicDiscriminant b c*B^2 =
      Polynomial.C 4*conicResultant b c B C := by
  simp only [completedLinearDifference,conicDiscriminant,conicResultant]
  simp only [map_ofNat]
  ring

lemma natDegree_conicDiscriminant (b c : Polynomial ℝ)
    (hb : b.natDegree ≤ 1) (hc : c.natDegree ≤ 2) :
    (conicDiscriminant b c).natDegree ≤ 2 := by
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · exact (natDegree_pow_le).trans (by omega)
  · exact (natDegree_C_mul_le _ _).trans hc

lemma natDegree_completedLinearDifference (b B C : Polynomial ℝ)
    (hb : b.natDegree ≤ 1) (hB : B.natDegree ≤ 1) (hC : C.natDegree ≤ 2) :
    (completedLinearDifference b B C).natDegree ≤ 2 := by
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · exact (natDegree_C_mul_le _ _).trans hC
  · exact (natDegree_mul_le).trans (by omega)

lemma natDegree_conicResultant (b c B C : Polynomial ℝ)
    (hb : b.natDegree ≤ 1) (hc : c.natDegree ≤ 2)
    (hB : B.natDegree ≤ 1) (hC : C.natDegree ≤ 2) :
    (conicResultant b c B C).natDegree ≤ 4 := by
  apply (natDegree_add_le _ _).trans
  apply max_le
  · apply (natDegree_sub_le _ _).trans
    apply max_le
    · exact (natDegree_pow_le).trans (by omega)
    · exact (natDegree_mul_le).trans (by have := natDegree_mul_le (p := b) (q := B); omega)
  · exact (natDegree_mul_le).trans (by have := natDegree_pow_le (p := B) (n := 2); omega)

/-- Fixed-power resultant separation in the coefficient of `Y` of the
linear difference. This is the only place the nonsquare geometry enters. -/
theorem exists_resultant_linear_stability :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (b c B C : Polynomial ℝ) (A : ℝ),
      b.natDegree ≤ 1 → c.natDegree ≤ 2 → B.natDegree ≤ 1 → C.natDegree ≤ 2 →
      1 ≤ A → b.supNorm ≤ A → c.supNorm ≤ A → B.supNorm ≤ A → C.supNorm ≤ A →
      (polynomialBinaryDisc (conicDiscriminant b c))^2*B.supNorm^24 ≤
        C₀*A^92*(conicResultant b c B C).supNorm := by
  obtain ⟨K,hK,hstable⟩ := exists_polynomial_nonsquare_stability
  refine ⟨K*8^46*4, by positivity, ?_⟩
  intro b c B C A hb hc hB hC hA hbA hcA hBA hCA
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hA2 : A ≤ A^2 := by nlinarith
  have hbb : (b^2).supNorm ≤ 3*A^2 := by
    have hh := supNorm_mul_upper b b 1 1 hb hb
    have hprod := mul_le_mul hbA hbA b.supNorm_nonneg hA0
    norm_num only [Nat.reduceAdd, Nat.cast_ofNat] at hh
    rw [pow_two]
    nlinarith only [hh,hprod]
  have hbB : (b*B).supNorm ≤ 3*A^2 := by
    have hh := supNorm_mul_upper b B 1 1 hb hB
    have hprod := mul_le_mul hbA hBA B.supNorm_nonneg hA0
    norm_num only [Nat.reduceAdd, Nat.cast_ofNat] at hh
    nlinarith only [hh,hprod]
  have h2C : (Polynomial.C 2*C).supNorm ≤ 2*A := by
    have hh := supNorm_C_mul_le 2 C
    norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hh
    nlinarith only [hh,hCA]
  have h4c : (Polynomial.C 4*c).supNorm ≤ 4*A := by
    have hh := supNorm_C_mul_le 4 c
    norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hh
    nlinarith only [hh,hcA]
  have hS : (completedLinearDifference b B C).supNorm ≤ 8*A^2 := by
    have hh := supNorm_sub_le (Polynomial.C 2*C) (b*B)
    change (Polynomial.C 2*C-b*B).supNorm ≤ _
    nlinarith only [hh,h2C,hbB,hA2]
  have hD : (conicDiscriminant b c).supNorm ≤ 8*A^2 := by
    have hh := supNorm_sub_le (b^2) (Polynomial.C 4*c)
    change (b^2-Polynomial.C 4*c).supNorm ≤ _
    nlinarith only [hh,hbb,h4c,hA2]
  have hBA' : B.supNorm ≤ 8*A^2 := by nlinarith only [hBA,hA2]
  have hA' : 1 ≤ 8*A^2 := by nlinarith only [hA,hA2]
  have hh := hstable (completedLinearDifference b B C) (conicDiscriminant b c) B (8*A^2)
    (natDegree_completedLinearDifference b B C hb hB hC) (natDegree_conicDiscriminant b c hb hc)
    hB hA' hS hD hBA'
  have hF : ((completedLinearDifference b B C)^2-conicDiscriminant b c*B^2).supNorm ≤
      4*(conicResultant b c B C).supNorm := by
    rw [completed_resultant_identity]
    simpa only [abs_of_pos (by norm_num : (0 : ℝ) < 4)] using supNorm_C_mul_le 4 (conicResultant b c B C)
  calc
    _ ≤ K*(8*A^2)^46*((completedLinearDifference b B C)^2-conicDiscriminant b c*B^2).supNorm := hh
    _ ≤ K*(8*A^2)^46*(4*(conicResultant b c B C).supNorm) := by gcongr
    _ = _ := by ring

end

end Submission.Lib.K4ConicFactorNets.ConicFactors
