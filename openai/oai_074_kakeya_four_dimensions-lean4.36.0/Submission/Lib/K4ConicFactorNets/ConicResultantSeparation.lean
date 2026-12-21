/- Adapted from: here:o267
   Session x1028, commit 44cb49b0, Submission/Obl/k4_original_potential_reference_completion/ConicResultantSeparation.lean.
   General conic-factor library export; the proofs are our own. -/
import Submission.Lib.K4ConicFactorNets.QuadraticResultant
import Submission.Lib.K4ConicFactorNets.ResultantPowerBudget

namespace Submission.Lib.K4ConicFactorNets.ConicFactors

noncomputable section

open Polynomial

lemma polynomialBinaryDisc_abs_le (p : Polynomial ℝ) {H : ℝ} (hH : 0 ≤ H)
    (hp : p.supNorm ≤ H) : |polynomialBinaryDisc p| ≤ 5*H^2 := by
  have hc (i : ℕ) : |p.coeff i| ≤ H := (coeff_abs_le_supNorm p i).trans hp
  have h1 : p.coeff 1^2 ≤ H^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (p.coeff 1)) hH).mpr (hc 1)
  have h02 : |p.coeff 0*p.coeff 2| ≤ H^2 := by
    rw [abs_mul]
    have hh := mul_le_mul (hc 0) (hc 2) (abs_nonneg _) hH
    nlinarith only [hh]
  change |p.coeff 1^2-4*p.coeff 0*p.coeff 2| ≤ _
  calc
    _ ≤ |p.coeff 1^2| + |4*p.coeff 0*p.coeff 2| := abs_sub _ _
    _ = p.coeff 1^2+4*|p.coeff 0*p.coeff 2| := by
      rw [abs_of_nonneg (sq_nonneg (p.coeff 1)),mul_assoc,abs_mul]
      norm_num
    _ ≤ _ := by nlinarith only [h1,h02]

lemma conicDiscriminant_supNorm_le (b c : Polynomial ℝ) {A : ℝ}
    (hb : b.natDegree ≤ 1) (hA : 1 ≤ A) (hbA : b.supNorm ≤ A) (hcA : c.supNorm ≤ A) :
    (conicDiscriminant b c).supNorm ≤ 8*A^2 := by
  have hbb := supNorm_mul_upper b b 1 1 hb hb
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at hbb
  have hb2 := mul_le_mul hbA hbA b.supNorm_nonneg (zero_le_one.trans hA)
  have h4c := supNorm_C_mul_le 4 c
  norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h4c
  have hsum := supNorm_sub_le (b^2) (Polynomial.C 4*c)
  change (b^2-Polynomial.C 4*c).supNorm ≤ _
  rw [pow_two] at hsum ⊢
  nlinarith only [hbb,hb2,h4c,hsum,hcA,mul_nonneg (sub_nonneg.mpr hA) (zero_le_one.trans hA)]

/-- The constant-in-Y difference is controlled by the same resultant and
by its linear-in-Y difference. Multiplication's lower estimate prevents
coefficient cancellation in the squared constant term. -/
lemma constant_difference_bound (b c B C : Polynomial ℝ) {A : ℝ}
    (hb : b.natDegree ≤ 1) (hc : c.natDegree ≤ 2)
    (hB : B.natDegree ≤ 1) (hC : C.natDegree ≤ 2)
    (hA : 0 ≤ A) (hbA : b.supNorm ≤ A) (hcA : c.supNorm ≤ A)
    (hBA : B.supNorm ≤ A) (hCA : C.supNorm ≤ A) :
    C.supNorm^2 ≤ 80*(conicResultant b c B C).supNorm+2400*A^2*B.supNorm := by
  have hbB := supNorm_mul_upper b B 1 1 hb hB
  have hbBC := supNorm_mul_upper (b*B) C 2 2
    ((natDegree_mul_le).trans (by omega)) hC
  have hBB := supNorm_mul_upper B B 1 1 hB hB
  have hcBB := supNorm_mul_upper c (B^2) 2 2 hc
    ((natDegree_pow_le).trans (by omega))
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at hbB hbBC hBB hcBB
  have hBn := B.supNorm_nonneg
  have hCn := C.supNorm_nonneg
  have hBsqn := (B^2).supNorm_nonneg
  have hbB' : (b*B).supNorm ≤ 3*A*B.supNorm := hbB.trans (by gcongr)
  have h1 : (b*B*C).supNorm ≤ 15*A^2*B.supNorm := by
    calc
      _ ≤ 5*(b*B).supNorm*C.supNorm := hbBC
      _ ≤ 5*(3*A*B.supNorm)*A := by gcongr
      _ = _ := by ring
  have h2 : (c*B^2).supNorm ≤ 15*A^2*B.supNorm := by
    have hB2 : B.supNorm*B.supNorm ≤ A*B.supNorm :=
      mul_le_mul_of_nonneg_right hBA B.supNorm_nonneg
    have hBB' : (B^2).supNorm ≤ 3*(A*B.supNorm) := by
      rw [pow_two]
      nlinarith only [hBB,hB2]
    calc
      _ ≤ 5*c.supNorm*(B^2).supNorm := hcBB
      _ ≤ 5*A*(3*(A*B.supNorm)) := by gcongr
      _ = _ := by ring
  have hrearr : C^2 = conicResultant b c B C+b*B*C-c*B^2 := by
    dsimp only [conicResultant]
    ring
  have hsum : (C^2).supNorm ≤ (conicResultant b c B C).supNorm+
      (b*B*C).supNorm+(c*B^2).supNorm := by
    rw [hrearr]
    exact (supNorm_sub_le _ _).trans (add_le_add (supNorm_add_le _ _) le_rfl)
  have hlower := supNorm_mul_lower C C 2 2 hC hC
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat,pow_succ,pow_zero,mul_one] at hlower
  rw [← pow_two C] at hlower
  nlinarith only [hlower,hsum,h1,h2]

/-- Separated bounded nonsingular conics have a resultant coefficient of
fixed-power size. The exponent and constant do not depend on the conics. -/
theorem exists_conic_resultant_separation :
    ∃ K : ℝ, 0 < K ∧ ∀ (b c B C : Polynomial ℝ) (A : ℝ),
      b.natDegree ≤ 1 → c.natDegree ≤ 2 → B.natDegree ≤ 1 → C.natDegree ≤ 2 →
      1 ≤ A → b.supNorm ≤ A → c.supNorm ≤ A → B.supNorm ≤ A → C.supNorm ≤ A →
      (polynomialBinaryDisc (conicDiscriminant b c))^2*(max B.supNorm C.supNorm)^48 ≤
        K*A^140*(conicResultant b c B C).supNorm := by
  obtain ⟨K,hK,hlinear⟩ := exists_resultant_linear_stability
  obtain ⟨C₀,hC₀,hbudget⟩ := exists_resultant_power_budget K hK
  refine ⟨C₀,hC₀,?_⟩
  intro b c B C A hb hc hB hC hA hbA hcA hBA hCA
  have hD := conicDiscriminant_supNorm_le b c hb hA hbA hcA
  have hdisc := polynomialBinaryDisc_abs_le (conicDiscriminant b c) (by positivity) hD
  have halpha : (polynomialBinaryDisc (conicDiscriminant b c))^2 ≤ 102400*A^8 := by
    have hh := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 5*(8*A^2)^2)).mpr hdisc
    simp only [sq_abs] at hh
    nlinarith only [hh]
  exact hbudget A ((polynomialBinaryDisc (conicDiscriminant b c))^2) B.supNorm C.supNorm
    (conicResultant b c B C).supNorm hA (sq_nonneg _) halpha B.supNorm_nonneg hBA
    C.supNorm_nonneg hCA (conicResultant b c B C).supNorm_nonneg
    (hlinear b c B C A hb hc hB hC hA hbA hcA hBA hCA)
    (constant_difference_bound b c B C hb hc hB hC (zero_le_one.trans hA) hbA hcA hBA hCA)

end

end Submission.Lib.K4ConicFactorNets.ConicFactors
