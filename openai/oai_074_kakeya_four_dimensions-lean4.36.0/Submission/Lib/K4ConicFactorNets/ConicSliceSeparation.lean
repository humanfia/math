/- Adapted from: here:o267
   Session x1028, commit 44cb49b0, Submission/Obl/k4_original_potential_reference_completion/ConicSliceSeparation.lean.
   General conic-factor library export; the proofs are our own. -/
import Submission.Lib.K4ConicFactorNets.ConicResultantSeparation

namespace Submission.Lib.K4ConicFactorNets.ConicFactors

noncomputable section

open Polynomial

lemma supNorm_sub_comm (p q : Polynomial ℝ) : (p-q).supNorm = (q-p).supNorm := by
  apply le_antisymm <;> apply supNorm_le_of_coeff_bound <;> intro i
  · rw [coeff_sub,abs_sub_comm]
    simpa only [coeff_sub] using coeff_abs_le_supNorm (q-p) i
  · rw [coeff_sub,abs_sub_comm]
    simpa only [coeff_sub] using coeff_abs_le_supNorm (p-q) i

set_option maxRecDepth 4096 in
/-- Coefficient separation and genuine conic nondegeneracy manufacture the
large resultant coefficient required by the finite common-slice argument. -/
theorem exists_separated_conic_slice_coefficient :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (b c b' c' : Polynomial ℝ) (K M zeta : ℝ),
      2 ≤ K → 0 ≤ zeta → b.natDegree ≤ 1 → c.natDegree ≤ 2 →
      b'.natDegree ≤ 1 → c'.natDegree ≤ 2 →
      b.supNorm ≤ K → c.supNorm ≤ K → b'.supNorm ≤ K → c'.supNorm ≤ K →
      K⁻¹ ≤ |polynomialBinaryDisc (conicDiscriminant b c)| →
      K⁻¹ ≤ max (b-b').supNorm (c-c').supNorm →
      C₀*(2*K)^140*M^16*zeta < (K⁻¹)^50 →
      ∃ n, M^16*zeta < |(conicResultant b c (b'-b) (c'-c)).coeff n| := by
  obtain ⟨C₀,hC₀,hsep⟩ := exists_conic_resultant_separation
  refine ⟨C₀,hC₀,?_⟩
  intro b c b' c' K M zeta hK hzeta hb hc hb' hc' hbK hcK hb'K hc'K hdisc hdist hbudget
  have hK0 : 0 < K := by linarith only [hK]
  have hK2 : K ≤ 2*K := by linarith only [hK]
  have hB : (b'-b).supNorm ≤ 2*K :=
    (supNorm_sub_le _ _).trans (by linarith only [hb'K,hbK])
  have hC : (c'-c).supNorm ≤ 2*K :=
    (supNorm_sub_le _ _).trans (by linarith only [hc'K,hcK])
  have hdist' : K⁻¹ ≤ max (b'-b).supNorm (c'-c).supNorm := by
    rwa [supNorm_sub_comm b' b,supNorm_sub_comm c' c]
  have hh := hsep b c (b'-b) (c'-c) (2*K) hb hc
    ((natDegree_sub_le _ _).trans (max_le hb' hb))
    ((natDegree_sub_le _ _).trans (max_le hc' hc))
    (by linarith only [hK]) (hbK.trans hK2) (hcK.trans hK2) hB hC
  have hproduct : (K⁻¹)^50 ≤
      (polynomialBinaryDisc (conicDiscriminant b c))^2*
        (max (b'-b).supNorm (c'-c).supNorm)^48 := by
    have hd := (sq_le_sq₀ (inv_nonneg.mpr hK0.le) (abs_nonneg _)).mpr hdisc
    simp only [sq_abs] at hd
    have hv := pow_le_pow_left₀ (inv_nonneg.mpr hK0.le) hdist' 48
    have hm := mul_le_mul hd hv (pow_nonneg (inv_nonneg.mpr hK0.le) _)
      (sq_nonneg (polynomialBinaryDisc (conicDiscriminant b c)))
    simpa only [← pow_add] using hm
  obtain ⟨n,hn⟩ := (conicResultant b c (b'-b) (c'-c)).exists_eq_supNorm
  refine ⟨n,?_⟩
  by_contra! hsmall
  have hnorm : (conicResultant b c (b'-b) (c'-c)).supNorm ≤ M^16*zeta := by
    simpa only [hn,Real.norm_eq_abs] using hsmall
  have hupper := mul_le_mul_of_nonneg_left hnorm (by positivity : 0 ≤ C₀*(2*K)^140)
  have hcontra := hproduct.trans (hh.trans hupper)
  exact (not_lt_of_ge hcontra) (by convert hbudget using 1 <;> ring)

end

end Submission.Lib.K4ConicFactorNets.ConicFactors
