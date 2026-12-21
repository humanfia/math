import Submission.Lib.K4PotentialPlaneMenus.DominantPolynomialLayer
import Submission.Lib.K4PotentialPlaneMenus.HomogeneousTimeSliceNorming
import Submission.Obl.k4_profile_adapted_degree_reduction.NativeDiscoveryWitnesses

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MvPolynomial
open Submission.Lib.K4ChartLifting Submission.Lib.K4PotentialPlaneMenus Submission.Lib.K4CubicTests

noncomputable section

/-- The homogeneous affine-row coefficient is the formal directional
jet divided by its positive factorial. -/
theorem eval_jet_mul_factorial (P : MvPolynomial (Fin 3) ℝ)
    (z dir : Fin 3 → ℝ) (k : ℕ) :
    eval dir (AllOrderJets.jet P z k)*(k.factorial : ℝ) =
      eval z ((polynomialDirectionalDerivative dir)^[k] P) := by
  have hh := PotentialThirdJets.iteratedDeriv_eval_affine P z dir k 0
  have hfun : (fun s => eval (fun i => z i+s*dir i) P) =
      (fun s => (lineRestrR P z dir).eval s) := by
    funext s
    exact (eval_lineRestrR P z dir s).symm
  rw [hfun,iteratedDeriv_polynomial_eval] at hh
  dsimp only at hh
  rw [← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_iterate_derivative] at hh
  simpa only [AllOrderJets.eval_jet,zero_add,Nat.descFactorial_self,nsmul_eq_mul,
    zero_mul,mul_zero,add_zero,mul_comm] using hh

theorem abs_eval_jet_le_formal (P : MvPolynomial (Fin 3) ℝ)
    (z dir : Fin 3 → ℝ) (k : ℕ) :
    |eval dir (AllOrderJets.jet P z k)| ≤
      |eval z ((polynomialDirectionalDerivative dir)^[k] P)| := by
  rw [← eval_jet_mul_factorial,abs_mul,
    abs_of_pos (show (0 : ℝ) < (k.factorial : ℝ) by exact_mod_cast Nat.factorial_pos k)]
  have hf : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  nlinarith [abs_nonneg (eval dir (AllOrderJets.jet P z k))]

/-- Fixed-degree projective norming normalizes any nonzero homogeneous
layer without making its coefficient bound depend on its original mass. -/
theorem exists_homogeneous_direction_normalization (q : ℕ) :
    ∃ Cnorm : ℝ, 1 ≤ Cnorm ∧ ∀ (k : ℕ), k ≤ q →
      ∀ H : MvPolynomial (Fin 3) ℝ, H.IsHomogeneous k → 0 < coeffL1 H →
      let Pk := (Cnorm/coeffL1 H) • H
      Pk.totalDegree ≤ q ∧ (∀ m, |Pk.coeff m| ≤ Cnorm) ∧
      ∃ omega : Fin 3 → ℝ, omega 0 = 1 ∧ |omega 1| ≤ 1 ∧ |omega 2| ≤ 1 ∧
        1 ≤ |eval omega Pk| := by
  obtain ⟨Ch,hCh,hNorm⟩ := HomogeneousTimeSliceNorming.homogeneous_coefficients_from_time_one q
  let Ch' := max 1 Ch
  let Cnorm := 2*((q : ℝ)+1)^3*Ch'
  have hCh' : 1 ≤ Ch' := le_max_left _ _
  have hCnorm : 1 ≤ Cnorm := by
    have hq : 1 ≤ ((q : ℝ)+1)^3 :=
      one_le_pow₀ (show 1 ≤ (q : ℝ)+1 by linarith [Nat.cast_nonneg (α := ℝ) q])
    dsimp only [Cnorm]
    nlinarith
  have hC0 : 0 < Cnorm := zero_lt_one.trans_le hCnorm
  refine ⟨Cnorm,hCnorm,?_⟩
  intro k hk H hH hMass
  dsimp only
  have hfactor : 0 < Cnorm/coeffL1 H := div_pos hC0 hMass
  have hLarge : ∃ v ∈ Icc (0 : Fin 2 → ℝ) 1,
      coeffL1 H/Cnorm < |eval ![1,v 0,v 1] H| := by
    by_contra hn
    push Not at hn
    have hE : 0 ≤ coeffL1 H/Cnorm := div_nonneg hMass.le hC0.le
    have hc := hNorm k hk H hH _ hE hn
    have hc' m : |H.coeff m| ≤ Ch'*(coeffL1 H/Cnorm) :=
      (hc m).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hE)
    have hh := coeffL1_le_of_coeff_le H (hH.totalDegree_le.trans hk) _ hc'
    have hbound : coeffL1 H ≤ ((q : ℝ)+1)^3*(Ch'*(coeffL1 H/Cnorm)) := by
      simpa only [Nat.cast_pow,Nat.cast_add,Nat.cast_one] using hh
    have heq : ((q : ℝ)+1)^3*(Ch'*(coeffL1 H/Cnorm)) = coeffL1 H/2 := by
      dsimp only [Cnorm]
      field_simp
    rw [heq] at hbound
    linarith
  obtain ⟨v,hv,hLarge⟩ := hLarge
  refine ⟨(totalDegree_smul_le _ _).trans (hH.totalDegree_le.trans hk),?_,
    ![1,v 0,v 1],rfl,?_,?_,?_⟩
  · intro m
    simp only [coeff_smul,smul_eq_mul,abs_mul,abs_of_pos hfactor]
    calc
      _ ≤ (Cnorm/coeffL1 H)*coeffL1 H :=
        mul_le_mul_of_nonneg_left (abs_coeff_le_coeffL1 H m) hfactor.le
      _ = Cnorm := div_mul_cancel₀ _ hMass.ne'
  · exact abs_le.mpr ⟨(by norm_num : (-1:ℝ) ≤ 0).trans (hv.1 0),hv.2 0⟩
  · exact abs_le.mpr ⟨(by norm_num : (-1:ℝ) ≤ 0).trans (hv.1 1),hv.2 1⟩
  · rw [MvPolynomial.smul_eval,abs_mul,abs_of_pos hfactor]
    have hh := mul_lt_mul_of_pos_left hLarge hfactor
    have heq : (Cnorm/coeffL1 H)*(coeffL1 H/Cnorm) = 1 := by field_simp
    rw [heq] at hh
    exact hh.le

/-- One fixed nonzero velocity polynomial is valid at every genuine
row-jet witness, even when the top homogeneous layer is negligible.
The dominant layer and jet remainder are supplied by IMPORTED lib. -/
theorem exists_normalized_velocity_polynomial (q : ℕ) :
    ∃ Cnorm : ℝ, 1 ≤ Cnorm ∧ ∀ P : MvPolynomial (Fin 3) ℝ,
      P.totalDegree ≤ q → ∀ T : ℝ, 1 ≤ T →
      0 < coeffL1 (PlaneTailTransport.higherPart P) →
      ∃ k : ℕ, 3 ≤ k ∧ k ≤ q ∧ ∃ Pk : MvPolynomial (Fin 3) ℝ,
        Pk.totalDegree ≤ q ∧ (∀ m, |Pk.coeff m| ≤ Cnorm) ∧
        (∃ omega : Fin 3 → ℝ, omega 0 = 1 ∧ |omega 1| ≤ 1 ∧ |omega 2| ≤ 1 ∧
          1 ≤ |eval omega Pk|) ∧
        ∀ (z dir : Fin 3 → ℝ) (B R E : ℝ), 0 ≤ B → 1 ≤ R → 0 ≤ E →
          (∀ i, |z i| ≤ B) → (∀ i, |dir i| ≤ R) →
          |eval dir (AllOrderJets.jet P z k)| ≤ E →
          |eval dir Pk| ≤ Cnorm*((q : ℝ)+1)^3*
            (T^q*E/coeffL1 (PlaneTailTransport.higherPart P)+(1+B)^q*R^q/T) := by
  obtain ⟨Cnorm,hC,hNormalize⟩ := exists_homogeneous_direction_normalization q
  refine ⟨Cnorm,hC,?_⟩
  intro P hP T hT hMass
  obtain ⟨k,hk3,hkq,hMk,hDominant,hTail⟩ :=
    GlobalJetControl.exists_dominant_polynomial_layer P hP hT hMass
  let H := homogeneousComponent k P
  let Pk := (Cnorm/coeffL1 H) • H
  have hHpos : 0 < coeffL1 H := hMk
  obtain ⟨hPkDeg,hPkCoeff,hPkLarge⟩ := hNormalize k hkq H (homogeneousComponent_isHomogeneous k P) hMk
  refine ⟨k,hk3,hkq,Pk,hPkDeg,hPkCoeff,hPkLarge,?_⟩
  intro z dir B R E hB hR hE hz hdir hJet
  have hC0 : 0 < Cnorm := zero_lt_one.trans_le hC
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hApprox := GlobalJetControl.jet_approximation P hP hkq z dir hB hR hz hdir
  have hH : |eval dir H| ≤ E+coeffL1 (GlobalJetControl.tail P k)*(1+B)^q*R^q := by
    have hh := abs_sub (eval dir (AllOrderJets.jet P z k))
      (eval dir (AllOrderJets.jet P z k)-eval dir H)
    rw [sub_sub_cancel] at hh
    exact hh.trans (add_le_add hJet hApprox)
  have hRatio : E/coeffL1 H ≤ (((q : ℝ)+1)^3*T^q*E)/coeffL1 (PlaneTailTransport.higherPart P) := by
    apply (div_le_div_iff₀ hMk hMass).mpr
    have hh := mul_le_mul_of_nonneg_left hDominant hE
    nlinarith
  change |eval dir ((Cnorm/coeffL1 H) • H)| ≤ _
  rw [MvPolynomial.smul_eval,abs_mul,abs_of_pos (div_pos hC0 hMk)]
  calc
    _ ≤ (Cnorm/coeffL1 H)*(E+coeffL1 (GlobalJetControl.tail P k)*(1+B)^q*R^q) :=
      mul_le_mul_of_nonneg_left hH (by positivity)
    _ ≤ (Cnorm/coeffL1 H)*(E+(((q : ℝ)+1)^3*(coeffL1 H/T))*(1+B)^q*R^q) := by gcongr
    _ = Cnorm*(E/coeffL1 H+((q : ℝ)+1)^3*(1+B)^q*R^q/T) := by
      field_simp [hHpos.ne', hT0.ne']
    _ ≤ Cnorm*((((q : ℝ)+1)^3*T^q*E)/coeffL1 (PlaneTailTransport.higherPart P)+
        ((q : ℝ)+1)^3*(1+B)^q*R^q/T) := mul_le_mul_of_nonneg_left (add_le_add hRatio le_rfl) hC0.le
    _ = _ := by ring

end
end Submission.Obl.k4_profile_adapted_degree_reduction
