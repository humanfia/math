import Submission.Obl.Mazur__x0_section_reducing_to_infinity.Branches
namespace Submission.Obl.Mazur__x0_section_reducing_to_infinity
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeModularPolynomial
open Submission.Lib.ModularPolynomialChart
open PowerSeries
noncomputable section
private abbrev S := PowerSeries BaseRing
private abbrev ι := algebraMap S (FractionRing S)
private abbrev Jq : S := PowerSeries.map (Int.castRingHom BaseRing) jqInt
private theorem Jq_const : constantCoeff Jq = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_jqInt, map_one]
theorem invJ_const : constantCoeff invJ = 0 := by
  simpa only [map_mul, Jq_const, mul_one, constantCoeff_X] using congrArg constantCoeff invJ_mul_jq
theorem invJ_ne : invJ ≠ 0 := fun h => X_ne_zero (by rw [← invJ_mul_jq, h, zero_mul])
variable (p : ℕ) [Fact p.Prime]
private abbrev ex := PowerSeries.expand p (NeZero.ne p) (R := BaseRing)
private abbrev V : S := ex p Jq * (Jq.invOfUnit 1)^p
private theorem V_const : constantCoeff (V p) = 1 := by
  simp [V, ex, constantCoeff_expand, Jq_const, constantCoeff_invOfUnit]
private theorem V_mul : V p * ex p invJ = invJ^p := by
  have h1 : Jq * Jq.invOfUnit 1 = 1 := mul_invOfUnit _ _ Jq_const
  have ht : X * Jq.invOfUnit 1 = invJ := by rw [← invJ_mul_jq, mul_assoc, h1, mul_one]
  have he : ex p invJ * ex p Jq = X^p := by
    rw [← map_mul, invJ_mul_jq, expand_X]
  calc
    _ = (ex p invJ * ex p Jq) * (Jq.invOfUnit 1)^p := by unfold V; ring
    _ = invJ^p := by rw [he, ← mul_pow, ht]
private theorem V_frac :
    ι (V p) = (ι invJ)^p * (ι (ex p invJ))⁻¹ := by
  have h := congrArg ι (V_mul p)
  rw [map_mul, map_pow] at h
  have h0 : ι invJ ≠ 0 := (map_ne_zero_iff ι (IsFractionRing.injective ..)).mpr invJ_ne
  have hu : ι (ex p invJ) ≠ 0 := right_ne_zero_of_mul (h ▸ pow_ne_zero _ h0)
  exact (eq_mul_inv_iff_mul_eq₀ hu).mpr h
private theorem V_root : (cuspEquation p invJ).eval (V p) = 0 := by
  apply IsFractionRing.injective S (FractionRing S)
  rw [map_zero, map_eval_cuspEquation, V_frac, eval_cuspEquation,
    show bivarEval (phi p) (ι invJ)⁻¹ (ι (ex p invJ))⁻¹ = 0 from
      by simpa only [ex, expand_apply] using chart_modular_equation p,
    mul_zero]
  exact (map_ne_zero_iff ι (IsFractionRing.injective ..)).mpr invJ_ne
theorem phi_corner : phiCoeff p p p = -1 := by
  have H := congrArg constantCoeff (V_root p)
  rw [map_zero, map_eval_cuspEquation, V_const, invJ_const, cuspEquation_zero] at H
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
    Polynomial.eval_mul, Polynomial.eval_C, mul_one] at H
  exact_mod_cast (show (phiCoeff p p p : BaseRing) = -1 by linear_combination H)
private abbrev T : reciprocalLine := ⟨invJ, Algebra.subset_adjoin (Set.mem_singleton invJ)⟩
/-- The integral chart coordinate `t^p j(q^p)`. -/
def cuspCoordinate : chartAlgebra p := by
  refine ⟨V p, ?_, ?_⟩
  · refine ⟨cuspEquation p T, cuspEquation_monic p T, ?_⟩
    rw [Polynomial.eval₂_eq_eval_map, map_cuspEquation]
    exact V_root p
  · change ι (V p) ∈ functionField p
    rw [V_frac]
    refine mul_mem (pow_mem ?_ _) (inv_mem ?_)
    · exact Subfield.subset_closure (Or.inl ⟨invJ, T.property, rfl⟩)
    · rw [show ex p invJ = subst (X^p) invJ from expand_apply ..]
      exact Subfield.subset_closure (Or.inr (Set.mem_singleton _))
theorem cuspCoordinate_mul :
    (cuspCoordinate p : S) * subst (X^p) invJ = invJ^p := by
  simpa only [cuspCoordinate, ex, expand_apply] using V_mul p
theorem cuspCoordinate_const : constantCoeff (cuspCoordinate p : S) = 1 := V_const p
theorem cuspCoordinate_root : (cuspEquation p (parameter p)).eval (cuspCoordinate p) = 0 := by
  apply Subtype.val_injective
  exact (map_eval_cuspEquation p (chartAlgebra p).val.toRingHom ..).trans (V_root p)
end
end Submission.Obl.Mazur__x0_section_reducing_to_infinity
