import Submission.Lib.ModularCuspChart
import Submission.Lib.PrimeModularPolynomial
import Submission.Lib.ModularPolynomialChart.LaurentExpansions
namespace Submission.Lib.ModularPolynomialChart
open UpperHalfPlane PowerSeries Submission.Lib.ModularCuspChart Submission.Lib.PrimeModularPolynomial
open scoped PowerSeries
noncomputable section
private abbrev castSeries := PowerSeries.map (Int.castRingHom BaseRing)
private abbrev ι := algebraMap BaseRing⟦X⟧ (FractionRing BaseRing⟦X⟧)
private abbrev emb := (Rat.castHom ℂ).comp (algebraMap BaseRing ℚ)
private theorem cast_sigma (k : ℕ) : castSeries (sigmaPS k) =
    PowerSeries.mk (fun n => ∑ d ∈ n.divisors, (d : BaseRing) ^ k) := by
  ext n
  by_cases hn : n = 0
  · subst n
    simp [sigmaPS]
  · simp [sigmaPS, hn, ArithmeticFunction.sigma_apply]
private theorem unit_denom : IsUnit (1728 : BaseRing) := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h : ((1728 : ℚ)⁻¹) ∈ (Rat.padicValuation 5).valuationSubring := by
    change Rat.padicValuation 5 _ ≤ 1
    rw [Rat.padicValuation_le_one_iff]
    norm_num
  refine isUnit_iff_exists_inv.mpr ⟨⟨_, h⟩, Subtype.ext ?_⟩
  change (1728 : ℚ) * (1728 : ℚ)⁻¹ = 1
  norm_num
/-- Multiplication by the integral expansion of j·q recovers q from the chart parameter. -/
theorem invJ_mul_jq : invJ * castSeries jqInt = X := by
  let a := castSeries E4Z
  let b := castSeries E6Z
  let i := a.invOfUnit 1
  let v := castSeries (deltaTail.invOfUnit 1)
  let t := castSeries deltaTail
  let c : BaseRing⟦X⟧ := C (Ring.inverse (1728 : BaseRing))
  have h4 : a * i = 1 := by
    apply mul_invOfUnit
    change constantCoeff (castSeries E4Z) = 1
    rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      coeff_zero_eq_constantCoeff_apply]
    simp [E4Z, sigmaPS]
  have ht : t * v = 1 := by
    exact (map_mul castSeries _ _).symm.trans ((congrArg castSeries
      (mul_invOfUnit deltaTail 1 constantCoeff_deltaTail)).trans (map_one _))
  have hc : c * 1728 = 1 := by
    simpa only [map_mul, map_ofNat, map_one, c] using
      congrArg (C : BaseRing →+* BaseRing⟦X⟧) (Ring.inverse_mul_cancel _ unit_denom)
  have hd : a^3 - b^2 = 1728 * (X*t) := by
    simpa only [a, b, t, deltaInt_eq_X_mul_deltaTail, map_sub, map_pow, map_mul, map_ofNat,
      PowerSeries.map_X] using congrArg castSeries E4Z_cube_sub_E6Z_sq
  have hpar : invJ = c * (1 - b^2 * i^3) := by
    simp only [invJ, c, i, a, b, E4Z, E6Z, map_add, map_sub, map_one, map_mul,
      map_ofNat, cast_sigma]
  calc
    invJ * castSeries jqInt = (c * (1-b^2*i^3)) * (a^3*v) := by
      rw [hpar, jqInt, map_mul, map_pow]
    _ = c * (a^3 - b^2*(a*i)^3) * v := by ring
    _ = c * (1728*(X*t)) * v := by rw [h4, one_pow, mul_one, hd]
    _ = (c * 1728) * X * (t*v) := by ring
    _ = X := by rw [hc, ht, one_mul, mul_one]
private theorem jq_nome : HasNomeExpansion emb (castSeries jqInt) (j * q) := by
  intro τ
  simpa only [PowerSeries.coeff_map, eq_intCast, map_intCast, Pi.mul_apply] using hasSum_j_mul_q τ
/-- The meromorphic q-expansion of j(nτ) is the inverse of the chart series t(qⁿ). -/
theorem chart_j_expansion (n : ℕ) [NeZero n] :
    HasLaurentExpansion emb (ι (PowerSeries.subst (X^n) invJ))⁻¹ (fun τ => j (AInf n • τ)) := by
  let en := PowerSeries.expand n (NeZero.ne n) (R := BaseRing)
  let s := en (castSeries jqInt)
  have he : ι (en invJ) * ι s = ι X ^ n := by
    simpa only [s, map_mul, en, PowerSeries.expand_X, map_pow] using
      congrArg (fun z => ι (en z)) invJ_mul_jq
  have hX : ι X ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr PowerSeries.X_ne_zero
  have hu : ι (en invJ) ≠ 0 := fun h => (pow_ne_zero n hX) (by simpa [h] using he.symm)
  rw [← PowerSeries.expand_apply n (NeZero.ne n) invJ]
  refine ⟨n, s, ?_, ?_⟩
  · change ι s = (ι X)^n * (ι (en invJ))⁻¹
    apply (eq_mul_inv_iff_mul_eq₀ hu).mpr
    rwa [mul_comm]
  · have hg := jq_nome.expand n
    have hq (τ : ℍ) : q (AInf n • τ) = q τ ^ n := by
      rw [q_AInf_smul, pow_two, pow_mul, wParam_pow_m]
    convert hg using 1
    ext τ
    simp [hq, mul_comm]
/-- The fraction-field generators 1/t(q) and 1/t(qᵖ) satisfy the integral modular polynomial Φₚ. -/
theorem chart_modular_equation (p : ℕ) [Fact p.Prime] :
    bivarEval (phi p) (ι invJ)⁻¹ (ι (PowerSeries.subst (X^p) invJ))⁻¹ = 0 := by
  have hbase : HasLaurentExpansion emb (ι invJ)⁻¹ j := by
    have h := chart_j_expansion 1
    have h1 (τ : ℍ) : AInf 1 • τ = τ := by
      apply UpperHalfPlane.ext
      simp only [coe_AInf_smul, Nat.cast_one, one_mul]
    simpa only [pow_one, PowerSeries.X_subst, h1] using h
  have he : Function.Injective emb := Rat.cast_injective.comp Subtype.val_injective
  apply ((hbase.of_bivarEval (chart_j_expansion p) (phi p)).eq_zero_iff he).mpr
  funext τ
  change (Pi.evalRingHom (fun _ : ℍ => ℂ) τ) (bivarEval _ _ _) = 0
  rw [map_bivarEval]
  simpa only [bivarEval, specializeZ, Polynomial.coe_mapRingHom, Polynomial.eval_map,
    f_none, Pi.evalRingHom_apply] using eval_phi p τ none
end
end Submission.Lib.ModularPolynomialChart
