import Submission.Lib.ModularPolynomialChart
import Submission.Obl.Mazur__x0_point_of_rational_kernel_polynomial.Specialization
namespace Submission.Obl.Mazur__x0_point_of_rational_kernel_polynomial
open Submission.Lib.ModularCuspChart Submission.Lib.ModularPolynomialChart
open Submission.Lib.PrimeModularPolynomial UpperHalfPlane Polynomial
open scoped PowerSeries
noncomputable section
private abbrev F := FractionRing BaseRing⟦X⟧
private abbrev ι := algebraMap BaseRing⟦X⟧ F
private abbrev Jq : F := (ι invJ)⁻¹
private abbrev emb := (Rat.castHom ℂ).comp (algebraMap BaseRing ℚ)
private theorem baseExpansion : HasLaurentExpansion emb Jq j := by
  have h₁ (τ : ℍ) : AInf 1 • τ = τ := by
    apply UpperHalfPlane.ext
    simp only [coe_AInf_smul, Nat.cast_one, one_mul]
  simpa only [pow_one, PowerSeries.X_subst, h₁] using chart_j_expansion 1
local instance : CharZero BaseRing⟦X⟧ := PowerSeries.constantCoeff.charZero
local instance : CharZero F := IsFractionRing.charZero _
private theorem jTranscendental : Transcendental ℚ Jq := by
  have := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  let : Algebra ℤ F := Ring.toIntAlgebra F
  have := IsScalarTower.of_algebraMap_eq' (R := ℤ) (S := ℚ) (A := F) (Subsingleton.elim _ _)
  apply Transcendental.extendScalars (R := ℤ)
  apply transcendental_iff.mpr
  intro P hP
  have hexp := baseExpansion.of_bivarEval baseExpansion (C P)
  have hzero : bivarEval (C P) Jq Jq = 0 := by
    simpa only [bivarEval, eval₂_C, coe_eval₂RingHom, aeval_def, algebraMap_int_eq] using hP
  have hfun := (hexp.eq_zero_iff (Rat.cast_injective.comp Subtype.val_injective)).mp hzero
  apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
  apply Polynomial.funext
  intro z
  obtain ⟨τ, rfl⟩ := j_surjective z
  have hv := RingHom.congr_arg (Pi.evalRingHom (fun _ : ℍ => ℂ) τ) hfun
  rw [map_bivarEval, map_zero] at hv
  simpa only [map_zero, Pi.evalRingHom_apply, bivarEval,
    eval₂_C, coe_eval₂RingHom, eval_map, eval_zero, eval₂_zero] using hv
/-- Over a nonzero rational j, a simple rational root of the prime modular polynomial
determines a rational point on the reciprocal-j chart. -/
theorem chartPoint_of_simple_phi_root {n : ℕ} [Fact n.Prime] (a b : ℚ)
    (ha : a ≠ 0)
    (hirr : Irreducible (((phi n).map (Polynomial.mapRingHom (Int.castRingHom ℚ))).map
      (algebraMap ℚ[X] (RatFunc ℚ))))
    (hb : bivarEval (phi n) a b = 0)
    (hd : bivarEval (phi n).derivative a b ≠ 0) :
    ∃ s : chartAlgebra n →ₐ[BaseRing] ℚ, s (parameter n) = a⁻¹ := by
  let G := (aeval (R := ℚ) Jq).toRingHom
  let k := RatFunc.liftRingHom G (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
    (transcendental_iff_injective.mp jTranscendental))
  let c := Polynomial.mapRingHom (Int.castRingHom ℚ)
  have hGC : (k.comp (algebraMap ℚ[X] (RatFunc ℚ))).comp c =
      eval₂RingHom (Int.castRingHom F) Jq := by
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    simp only [RingHom.comp_apply, c, coe_mapRingHom, map_X, RatFunc.algebraMap_X,
      k, RatFunc.liftRingHom_X, G, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_X,
      coe_eval₂RingHom, eval₂_X]
  have hEval : (evalRingHom a).comp c = eval₂RingHom (Int.castRingHom ℚ) a :=
    Polynomial.ringHom_ext' (Subsingleton.elim _ _) (by simp [c])
  apply point_of_simple_root ((phi n).map c) ((phi_monic_natDegree n).1.map _) hirr k
    ((RatFunc.liftRingHom_X _ _).trans (aeval_X _)) _ a b ha
  · rw [eval₂_map, hEval]
    exact hb
  · rw [derivative_map, eval₂_map, hEval]
    exact hd
  · rw [eval₂_map, eval₂_map, hGC]
    exact chart_modular_equation n
end
end Submission.Obl.Mazur__x0_point_of_rational_kernel_polynomial
