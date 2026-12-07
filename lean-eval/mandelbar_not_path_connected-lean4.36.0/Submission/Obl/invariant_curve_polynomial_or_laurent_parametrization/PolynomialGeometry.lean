import Submission.Port.RealIrreducible
import Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization.DynamicalData

namespace Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization

open Polynomial

noncomputable def parameterSubstitution (Q₁ Q₂ : Polynomial ℂ) :
    Polynomial (Polynomial ℂ) →+* Polynomial ℂ :=
  eval₂RingHom (compRingHom Q₁) Q₂

theorem eval_parameterSubstitution (Q₁ Q₂ : Polynomial ℂ)
    (H : Polynomial (Polynomial ℂ)) (t : ℂ) :
    (parameterSubstitution Q₁ Q₂ H).eval t = H.evalEval (Q₁.eval t) (Q₂.eval t) := by
  induction H using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, eval_add, evalEval_add, hp, hq]
  | monomial n A =>
    simp [parameterSubstitution, evalEval, eval₂_monomial, eval_comp]

section Parameter

variable (R : Polynomial (Polynomial ℂ)) [Fact (Irreducible R)] [Fact (0 < R.natDegree)]
    (e : RatFunc ℂ ≃ₐ[ℂ] CurveField R) (Q₁ Q₂ : Polynomial ℂ)
    (hQ₁ : e (algebraMap (Polynomial ℂ) (RatFunc ℂ) Q₁) = curveX R)
    (hQ₂ : e (algebraMap (Polynomial ℂ) (RatFunc ℂ) Q₂) = curveY R)

include hQ₁ hQ₂

/-- Substitution by the parameter agrees with evaluation in the curve function field. -/
theorem parameterSubstitution_field :
    ((e.toRingHom.comp (algebraMap (Polynomial ℂ) (RatFunc ℂ))).comp
      (parameterSubstitution Q₁ Q₂)) = (curveRingToField R).comp (AdjoinRoot.mk R) := by
  apply Polynomial.ringHom_ext
  · intro A
    simp only [RingHom.comp_apply, parameterSubstitution, coe_eval₂RingHom, eval₂_C, coe_compRingHom_apply]
    change e (algebraMap (Polynomial ℂ) (RatFunc ℂ) (A.comp Q₁)) =
      curveRingToField R (AdjoinRoot.mk R (C A))
    rw [AdjoinRoot.mk_C, ← ratFunc_aeval_polynomial, ← aeval_algHom_apply, hQ₁,
      curveRingToField_of, curveX_aeval]
    exact (IsScalarTower.algebraMap_apply (Polynomial ℂ) (RatFunc ℂ) (CurveField R) A).symm
  · simp only [RingHom.comp_apply, parameterSubstitution, coe_eval₂RingHom, eval₂_X]
    change e (algebraMap (Polynomial ℂ) (RatFunc ℂ) Q₂) =
      curveRingToField R (AdjoinRoot.root R)
    rw [curveRingToField_root]
    exact hQ₂

theorem parameterSubstitution_equation : parameterSubstitution Q₁ Q₂ R = 0 := by
  apply RatFunc.algebraMap_injective ℂ
  apply e.injective
  have h := DFunLike.congr_fun (parameterSubstitution_field R e Q₁ Q₂ hQ₁ hQ₂) R
  simp only [RingHom.comp_apply, AdjoinRoot.mk_self, map_zero] at h
  simp only [map_zero]
  exact h

/-- The affine coordinate ring maps to the polynomial parameter ring. -/
noncomputable def curvePolynomialMap : AdjoinRoot R →+* Polynomial ℂ :=
  AdjoinRoot.lift (compRingHom Q₁) Q₂ (parameterSubstitution_equation R e Q₁ Q₂ hQ₁ hQ₂)

theorem curvePolynomialMap_mk (H : Polynomial (Polynomial ℂ)) :
    curvePolynomialMap R e Q₁ Q₂ hQ₁ hQ₂ (AdjoinRoot.mk R H) =
      parameterSubstitution Q₁ Q₂ H := AdjoinRoot.lift_mk _ H

theorem curvePolynomialMap_field (a : AdjoinRoot R) :
    e (algebraMap (Polynomial ℂ) (RatFunc ℂ) (curvePolynomialMap R e Q₁ Q₂ hQ₁ hQ₂ a)) =
      curveRingToField R a := by
  induction a using AdjoinRoot.induction_on with
  | ih H =>
    rw [curvePolynomialMap_mk]
    exact DFunLike.congr_fun (parameterSubstitution_field R e Q₁ Q₂ hQ₁ hQ₂) H

theorem curvePolynomialMap_injective :
    Function.Injective (curvePolynomialMap R e Q₁ Q₂ hQ₁ hQ₂) := by
  intro a b hab
  apply curveRingToField_injective R
  rw [← curvePolynomialMap_field R e Q₁ Q₂ hQ₁ hQ₂ a,
    ← curvePolynomialMap_field R e Q₁ Q₂ hQ₁ hQ₂ b, hab]

end Parameter

section Fractions

variable (R : Polynomial (Polynomial ℂ)) [Fact (Irreducible R)] [Fact (0 < R.natDegree)]

/-- Every element of the curve function field is a quotient of affine coordinate functions. -/
theorem curveField_fraction (z : CurveField R) :
    ∃ a b : AdjoinRoot R, z = curveRingToField R a / curveRingToField R b := by
  let f := curveRingToField R
  let S := Subfield.closure (Set.range f)
  have hof : ∀ r : RatFunc ℂ, AdjoinRoot.of (localizedEquation R) r ∈ S := by
    intro r
    have hp (p : Polynomial ℂ) :
        AdjoinRoot.of (localizedEquation R) (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) ∈ S := by
      apply Subfield.subset_closure
      exact ⟨AdjoinRoot.of R p, curveRingToField_of R p⟩
    rw [← r.num_div_denom, map_div₀]
    exact S.div_mem (hp r.num) (hp r.denom)
  have hroot : AdjoinRoot.root (localizedEquation R) ∈ S :=
    Subfield.subset_closure ⟨AdjoinRoot.root R, curveRingToField_root R⟩
  have hz : z ∈ S := by
    induction z using AdjoinRoot.induction_on with
    | ih H =>
      induction H using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
      | monomial n r =>
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C]
        exact S.mul_mem (hof r) (S.pow_mem hroot n)
  rw [Subfield.mem_closure_iff] at hz
  obtain ⟨a, ha, b, hb, hab⟩ := hz
  have hclosure : Subring.closure (Set.range f) = f.range := Subring.closure_eq f.range
  rw [hclosure] at ha hb
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  exact ⟨a, b, hab.symm⟩

end Fractions

end Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization
