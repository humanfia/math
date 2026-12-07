import Submission.Port.RealIrreducible
import Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization.PolynomialCoverage

namespace Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization

open Polynomial

section Parameter

variable (R : Polynomial (Polynomial ℂ)) [Fact (Irreducible R)] [Fact (0 < R.natDegree)]
    (e : RatFunc ℂ ≃ₐ[ℂ] CurveField R) (Q₁ Q₂ : Polynomial ℂ)
    (hQ₁ : e (algebraMap (Polynomial ℂ) (RatFunc ℂ) Q₁) = curveX R)
    (hQ₂ : e (algebraMap (Polynomial ℂ) (RatFunc ℂ) Q₂) = curveY R)

include hQ₁ hQ₂

/-- Coordinate equality implies equality of every affine regular function. -/
theorem curvePolynomialMap_eval_eq (a : AdjoinRoot R) (s t : ℂ)
    (h₁ : Q₁.eval s = Q₁.eval t) (h₂ : Q₂.eval s = Q₂.eval t) :
    (curvePolynomialMap R e Q₁ Q₂ hQ₁ hQ₂ a).eval s =
      (curvePolynomialMap R e Q₁ Q₂ hQ₁ hQ₂ a).eval t := by
  induction a using AdjoinRoot.induction_on with
  | ih H => rw [curvePolynomialMap_mk, eval_parameterSubstitution,
      eval_parameterSubstitution, h₁, h₂]

/-- The inverse field parameter is a fraction of affine functions; away from its denominator,
the polynomial parametrization is injective. -/
theorem polynomial_parameter_generically_injective :
    ∃ T : Finset ℂ, ∀ s t : ℂ, s ∉ T → t ∉ T →
      Q₁.eval s = Q₁.eval t → Q₂.eval s = Q₂.eval t → s = t := by
  classical
  obtain ⟨a, b, hab⟩ := curveField_fraction R (e RatFunc.X)
  let A := curvePolynomialMap R e Q₁ Q₂ hQ₁ hQ₂ a
  let B := curvePolynomialMap R e Q₁ Q₂ hQ₁ hQ₂ b
  have heq : (RatFunc.X : RatFunc ℂ) =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) A / algebraMap (Polynomial ℂ) (RatFunc ℂ) B := by
    apply e.injective
    rw [map_div₀]
    change e RatFunc.X = e (algebraMap (Polynomial ℂ) (RatFunc ℂ)
      (curvePolynomialMap R e Q₁ Q₂ hQ₁ hQ₂ a)) /
      e (algebraMap (Polynomial ℂ) (RatFunc ℂ) (curvePolynomialMap R e Q₁ Q₂ hQ₁ hQ₂ b))
    rw [curvePolynomialMap_field, curvePolynomialMap_field]
    exact hab
  have hB : B ≠ 0 := by
    intro hzero
    rw [hzero, map_zero, div_zero] at heq
    exact RatFunc.X_ne_zero heq
  have hidentity : X * B = A := by
    apply RatFunc.algebraMap_injective ℂ
    rw [map_mul, RatFunc.algebraMap_X]
    apply (eq_div_iff ?_).mp heq
    intro hzero
    apply hB
    apply RatFunc.algebraMap_injective ℂ
    simpa only [map_zero] using hzero
  refine ⟨B.roots.toFinset, ?_⟩
  intro s t hs _ h₁ h₂
  have hsB : B.eval s ≠ 0 := by
    intro hzero
    exact hs (by simpa only [Multiset.mem_toFinset] using (mem_roots hB).mpr hzero)
  have hAeval : A.eval s = A.eval t :=
    curvePolynomialMap_eval_eq R e Q₁ Q₂ hQ₁ hQ₂ a s t h₁ h₂
  have hBeval : B.eval s = B.eval t :=
    curvePolynomialMap_eval_eq R e Q₁ Q₂ hQ₁ hQ₂ b s t h₁ h₂
  have hsI := congrArg (eval s) hidentity
  have htI := congrArg (eval t) hidentity
  simp only [eval_mul, eval_X] at hsI htI
  apply mul_right_cancel₀ hsB
  calc
    s * B.eval s = A.eval s := hsI
    _ = A.eval t := hAeval
    _ = t * B.eval t := htI.symm
    _ = t * B.eval s := by rw [hBeval]

theorem polynomialParametrization_of_field_parameter (F G P : Polynomial ℂ)
    (hdeg : 0 < Q₁.natDegree) (hcomp₁ : F.comp Q₁ = Q₁.comp P)
    (hcomp₂ : G.comp Q₂ = Q₂.comp P) : PolynomialParametrization F G R := by
  refine ⟨P, Q₁, Q₂, hdeg, hcomp₁, hcomp₂, ?_, ?_⟩
  · exact polynomial_parameter_covers R e Q₁ Q₂ hQ₁ hQ₂ hdeg
  · exact polynomial_parameter_generically_injective R e Q₁ Q₂ hQ₁ hQ₂

end Parameter

/-- The dynamical classification with the affine parametrization requirements. -/
theorem invariant_curve_dichotomy (F G : Polynomial ℂ) (R : Polynomial (Polynomial ℂ))
    (hF : 2 ≤ F.natDegree) (hG : G.natDegree = F.natDegree)
    (hirr : Irreducible R) (hR : 0 < R.natDegree)
    (hinv : ∀ u v : ℂ, R.evalEval u v = 0 → R.evalEval (F.eval u) (G.eval v) = 0) :
    PolynomialParametrization F G R ∨ LaurentSemiconjugacy F := by
  let : Fact (Irreducible R) := ⟨hirr⟩
  let : Fact (0 < R.natDegree) := ⟨hR⟩
  have hdiv := invariant_equation_dvd_substitution F G R hirr hinv
  rcases curve_dynamical_data F G R hdiv hF hG with
    ⟨e, P, Q₁, Q₂, hQ₁, hQ₂, hdeg, hcomp₁, hcomp₂⟩ | hL
  · exact Or.inl (polynomialParametrization_of_field_parameter R e Q₁ Q₂ hQ₁ hQ₂
      F G P hdeg hcomp₁ hcomp₂)
  · exact Or.inr hL

end Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization
