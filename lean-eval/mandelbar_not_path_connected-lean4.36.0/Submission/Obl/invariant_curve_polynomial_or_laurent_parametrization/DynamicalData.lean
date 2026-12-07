import Submission.Port.RealIrreducible
import Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization.RationalClassification
-- v4.36 port: heartbeats
set_option maxHeartbeats 4000000

namespace Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization

open Polynomial FunctionField

/-- The algebraic dynamical dichotomy, before the affine coverage and birationality step. -/
theorem curve_dynamical_data (F G : Polynomial ℂ) (R : Polynomial (Polynomial ℂ))
    [Fact (Irreducible R)] [Fact (0 < R.natDegree)]
    (hdiv : R ∣ splitSubstitution F G R) (hF : 2 ≤ F.natDegree)
    (hG : G.natDegree = F.natDegree) :
    (∃ (e : RatFunc ℂ ≃ₐ[ℂ] CurveField R) (P Q₁ Q₂ : Polynomial ℂ),
      e (algebraMap (Polynomial ℂ) (RatFunc ℂ) Q₁) = curveX R ∧
      e (algebraMap (Polynomial ℂ) (RatFunc ℂ) Q₂) = curveY R ∧
      0 < Q₁.natDegree ∧ F.comp Q₁ = Q₁.comp P ∧ G.comp Q₂ = Q₂.comp P)
    ∨ LaurentSemiconjugacy F := by
  let : CharZero (CurveField R) := ⟨fun m n h => Nat.cast_injective (R := ℂ)
    ((algebraMap ℂ (CurveField R)).injective (by simpa only [map_natCast] using h))⟩
  have hFpos : 0 < F.natDegree := by omega
  have hGpos : 0 < G.natDegree := by omega
  let φ := curveFieldAlgEndomorphism F G R hdiv hFpos
  have hx : curveX R = Chart.XK ℂ (CurveField R) := by
    change algebraMap (Polynomial ℂ) (CurveField R) X =
      algebraMap (RatFunc ℂ) (CurveField R) RatFunc.X
    rw [IsScalarTower.algebraMap_apply (Polynomial ℂ) (RatFunc ℂ) (CurveField R),
      RatFunc.algebraMap_X]
  have hφx : φ (curveX R) = F.aeval (curveX R) :=
    curveFieldAlgEndomorphism_X F G R hdiv hFpos
  have hφy : φ (curveY R) = G.aeval (curveY R) :=
    curveFieldAlgEndomorphism_Y F G R hdiv hFpos
  obtain ⟨e, n, P, hn, hPdegree, hψX, hInf⟩ :=
    exists_polynomial_iterate_parameter ℂ (CurveField R) φ F hF (by rw [← hx]; exact hφx)
  let U := e.symm (curveX R)
  let V := e.symm (curveY R)
  let f := conjugateEndomorphism e φ
  let ψ := conjugateEndomorphism e (φ ^ n)
  let H := F.comp^[n] X
  let J := G.comp^[n] X
  have hU : Transcendental ℂ U := transcendental_equiv e (curveX R) (curveX_transcendental R)
  have hfU : f U = F.aeval U := conjugateEndomorphism_coordinate e φ (curveX R) F hφx
  have hfV : f V = G.aeval V := conjugateEndomorphism_coordinate e φ (curveY R) G hφy
  have hψU : ψ U = H.aeval U := conjugateEndomorphism_coordinate e (φ ^ n) (curveX R) H
    (selfmap_pow_coordinate φ (curveX R) F hφx n)
  have hψV : ψ V = J.aeval V := conjugateEndomorphism_coordinate e (φ ^ n) (curveY R) J
    (selfmap_pow_coordinate φ (curveY R) G hφy n)
  have hH : 0 < H.natDegree := by simp only [H, natDegree_iterate_comp, natDegree_X, mul_one]; positivity
  have hJ : 0 < J.natDegree := by simp only [J, natDegree_iterate_comp, natDegree_X, mul_one]; positivity
  have hP : 2 ≤ P.natDegree := by
    rw [hPdegree]
    exact hF.trans (le_self_pow₀ (by omega : 1 ≤ F.natDegree) hn.ne')
  let : FiniteDimensional (IntermediateField.adjoin ℂ {U}) (RatFunc ℂ) :=
    Chart.finiteDimensional_rationalSubfield ℂ (RatFunc ℂ) hU
  let : FiniteDimensional f.fieldRange (RatFunc ℂ) := by
    apply FiniteDimensional.of_finrank_pos
    rw [finrank_selfmap_of_coordinate ℂ U hU f F hfU]
    exact hFpos
  let : FiniteDimensional ψ.fieldRange (RatFunc ℂ) := by
    apply FiniteDimensional.of_finrank_pos
    rw [finrank_selfmap_of_coordinate ℂ U hU ψ H hψU]
    exact hH
  have hInfU : 1 < (ratInftyPlace ℂ).valuation U := by simpa only [U, hx] using hInf
  rcases rational_polynomial_or_laurent f ψ U V hU F G H J P hFpos hGpos hH hJ hP
      hfU hfV hψU hψV hψX hInfU with ⟨P₀, Q₁, Q₂, hQ₁, hQ₂, hdeg, hcomp₁, hcomp₂⟩ | hL
  · refine Or.inl ⟨e, P₀, Q₁, Q₂, ?_, ?_, hdeg, hcomp₁, hcomp₂⟩
    · rw [hQ₁]
      exact e.apply_symm_apply _
    · rw [hQ₂]
      exact e.apply_symm_apply _
  · exact Or.inr hL

end Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization
