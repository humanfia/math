import Submission.Lib.LegendreCover.LegendreNormalization
import Mathlib.RingTheory.Localization.BaseChange
/-! Adapted from: here:root (a45f0b9). -/
namespace Submission.Lib.LegendreCover
open Polynomial
open scoped nonZeroDivisors TensorProduct IntermediateField
noncomputable section
variable (R k : Type*) [CommRing R] [CommRing k] [Algebra R k]
/-- Formation of the Legendre chart commutes with an arbitrary change of constants. -/
def chartBaseChange : (k ⊗[R] chart R) ≃+* chart k := by
  let g := (1 : k) ⊗ₜ[R] denominator R
  let e := (polyEquivTensor R k).symm.toRingEquiv
  have hg : e g = denominator k := by
    change (polyEquivTensor R k).symm ((1 : k) ⊗ₜ[R] denominator R) = _
    simp only [polyEquivTensor_symm_apply_tmul_eq_smul, one_smul, denominator,
      Polynomial.map_mul, Polynomial.map_X, Polynomial.map_sub, Polynomial.map_one]
  refine (IsLocalization.Away.tensorProductEquivTMulRight R k (denominator R) (chart R)).toRingEquiv.trans ?_
  exact IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers g) (T := Submonoid.powers (denominator k))
    (Localization.Away g) (chart k) e (by rw [Submonoid.map_powers]; exact congrArg Submonoid.powers hg)
/-- Every geometric fiber of the Legendre chart is a normal domain. -/
theorem chart_fiber_normal [IsDomain k] [IsIntegrallyClosed k] :
    IsDomain (k ⊗[R] chart R) ∧ IsIntegrallyClosed (k ⊗[R] chart R) := by
  have := chart_domain k
  have := chart_integrallyClosed k
  exact ⟨(chartBaseChange R k).toMulEquiv.isDomain_iff.mpr inferInstance, IsIntegrallyClosed.of_equiv (chartBaseChange R k).symm⟩
local instance rationalAlgebra : Algebra ℚ F := RatFunc.instAlgebraOfPolynomial ℚ ℚ
local instance rationalBaseAlgebra : Algebra ℚ base := base.algebra'
/-- Identifies an abstract copy of the generic j-line with the field inside ℚ(t). -/
def jEquiv : F ≃ₐ[ℚ] base := RatFunc.algEquivOfTranscendental j j_transcendental
@[simp] theorem jEquiv_X : jEquiv t = jCoord := Subtype.ext (RatFunc.algEquivOfTranscendental_X ..)
variable [IsDomain R] [Algebra R ℚ] [IsFractionRing R ℚ]
/-- The coefficients and coordinate of the j-polynomial ring inside ℚ(j). -/
def jBaseMap : R[X] →+* base := jEquiv.toRingHom.comp (tFieldMap R)
theorem jBaseMap_fractionRing :
    letI := (jBaseMap R).toAlgebra
    IsFractionRing R[X] base := by
  let := (jBaseMap R).toAlgebra
  let := (tFieldMap R).toAlgebra
  have : IsFractionRing R[X] F := tFieldMap_fractionRing R
  exact IsFractionRing.of_algEquiv ({jEquiv.toRingEquiv with commutes' := fun _ => rfl} : F ≃ₐ[R[X]] base)
/-- The two routes from R[j] into ℚ(t), via the base field and via the Legendre
coordinate ring, agree on the entire polynomial ring. -/
theorem jFieldMap_eq : jFieldMap R = (algebraMap base F).comp (jBaseMap R) := by
  apply Polynomial.ringHom_ext
  · intro r
    simp only [jFieldMap, jBaseMap, RingHom.comp_apply, jLineMap_C, chartToField_tLine]
    change algebraMap ℚ[X] F ((C r).map (algebraMap R ℚ)) =
      (jEquiv (algebraMap ℚ[X] F ((C r).map (algebraMap R ℚ))) : F)
    rw [Polynomial.map_C, jEquiv, RatFunc.algEquivOfTranscendental_algebraMap, aeval_C]
    rfl
  · simp only [jFieldMap, RingHom.comp_apply, jLineMap_X, chartToField_J, jBaseMap, tFieldMap]
    change j = (jEquiv (algebraMap ℚ[X] F (X.map (algebraMap R ℚ))) : F)
    rw [Polynomial.map_X, RatFunc.algebraMap_X, jEquiv_X]
    rfl
end
end Submission.Lib.LegendreCover
