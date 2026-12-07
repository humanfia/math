import Submission.Lib.LegendreCover.LegendreFibers
import Submission.Obl.Mazur__normalized_finite_j_open_smooth.LegendreDescent
namespace Submission.Obl.Mazur__normalized_finite_j_open_smooth
open Polynomial Submission.Lib.ModularCuspChart
open scoped TensorProduct
open Submission.Lib.LegendreCover
noncomputable section
private theorem rational_parameter_trans (h : Algebra ℚ (RatFunc ℚ)) :
    letI := h
    Transcendental ℚ (RatFunc.X : RatFunc ℚ) := by
  obtain rfl : h = RatFunc.instAlgebraOfPolynomial ℚ ℚ := Subsingleton.elim _ _
  exact RatFunc.transcendental_X
theorem finite_j_normal_fibers (p : ℕ) [Fact p.Prime] (hp : 5 < p)
    (k : Type*) [Field k] [Algebra BaseRing k] :
    IsReduced (k ⊗[BaseRing] (jIntegralAlgebra p)) ∧
      IsIntegrallyClosed (k ⊗[BaseRing] (jIntegralAlgebra p)) := by
  let D := Submission.Lib.LegendreCover.chart BaseRing
  let K := Submission.Lib.LegendreCover.base
  let E := RatFunc ℚ
  let t := chartT BaseRing
  have h256 : IsUnit (256 : BaseRing) := by
    exact_mod_cast FiveMap.base_int_unit 256 (by decide)
  have h6 : IsUnit (6 : BaseRing) := by
    exact_mod_cast FiveMap.base_int_unit 6 (by decide)
  have hv : IsUnit (v BaseRing) := isUnit_iff_exists_inv.mpr ⟨_,v_mul_invV BaseRing⟩
  rw [v_eq,(Commute.all _ _).isUnit_mul_iff] at hv
  have ht : IsUnit t := hv.1
  have ht' : IsUnit (1-t) := by simpa only [neg_sub] using hv.2.neg
  have : IsDomain D := chart_domain BaseRing
  have : IsIntegrallyClosed D := chart_integrallyClosed BaseRing
  obtain ⟨_,_⟩ := chart_fiber_normal BaseRing k
  let : Algebra BaseRing[X] D := (Submission.Lib.LegendreCover.jLineMap BaseRing).toAlgebra
  let : SMul BaseRing[X] D := (Submission.Lib.LegendreCover.jLineMap BaseRing).toAlgebra.toSMul
  let : Module BaseRing[X] D := (Submission.Lib.LegendreCover.jLineMap BaseRing).toAlgebra.toModule
  have : Module.Finite BaseRing[X] D := jLineMap_finite BaseRing h256
  have : IsScalarTower BaseRing BaseRing[X] D := .of_algebraMap_eq fun r =>
    (Submission.Lib.LegendreCover.jLineMap_C BaseRing r).symm
  let : Algebra D E := (chartToField BaseRing).toAlgebra
  let : Algebra BaseRing[X] K := (jBaseMap BaseRing).toAlgebra
  let : Algebra BaseRing[X] E := (jFieldMap BaseRing).toAlgebra
  have : IsFractionRing D E := chart_fractionRing BaseRing
  have : IsFractionRing BaseRing[X] K := jBaseMap_fractionRing BaseRing
  have : IsScalarTower BaseRing[X] K E := .of_algebraMap_eq' (jFieldMap_eq BaseRing)
  have : IsScalarTower BaseRing[X] D E := .of_algebraMap_eq' rfl
  have : FiniteDimensional K E :=
    Module.finite_of_finrank_pos (generic_degree ▸ (by decide : 0 < 6))
  have : IsGalois K E := generic_galois
  obtain ⟨c⟩ := complex_embedding_of_ratFunc (K := E)
  apply normal_j_fiber_of_legendre p hp k D K E (generic_degree ▸ h6) t ht ht' c
  · change Transcendental ℚ (chartToField BaseRing (chartT BaseRing))
    rw [chartToField_T]
    exact rational_parameter_trans _
  · change ((algebraMap K E).comp (jBaseMap BaseRing)) X =
      legendreJ (chartToField BaseRing (chartT BaseRing))
    rw [← jFieldMap_eq,chartToField_T]
    change chartToField BaseRing (Submission.Lib.LegendreCover.jLineMap BaseRing X) = _
    rw [Submission.Lib.LegendreCover.jLineMap_X,chartToField_J]
    rfl
end
end Submission.Obl.Mazur__normalized_finite_j_open_smooth
