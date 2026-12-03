import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalEnvelopeGeometry
import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalMarkBudget

namespace Submission.Obl.k4_profile_adapted_degree_reduction.OriginalGeometryPowers

open MeasureTheory Set
open scoped ENNReal
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
open Submission.Obl.k4_profile_adapted_degree_reduction.OriginalPreclassCatalog
open Submission.Obl.k4_profile_adapted_degree_reduction.PolynomialCoreBand

noncomputable section
set_option autoImplicit false

def geometryPower (J : ℕ) : ℕ := 5000*(J+1)^2+100

theorem geometryPower_bounds (J : ℕ) :
    preclassMarkedPower J ≤ geometryPower J ∧
      1000*(J+1)+1 ≤ geometryPower J ∧ J*preclassMarkedPower J+23 ≤ geometryPower J := by
  unfold geometryPower preclassMarkedPower
  constructor
  · nlinarith
  constructor <;> nlinarith

def slabDegreeConstant (D : ℕ) : ℝ := 2621440*
  (Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.spatialBandMultiplicity 2 : ℝ)*
  ((Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.spatialBandMultiplicity D : ℝ)/
    (Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.spatialBandMultiplicity 2 : ℝ))

theorem polynomial_slab_envelope (D J : ℕ) {κ Uquery H V : ℝ}
    (hκ : 0 ≤ κ) (hH : 1 ≤ H) (hκH : κ ≤ H) (hU0 : 0 ≤ Uquery)
    (hU : Uquery ≤ 4*H^2) (hV0 : 0 ≤ V) (hV : V ≤ H^12) :
    polynomialSlabConstant D κ (2*κ) (16*κ^5+Uquery)
      ((2*(H^preclassMarkedPower J)^J)*V) (1/(2*κ)) ≤
        slabDegreeConstant D*H^(preclassMarkedPower J*J+22) := by
  let ratio :=
    (Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.spatialBandMultiplicity D : ℝ)/
      (Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.spatialBandMultiplicity 2 : ℝ)
  have hr : 0 ≤ ratio := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  have hκ5 : κ^5 ≤ H^5 := pow_le_pow_left₀ hκ hκH 5
  have h25 : H^2 ≤ H^5 := pow_le_pow_right₀ hH (by norm_num)
  have hE : 16*κ^5+Uquery ≤ 20*H^5 := by nlinarith only [hκ5,h25,hU]
  have heq : polynomialSlabConstant D κ (2*κ) (16*κ^5+Uquery)
      ((2*(H^preclassMarkedPower J)^J)*V) (1/(2*κ))=
      65536*(Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.spatialBandMultiplicity 2 : ℝ)*
        ratio*κ^5*(16*κ^5+Uquery)*(2*(H^preclassMarkedPower J)^J)*V := by
    unfold polynomialSlabConstant regularCoreSlabConstant ratio
    simp only [one_div,div_eq_mul_inv,mul_inv_rev]
    simp only [inv_inv]
    ring
  rw [heq]
  calc
    _ ≤ 65536*(Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.spatialBandMultiplicity 2 : ℝ)*
        ratio*H^5*(20*H^5)*(2*(H^preclassMarkedPower J)^J)*H^12 := by gcongr
    _ = _ := by
      unfold slabDegreeConstant ratio
      rw [pow_add,pow_mul]
      ring

theorem core_budgets (D J : ℕ) {κ Uquery H V : ℝ}
    (hκ : 0 ≤ κ) (hH : 729 ≤ H) (hκH : κ ≤ H) (hU0 : 0 ≤ Uquery)
    (hU : Uquery ≤ 4*H^2) (hV0 : 0 ≤ V) (hV : V ≤ H^12)
    (hD : slabDegreeConstant D ≤ H) :
    ((H^preclassMarkedPower J)⁻¹)⁻¹ ≤ H^geometryPower J ∧
      (Fintype.card (Mark ((H^100)⁻¹) (preclassRefineMesh H J)) : ℝ) ≤ H^geometryPower J ∧
      polynomialSlabConstant D κ (2*κ) (16*κ^5+Uquery)
        ((2*(H^preclassMarkedPower J)^J)*V) (1/(2*κ)) ≤ H^geometryPower J := by
  have hH1 : 1 ≤ H := by linarith only [hH]
  have hH0 : 0 ≤ H := zero_le_one.trans hH1
  obtain ⟨hP,hM,hS⟩ := geometryPower_bounds J
  refine ⟨by rw [inv_inv]; exact pow_le_pow_right₀ hH1 hP,?_,?_⟩
  · rw [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
    calc _ ≤ H^(1000*(J+1))*2 :=
      mul_le_mul_of_nonneg_right (preclass_refined_count hH J) (by norm_num)
         _ ≤ H^(1000*(J+1))*H := mul_le_mul_of_nonneg_left (by linarith only [hH]) (by positivity)
         _ = H^(1000*(J+1)+1) := (pow_succ _ _).symm
         _ ≤ _ := pow_le_pow_right₀ hH1 hM
  · calc
      _ ≤ slabDegreeConstant D*H^(preclassMarkedPower J*J+22) :=
        polynomial_slab_envelope D J hκ hH1 hκH hU0 hU hV0 hV
      _ ≤ H*H^(preclassMarkedPower J*J+22) := mul_le_mul_of_nonneg_right hD (by positivity)
      _ = H^(J*preclassMarkedPower J+23) := by rw [← pow_succ']; congr 1; ring
      _ ≤ _ := pow_le_pow_right₀ hH1 hS

end
end Submission.Obl.k4_profile_adapted_degree_reduction.OriginalGeometryPowers
