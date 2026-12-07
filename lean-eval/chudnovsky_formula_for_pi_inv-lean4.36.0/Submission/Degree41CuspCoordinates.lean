import Submission.Degree41ScaledAsymptotics
import Submission.Degree41Holomorphic

set_option warningAsError false

noncomputable section

open Complex Filter Function UpperHalfPlane
open scoped BigOperators Topology

namespace Degree41Analytic

open WeberSystemCertificate

def degree41Cusp (z : ℍ) : ℂ :=
  Periodic.qParam 82 z

def degree41Lead (z : ℍ) : ℂ :=
  Complex.exp (-Real.pi * Complex.I * (z : ℂ) / 984)

theorem degree41Cusp_ne_zero (z : ℍ) : degree41Cusp z ≠ 0 := by
  exact Periodic.qParam_ne_zero z

theorem degree41Lead_ne_zero (z : ℍ) : degree41Lead z ≠ 0 := by
  exact Complex.exp_ne_zero _

theorem degree41Cusp_norm_lt_one (z : ℍ) : ‖degree41Cusp z‖ < 1 := by
  exact Periodic.norm_qParam_lt_one (by norm_num) z.im_pos

theorem degree41Cusp_tendsto_zero :
    Tendsto degree41Cusp atImInfty (nhds 0) := by
  exact qParam_tendsto_atImInfty (by norm_num)

theorem degree41Lead_pow_24_mul_cusp (z : ℍ) :
    degree41Lead z ^ 24 * degree41Cusp z = 1 := by
  simp only [degree41Lead, degree41Cusp, Periodic.qParam]
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  convert Complex.exp_zero using 2
  push_cast
  ring

theorem degree41Lead_pow_1680_mul_cusp_pow_70 (z : ℍ) :
    degree41Lead z ^ 1680 * degree41Cusp z ^ 70 = 1 := by
  calc
    degree41Lead z ^ 1680 * degree41Cusp z ^ 70 =
        (degree41Lead z ^ 24 * degree41Cusp z) ^ 70 := by
          rw [mul_pow, ← pow_mul]
    _ = 1 := by rw [degree41Lead_pow_24_mul_cusp]; simp

theorem degree41Lead_pow_1728_mul_cusp_pow_72 (z : ℍ) :
    degree41Lead z ^ 1728 * degree41Cusp z ^ 72 = 1 := by
  calc
    degree41Lead z ^ 1728 * degree41Cusp z ^ 72 =
        (degree41Lead z ^ 24 * degree41Cusp z) ^ 72 := by
          rw [mul_pow, ← pow_mul]
    _ = 1 := by rw [degree41Lead_pow_24_mul_cusp]; simp

theorem halfQ_eq_degree41Cusp_pow_41 (z : ℍ) :
    halfQ z = degree41Cusp z ^ 41 := by
  simp only [halfQ, degree41Cusp, Periodic.qParam]
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem weberLead_eq_degree41Lead_pow_41 (z : ℍ) :
    weberLead z = degree41Lead z ^ 41 := by
  simp only [weberLead, degree41Lead]
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem halfQ_repPoint_some (nu : Fin 41) (z : ℍ) :
    halfQ (repPoint (some nu) z) =
      Degree41TaylorKernel.zeta41 ^ (24 * (nu : Nat)) * degree41Cusp z := by
  simp only [halfQ, Periodic.qParam, coe_repPoint, repArg,
    Degree41TaylorKernel.zeta41, degree41Cusp]
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem weberLead_repPoint_some (nu : Fin 41) (z : ℍ) :
    weberLead (repPoint (some nu) z) =
      degree41Lead z *
        Degree41TaylorKernel.zeta41 ^ (40 * (nu : Nat)) := by
  simp only [weberLead, degree41Lead, coe_repPoint, repArg,
    Degree41TaylorKernel.zeta41]
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  apply (Complex.exp_eq_exp_iff_exists_int).2
  refine ⟨-(nu : Int), ?_⟩
  push_cast
  ring

theorem halfQ_repPoint_none (z : ℍ) :
    halfQ (repPoint none z) = degree41Cusp z ^ 1681 := by
  simp only [halfQ, Periodic.qParam, coe_repPoint, repArg, degree41Cusp]
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem weberLead_repPoint_none (z : ℍ) :
    weberLead (repPoint none z) = degree41Lead z ^ 1681 := by
  simp only [weberLead, degree41Lead, coe_repPoint, repArg]
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem weberF_base_cusp (z : ℍ) :
    weberF z = degree41Lead z ^ 41 *
      Degree41Analytic.oddProduct (degree41Cusp z ^ 41) := by
  rw [weberF_eq_weberLead_mul_oddProduct,
    weberLead_eq_degree41Lead_pow_41, halfQ_eq_degree41Cusp_pow_41]

theorem rootValue_base_some_cusp (nu : Fin 41) (z : ℍ) :
    rootValue baseState (some nu) z = degree41Lead z *
      Degree41TaylorKernel.fullTranslatedRootValue nu (degree41Cusp z) := by
  rw [rootValue, scaledState_baseState, baseState_value,
    weberF_eq_weberLead_mul_oddProduct,
    weberLead_repPoint_some, halfQ_repPoint_some]
  simp only [Degree41TaylorKernel.fullTranslatedRootValue]
  ring

theorem rootValue_base_none_cusp (z : ℍ) :
    rootValue baseState none z = degree41Lead z ^ 1681 *
      Degree41Analytic.oddProduct (degree41Cusp z ^ 1681) := by
  rw [rootValue, scaledState_baseState, baseState_value,
    weberF_eq_weberLead_mul_oddProduct,
    weberLead_repPoint_none, halfQ_repPoint_none]

end Degree41Analytic
