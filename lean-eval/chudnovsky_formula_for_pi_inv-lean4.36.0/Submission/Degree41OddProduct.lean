import Submission.Degree41Roots
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

set_option warningAsError false

noncomputable section

open Complex Filter Function UpperHalfPlane
open scoped BigOperators ModularForm

namespace Degree41Analytic

open WeberSystemCertificate

def etaEulerProduct (q : ℂ) : ℂ :=
  ∏' n : Nat, (1 - q ^ (n + 1))

def oddProduct (t : ℂ) : ℂ :=
  ∏' n : Nat, (1 + t ^ (2 * n + 1))

theorem norm_sq_lt_one {t : ℂ} (ht : ‖t‖ < 1) : ‖t ^ 2‖ < 1 := by
  rw [norm_pow]
  nlinarith [norm_nonneg t]

theorem summable_odd_powers {t : ℂ} (ht : ‖t‖ < 1) :
    Summable (fun k : Nat ↦ t ^ (2 * k + 1)) := by
  have h := (summable_geometric_of_norm_lt_one (norm_sq_lt_one ht)).mul_left t
  refine h.congr fun k ↦ ?_
  rw [← pow_mul, pow_add]
  ring

lemma neg_pow_odd_term (t : ℂ) (k : Nat) :
    1 - (-t) ^ (2 * k + 1) = 1 + t ^ (2 * k + 1) := by
  simp [pow_add, pow_mul]

lemma neg_pow_even_term (t : ℂ) (k : Nat) :
    1 - (-t) ^ (2 * k + 2) = 1 - (t ^ 2) ^ (k + 1) := by
  congr 1
  simp [pow_add, pow_mul]

theorem multipliable_neg_odd_terms {t : ℂ} (ht : ‖t‖ < 1) :
    Multipliable (fun k : Nat ↦ 1 - (-t) ^ (2 * k + 1)) := by
  exact (multipliable_one_add_of_summable (summable_odd_powers ht).norm).congr
    fun k ↦ (neg_pow_odd_term t k).symm

theorem multipliable_neg_even_terms {t : ℂ} (ht : ‖t‖ < 1) :
    Multipliable (fun k : Nat ↦ 1 - (-t) ^ (2 * k + 2)) := by
  exact (ModularForm.multipliable_one_sub_pow (norm_sq_lt_one ht)).congr
    fun k ↦ (neg_pow_even_term t k).symm

theorem etaEulerProduct_neg_split {t : ℂ} (ht : ‖t‖ < 1) :
    etaEulerProduct (-t) = oddProduct t * etaEulerProduct (t ^ 2) := by
  have heven : Multipliable (fun k : Nat ↦ 1 - (-t) ^ (2 * k + 1)) :=
    multipliable_neg_odd_terms ht
  have hodd : Multipliable (fun k : Nat ↦ 1 - (-t) ^ (2 * k + 2)) :=
    multipliable_neg_even_terms ht
  have hsplit := tprod_even_mul_odd
    (f := fun n : Nat ↦ 1 - (-t) ^ (n + 1)) heven hodd
  calc
    etaEulerProduct (-t) =
        (∏' k : Nat, (1 - (-t) ^ (2 * k + 1))) *
          ∏' k : Nat, (1 - (-t) ^ (2 * k + 2)) := hsplit.symm
    _ = oddProduct t * etaEulerProduct (t ^ 2) := by
      rw [tprod_congr (neg_pow_odd_term t), tprod_congr (neg_pow_even_term t)]
      rfl

def halfQ (z : ℍ) : ℂ := Periodic.qParam 2 z

def weberLead (z : ℍ) : ℂ :=
  Complex.exp (-Real.pi * Complex.I * (z : ℂ) / 24)

theorem norm_halfQ_lt_one (z : ℍ) : ‖halfQ z‖ < 1 := by
  exact Periodic.norm_qParam_lt_one (by norm_num) z.im_pos

theorem qParam_one_eq_halfQ_sq (z : ℍ) :
    Periodic.qParam 1 z = halfQ z ^ 2 := by
  simp only [Periodic.qParam, halfQ, Complex.ofReal_one, div_one]
  rw [← Complex.exp_nat_mul]
  congr 1
  norm_num
  ring

theorem qParam_halfShift_eq_neg_halfQ (z : ℍ) :
    Periodic.qParam 1 (halfShiftPoint z) = -halfQ z := by
  rw [WeberSystemCertificate.qParam_halfShift_eq_neg_half, neg_inj]
  simp only [Periodic.qParam, halfQ, coe_halfPoint, halfArg,
    Complex.ofReal_one, div_one]
  congr 1
  push_cast
  ring

theorem eta_eq_q_mul_euler (z : ℍ) :
    ModularForm.eta z = Periodic.qParam 24 z *
      etaEulerProduct (Periodic.qParam 1 z) := by
  rfl

theorem etaEulerProduct_halfQ_sq_ne_zero (z : ℍ) :
    etaEulerProduct (halfQ z ^ 2) ≠ 0 := by
  rw [← qParam_one_eq_halfQ_sq]
  exact ModularForm.eta_tprod_ne_zero z.2

theorem weber_leading_factor (z : ℍ) :
    weberPhase * Periodic.qParam 24 (halfShiftPoint z) /
      Periodic.qParam 24 z = weberLead z := by
  simp only [weberPhase, weberLead, Periodic.qParam, coe_halfShiftPoint,
    halfShiftArg]
  rw [div_eq_mul_inv, ← Complex.exp_neg, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  norm_num
  ring

theorem weberF_eq_weberLead_mul_oddProduct (z : ℍ) :
    weberF z = weberLead z * oddProduct (halfQ z) := by
  have hq : Periodic.qParam 24 z ≠ 0 := Periodic.qParam_ne_zero z
  have hp := etaEulerProduct_halfQ_sq_ne_zero z
  rw [weberF]
  change weberPhase * ModularForm.eta (halfShiftPoint z) /
      ModularForm.eta z = weberLead z * oddProduct (halfQ z)
  rw [eta_eq_q_mul_euler (halfShiftPoint z), eta_eq_q_mul_euler z,
    qParam_halfShift_eq_neg_halfQ, qParam_one_eq_halfQ_sq,
    etaEulerProduct_neg_split (norm_halfQ_lt_one z)]
  calc
    weberPhase *
          (Periodic.qParam 24 (halfShiftPoint z) *
            (oddProduct (halfQ z) * etaEulerProduct (halfQ z ^ 2))) /
        (Periodic.qParam 24 z * etaEulerProduct (halfQ z ^ 2)) =
        (weberPhase * Periodic.qParam 24 (halfShiftPoint z) /
          Periodic.qParam 24 z) * oddProduct (halfQ z) := by
      field_simp [hq, hp]
    _ = weberLead z * oddProduct (halfQ z) := by
      rw [weber_leading_factor]

end Degree41Analytic
