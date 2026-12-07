import Submission.Port.RealIrreducible
import Submission.Obl.nonsymmetric_parabolic_five_witness.JetCertificate

open Function
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.nonsymmetric_parabolic_five_witness

lemma parameter_disks {v : Fin 3 → ℝ} (hv : ∀ i, |v i - center i| ≤ radius) :
    ‖(⟨v 0, 447 / 2500⟩ : ℂ) - cCenter‖ ≤ radius ∧
    ‖(⟨v 1, v 2⟩ : ℂ) - zCenter‖ ≤ 2 * radius := by
  constructor
  · calc
      _ ≤ |((⟨v 0, 447 / 2500⟩ : ℂ) - cCenter).re| +
          |((⟨v 0, 447 / 2500⟩ : ℂ) - cCenter).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ radius := by simpa [cCenter, center] using hv 0
  · calc
      _ ≤ |((⟨v 1, v 2⟩ : ℂ) - zCenter).re| +
          |((⟨v 1, v 2⟩ : ℂ) - zCenter).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ radius + radius := by simpa [zCenter, center] using add_le_add (hv 1) (hv 2)
      _ = 2 * radius := by ring

lemma parameter_equations {v : Fin 3 → ℝ} (hs : system v = 0) :
    (Tantibar (⟨v 0, 447 / 2500⟩ : ℂ))^[5] (⟨v 1, v 2⟩ : ℂ) = ⟨v 1, v 2⟩ ∧
      Complex.normSq (jet ⟨v 0, 447 / 2500⟩ ⟨v 1, v 2⟩ 5).a = 1 := by
  have h0 := congrFun hs 0
  have h1 := congrFun hs 1
  have h2 := congrFun hs 2
  change (realJet (v 0) (447 / 2500) (v 1) (v 2) 5).1 - v 1 = 0 at h0
  change (realJet (v 0) (447 / 2500) (v 1) (v 2) 5).2.1 - v 2 = 0 at h1
  change (realJet (v 0) (447 / 2500) (v 1) (v 2) 5).2.2.1 *
      (realJet (v 0) (447 / 2500) (v 1) (v 2) 5).2.2.1 +
      (realJet (v 0) (447 / 2500) (v 1) (v 2) 5).2.2.2 *
      (realJet (v 0) (447 / 2500) (v 1) (v 2) 5).2.2.2 - 1 = 0 at h2
  have hj := realJet_eq (v 0) (447 / 2500) (v 1) (v 2) 5
  constructor
  · rw [← jet_value, hj.1]
    apply Complex.ext
    · exact sub_eq_zero.mp h0
    · exact sub_eq_zero.mp h1
  · rw [hj.2, Complex.normSq_apply]
    exact sub_eq_zero.mp h2

lemma parameter_geometry {v : Fin 3 → ℝ} (hv : ∀ i, |v i - center i| ≤ radius) :
    ((⟨v 0, 447 / 2500⟩ : ℂ) ^ 3).im ≠ 0 ∧
      Tantibar (⟨v 0, 447 / 2500⟩ : ℂ) (⟨v 1, v 2⟩ : ℂ) ≠ ⟨v 1, v 2⟩ := by
  have h0 := abs_le.mp (hv 0)
  have h1 := abs_le.mp (hv 1)
  have h2 := abs_le.mp (hv 2)
  norm_num [center, radius] at h0 h1 h2
  have hc : -(6 / 5 : ℝ) ≤ v 0 ∧ v 0 ≤ -(11 / 10 : ℝ) := by constructor <;> linarith
  have hx : -(6 / 5 : ℝ) ≤ v 1 ∧ v 1 ≤ -(11 / 10 : ℝ) := by constructor <;> linarith
  have hy : (1 / 10 : ℝ) ≤ v 2 ∧ v 2 ≤ (1 / 5 : ℝ) := by constructor <;> linarith
  constructor
  · intro he
    norm_num [pow_succ, Complex.mul_re, Complex.mul_im] at he
    nlinarith [sq_nonneg (v 0 + 1)]
  · intro he
    have hre := congrArg Complex.re he
    norm_num [Tantibar, pow_two, Complex.mul_re, Complex.mul_im] at hre
    nlinarith [sq_nonneg (v 1 + 1), mul_nonneg (by linarith : 0 ≤ 1 / 5 - v 2)
      (by linarith : 0 ≤ 1 / 5 + v 2)]

lemma exact_period_five {c z : ℂ} (hp : (Tantibar c)^[5] z = z)
    (hf : Tantibar c z ≠ z) :
    ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hmin : minimalPeriod (Tantibar c) z = 5 := minimalPeriod_eq_prime hp hf
  intro n hn hn5 he
  have hd := (show IsPeriodicPt (Tantibar c) n z from he).minimalPeriod_dvd
  rw [hmin] at hd
  have := Nat.le_of_dvd hn hd
  omega

lemma quadratic_coefficient_lower {b : ℂ} (hb : ‖b - (⟨-762, -14⟩ : ℂ)‖ ≤ 1) :
    750 ≤ ‖b‖ := by
  have hre := (Complex.abs_re_le_norm (b - (⟨-762, -14⟩ : ℂ))).trans hb
  norm_num [Complex.sub_re] at hre
  have hre' := (abs_le.mp hre).2
  have hnorm := Complex.abs_re_le_norm b
  have hab := neg_abs_le b.re
  linarith

end Submission.Obl.nonsymmetric_parabolic_five_witness
