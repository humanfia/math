import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.p6coaxal.radical`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.p6coaxal__radical`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/p6coaxal__radical/`
belong to this obligation.
-/

namespace Submission.Obl.p6coaxal__radical

lemma coeff_identity_A (p q r : ℝ)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hqr1 : 1 - q * r ≠ 0) (hpr1 : 1 - p * r ≠ 0) (hpq1 : 1 - p * q ≠ 0)
    (h : p * q * r = p + q + r + 1) :
    ((-r - (1 + r) * (q * (1 - p) / (1 - p * q)) - ((p * (1 - q) / (1 - p * q)) ^ 2 - (p * (1 - q) / (1 - p * q)) * (q * (1 - p) / (1 - p * q)) + (q * (1 - p) / (1 - p * q)) ^ 2)) / (p * (1 - q) / (1 - p * q) - q * (1 - p) / (1 - p * q))) - (-(1 + p)) = ((r - p) / (p - q)) * ((-(1 + p)) - ((((1 + q) * (-(r * (1 - p)) / (1 - p * r)) - q - (((p - r) / (1 - p * r)) ^ 2 - ((p - r) / (1 - p * r)) * (-(r * (1 - p)) / (1 - p * r)) + (-(r * (1 - p)) / (1 - p * r)) ^ 2)) / ((p - r) / (1 - p * r))))) := by
  have hqr1b : 1 - r * q ≠ 0 := by simpa only [mul_comm] using hqr1
  have hpr1b : 1 - r * p ≠ 0 := by simpa only [mul_comm] using hpr1
  have hpq1b : 1 - q * p ≠ 0 := by simpa only [mul_comm] using hpq1
  have hv1 : (q - r) / (1 - q * r) ≠ 0 := div_ne_zero (sub_ne_zero.mpr hqr) hqr1
  have hv1b : (q - r) / (1 - r * q) ≠ 0 := div_ne_zero (sub_ne_zero.mpr hqr) hqr1b
  have hv2 : (p - r) / (1 - p * r) ≠ 0 := div_ne_zero (sub_ne_zero.mpr hpr) hpr1
  have hv2b : (p - r) / (1 - r * p) ≠ 0 := div_ne_zero (sub_ne_zero.mpr hpr) hpr1b
  have hden3 : p * (1 - q) / (1 - p * q) - q * (1 - p) / (1 - p * q) ≠ 0 := by
    have heq : p * (1 - q) / (1 - p * q) - q * (1 - p) / (1 - p * q)
        = (p - q) / (1 - p * q) := by
      field_simp [hpq1]
      ring
    rw [heq]
    exact div_ne_zero (sub_ne_zero.mpr hpq) hpq1
  have hden3b : p * (1 - q) - q * (1 - p) ≠ 0 := by
    have : p * (1 - q) - q * (1 - p) = p - q := by ring
    rw [this]; exact sub_ne_zero.mpr hpq
  have hqr1' : q * r - 1 ≠ 0 := by
    intro hz; apply hqr1; linarith
  have hmul : p * (q * r - 1) = q + r + 1 := by nlinarith [h]
  have hp_eq : p = (q + r + 1) / (q * r - 1) := by
    rw [eq_div_iff hqr1']
    exact hmul
  field_simp [hqr1, hpr1, hpq1, hqr1b, hpr1b, hpq1b, hv1, hv1b, hv2, hv2b, hden3, hden3b]
  rw [hp_eq]
  field_simp [hqr1']
  ring

lemma coeff_identity_B (p q r : ℝ)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hqr1 : 1 - q * r ≠ 0) (hpr1 : 1 - p * r ≠ 0) (hpq1 : 1 - p * q ≠ 0)
    (h : p * q * r = p + q + r + 1) :
    (1 + r - ((-r - (1 + r) * (q * (1 - p) / (1 - p * q)) - ((p * (1 - q) / (1 - p * q)) ^ 2 - (p * (1 - q) / (1 - p * q)) * (q * (1 - p) / (1 - p * q)) + (q * (1 - p) / (1 - p * q)) ^ 2)) / (p * (1 - q) / (1 - p * q) - q * (1 - p) / (1 - p * q)))) - ((((1 + p) * (-(r * (1 - q)) / (1 - q * r)) - p - ((-(r * (1 - q)) / (1 - q * r)) ^ 2 - (-(r * (1 - q)) / (1 - q * r)) * ((q - r) / (1 - q * r)) + ((q - r) / (1 - q * r)) ^ 2)) / ((q - r) / (1 - q * r)))) = ((r - p) / (p - q)) * (((((1 + p) * (-(r * (1 - q)) / (1 - q * r)) - p - ((-(r * (1 - q)) / (1 - q * r)) ^ 2 - (-(r * (1 - q)) / (1 - q * r)) * ((q - r) / (1 - q * r)) + ((q - r) / (1 - q * r)) ^ 2)) / ((q - r) / (1 - q * r)))) - (-(1 + q))) := by
  have hqr1b : 1 - r * q ≠ 0 := by simpa only [mul_comm] using hqr1
  have hpr1b : 1 - r * p ≠ 0 := by simpa only [mul_comm] using hpr1
  have hpq1b : 1 - q * p ≠ 0 := by simpa only [mul_comm] using hpq1
  have hv1 : (q - r) / (1 - q * r) ≠ 0 := div_ne_zero (sub_ne_zero.mpr hqr) hqr1
  have hv1b : (q - r) / (1 - r * q) ≠ 0 := div_ne_zero (sub_ne_zero.mpr hqr) hqr1b
  have hv2 : (p - r) / (1 - p * r) ≠ 0 := div_ne_zero (sub_ne_zero.mpr hpr) hpr1
  have hv2b : (p - r) / (1 - r * p) ≠ 0 := div_ne_zero (sub_ne_zero.mpr hpr) hpr1b
  have hden3 : p * (1 - q) / (1 - p * q) - q * (1 - p) / (1 - p * q) ≠ 0 := by
    have heq : p * (1 - q) / (1 - p * q) - q * (1 - p) / (1 - p * q)
        = (p - q) / (1 - p * q) := by
      field_simp [hpq1]
      ring
    rw [heq]
    exact div_ne_zero (sub_ne_zero.mpr hpq) hpq1
  have hden3b : p * (1 - q) - q * (1 - p) ≠ 0 := by
    have : p * (1 - q) - q * (1 - p) = p - q := by ring
    rw [this]; exact sub_ne_zero.mpr hpq
  have hqr1' : q * r - 1 ≠ 0 := by
    intro hz; apply hqr1; linarith
  have hmul : p * (q * r - 1) = q + r + 1 := by nlinarith [h]
  have hp_eq : p = (q + r + 1) / (q * r - 1) := by
    rw [eq_div_iff hqr1']
    exact hmul
  field_simp [hqr1, hpr1, hpq1, hqr1b, hpr1b, hpq1b, hv1, hv1b, hv2, hv2b, hden3, hden3b]
  rw [hp_eq]
  have hqr1c : -1 + r * q ≠ 0 := by intro hz; apply hqr1'; linarith
  have hqr1d : -1 + q * r ≠ 0 := by intro hz; apply hqr1'; linarith
  have hqr1e : r * q - 1 ≠ 0 := by intro hz; apply hqr1'; linarith
  have hqr1f : 1 - r * q ≠ 0 := hqr1b
  field_simp [hqr1', hqr1b, hqr1c, hqr1d, hqr1e]
  ring

end Submission.Obl.p6coaxal__radical

theorem Submission.p6coaxal.radical : ∀ p q r : ℝ, p ∈ Set.Ioo (-1/2 : ℝ) 1 → q ∈ Set.Ioo (-1/2 : ℝ) 1 → r ∈ Set.Ioo (-1/2 : ℝ) 1 → p ≠ q → p ≠ r → q ≠ r → p * q * r = p + q + r + 1 → ∀ X Y : ℝ, ((X) ^ 2 - (X) * (Y) + (Y) ^ 2 + (-(1 + p)) * (X) + ((((1 + p) * (-(r * (1 - q)) / (1 - q * r)) - p - ((-(r * (1 - q)) / (1 - q * r)) ^ 2 - (-(r * (1 - q)) / (1 - q * r)) * ((q - r) / (1 - q * r)) + ((q - r) / (1 - q * r)) ^ 2)) / ((q - r) / (1 - q * r)))) * (Y) + (p) = 0) → ((X) ^ 2 - (X) * (Y) + (Y) ^ 2 + ((((1 + q) * (-(r * (1 - p)) / (1 - p * r)) - q - (((p - r) / (1 - p * r)) ^ 2 - ((p - r) / (1 - p * r)) * (-(r * (1 - p)) / (1 - p * r)) + (-(r * (1 - p)) / (1 - p * r)) ^ 2)) / ((p - r) / (1 - p * r)))) * (X) + (-(1 + q)) * (Y) + (q) = 0) → ((X) ^ 2 - (X) * (Y) + (Y) ^ 2 + (((-r - (1 + r) * (q * (1 - p) / (1 - p * q)) - ((p * (1 - q) / (1 - p * q)) ^ 2 - (p * (1 - q) / (1 - p * q)) * (q * (1 - p) / (1 - p * q)) + (q * (1 - p) / (1 - p * q)) ^ 2)) / (p * (1 - q) / (1 - p * q) - q * (1 - p) / (1 - p * q)))) * (X) + ((1 + r - ((-r - (1 + r) * (q * (1 - p) / (1 - p * q)) - ((p * (1 - q) / (1 - p * q)) ^ 2 - (p * (1 - q) / (1 - p * q)) * (q * (1 - p) / (1 - p * q)) + (q * (1 - p) / (1 - p * q)) ^ 2)) / (p * (1 - q) / (1 - p * q) - q * (1 - p) / (1 - p * q))))) * (Y) + (r) = 0) := by
  intro p q r hp hq hr hp_ne_q hp_ne_r hq_ne_r h X Y hA hB
  have hp_lt : p < 1 := hp.2
  have hp_gt : -1/2 < p := hp.1
  have hq_lt : q < 1 := hq.2
  have hq_gt : -1/2 < q := hq.1
  have hr_lt : r < 1 := hr.2
  have hr_gt : -1/2 < r := hr.1
  have hqr_lt : q * r < 1 := by
    nlinarith [mul_pos (sub_pos.mpr hq_lt) (sub_pos.mpr hr_lt), hq_gt, hr_gt]
  have hpr_lt : p * r < 1 := by
    nlinarith [mul_pos (sub_pos.mpr hp_lt) (sub_pos.mpr hr_lt), hp_gt, hr_gt]
  have hpq_lt : p * q < 1 := by
    nlinarith [mul_pos (sub_pos.mpr hp_lt) (sub_pos.mpr hq_lt), hp_gt, hq_gt]
  have hqr1 : 1 - q * r ≠ 0 := by linarith
  have hpr1 : 1 - p * r ≠ 0 := by linarith
  have hpq1 : 1 - p * q ≠ 0 := by linarith
  have hE1 := Submission.Obl.p6coaxal__radical.coeff_identity_A p q r hp_ne_q hp_ne_r hq_ne_r hqr1 hpr1 hpq1 h
  have hE2 := Submission.Obl.p6coaxal__radical.coeff_identity_B p q r hp_ne_q hp_ne_r hq_ne_r hqr1 hpr1 hpq1 h
  set u1 : ℝ := -(r * (1 - q)) / (1 - q * r) with hu1
  set v1 : ℝ := (q - r) / (1 - q * r) with hv1d
  set u2 : ℝ := -(r * (1 - p)) / (1 - p * r) with hu2
  set v2 : ℝ := (p - r) / (1 - p * r) with hv2d
  set u3 : ℝ := q * (1 - p) / (1 - p * q) with hu3
  set v3 : ℝ := p * (1 - q) / (1 - p * q) with hv3d
  set aA : ℝ := -(1 + p) with haA
  set bA : ℝ := ((1 + p) * u1 - p - (u1 ^ 2 - u1 * v1 + v1 ^ 2)) / v1 with hbA
  set aB : ℝ := ((1 + q) * u2 - q - (v2 ^ 2 - v2 * u2 + u2 ^ 2)) / v2 with haB
  set bB : ℝ := -(1 + q) with hbB
  set aC : ℝ := (-r - (1 + r) * u3 - (v3 ^ 2 - v3 * u3 + u3 ^ 2)) / (v3 - u3) with haC
  set bC : ℝ := 1 + r - aC with hbC
  have hpq' : p - q ≠ 0 := sub_ne_zero.mpr hp_ne_q
  have E0 : r - p = ((r - p) / (p - q)) * (p - q) := by
    field_simp [hpq']
  have key : X ^ 2 - X * Y + Y ^ 2 + aC * X + bC * Y + r
      = (X ^ 2 - X * Y + Y ^ 2 + aA * X + bA * Y + p)
        + ((r - p) / (p - q)) * ((X ^ 2 - X * Y + Y ^ 2 + aA * X + bA * Y + p)
          - (X ^ 2 - X * Y + Y ^ 2 + aB * X + bB * Y + q)) := by
    linear_combination (X : ℝ) * hE1 + (Y : ℝ) * hE2 + E0
  have hd : (X ^ 2 - X * Y + Y ^ 2 + aA * X + bA * Y + p)
      - (X ^ 2 - X * Y + Y ^ 2 + aB * X + bB * Y + q) = 0 := by
    rw [hA, hB]; ring
  rw [key, hd, hA]
  ring
