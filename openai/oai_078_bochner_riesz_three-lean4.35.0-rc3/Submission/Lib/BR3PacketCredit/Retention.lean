/-
Adapted from: here:o044
Finite packet credit and candidate laws, developed by session x0156.
-/

import Mathlib

/-!
Finite conditional-credit retention, as in Lemma 11.1 of the supplied paper.
The arrays are joint laws before and after restricting to an event. Restriction
does not have to be determined by either displayed coordinate.
-/

namespace Submission.Lib.BR3PacketCredit

open scoped BigOperators

/-- After conditioning on an event of mass `pA`, the rows whose retention
fraction is below `pA * z` have total conditional mass at most `z`.
Every other positive row retains a pointwise conditional bound, with the
explicit factor `1 / (pA * z)`. -/
theorem conditional_credit_retention
    {P W : Type*} [Fintype P] [Fintype W]
    (p a : P → W → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (ha : ∀ i j, 0 ≤ a i j)
    (hap : ∀ i j, a i j ≤ p i j)
    (hpsum : (∑ i, ∑ j, p i j) = 1)
    {pA u z : ℝ} (hpA : pA = ∑ i, ∑ j, a i j)
    (hpApos : 0 < pA) (hu : 0 ≤ u) (hz : 0 < z)
    (hcredit : ∀ i j, p i j ≤ u * ∑ k, p i k) :
    (∑ i, if (∑ j, a i j) < pA * z * ∑ j, p i j
      then (∑ j, a i j) / pA else 0) ≤ z ∧
    ∀ i, pA * z * ∑ j, p i j ≤ ∑ j, a i j →
      0 < ∑ j, a i j → ∀ j,
        a i j / (∑ k, a i k) ≤ u / (pA * z) := by
  classical
  constructor
  · have hterm (i : P) :
        (if (∑ j, a i j) < pA * z * ∑ j, p i j
          then (∑ j, a i j) / pA else 0) ≤ z * ∑ j, p i j := by
      split_ifs with hi
      · apply (div_le_iff₀ hpApos).mpr
        nlinarith [hi.le]
      · exact mul_nonneg hz.le (Finset.sum_nonneg fun j _ => hp i j)
    calc
      _ ≤ ∑ i, z * ∑ j, p i j := Finset.sum_le_sum fun i _ => hterm i
      _ = z := by rw [← Finset.mul_sum, hpsum, mul_one]
  · intro i hrow hrowpos j
    apply (div_le_div_iff₀ hrowpos (mul_pos hpApos hz)).mpr
    have hpoint : a i j ≤ u * ∑ k, p i k := (hap i j).trans (hcredit i j)
    have hmul := mul_le_mul_of_nonneg_right hpoint (mul_pos hpApos hz).le
    have hrowmul := mul_le_mul_of_nonneg_left hrow hu
    nlinarith

/-- The exact exponent cost of restricting to an event, in the normalized
logarithm convention of the packet scores. -/
theorem conditional_credit_retention_pow
    {P W : Type*} [Fintype P] [Fintype W]
    (p a : P → W → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (ha : ∀ i j, 0 ≤ a i j)
    (hap : ∀ i j, a i j ≤ p i j)
    (hpsum : (∑ i, ∑ j, p i j) = 1)
    {pA e k alpha zeta : ℝ} (hpA : pA = ∑ i, ∑ j, a i j)
    (hpApos : 0 < pA) (he : 0 < e) (he1 : e < 1)
    (hcredit : ∀ i j, p i j ≤ e ^ (k - alpha) * ∑ l, p i l) :
    (∑ i, if (∑ j, a i j) < pA * e ^ zeta * ∑ j, p i j
      then (∑ j, a i j) / pA else 0) ≤ e ^ zeta ∧
    ∀ i, pA * e ^ zeta * ∑ j, p i j ≤ ∑ j, a i j →
      0 < ∑ j, a i j → ∀ j,
        a i j / (∑ l, a i l) ≤
          e ^ (k - alpha - zeta - Real.log (1 / pA) / Real.log (1 / e)) := by
  have he0 : Real.log e ≠ 0 := (Real.log_neg he he1).ne
  have hfactor :
      e ^ (k - alpha) / (pA * e ^ zeta) =
        e ^ (k - alpha - zeta - Real.log (1 / pA) / Real.log (1 / e)) := by
    apply Real.log_injOn_pos
      (div_pos (Real.rpow_pos_of_pos he _) (mul_pos hpApos (Real.rpow_pos_of_pos he _)))
      (Real.rpow_pos_of_pos he _)
    rw [Real.log_div (Real.rpow_pos_of_pos he _).ne'
        (mul_pos hpApos (Real.rpow_pos_of_pos he _)).ne',
      Real.log_mul hpApos.ne' (Real.rpow_pos_of_pos he _).ne',
      Real.log_rpow he, Real.log_rpow he, Real.log_rpow he]
    simp only [one_div, Real.log_inv]
    field_simp
    <;> ring
  obtain ⟨hbad, hgood⟩ := conditional_credit_retention p a hp ha hap hpsum hpA hpApos
    (Real.rpow_pos_of_pos he _).le (Real.rpow_pos_of_pos he _) hcredit
  refine ⟨hbad, ?_⟩
  intro i hi hipos j
  simpa only [hfactor] using hgood i hi hipos j

/-- A conditional point-probability bound gives its normalized Shannon
entropy lower bound, with zero masses included in the displayed sum. -/
theorem conditional_entropy_ge_credit
    {P W : Type*} [Fintype P] [Fintype W]
    (p : P → W → ℝ) (hp : ∀ i j, 0 ≤ p i j)
    (hpsum : (∑ i, ∑ j, p i j) = 1)
    {e credit : ℝ} (he : 0 < e) (he1 : e < 1)
    (hcredit : ∀ i j, p i j ≤ e ^ credit * ∑ k, p i k) :
    credit ≤ -(∑ i, ∑ j, p i j *
      Real.log (p i j / (∑ k, p i k))) / Real.log (1 / e) := by
  have hell : 0 < Real.log (1 / e) := Real.log_pos ((one_lt_div he).mpr he1)
  have hterm (i : P) (j : W) :
      p i j * Real.log (p i j / (∑ k, p i k)) ≤
        p i j * (credit * Real.log e) := by
    by_cases hz : p i j = 0
    · simp [hz]
    have hij : 0 < p i j := lt_of_le_of_ne (hp i j) (Ne.symm hz)
    have hrow : 0 < ∑ k, p i k := hij.trans_le
      (Finset.single_le_sum (fun k _ => hp i k) (Finset.mem_univ j))
    have hratio : p i j / (∑ k, p i k) ≤ e ^ credit :=
      (div_le_iff₀ hrow).mpr (hcredit i j)
    have hlog := Real.log_le_log (div_pos hij hrow) hratio
    rw [Real.log_rpow he] at hlog
    exact mul_le_mul_of_nonneg_left hlog hij.le
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm i j
  simp only [← Finset.sum_mul, hpsum, one_mul] at hsum
  apply (le_div_iff₀ hell).mpr
  simp only [one_div, Real.log_inv] at *
  linarith

end Submission.Lib.BR3PacketCredit
