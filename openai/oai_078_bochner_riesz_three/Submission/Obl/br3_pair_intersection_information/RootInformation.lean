/-
Adapted from: here:o071

Finite pair cap helpers written by session x0270 on o071;
PairInformation was written by session x0303 (commit d13489b).
The library form has no dependency on any obligation module.
-/

import Submission.Obl.br3_pair_intersection_information.Variational
import Submission.Lib.BR3RateModel

namespace Submission.Obl.br3_pair_intersection_information

open Finset
open Submission.Lib.BR3Transport
open Submission.Lib.BR3RateModel
open scoped Classical

/-- Cap mass bounds imply the stochastic root-information estimate for any
finite law with the given marginal, at the supplied level `h`. -/
theorem score_le_support_mass_mul {I J : Type*} [Fintype I] [Fintype J]
    (p : I → J → ℝ) (μ : I → ℝ) (ν w : J → ℝ) (cap : J → Finset I)
    {ρ h C : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hC : 0 < C)
    (hp : ∀ i j, 0 ≤ p i j) (hprob : (∑ i, ∑ j, p i j) = 1)
    (hrow : ∀ i, μ i = ∑ j, p i j) (hcol : ∀ j, ν j = ∑ i, p i j)
    (hsupport : ∀ i j, 0 < p i j → i ∈ cap j)
    (hcap : ∀ j, ∑ i ∈ cap j, μ i ≤ C * ρ ^ (w j - h)) :
    (∑ j, ν j * w j) - tableInformation p / Real.log (1 / ρ) ≤ h + Real.log C / Real.log (1 / ρ) := by
  have hμ (i : I) : 0 ≤ μ i := by rw [hrow]; exact sum_nonneg fun j _ => hp i j
  have hν (j : J) : 0 ≤ ν j := by rw [hcol]; exact sum_nonneg fun i _ => hp i j
  have hμpos (i : I) (j : J) (hij : 0 < p i j) : 0 < μ i := by
    rw [hrow]
    exact hij.trans_le (single_le_sum (fun l _ => hp i l) (mem_univ j))
  have hνpos (i : I) (j : J) (hij : 0 < p i j) : 0 < ν j := by
    rw [hcol]
    exact hij.trans_le (single_le_sum (fun l _ => hp l j) (mem_univ i))
  have hνsum : ∑ j, ν j = 1 := by simp_rw [hcol]; rw [sum_comm, hprob]
  have hpart (j : J) :
      (∑ i, if 0 < p i j then μ i * ν j * ρ ^ (-(w j - h)) else 0) ≤ C * ν j := by
    rw [show -(w j - h) = h - w j by ring]
    calc
      _ ≤ ∑ i, (if i ∈ cap j then μ i else 0) * (ν j * ρ ^ (h - w j)) := by
        apply sum_le_sum
        intro i _
        by_cases hij : 0 < p i j
        · simp only [ite_eq_left hij, ite_eq_left (hsupport i j hij)]
          exact le_of_eq (by ring)
        · simp only [ite_eq_right hij]
          exact mul_nonneg (by split_ifs <;> first | exact hμ i | exact le_rfl)
            (mul_nonneg (hν j) (Real.rpow_pos_of_pos hρ _).le)
      _ = (∑ i ∈ cap j, μ i) * (ν j * ρ ^ (h - w j)) := by
        rw [← sum_mul, ← sum_filter]
        simp
      _ ≤ (C * ρ ^ (w j - h)) * (ν j * ρ ^ (h - w j)) :=
        mul_le_mul_of_nonneg_right (hcap j)
          (mul_nonneg (hν j) (Real.rpow_pos_of_pos hρ _).le)
      _ = (C * ν j) * (ρ ^ (w j - h) * ρ ^ (h - w j)) := by ring
      _ = C * ν j := by
        rw [← Real.rpow_add hρ]
        simp
  have hpartition : (∑ x : I × J, if 0 < p x.1 x.2 then
      (μ x.1 * ν x.2) * ρ ^ (-(w x.2 - h)) else 0) ≤ C := by
    rw [Fintype.sum_prod_type, sum_comm]
    calc
      _ ≤ ∑ j, C * ν j := sum_le_sum fun j _ => hpart j
      _ = C := by rw [← mul_sum, hνsum, mul_one]
  have hg := gibbs_rpow_bound (fun x : I × J => p x.1 x.2)
    (fun x : I × J => μ x.1 * ν x.2) (fun x : I × J => w x.2 - h)
    hρ hρ1 (fun x => hp x.1 x.2)
    (by simpa only [Fintype.sum_prod_type] using hprob)
    (fun x => mul_nonneg (hμ x.1) (hν x.2))
    (fun x hx => mul_pos (hμpos x.1 x.2 hx) (hνpos x.1 x.2 hx)) hpartition
  have hw : (∑ x : I × J, p x.1 x.2 * (w x.2 - h)) =
      (∑ j, ν j * w j) - h := by
    rw [Fintype.sum_prod_type]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hprob, one_mul]
    rw [sum_comm (f := fun i j => p i j * w j)]
    simp only [← sum_mul, ← hcol]
  have hi : (∑ x : I × J, p x.1 x.2 * Real.log (p x.1 x.2 / (μ x.1 * ν x.2))) =
      tableInformation p := by
    rw [tableInformation_eq_sum p hp]
    simp only [Fintype.sum_prod_type, ← hrow, ← hcol]
  rw [hw, hi] at hg
  linarith

/-- Unit-constant support mass bounds give the exact stochastic root estimate. -/
theorem score_le_support_mass {I J : Type*} [Fintype I] [Fintype J]
    (p : I → J → ℝ) (μ : I → ℝ) (ν w : J → ℝ) (cap : J → Finset I)
    {ρ h : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hp : ∀ i j, 0 ≤ p i j) (hprob : (∑ i, ∑ j, p i j) = 1)
    (hrow : ∀ i, μ i = ∑ j, p i j) (hcol : ∀ j, ν j = ∑ i, p i j)
    (hsupport : ∀ i j, 0 < p i j → i ∈ cap j)
    (hcap : ∀ j, ∑ i ∈ cap j, μ i ≤ ρ ^ (w j - h)) :
    (∑ j, ν j * w j) - tableInformation p / Real.log (1 / ρ) ≤ h := by
  have hh := score_le_support_mass_mul p μ ν w cap hρ hρ1 (by norm_num : (0 : ℝ) < 1)
    hp hprob hrow hcol hsupport (fun j => by simpa only [one_mul] using hcap j)
  simpa only [Real.log_one, zero_div, add_zero] using hh

/-- The frozen cap inequality controls every admissible stochastic root
test, with no assumption that the cap level is attained. -/
theorem rootBound_of_capMassBound {n : ℕ} {ρ γ L h : ℝ}
    {μ : Fin n → ℝ} {V A₀ : Fin n → ℂ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hμsum : ∑ i, μ i = 1)
    (hcap : CapMassBound ρ γ L μ V A₀ h) : RootBound ρ γ L μ V A₀ h := by
  intro m p b a r z w hp hrow hshape hcompat
  let cap (j : Fin m) : Finset (Fin n) := univ.filter fun i =>
    InRectangle (V i) (z j) (r j) (ρ ^ b j) (ρ ^ a j) ∧
      InRectangle (A₀ i) (w j) (r j) (ρ ^ b j) (ρ ^ a j)
  have hprob : (∑ i, ∑ j, p i j) = 1 := by simp_rw [hrow]; exact hμsum
  have hc (j : Fin m) : ∑ i ∈ cap j, μ i ≤ ρ ^ (apertureWeight γ (b j) (a j) - h) := by
    simpa only [cap, InRectangle, and_assoc, apertureWeight] using
      hcap (b j) (a j) (r j) (z j) (w j) (hshape j).1 (hshape j).2.1
        (hshape j).2.2.1 (hshape j).2.2.2
  have hs := score_le_support_mass p μ (fun j => ∑ i, p i j)
    (fun j => apertureWeight γ (b j) (a j)) cap hρ hρ1 hp hprob
    (fun i => (hrow i).symm) (fun _ => rfl)
    (fun i j hij => mem_filter.mpr ⟨mem_univ i, hcompat i j hij⟩) hc
  simp only [sum_mul] at hs
  rw [sum_comm (f := fun j i => p i j * apertureWeight γ (b j) (a j))] at hs
  simp only [tableInformation_eq_sum p hp, hrow] at hs
  simp only [mul_sub, ← mul_div_assoc, sum_sub_distrib, ← sum_div]
  exact hs

end Submission.Obl.br3_pair_intersection_information
