/- Adapted from: here:o267
   Session x0945, commit 0ec669f1, Submission/Obl/k4_original_potential_reference_completion/DominantPolynomialLayer.lean.
   General library export; earlier provenance comments are retained below. -/
import Submission.Lib.K4PotentialPlaneMenus.Basic
import Submission.Lib.K4PotentialPlaneMenus.GlobalJetControl

namespace Submission.Lib.K4PotentialPlaneMenus.GlobalJetControl

open MvPolynomial Set
open Submission.Lib.K4ChartLifting
open scoped BigOperators

noncomputable section

/-- One globally chosen layer dominates the upper tail. Its lower mass
bound depends only on the fixed degree and the displayed precision T. -/
theorem exists_dominant_polynomial_layer (P : MvPolynomial (Fin 3) ℝ) {q : ℕ}
    (hP : P.totalDegree ≤ q) {T : ℝ} (hT : 1 ≤ T)
    (hL : 0 < coeffL1 (PlaneTailTransport.higherPart P)) :
    ∃ k : ℕ, 3 ≤ k ∧ k ≤ q ∧
      0 < coeffL1 (homogeneousComponent k P) ∧
      coeffL1 (PlaneTailTransport.higherPart P) ≤
        ((q : ℝ) + 1) ^ 3 * T ^ q * coeffL1 (homogeneousComponent k P) ∧
      coeffL1 (tail P k) ≤
        ((q : ℝ) + 1) ^ 3 * (coeffL1 (homogeneousComponent k P) / T) := by
  classical
  let I := Finset.Icc 3 q
  let a (k : ℕ) := coeffL1 (homogeneousComponent k P)
  have hsupp : (PlaneTailTransport.higherPart P).support.Nonempty := by
    by_contra hn
    have he : (PlaneTailTransport.higherPart P).support = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hn
    simp only [coeffL1, he, Finset.sum_empty, lt_self_iff_false] at hL
  obtain ⟨m, hm⟩ := hsupp
  have hmcoeff := mem_support_iff.mp hm
  have hmhigh : 3 ≤ m.degree := by
    by_contra hn
    rw [PlaneTailTransport.higherPart_coeff, ite_eq_right hn] at hmcoeff
    exact hmcoeff rfl
  have hmP : P.coeff m ≠ 0 := by
    simpa only [PlaneTailTransport.higherPart_coeff, ite_eq_left hmhigh] using hmcoeff
  have hmdeg : m.degree ≤ q := by
    exact (le_totalDegree (mem_support_iff.mpr hmP)).trans hP
  have hma : 0 < a m.degree := by
    apply (abs_pos.mpr hmP).trans_le
    have hh := abs_coeff_le_coeffL1 (homogeneousComponent m.degree P) m
    simpa only [coeff_homogeneousComponent, ite_true] using hh
  have hsum : 0 < ∑ k ∈ I, a k := hma.trans_le
    (Finset.single_le_sum (f := a) (fun k _ => coeffL1_nonneg (homogeneousComponent k P))
      (show m.degree ∈ I from Finset.mem_Icc.mpr ⟨hmhigh, hmdeg⟩))
  obtain ⟨k, hk, hak, hsumBound, hpoint, hupper⟩ := exists_dominant_homogeneous_layer I a hT
    (fun k _ => coeffL1_nonneg _) (fun k hk => (Finset.mem_Icc.mp hk).2) hsum
  have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
  have hkq : k ≤ q := (Finset.mem_Icc.mp hk).2
  have hq2 : 2 ≤ q := by omega
  have hhighdegree : (PlaneTailTransport.higherPart P).totalDegree ≤ q :=
    (totalDegree_sub _ _).trans
      (max_le hP ((PlaneTailTransport.lowQuadraticPart_degree P).trans hq2))
  have hcoeff (d : Fin 3 →₀ ℕ) :
      |(PlaneTailTransport.higherPart P).coeff d| ≤ T ^ q * a k := by
    rw [PlaneTailTransport.higherPart_coeff]
    split_ifs with hd
    · by_cases hdP : P.coeff d = 0
      · rw [hdP, abs_zero]
        positivity
      · have hdq : d.degree ≤ q := (le_totalDegree (mem_support_iff.mpr hdP)).trans hP
        have hcomp : |P.coeff d| ≤ a d.degree := by
          simpa only [coeff_homogeneousComponent, ite_true] using
            abs_coeff_le_coeffL1 (homogeneousComponent d.degree P) d
        exact hcomp.trans (hpoint d.degree (Finset.mem_Icc.mpr ⟨hd, hdq⟩))
    · rw [abs_zero]
      positivity
  have htail (d : Fin 3 →₀ ℕ) :
      |(tail P k).coeff d| ≤ a k / T := by
    rw [tail_coeff]
    split_ifs with hd
    · by_cases hdP : P.coeff d = 0
      · rw [hdP, abs_zero]
        positivity
      · have hdq : d.degree ≤ q := (le_totalDegree (mem_support_iff.mpr hdP)).trans hP
        have hcomp : |P.coeff d| ≤ a d.degree := by
          simpa only [coeff_homogeneousComponent, ite_true] using
            abs_coeff_le_coeffL1 (homogeneousComponent d.degree P) d
        have hu : a d.degree ≤ a k / T :=
          (le_div_iff₀ (zero_lt_one.trans_le hT)).mpr
            (hupper d.degree (Finset.mem_Icc.mpr ⟨by omega, hdq⟩) hd)
        exact hcomp.trans hu
    · rw [abs_zero]
      positivity
  refine ⟨k, hk3, hkq, hak, ?_, ?_⟩
  · have hh := coeffL1_le_of_coeff_le (PlaneTailTransport.higherPart P) hhighdegree _ hcoeff
    simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, mul_assoc, a] using hh
  · have hh := coeffL1_le_of_coeff_le (tail P k) (tail_degree P hP hkq) _ htail
    simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, a] using hh

end

end Submission.Lib.K4PotentialPlaneMenus.GlobalJetControl
