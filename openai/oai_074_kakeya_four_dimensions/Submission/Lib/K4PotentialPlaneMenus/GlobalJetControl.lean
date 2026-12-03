/- Adapted from: here:o267
   Session x0945, commit 0ec669f1, Submission/Obl/k4_original_potential_reference_completion/GlobalJetControl.lean.
   General library export; earlier provenance comments are retained below. -/
import Submission.Lib.K4PotentialPlaneMenus.Basic
import Submission.Lib.K4ChartLifting.Sizes
import Submission.Lib.K4PotentialPlaneMenus.TopDegreeJets
import Submission.Lib.K4PotentialPlaneMenus.DominantHomogeneousLayer

namespace Submission.Lib.K4PotentialPlaneMenus.GlobalJetControl

open MvPolynomial Set
open Submission.Lib.K4ChartLifting
open scoped BigOperators

noncomputable section

def lowPart {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (k : ℕ) :
    MvPolynomial (Fin n) ℝ := ∑ i ∈ Finset.range (k + 1), homogeneousComponent i P

def tail {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (k : ℕ) :
    MvPolynomial (Fin n) ℝ := P - lowPart P k

theorem lowPart_degree {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (k : ℕ) :
    (lowPart P k).totalDegree ≤ k := by
  apply totalDegree_finsetSum_le
  intro i hi
  exact (homogeneousComponent_isHomogeneous i P).totalDegree_le.trans
    (by have hh := Finset.mem_range.mp hi; omega)

theorem lowPart_coeff {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (k : ℕ) (m : Fin n →₀ ℕ) :
    (lowPart P k).coeff m = if m.degree ≤ k then P.coeff m else 0 := by
  simp only [lowPart, coeff_sum, coeff_homogeneousComponent,
    Finset.sum_ite_eq, Finset.mem_range]
  by_cases hm : m.degree ≤ k
  · simp only [ite_eq_left hm, ite_eq_left (show m.degree < k + 1 by omega)]
  · simp only [ite_eq_right hm, ite_eq_right (show ¬m.degree < k + 1 by omega)]

theorem tail_coeff {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (k : ℕ) (m : Fin n →₀ ℕ) :
    (tail P k).coeff m = if k < m.degree then P.coeff m else 0 := by
  change P.coeff m - (lowPart P k).coeff m = _
  rw [lowPart_coeff]
  by_cases hm : k < m.degree
  · simp [hm, show ¬m.degree ≤ k by omega]
  · simp [hm, show m.degree ≤ k by omega]

theorem tail_degree {n k q : ℕ} (P : MvPolynomial (Fin n) ℝ)
    (hP : P.totalDegree ≤ q) (hk : k ≤ q) : (tail P k).totalDegree ≤ q :=
  (totalDegree_sub _ _).trans (max_le hP ((lowPart_degree P k).trans hk))

theorem homogeneous_lowPart {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (k : ℕ) :
    homogeneousComponent k (lowPart P k) = homogeneousComponent k P := by
  ext m
  rw [coeff_homogeneousComponent, coeff_homogeneousComponent, lowPart_coeff]
  by_cases hm : m.degree = k <;> simp [hm]

/-- The k-th jet splits into ONE fixed global homogeneous tensor and
the actual higher-layer remainder, uniformly at every base point. -/
theorem jet_decomposition {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) (k : ℕ) :
    AllOrderJets.jet P x k = homogeneousComponent k P + AllOrderJets.jet (tail P k) x k := by
  have he : P = lowPart P k + tail P k := by unfold tail; ring
  conv_lhs => rw [he]
  simp only [AllOrderJets.jet, AllOrderJets.translate, map_add]
  rw [show homogeneousComponent k (bind₁ (fun i => X i + C (x i)) (lowPart P k)) =
      homogeneousComponent k P from
    (TopDegreeJets.top_jet_eq (lowPart P k) (lowPart_degree P k) x).trans (homogeneous_lowPart P k)]

theorem homogeneous_mass_le {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (k : ℕ) :
    coeffL1 (homogeneousComponent k P) ≤ coeffL1 P := by
  classical
  have hsub : (homogeneousComponent k P).support ⊆ P.support := by
    intro m hm
    have hh := mem_support_iff.mp hm
    rw [coeff_homogeneousComponent] at hh
    by_cases he : m.degree = k
    · exact mem_support_iff.mpr (by simpa only [ite_eq_left he] using hh)
    · simp only [ite_eq_right he] at hh
      exact (hh rfl).elim
  rw [coeffL1_eq_sum_of_support_subset _ _ hsub, coeffL1]
  apply Finset.sum_le_sum
  intro m _
  rw [coeff_homogeneousComponent]
  split_ifs
  · exact le_rfl
  · simpa only [abs_zero] using abs_nonneg (P.coeff m)

/-- Uniform tensor error uses only the HIGHER layers' coefficient mass.
There is no nearby-base hypothesis and no coefficient-height loss. -/
theorem jet_approximation {n k q : ℕ} (P : MvPolynomial (Fin n) ℝ)
    (hP : P.totalDegree ≤ q) (hk : k ≤ q) (x v : Fin n → ℝ)
    {B R : ℝ} (hB : 0 ≤ B) (hR : 1 ≤ R) (hx : ∀ i, |x i| ≤ B)
    (hv : ∀ i, |v i| ≤ R) :
    |eval v (AllOrderJets.jet P x k) - eval v (homogeneousComponent k P)| ≤
      coeffL1 (tail P k) * (1 + B) ^ q * R ^ q := by
  rw [jet_decomposition, map_add, add_sub_cancel_left]
  have hdeg : (tail P k).totalDegree ≤ q := tail_degree P hP hk
  have hm : coeffL1 (AllOrderJets.jet (tail P k) x k) ≤
      coeffL1 (tail P k) * (1 + B) ^ q := by
    apply (homogeneous_mass_le (AllOrderJets.translate (tail P k) x) k).trans
    apply (AllOrderCoefficientRecovery.coeffL1_translate_le _ x B hB hx).trans
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith : 1 ≤ 1 + B) hdeg) (coeffL1_nonneg _)
  have hjetdeg : (AllOrderJets.jet (tail P k) x k).totalDegree ≤ q :=
    (AllOrderJets.jet_homogeneous _ _ _).totalDegree_le.trans hk
  have hh := abs_eval_le_coeffL1 (AllOrderJets.jet (tail P k) x k) v R hR hv
  exact hh.trans (mul_le_mul hm (pow_le_pow_right₀ hR hjetdeg)
    (pow_nonneg (zero_le_one.trans hR) _)
    (mul_nonneg (coeffL1_nonneg _) (pow_nonneg (by linarith) _)))

end

end Submission.Lib.K4PotentialPlaneMenus.GlobalJetControl
