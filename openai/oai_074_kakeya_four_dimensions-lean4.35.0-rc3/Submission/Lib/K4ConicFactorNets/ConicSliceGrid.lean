/- Adapted from: here:o267
   Session x1028, commit 44cb49b0, Submission/Obl/k4_original_potential_reference_completion/ConicSliceGrid.lean.
   General conic-factor library export; the proofs are our own. -/
import Submission.Lib.K4ConicFactorNets.PolynomialBadNodes

namespace Submission.Lib.K4ConicFactorNets.ConicFactors

noncomputable section

/-- A fixed number of vertical slices, determined only by the degree. -/
def conicSliceCount (q : ℕ) : ℕ := 4*(q+1)^2+(q+1)

lemma conicSliceCount_ge_two (q : ℕ) : 2 ≤ conicSliceCount q := by
  have hh : 0 < (q+1)^2 := by positivity
  dsimp only [conicSliceCount]
  omega

def conicSliceGrid (q : ℕ) (i : Fin (conicSliceCount q)) : ℝ :=
  (i : ℝ)/(conicSliceCount q : ℝ)

lemma conicSliceGrid_abs_le_one (q : ℕ) (i : Fin (conicSliceCount q)) :
    |conicSliceGrid q i| ≤ 1 := by
  have hM : 0 < (conicSliceCount q : ℝ) := by exact_mod_cast (conicSliceCount_ge_two q).trans_lt' (by norm_num : 0 < 2)
  rw [abs_of_nonneg (by unfold conicSliceGrid; positivity)]
  apply (div_le_one hM).mpr
  exact_mod_cast i.isLt.le

lemma conicSliceGrid_separated (q : ℕ) (i j : Fin (conicSliceCount q)) (hij : i ≠ j) :
    (conicSliceCount q : ℝ)⁻¹ ≤ |conicSliceGrid q i-conicSliceGrid q j| := by
  have hM : 0 < (conicSliceCount q : ℝ) := by exact_mod_cast (conicSliceCount_ge_two q).trans_lt' (by norm_num : 0 < 2)
  have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hd : (1 : ℝ) ≤ |(i : ℝ)-(j : ℝ)| := by
    rcases lt_or_gt_of_ne hij' with h | h
    · have hh : (i : ℝ)+1 ≤ (j : ℝ) := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith only [hh])]
      linarith only [hh]
    · have hh : (j : ℝ)+1 ≤ (i : ℝ) := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith only [hh])]
      linarith only [hh]
  unfold conicSliceGrid
  rw [← sub_div,abs_div,abs_of_pos hM,inv_eq_one_div]
  exact div_le_div_of_nonneg_right hd hM.le

/-- All pair resultants are simultaneously non-small on degree-plus-one
common slices in the unit interval. -/
theorem exists_good_conic_slices (q : ℕ) (eps : ℝ) (heps : 0 ≤ eps)
    (R : Fin (q+1) → Fin (q+1) → Polynomial ℝ)
    (hdegree : ∀ i j, i ≠ j → (R i j).natDegree ≤ 4)
    (hlarge : ∀ i j, i ≠ j → ∃ n, (conicSliceCount q : ℝ)^16*eps < |(R i j).coeff n|) :
    ∃ u : Fin (q+1) → ℝ, (∀ i, |u i| ≤ 1) ∧
      (∀ i j, i ≠ j → (conicSliceCount q : ℝ)⁻¹ ≤ |u i-u j|) ∧
      ∀ k i j, i ≠ j → eps < |(R i j).eval (u k)| := by
  apply exists_common_polynomial_good_nodes q 4 (conicSliceGrid q) (conicSliceCount q) eps
    (by exact_mod_cast conicSliceCount_ge_two q) heps (conicSliceGrid_abs_le_one q)
    (conicSliceGrid_separated q) R hdegree
  simpa using hlarge

end

end Submission.Lib.K4ConicFactorNets.ConicFactors
