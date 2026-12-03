/- Adapted from LOT o169, branch x0619, file FiniteSelection.lean. -/
import Mathlib

namespace Submission.Obl.br3_rw_degree_controlled_collision_localization

open scoped BigOperators

/-- A bounded collision score and an averaged cost bound give a cell that has
both a large score and a controlled cost. The weights are the original cell
populations; no uniformity of the occupied cells is required. -/
theorem exists_score_and_cost {I : Type*} (S : Finset I)
    (w score cost : I → ℝ) {A M B K : ℝ}
    (hA : 0 < A) (hM : 0 ≤ M) (hK : 0 < K)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hprob : ∑ i ∈ S, w i ≤ 1)
    (hscore : ∀ i ∈ S, score i ≤ M)
    (hcost : ∀ i ∈ S, 0 ≤ cost i)
    (havg : A ≤ ∑ i ∈ S, w i * score i)
    (hbudget : ∑ i ∈ S, w i * cost i ≤ B)
    (hsmall : M / K * B ≤ A / 4) :
    ∃ i ∈ S, 0 < w i ∧ A / 2 ≤ score i ∧ cost i ≤ K := by
  classical
  by_contra h
  have hterm (i : I) (hi : i ∈ S) :
      w i * score i ≤ A / 2 * w i + M / K * (w i * cost i) := by
    by_cases hwpos : 0 < w i
    · by_cases hcheap : cost i ≤ K
      · have hlow : score i < A / 2 := by
          by_contra hlow
          exact h ⟨i, hi, hwpos, le_of_not_gt hlow, hcheap⟩
        have hn : 0 ≤ M / K * (w i * cost i) :=
          mul_nonneg (div_nonneg hM hK.le) (mul_nonneg (hw i hi) (hcost i hi))
        nlinarith [mul_le_mul_of_nonneg_left hlow.le (hw i hi)]
      · have hhigh : K ≤ cost i := (lt_of_not_ge hcheap).le
        have hratio : M ≤ M / K * cost i := by
          have ht := mul_le_mul_of_nonneg_left hhigh (div_nonneg hM hK.le)
          simpa only [div_mul_cancel₀ M hK.ne'] using ht
        have hs : w i * score i ≤ w i * (M / K * cost i) :=
          mul_le_mul_of_nonneg_left ((hscore i hi).trans hratio) (hw i hi)
        have hn : 0 ≤ A / 2 * w i := mul_nonneg (by linarith) (hw i hi)
        nlinarith
    · have hz : w i = 0 := le_antisymm (le_of_not_gt hwpos) (hw i hi)
      simp [hz]
  have hsum := Finset.sum_le_sum hterm
  have heq :
      (∑ i ∈ S, (A / 2 * w i + M / K * (w i * cost i))) =
        A / 2 * (∑ i ∈ S, w i) + M / K * (∑ i ∈ S, w i * cost i) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  rw [heq] at hsum
  have hp := mul_le_mul_of_nonneg_left hprob (show 0 ≤ A / 2 by linarith)
  have hb := mul_le_mul_of_nonneg_left hbudget (div_nonneg hM hK.le)
  nlinarith

/-- Include a population floor in the same weighted selection. The inverse
population penalty has total cost equal to the number of occupied cells. -/
theorem exists_score_cost_and_population {I : Type*} (S : Finset I)
    (w score cost : I → ℝ) {A M B K wmin : ℝ}
    (hA : 0 < A) (hM : 0 ≤ M) (hK : 0 < K) (hwmin : 0 ≤ wmin)
    (hw : ∀ i ∈ S, 0 < w i) (hprob : ∑ i ∈ S, w i ≤ 1)
    (hscore : ∀ i ∈ S, score i ≤ M) (hcost : ∀ i ∈ S, 0 ≤ cost i)
    (havg : A ≤ ∑ i ∈ S, w i * score i)
    (hbudget : ∑ i ∈ S, w i * cost i ≤ B)
    (hsmall : M * (B / K + wmin * S.card) ≤ A / 4) :
    ∃ i ∈ S, A / 2 ≤ score i ∧ cost i ≤ K ∧ wmin ≤ w i := by
  classical
  let penalty (i : I) := cost i / K + wmin / w i
  have hpenalty : ∑ i ∈ S, w i * penalty i ≤ B / K + wmin * S.card := by
    calc
      _ = (∑ i ∈ S, w i * cost i) / K + wmin * S.card := by
        simp only [penalty, mul_add, Finset.sum_add_distrib]
        have heq (i : I) (hi : i ∈ S) : w i * (wmin / w i) = wmin := by
          field_simp [(hw i hi).ne']
        simp only [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul]
        rw [Finset.sum_div]
        congr 1
        · apply Finset.sum_congr rfl
          intro i hi
          ring
        · ring
      _ ≤ _ := add_le_add (div_le_div_of_nonneg_right hbudget hK.le) le_rfl
  obtain ⟨i, hi, hwi, hlarge, hp⟩ := exists_score_and_cost S w score penalty hA hM
    zero_lt_one (fun i hi => (hw i hi).le) hprob hscore
    (fun i hi => add_nonneg (div_nonneg (hcost i hi) hK.le)
      (div_nonneg hwmin (hw i hi).le)) havg hpenalty (by simpa using hsmall)
  have hcost0 := div_nonneg (hcost i hi) hK.le
  have hwmin0 := div_nonneg hwmin (hw i hi).le
  change cost i / K + wmin / w i ≤ 1 at hp
  exact ⟨i, hi, hlarge, (div_le_one hK).mp (by linarith),
    (div_le_one (hw i hi)).mp (by linarith)⟩

end Submission.Obl.br3_rw_degree_controlled_collision_localization
