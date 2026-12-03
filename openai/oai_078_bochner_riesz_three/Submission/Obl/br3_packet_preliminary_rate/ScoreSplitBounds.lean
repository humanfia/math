import Submission.Obl.br3_packet_preliminary_rate.LabelSplit
import Submission.Obl.br3_packet_preliminary_rate.TableBridge

namespace Submission.Obl.br3_packet_preliminary_rate

open scoped BigOperators Classical
open Score

/-- Uniform bounds for the positive parts of a finite split combine with only
three halves of the tag entropy. Zero-probability parts impose no condition. -/
theorem frozenScore_le_of_tag_bounds {O D T : Type*}
    [Fintype O] [Fintype D] [Fintype T] [DecidableEq T]
    (p : O → D → ℝ) (hp : ∀ o d, 0 ≤ p o d) (hprob : ∑ o, ∑ d, p o d = 1)
    (m : O → ℝ) (wt : D → ℝ) (ℓ R : ℝ) (tag : O → D → T)
    (hparts : ∀ t, 0 < tagMass p tag t → frozenScore (tagTable p tag t) m wt ℓ ≤ R) :
    frozenScore p m wt ℓ ≤ R + (3 / 2 : ℝ) * Real.log (Fintype.card T) := by
  classical
  have hsplit := packetScoreNat_le_tag_split (B := tag) hp hprob m wt ℓ
  have hent := tagEntropy_le_log_card (B := tag) hp hprob
  have hnn (t : T) : ∀ o d, 0 ≤ tagTable p tag t o d := by
    intro o d
    unfold tagTable
    split_ifs
    · exact div_nonneg (hp o d) (tagMass_nonneg hp t)
    · exact le_rfl
  have havg : (∑ t, tagMass p tag t * packetScoreNat (tagTable p tag t) m wt ℓ) ≤ R := by
    calc
      _ ≤ ∑ t, tagMass p tag t * R := by
        apply Finset.sum_le_sum
        intro t _
        rcases (tagMass_nonneg (B := tag) hp t).eq_or_lt with hz | ht
        · simp [← hz]
        · rw [← frozenScore_eq_packetScoreNat _ (hnn t)]
          exact mul_le_mul_of_nonneg_left (hparts t ht) ht.le
      _ = R := by rw [← Finset.sum_mul, sum_tagMass, hprob, one_mul]
  rw [← frozenScore_eq_packetScoreNat p hp] at hsplit
  linarith

end Submission.Obl.br3_packet_preliminary_rate
