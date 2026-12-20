import ChallengeDeps
import Submission.Helpers
import Submission.Obl.lt_counterexample
import Submission.Obl.gt_counterexample
import Submission.Obl.eventually_last_chain
import Submission.Obl.last_phase_bound

open Imo2022P1
open scoped Finset

namespace Submission

/-- Ceiling division by two never exceeds `2 * n` for `3 * n`. -/
private lemma three_mul_ceilDiv_two_le (n : ℕ) : 3 * n ⌈/⌉ 2 ≤ 2 * n := by
  rw [ceilDiv_le_iff_le_mul (by norm_num : (0 : ℕ) < 2)]
  omega

theorem imo2022_p1 : {(n, k) | ∃ hk1 : 1 ≤ k, ∃ hkn : k ≤ 2 * n, ∀ c : Row n, c.valid →
    ∃ i, ((Row.operationOneBased hk1 hkn)^[i] c).leftmostNSame} =
    answer := by
  ext ⟨n, k⟩
  show (∃ hk1 : 1 ≤ k, ∃ hkn : k ≤ 2 * n, ∀ c : Row n, c.valid →
      ∃ i, ((Row.operationOneBased hk1 hkn)^[i] c).leftmostNSame) ↔
    0 < n ∧ n ≤ k ∧ k ≤ 3 * n ⌈/⌉ 2
  constructor
  · rintro ⟨hk1, hkn, h⟩
    refine ⟨?_, ?_, ?_⟩
    · omega
    · by_contra hlt
      have hlt' : k < n := Nat.lt_of_not_le hlt
      obtain ⟨c, hc, hnever⟩ := lt_counterexample n k hk1 hkn hlt'
      obtain ⟨i, hi⟩ := h c hc
      exact hnever i hi
    · by_contra hgt
      have hgt' : 3 * n ⌈/⌉ 2 < k := Nat.lt_of_not_le hgt
      obtain ⟨c, hc, hnever⟩ := gt_counterexample n k hk1 hkn hgt'
      obtain ⟨i, hi⟩ := h c hc
      exact hnever i hi
  · rintro ⟨hn, hnk, hk⟩
    have hk1 : 1 ≤ k := by omega
    have hkn : k ≤ 2 * n := by
      have := three_mul_ceilDiv_two_le n
      omega
    refine ⟨hk1, hkn, ?_⟩
    intro c hc
    by_contra h
    push Not at h
    obtain ⟨T, hT⟩ := eventually_last_chain n k hk1 hkn c hnk hc h
    have hbound : 3 * n ⌈/⌉ 2 < k :=
      last_phase_bound n k hk1 hkn (fun t => ((Row.operationOneBased hk1 hkn)^[t]) c) T hnk
        (fun t => Function.iterate_succ_apply' _ t c) (fun t ht => hT t ht) (fun t ht => h t)
    omega

end Submission
