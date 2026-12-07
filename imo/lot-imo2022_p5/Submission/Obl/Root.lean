import ChallengeDeps
import Submission.Helpers
import Submission.Obl.small_primes
import Submission.Obl.below_p
import Submission.Obl.power_reduction
import Submission.Obl.no_p_factorial

open Imo2022P5

namespace Submission

/-- IMO 2022 Problem 5: for positive integers `a`, `b` and a prime `p`,
`⟨a,b,p⟩ ∈ {(2,2,2),(3,4,3)}` if and only if `a^p = b! + p`.

The proof splits into four children: `small_primes` (the cases `p = 2` and `p = 3`),
`below_p` (no solution with `p ≥ 5` and `b < p`), `power_reduction` (in the range
`p ≥ 5`, `b ≥ p` a solution forces `a = p`) and `no_p_factorial` (no solution with
`p ≥ 7` and `b ≥ p`). The remaining case `p = 5`, `a = p`, where the equation reads
`b! = 3120`, is checked here. -/
theorem imo2022_p5 (a b p : ℕ) (ha : 0 < a) (hb : 0 < b) (hp : p.Prime) :
    ⟨a,b,p⟩ ∈ solution_set ↔ a^p = Nat.factorial b + p := by
  constructor
  · -- Forward: membership in the explicit two-element set.
    intro hmem
    have hcases : (a = 2 ∧ b = 2 ∧ p = 2) ∨ (a = 3 ∧ b = 4 ∧ p = 3) := by
      simpa [Imo2022P5.solution_set] using hmem
    rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> norm_num
  · -- Backward: classify by the prime `p`.
    intro heq
    by_cases hp2 : p = 2
    · subst hp2
      exact (small_primes a b ha hb).1.mpr heq
    by_cases hp3 : p = 3
    · subst hp3
      exact (small_primes a b ha hb).2.mpr heq
    have hp5 : 5 ≤ p := by
      have h2 : 2 ≤ p := hp.two_le
      have h4 : p ≠ 4 := by rintro rfl; norm_num at hp
      omega
    by_cases hbp : b < p
    · -- No solution below `p` (child `below_p`).
      exact absurd heq (below_p a b p ha hb hp hp5 hbp)
    · have hpb : p ≤ b := Nat.le_of_not_lt hbp
      -- A solution forces `a = p` (child `power_reduction`).
      have hap : a = p := power_reduction a b p ha hb hp hp5 hpb heq
      rw [hap] at heq ⊢
      by_cases hp7 : 7 ≤ p
      · -- No solution for `a = p` and `p ≥ 7` (child `no_p_factorial`).
        exact absurd heq (no_p_factorial b p hb hp hp7 hpb)
      · have hp_lt7 : p < 7 := Nat.lt_of_not_le hp7
        -- The remaining prime is `p = 5`; then `b! = 5^5 - 5 = 3120`, impossible.
        have hp_eq5 : p = 5 := by
          have h : p = 5 ∨ p = 6 := by omega
          rcases h with h | h
          · exact h
          · exfalso
            subst h
            norm_num at hp
        subst hp_eq5
        norm_num at heq
        rcases Nat.lt_or_ge b 7 with hb7 | hb7
        · have hle : Nat.factorial b ≤ 720 := by
            have h1 := Nat.factorial_le (show b ≤ 6 by omega)
            norm_num at h1 ⊢
            exact h1
          exfalso
          omega
        · have hge : 5040 ≤ Nat.factorial b := by
            have h1 := Nat.factorial_le hb7
            norm_num at h1 ⊢
            exact h1
          exfalso
          omega

end Submission
