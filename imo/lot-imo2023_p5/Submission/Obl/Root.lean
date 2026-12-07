import ChallengeDeps
import Submission.Helpers
import Submission.Obl.mass
import Submission.Obl.dp_path
import Submission.Obl.upper

open Imo2023P5

namespace Submission

theorem imo2023_p5 (n : ℕ) :
    IsGreatest {k | ∀ j : JapaneseTriangle n,
                    ∃ p : NinjaPath n,
                      k ≤ Fintype.card {i // j.red i = p.steps i}}
               (solution_value n) := by
  constructor
  · -- lower bound: the value itself is attained by some path in every triangle
    intro j
    obtain ⟨r, F, p, hr, hred, hbot, hstep, hF⟩ := dp_path n j
    by_cases hn : n = 0
    · subst hn
      refine ⟨p, ?_⟩
      exact Nat.clog_le_of_le_pow (b := 2) (by simpa using Nat.one_le_two_pow (n := Fintype.card {i // j.red i = p.steps i}))
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hmass : n + 1 ≤ F 1 0 := mass n hn1 r hr F hbot hstep
      have hpow : n + 1 ≤ 2 ^ (Fintype.card {i // j.red i = p.steps i}) := by
        rw [← hF]
        exact hmass
      have hclog : Nat.clog 2 (n + 1) ≤ Fintype.card {i // j.red i = p.steps i} :=
        (Nat.clog_le_iff_le_pow (by norm_num)).mpr hpow
      exact ⟨p, by simpa only [solution_value] using hclog⟩
  · -- upper bound: a colouring where every path hits at most solution_value n red dots
    intro k hk
    obtain ⟨j, hj⟩ := upper n
    obtain ⟨p, hp⟩ := hk j
    calc k ≤ Fintype.card {i // j.red i = p.steps i} := hp
      _ ≤ solution_value n := by simpa only [solution_value] using hj p

end Submission
