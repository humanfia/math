import Mathlib
import ChallengeDeps
import Submission.Obl.many_cut_one
import Submission.Obl.many_cut_two
import Submission.Obl.many_cut_three
set_option linter.unusedVariables false

/-!
# `Submission.push_step_many_many`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.push_step_many_many`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/push_step_many_many/`
belong to this obligation.

The glue is the case split of the proof of `PROOF.md` §5 on the number of pieces
lying in the `m - 1` bins below the largest one.  With
`Lsum = ((List.ofFn (fun j => (G j).length)).take (m - 1)).sum` the number of
cuts below the largest bin is `Lsum - (m - 1)`, so:

* `Lsum = m`      is the case `C' = 1` (`Submission.many_cut_one`),
* `Lsum = m + 1`  is the case `C' = 2` (`Submission.many_cut_two`),
* otherwise       is the case `C' ≥ 3` (`Submission.many_cut_three`).
-/

theorem Submission.push_step_many_many : ∀ (m : ℕ), 0 < m → ∀ (G : Fin m → List ℝ), (∀ (j : Fin m), (G j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m - 1)) → (∀ (j : Fin m) (x : ℝ), x ∈ G j → 0 < x) → (List.ofFn G).flatten.length ≤ 2 * m - 1 → (∀ (j : Fin m), (j : ℕ) = m - 1 → 3 ≤ (G j).length) → (∃ (j : Fin m), (j : ℕ) < m - 1 ∧ 2 ≤ (G j).length) → (∀ (j : Fin m), (j : ℕ) = m - 1 → 4 ≤ (G j).length) → (∀ (m' : ℕ), 0 < m' → m' < m → ∀ (G' : Fin m' → List ℝ), (∀ (j : Fin m'), (G' j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m' - 1)) → (∀ (j : Fin m') (x : ℝ), x ∈ G' j → 0 < x) → (List.ofFn G').flatten.length ≤ 2 * m' - 1 → (1 + ((2 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length) + (-1 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length - 1)) / (3 * ((2 : ℝ) ^ m' - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G').flatten) → (1 + ((2 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length) + (-1 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length - 1)) / (3 * ((2 : ℝ) ^ m - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G).flatten := by
  intro m hm G hsum hpos hN htop3 hcut htop4 hIH
  by_cases h1 : ((List.ofFn (fun j : Fin m => (G j).length)).take (m - 1)).sum = m
  · exact Submission.many_cut_one m hm G hsum hpos hN htop3 hcut h1 htop4 hIH
  · by_cases h2 : ((List.ofFn (fun j : Fin m => (G j).length)).take (m - 1)).sum = m + 1
    · exact Submission.many_cut_two m hm G hsum hpos hN htop3 hcut h2 htop4 hIH
    · exact Submission.many_cut_three m hm G hsum hpos hN htop3 hcut ⟨h1, h2⟩ htop4 hIH
