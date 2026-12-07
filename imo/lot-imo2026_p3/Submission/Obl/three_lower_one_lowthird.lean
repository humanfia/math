import Mathlib
import ChallengeDeps
import Submission.Obl.three_lower_one_lowthird_small
import Submission.Obl.three_lower_one_lowthird_allge
import Submission.Obl.three_lower_one_lowthird_tinytop
import Submission.Obl.three_lower_one_lowthird_tinylower
set_option linter.unusedVariables false

/-!
# `Submission.three_lower_one_lowthird`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.three_lower_one_lowthird`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/three_lower_one_lowthird/`
belong to this obligation.

The proof is a four-way case split, each case being one child obligation (see
`outbox/PROOF.md`): `n ≤ 3`; `4 ≤ n` with every piece at least
`c = 1/(2^(n+1)-1)`; `4 ≤ n` with a top-bin piece below `c`; and `4 ≤ n` with a
clean top bin but some piece below `c`.
-/

theorem Submission.three_lower_one_lowthird : ∀ (n : ℕ), 0 < n + 1 → ∀ (G : Fin (n + 1) → List ℝ) (t1 t2 t3 : ℝ), (∀ (j : Fin (n + 1)), (G j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ (n + 1) - 1)) → (∀ (j : Fin (n + 1)) (x : ℝ), x ∈ G j → 0 < x) → (List.ofFn G).flatten.length ≤ 2 * (n + 1) - 1 → (∀ (j : Fin (n + 1)), (j : ℕ) = n → 3 ≤ (G j).length) → (∃ (j : Fin (n + 1)), (j : ℕ) < n ∧ 2 ≤ (G j).length) → (∀ (j : Fin (n + 1)), (j : ℕ) = n → (G j).length = 3) → (∀ (j : Fin (n + 1)), (j : ℕ) < n - 1 → (G j).length = 1) → (∀ (j : Fin (n + 1)), (j : ℕ) = n - 1 → (G j).length = 2) → (∀ (m' : ℕ), 0 < m' → m' < n + 1 → ∀ (G' : Fin m' → List ℝ), (∀ (j : Fin m'), (G' j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m' - 1)) → (∀ (j : Fin m') (x : ℝ), x ∈ G' j → 0 < x) → (List.ofFn G').flatten.length ≤ 2 * m' - 1 → (1 + ((2 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length) + (-1 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length - 1)) / (3 * ((2 : ℝ) ^ m' - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G').flatten) → G (Fin.last n) = [t1, t2, t3] → 2 * max (min t1 t2) (min (max t1 t2) t3) < (2 : ℝ) ^ n / ((2 : ℝ) ^ (n + 1) - 1) - ((2 : ℝ) ^ (n - 2) + 2 * (-1 : ℝ) ^ (n - 2)) / (3 * ((2 : ℝ) ^ (n + 1) - 1)) → t3 ≤ (2 : ℝ) ^ (n - 2) / ((2 : ℝ) ^ (n + 1) - 1) → (1 + ((2 : ℝ) ^ (2 * (n + 1) - (List.ofFn G).flatten.length) + (-1 : ℝ) ^ (2 * (n + 1) - (List.ofFn G).flatten.length - 1)) / (3 * ((2 : ℝ) ^ (n + 1) - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G).flatten := by
  intro n hn G t1 t2 t3 hsum hpos hlen h3 hsplit htop3 hsingle htwo hIH hlast hmid ht3
  by_cases hsmall : n ≤ 3
  · exact Submission.three_lower_one_lowthird_small n hn G t1 t2 t3 hsum hpos hlen h3
      hsplit htop3 hsingle htwo hIH hlast hmid ht3 hsmall
  · have h4 : 4 ≤ n := by omega
    by_cases htop : ∀ (x : ℝ), x ∈ G (Fin.last n) → 1 / ((2 : ℝ) ^ (n + 1) - 1) ≤ x
    · by_cases hall : ∀ (j : Fin (n + 1)) (x : ℝ), x ∈ G j → 1 / ((2 : ℝ) ^ (n + 1) - 1) ≤ x
      · exact Submission.three_lower_one_lowthird_allge n hn G t1 t2 t3 hsum hpos hlen h3
          hsplit htop3 hsingle htwo hIH hlast hmid ht3 hall h4
      · exact Submission.three_lower_one_lowthird_tinylower n hn G t1 t2 t3 hsum hpos hlen h3
          hsplit htop3 hsingle htwo hIH hlast hmid ht3 htop hall h4
    · have hex : ∃ (x : ℝ), x ∈ G (Fin.last n) ∧ x < 1 / ((2 : ℝ) ^ (n + 1) - 1) := by
        by_contra hcon
        apply htop
        intro x hx
        by_contra hlt
        exact hcon ⟨x, hx, lt_of_not_ge hlt⟩
      exact Submission.three_lower_one_lowthird_tinytop n hn G t1 t2 t3 hsum hpos hlen h3
        hsplit htop3 hsingle htwo hIH hlast hmid ht3 hex h4
