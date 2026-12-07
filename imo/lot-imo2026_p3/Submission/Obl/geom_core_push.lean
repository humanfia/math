import Mathlib
import ChallengeDeps
import Submission.Obl.push_step_uncut
import Submission.Obl.push_step_two
import Submission.Obl.push_step_many
import Submission.Obl.push_extremal
set_option linter.unusedVariables false

/-!
# `Submission.geom_core_push`

Concentration of the cuts in the largest bin.  The glue performs the strong
induction on the number of bins: the three `push_step_*` children are the
induction step, split by the number of pieces of the largest bin.  They take
the sharp lower bound for all smaller `m` as an explicit hypothesis, so the
induction lives here.  `push_extremal` supplies the explicit top-only
configuration with exactly as many pieces as `G` and share
`(1 + f(m-C)c)/2`, which the lower bound shows is at most the share of `G`.
-/

theorem Submission.geom_core_push : ∀ (m : ℕ), 0 < m → ∀ (G : Fin m → List ℝ), (∀ (j : Fin m), (G j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m - 1)) → (∀ (j : Fin m) (x : ℝ), x ∈ G j → 0 < x) → (List.ofFn G).flatten.length ≤ 2 * m - 1 → ∃ (G' : Fin m → List ℝ), (∀ (j : Fin m), (G' j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m - 1)) ∧ (∀ (j : Fin m) (x : ℝ), x ∈ G' j → 0 < x) ∧ (List.ofFn G').flatten.length ≤ (List.ofFn G).flatten.length ∧ (∀ (j : Fin m), (j : ℕ) < m - 1 → (G' j).length = 1) ∧ LiuBangXiangYu.firstPlayerShare (List.ofFn G').flatten ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G).flatten := by
  intro m hm G hsum hpos hlen
  have hpow : ∀ (n : ℕ), 0 < n → (0 : ℝ) < (2 : ℝ) ^ n - 1 := by
    intro n hn
    have h2 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ n :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ n)
    norm_num at h2
    linarith
  -- The sharp lower bound for every configuration with at most `2m-1` pieces,
  -- proved by strong induction on `m`.
  have key : ∀ (m : ℕ), 0 < m → ∀ (G : Fin m → List ℝ), (∀ (j : Fin m), (G j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m - 1)) → (∀ (j : Fin m) (x : ℝ), x ∈ G j → 0 < x) → (List.ofFn G).flatten.length ≤ 2 * m - 1 → (1 + ((2 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length) + (-1 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length - 1)) / (3 * ((2 : ℝ) ^ m - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G).flatten := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro n ih hn G hsum hpos hlen
    have hIH : ∀ (m' : ℕ), 0 < m' → m' < n → ∀ (G' : Fin m' → List ℝ), (∀ (j : Fin m'), (G' j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m' - 1)) → (∀ (j : Fin m') (x : ℝ), x ∈ G' j → 0 < x) → (List.ofFn G').flatten.length ≤ 2 * m' - 1 → (1 + ((2 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length) + (-1 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length - 1)) / (3 * ((2 : ℝ) ^ m' - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G').flatten := by
      intro m' hm' hlt G' hs' hp' hl'
      exact ih m' hlt hm' G' hs' hp' hl'
    let jlast : Fin n := ⟨n - 1, by omega⟩
    have hlastpos : 0 < (G jlast).length := by
      cases hgj : (G jlast) with
      | nil =>
          have hzero : (G jlast).sum = 0 := by simp [hgj]
          rw [hsum jlast] at hzero
          have hjpos : (0 : ℝ) < (2 : ℝ) ^ ((jlast : ℕ)) / ((2 : ℝ) ^ n - 1) :=
            div_pos (by positivity) (hpow n hn)
          linarith
      | cons a l => simp
    have hcases : (G jlast).length = 1 ∨ (G jlast).length = 2 ∨ 3 ≤ (G jlast).length := by omega
    rcases hcases with h1 | h2 | h3
    · have htop : ∀ (j : Fin n), (j : ℕ) = n - 1 → (G j).length = 1 := by
        intro j hj
        have hjeq : j = jlast := Fin.ext (by simpa [jlast] using hj)
        rw [hjeq]; exact h1
      exact Submission.push_step_uncut n hn G hsum hpos hlen htop hIH
    · have htop : ∀ (j : Fin n), (j : ℕ) = n - 1 → (G j).length = 2 := by
        intro j hj
        have hjeq : j = jlast := Fin.ext (by simpa [jlast] using hj)
        rw [hjeq]; exact h2
      exact Submission.push_step_two n hn G hsum hpos hlen htop hIH
    · have htop : ∀ (j : Fin n), (j : ℕ) = n - 1 → 3 ≤ (G j).length := by
        intro j hj
        have hjeq : j = jlast := Fin.ext (by simpa [jlast] using hj)
        rw [hjeq]; exact h3
      exact Submission.push_step_many n hn G hsum hpos hlen htop hIH
  -- Each bin is nonempty, so `m ≤ (List.ofFn G).flatten.length`.
  have hD : (0 : ℝ) < (2 : ℝ) ^ m - 1 := hpow m hm
  have hnonempty : ∀ j : Fin m, 0 < (G j).length := by
    intro j
    cases hgj : (G j) with
    | nil =>
        have hzero : (G j).sum = 0 := by simp [hgj]
        rw [hsum j] at hzero
        have hjpos : (0 : ℝ) < (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m - 1) :=
          div_pos (by positivity) hD
        linarith
    | cons a l => simp
  have hLge : m ≤ (List.ofFn G).flatten.length := by
    have hlen_eq : (List.ofFn G).flatten.length = ∑ j : Fin m, (G j).length := by
      simp [List.length_flatten, List.sum_ofFn]
    rw [hlen_eq]
    calc m = ∑ _j : Fin m, 1 := by simp
      _ ≤ ∑ j : Fin m, (G j).length := Finset.sum_le_sum (fun j _ => by have := hnonempty j; omega)
  -- The bound at `m`, and the extremal configuration with `C = |flatten G| - m` cuts.
  have hbound := key m hm G hsum hpos hlen
  have hC : (List.ofFn G).flatten.length - m ≤ m - 1 := by omega
  obtain ⟨G', hsum', hpos', hlen', hsingle, hshare⟩ :=
    Submission.push_extremal m ((List.ofFn G).flatten.length - m) hm hC
  refine ⟨G', hsum', hpos', ?_, hsingle, ?_⟩
  · rw [hlen']; omega
  · rw [hshare]
    have hexp : m - ((List.ofFn G).flatten.length - m) = 2 * m - (List.ofFn G).flatten.length := by omega
    rw [hexp]
    exact hbound
