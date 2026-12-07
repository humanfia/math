import Mathlib
import ChallengeDeps
import Submission.Obl.many_cut_three_spread
import Submission.Obl.push_step_two
set_option linter.unusedVariables false

/-!
# `Submission.three_lower_many`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.three_lower_many`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/three_lower_many/`
belong to this obligation.

The proof is the `t = 1`-free part of the observation that the general lower bound
proved in o067 (`Submission.Obl.many_cut_three_spread.core`) applies directly:
for `c = 1/(2^m-1)` the hypotheses give `Hyp m c G` and at most `2m` pieces, so
`Goal m c N G` yields `F (2m - N) * c ≤ alt (flatten G)` because the bin sums are
exact (total mass `1 = (2^m-1)c`).  The dictionary `2 * firstPlayerShare = sum + alt`
(o034) then converts this into the stated first-player-share bound.
-/

open Submission.Obl.many_cut_three_spread
open Submission.Obl.push_step_two

theorem Submission.three_lower_many : ∀ (m : ℕ), 0 < m → ∀ (G : Fin m → List ℝ), (∀ (j : Fin m), (G j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m - 1)) → (∀ (j : Fin m) (x : ℝ), x ∈ G j → 0 < x) → (List.ofFn G).flatten.length ≤ 2 * m - 1 → (∀ (j : Fin m), (j : ℕ) = m - 1 → 3 ≤ (G j).length) → (∃ (j : Fin m), (j : ℕ) < m - 1 ∧ 2 ≤ (G j).length) → (∀ (j : Fin m), (j : ℕ) = m - 1 → (G j).length = 3) → (∀ (j : Fin m), (j : ℕ) < m - 2 → (G j).length = 1) → (∀ (j : Fin m), (j : ℕ) = m - 2 → 3 ≤ (G j).length) → (∀ (m' : ℕ), 0 < m' → m' < m → ∀ (G' : Fin m' → List ℝ), (∀ (j : Fin m'), (G' j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m' - 1)) → (∀ (j : Fin m') (x : ℝ), x ∈ G' j → 0 < x) → (List.ofFn G').flatten.length ≤ 2 * m' - 1 → (1 + ((2 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length) + (-1 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length - 1)) / (3 * ((2 : ℝ) ^ m' - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G').flatten) → (1 + ((2 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length) + (-1 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length - 1)) / (3 * ((2 : ℝ) ^ m - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G).flatten := by
  intro m hm G hsum hpos hlen hlast3le hex hlast3eq hlow hsecond hIH
  set c : ℝ := 1 / ((2 : ℝ) ^ m - 1) with hcdef
  have hDpos : (0 : ℝ) < (2 : ℝ) ^ m - 1 := by
    have h2 : (1 : ℝ) < (2 : ℝ) ^ m := one_lt_pow₀ (by norm_num) (by omega)
    linarith
  have hcpos : 0 < c := by rw [hcdef]; positivity
  have hHyp : Hyp m c G := by
    refine ⟨?_, hpos, ?_⟩
    · intro j hnil
      have h := hsum j
      rw [hnil] at h
      simp at h
      have hpos' : (0 : ℝ) < (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m - 1) :=
        div_pos (by positivity) hDpos
      linarith
    · intro j
      have heq : (G j).sum = (2 : ℝ) ^ (j : ℕ) * c := by
        rw [hsum j, hcdef, div_eq_mul_inv, one_div]
      rw [heq]
  have hNle : (List.ofFn G).flatten.length ≤ 2 * m := by omega
  have hgoal := core m c hcpos G hHyp hNle
  rw [Goal] at hgoal
  have hsumG : (List.ofFn G).flatten.sum = 1 := by
    rw [Submission.Obl.toponly_all_ge.sum_flatten_ofFn]
    calc Finset.univ.sum (fun j : Fin m => (G j).sum)
        = Finset.univ.sum (fun j : Fin m => (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m - 1)) :=
          Finset.sum_congr rfl (fun j _ => hsum j)
      _ = (Finset.univ.sum (fun j : Fin m => (2 : ℝ) ^ (j : ℕ))) / ((2 : ℝ) ^ m - 1) := by
          rw [Finset.sum_div]
      _ = 1 := by
          rw [Submission.Obl.toponly_all_ge.geom_sum_two_fin]
          exact div_self (ne_of_gt hDpos)
  have hdc : ((2 : ℝ) ^ m - 1) * c = 1 := by
    rw [hcdef]
    field_simp
  rw [hsumG, hdc] at hgoal
  have hfps := two_mul_firstPlayerShare (List.ofFn G).flatten
  rw [hsumG] at hfps
  have ht : 1 ≤ 2 * m - (List.ofFn G).flatten.length := by omega
  have hFval : F (2 * m - (List.ofFn G).flatten.length) * c
      = ((2 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length) +
          (-1 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length - 1)) / (3 * ((2 : ℝ) ^ m - 1)) := by
    rw [F_eq_formula _ ht, hcdef]
    field_simp
  rw [hFval] at hgoal
  linarith [hgoal, hfps]
