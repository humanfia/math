import Mathlib
import ChallengeDeps
import Submission.Obl.br3_finite_bounded_sum_concentration
import Submission.Obl.br3_regular_iterated_sumset_saturation
import Submission.Obl.br3_regular_small_sum_tree_inverse.Sumsets
import Submission.Obl.br3_regular_small_sum_tree_inverse.TreeGlue
set_option linter.unusedVariables false

open Submission.Obl.br3_regular_small_sum_tree_inverse

/-!
# `Submission.br3_regular_small_sum_tree_inverse`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_regular_small_sum_tree_inverse`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_regular_small_sum_tree_inverse/`
belong to this obligation.
-/

theorem Submission.br3_regular_small_sum_tree_inverse : ∀ σ : ℝ, 0 < σ → σ < 1 → ∀ m₀ : ℕ, ∃ m : ℕ, 0 < m ∧ m₀ ≤ m ∧ ∃ η : ℝ, 0 < η ∧ ∃ l₀ : ℕ, ∀ l : ℕ, l₀ ≤ l → ∀ A B : Finset ℤ, A.Nonempty → B.Nonempty → (∀ x ∈ A, |(x : ℝ)| ≤ (2 : ℝ) ^ (m*l)) → (∀ z ∈ B, |(z : ℝ)| ≤ (2 : ℝ) ^ (m*l)) → (∀ k : ℕ, k ≤ l → ∀ x ∈ B, ∀ y ∈ B, (B.filter (fun z => z / (2 : ℤ) ^ (m*(l-k)) = x / (2 : ℤ) ^ (m*(l-k)))).card = (B.filter (fun z => z / (2 : ℤ) ^ (m*(l-k)) = y / (2 : ℤ) ^ (m*(l-k)))).card) → (((A.product B).image (fun p => p.1 + p.2)).card : ℝ) ≤ (2 : ℝ) ^ (η*(m*l)) * A.card → ∃ T : Finset ℤ, T ⊆ B ∧ (2 : ℝ) ^ (-σ*(m*l)) * B.card ≤ (T.card : ℝ) ∧ ∃ s : ℤ, ∃ J : Finset ℕ, J ⊆ Finset.range l ∧ (2 : ℝ) ^ ((1-σ)*m*J.card) ≤ A.card ∧ (∀ j ∈ Finset.range l, j ∉ J → ∀ z : ℤ, (((T.filter (fun y => (y+s) / (2 : ℤ) ^ (m*(l-j)) = z)).image (fun y => (y+s) / (2 : ℤ) ^ (m*(l-(j+1))))).card : ℝ) ≤ (2 : ℝ) ^ (σ*m)) := by
  classical
  intro σ hσ hσ1 m₀
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / σ)
  have hlarge (n : ℕ) (hn : M ≤ n) : (2 : ℝ) ≤ σ * n := by
    have hnR : (M : ℝ) ≤ n := Nat.cast_le.mpr hn
    have hσM : 2 < (M : ℝ) * σ := (div_lt_iff₀ hσ).mp hM
    nlinarith
  obtain ⟨C, hC, hconc⟩ := Submission.br3_finite_bounded_sum_concentration
  obtain ⟨m, hm, hmm, t, ht, l₀, hsat⟩ :=
    Submission.br3_regular_iterated_sumset_saturation C hC hconc
      (σ / 8) (by positivity) (by linarith) (max m₀ M)
  have hm₀ : m₀ ≤ m := (le_max_left m₀ M).trans hmm
  have hMm : M ≤ m := (le_max_right m₀ M).trans hmm
  have hthree : (3 : ℝ) ≤ (2 : ℝ) ^ (σ*m) := by
    calc
      (3 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ (σ*m) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (hlarge m hMm)
  refine ⟨m, hm, hm₀, (σ/8)/t, div_pos (by positivity)
    (Nat.cast_pos.mpr ht), max l₀ M, ?_⟩
  intro l hl A B hA hB _hAbound _hBbound hreg hsmall
  obtain ⟨H, hH, hbranch, hsaturation⟩ :=
    hsat l ((le_max_left l₀ M).trans hl) B hB hreg
  have hbudget := saturation_budget (e := σ/8) m l t A B hA ht H hsmall hsaturation
  obtain ⟨T, hTB, hmass, J, hJ, hJbudget, hTbranch⟩ :=
    trim_tree σ hσ hσ1 m l (hlarge l ((le_max_right l₀ M).trans hl))
      hthree A B hA H hH hbranch hbudget
  refine ⟨T, hTB, hmass, 0, J, hJ, hJbudget, ?_⟩
  intro j hj hjJ z
  simpa only [Int.add_zero, children] using hTbranch j hj hjJ z
