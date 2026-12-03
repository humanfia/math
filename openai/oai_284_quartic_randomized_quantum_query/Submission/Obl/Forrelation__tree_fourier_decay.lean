import Mathlib
import ChallengeDeps
import Submission.Obl.Forrelation__tree_fourier_decay.Specialization
set_option linter.unusedVariables false

/-!
# `Submission.Forrelation.tree_fourier_decay`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.Forrelation__tree_fourier_decay`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/Forrelation__tree_fourier_decay/`
belong to this obligation.
-/

open Submission.Obl.Forrelation__tree_fourier_decay in
theorem Submission.Forrelation.tree_fourier_decay : ∀ (k : ℕ) (c : ℝ), 0 < c → ∃ t0 : ℕ, ∀ t : ℕ, t0 ≤ t → ∀ T : QueryComplexity.DecisionTree ((k + 2) * (4 ^ t)), T.depth ≤ (Nat.floor (((4 : ℝ) ^ t) ^ (1 - 1 / (k + 2 : ℝ)) / (t + 1 : ℝ) ^ 2)) → ∀ (rho : Fin ((k + 2) * (4 ^ t)) → Option Bool) (ell : ℕ), (k + 2) ≤ ell → ell ≤ (k + 2) * (k + 1) → ((fun (f : (Fin ((k + 2) * (4 ^ t)) → Bool) → ℝ) => ∑ S ∈ (Finset.univ : Finset (Fin ((k + 2) * (4 ^ t)))).powersetCard ell, |(∑ a : (Fin ((k + 2) * (4 ^ t)) → Bool), f a * (∏ i ∈ S, if a i then (-1 : ℝ) else 1)) / (2 : ℝ) ^ ((k + 2) * (4 ^ t))|) (fun a => if T.eval (fun i => (rho i).getD (a i)) then (1 : ℝ) else 0)) ≤ c * (((4 : ℝ) ^ t) ^ ((1 - 1 / (k + 2 : ℝ)) * (ell : ℝ) / 2)) := by
  intro k c hc
  let A : ℝ := 4 * (k + 2 : ℝ)
  let M : ℕ := (k + 2) * (k + 1)
  obtain ⟨t0, ht0⟩ := exists_square_cutoff ((4 * A) ^ M) c hc
  refine ⟨t0, ?_⟩
  intro t ht T hT rho ell hell hellM
  let E : ℝ := ((4 : ℝ) ^ t) ^ (1 - 1 / (k + 2 : ℝ))
  let D : ℕ := Nat.floor (E / (t + 1 : ℝ) ^ 2)
  have hm : 0 < (4 : ℝ) ^ t := by positivity
  have hE : 0 < E := Real.rpow_pos_of_pos hm _
  have hd : (D : ℝ) ≤ E / (t + 1 : ℝ) ^ 2 := Nat.floor_le (by positivity)
  have hA : 1 ≤ A := by dsimp [A]; norm_cast; omega
  have hn : (((k + 2) * 4 ^ t : ℕ) : ℝ) ≤ A ^ (t + 1) :=
    dimension_le_exponential k t
  have hnum : (4 * A) ^ M ≤ c ^ 2 * ((t + 1 : ℕ) : ℝ) ^ 2 := by
    simpa only [Nat.cast_add, Nat.cast_one] using ht0 t ht
  have hbudget : (D : ℝ) ≤ E / ((t + 1 : ℕ) : ℝ) ^ 2 := by
    simpa only [Nat.cast_add, Nat.cast_one] using hd
  have hdepth : (restrictTree rho T).depth ≤ D := (restrictTree_depth rho T).trans hT
  have hlevel := tree_level_sq_budget (Nat.succ_pos t) (by omega : 0 < ell)
    hellM hA hE hn hbudget hnum (restrictTree rho T) hdepth
  have hsq : level (fun a => if (restrictTree rho T).eval a then 1 else 0) ell ^ 2 ≤
      (c * ((4 : ℝ) ^ t) ^ ((1 - 1 / (k + 2 : ℝ)) * (ell : ℝ) / 2)) ^ 2 := by
    rw [mul_pow, rpow_half_sq hm.le]
    exact hlevel
  have h := le_of_sq_le_sq hsq (by positivity)
  simpa only [level, Submission.Obl.Forrelation__tree_fourier_decay.fourier, mean, character, bitSign, restrictTree_eval] using h
