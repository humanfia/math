import Mathlib
import ChallengeDeps
import Submission.Obl.br3_finite_bounded_sum_concentration
import Submission.Obl.br3_regular_iterated_sumset_saturation.SaturationAssembly
import Submission.Obl.br3_regular_iterated_sumset_saturation.LocalIncrement
import Submission.Obl.br3_regular_iterated_sumset_saturation.Parameters
set_option linter.unusedVariables false

/-!
# `Submission.br3_regular_iterated_sumset_saturation`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_regular_iterated_sumset_saturation`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_regular_iterated_sumset_saturation/`
belong to this obligation.
-/

open Submission.Obl.br3_regular_iterated_sumset_saturation in
theorem Submission.br3_regular_iterated_sumset_saturation : ∀ C : ℝ, 0 < C → (∀ (n t : ℕ) (p : Fin t → Fin n → ℝ) (x : Fin t → Fin n → ℝ) (R : ℝ), 0 < R → (∀ i a, 0 ≤ p i a) → (∀ i, ∑ a : Fin n, p i a = 1) → (∀ i a b, |x i a - x i b| ≤ R) → ∀ V : ℝ, V = ∑ i : Fin t, ∑ a : Fin n, ∑ b : Fin n, p i a * p i b * (x i a - x i b)^2 → 0 < V → ∀ c : ℝ, (∑ ω ∈ Finset.univ.filter (fun ω : Fin t → Fin n => |(∑ i : Fin t, x i (ω i)) - c| ≤ R), ∏ i : Fin t, p i (ω i)) ≤ C * R / Real.sqrt V) → ∀ e : ℝ, 0 < e → e < 1 → ∀ m₀ : ℕ, ∃ m : ℕ, 0 < m ∧ m₀ ≤ m ∧ ∃ t : ℕ, 0 < t ∧ ∃ l₀ : ℕ, ∀ l : ℕ, l₀ ≤ l → ∀ B : Finset ℤ, B.Nonempty → (∀ k : ℕ, k ≤ l → ∀ x ∈ B, ∀ y ∈ B, (B.filter (fun z => z / (2 : ℤ) ^ (m*(l-k)) = x / (2 : ℤ) ^ (m*(l-k)))).card = (B.filter (fun z => z / (2 : ℤ) ^ (m*(l-k)) = y / (2 : ℤ) ^ (m*(l-k)))).card) → ∃ H : Finset ℕ, H ⊆ Finset.range l ∧ (∀ j ∈ Finset.range l, j ∉ H → ∀ z : ℤ, (((B.filter (fun y => y / (2 : ℤ) ^ (m*(l-j)) = z)).image (fun y => y / (2 : ℤ) ^ (m*(l-(j+1))))).card : ℝ) ≤ 3) ∧ (2 : ℝ) ^ ((1-e)*m*H.card-e*m*l) ≤ ((Finset.image (fun w : Fin t → ℤ => ∑ i : Fin t, w i) (Fintype.piFinset (fun _ : Fin t => B))).card : ℝ) := by
  intro C hC hconc e he he1 m₀
  obtain ⟨m, hm, hm₀, hK⟩ := exists_block_length e (Real.log (8 * C) + 1) he m₀
  refine ⟨m, hm, hm₀, 2 * 2 ^ (6 * m), by positivity, ?_⟩
  obtain ⟨l₀, hl₀⟩ := exists_depth_threshold e he
  refine ⟨l₀, fun l hl B hB hreg => ?_⟩
  refine saturation_of_fiber_increments m l (2 * 2 ^ (6 * m)) B hB e (Real.log (8 * C) + 1)
    he he1 hK (hl₀ l hl) ?_
  intro j hj1 hjl hbig z hz
  have h := local_increment hC hconc (le_refl _) hreg hj1 hjl hbig z hz
  rw [Real.log_pow] at h
  exact h
