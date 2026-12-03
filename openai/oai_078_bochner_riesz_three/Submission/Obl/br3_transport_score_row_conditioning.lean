import Mathlib
import ChallengeDeps
import Submission.Obl.br3_transport_score_row_conditioning.Score
set_option linter.unusedVariables false

/-!
# `Submission.br3_transport_score_row_conditioning`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_transport_score_row_conditioning`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_transport_score_row_conditioning/`
belong to this obligation.
-/

theorem Submission.br3_transport_score_row_conditioning : ∀ e : ℝ, 0 < e → e < 1 → ∀ n m k : ℕ, ∀ (p : Fin n → Fin m → ℝ) (μ : Fin n → ℝ) (ω c : Fin m → ℝ) (d : Fin n → Fin k) (π : Fin k → ℝ) (F : (Fin n → Fin m → ℝ) → ℝ), (∀ i j, 0 ≤ p i j) → (∑ i, ∑ j, p i j) = 1 → (∀ i, μ i = ∑ j, p i j) → (∀ l, 0 < π l) → (∀ l, π l = ∑ i, if d i = l then μ i else 0) → (∀ r, F r = (∑ j, (∑ i, r i j) * ω j) - (∑ i, ∑ j, r i j * (Real.log (r i j / ((∑ a, r i a) * ∑ a, r a j)) + 2 * Real.log ((∑ a, if c a = c j then r i a else 0) / (∑ a, r i a)))) / Real.log (1 / e)) → ∃ q : Fin k → Fin n → Fin m → ℝ, (∀ l i j, 0 ≤ q l i j) ∧ (∀ l, (∑ i, ∑ j, q l i j) = 1) ∧ (∀ i j, p i j = ∑ l, π l * q l i j) ∧ (∀ l i, (∑ j, q l i j) = (if d i = l then μ i else 0) / π l) ∧ F p ≤ ∑ l, π l * F (q l) := by
  classical
  intro e he he1 n m k p μ ω c d π F hp hsum hμ hπ hπeq hF
  let q := Submission.Obl.br3_transport_score_row_conditioning.crestr p d
  have hmass : ∀ l, Submission.Obl.br3_transport_score_row_conditioning.cmass p d l = π l := by
    intro l
    rw [hπeq l]
    simp only [Submission.Obl.br3_transport_score_row_conditioning.cmass,
      Finset.sum_filter, hμ]
  have hmasspos : ∀ l, 0 < Submission.Obl.br3_transport_score_row_conditioning.cmass p d l := by
    intro l
    rw [hmass l]
    exact hπ l
  have hrow : ∀ l i, (∑ j, q l i j) = (if d i = l then μ i else 0) / π l := by
    intro l i
    dsimp only [q]
    rw [Submission.Obl.br3_transport_score_row_conditioning.crestr_row, hmass l, hμ i]
    split_ifs <;> simp
  refine ⟨q, ?_, ?_, ?_, hrow, ?_⟩
  · intro l i j
    dsimp only [q, Submission.Obl.br3_transport_score_row_conditioning.crestr]
    split_ifs
    · exact div_nonneg (hp i j) (hmasspos l).le
    · exact le_rfl
  · intro l
    simp_rw [hrow l]
    rw [← Finset.sum_div, ← hπeq l, div_self (hπ l).ne']
  · intro i j
    rw [Finset.sum_eq_single (d i)]
    · dsimp only [q, Submission.Obl.br3_transport_score_row_conditioning.crestr]
      rw [ite_eq_left rfl, hmass (d i), mul_div_cancel₀ _ (hπ (d i)).ne']
    · intro l hl hne
      dsimp only [q, Submission.Obl.br3_transport_score_row_conditioning.crestr]
      rw [ite_eq_right (Ne.symm hne), mul_zero]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  · have hlog : 0 < Real.log (1 / e) := Real.log_pos ((one_lt_div he).mpr he1)
    have hm := Submission.Obl.br3_transport_score_row_conditioning.tscore_le_mixture
      d ω c hlog hp hsum
    have hscore : ∀ r, F r = Submission.Obl.br3_transport_score_row_conditioning.tscore
        ω c (Real.log (1 / e)) r := hF
    simp_rw [hmass] at hm
    simpa only [hscore, q] using hm
