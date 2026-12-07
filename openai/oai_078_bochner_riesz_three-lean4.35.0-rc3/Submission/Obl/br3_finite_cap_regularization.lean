import Mathlib
import ChallengeDeps
import Submission.Obl.br3_scalar_cap_partition
import Submission.Obl.br3_transport_score_row_conditioning
set_option linter.unusedVariables false

/-!
# `Submission.br3_finite_cap_regularization`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_finite_cap_regularization`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_finite_cap_regularization/`
belong to this obligation.
-/

theorem Submission.br3_finite_cap_regularization : ∀ δ W : ℝ, 0 < δ → 0 ≤ W → ∀ N : ℕ, 0 < N → ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e < min e₀ 1 → ∀ n m : ℕ, ∀ (p : Fin n → Fin m → ℝ) (μ : Fin n → ℝ) (ω c : Fin m → ℝ) (h : ℝ) (R : Finset (Fin n) → ℝ → Prop) (F : (Fin n → Fin m → ℝ) → ℝ), (∀ i j, 0 ≤ p i j) → (∑ i, ∑ j, p i j) = 1 → (∀ i, μ i = ∑ j, p i j) → (∀ S v, R S v → 0 ≤ v ∧ v ≤ W) → (∀ S T v, T ⊆ S → R S v → R T v) → (∃ d : Fin N → Finset (Fin n), (∀ j, R (d j) 0) ∧ ∀ i, ∃ j, i ∈ d j) → (∀ k : ℕ, ∀ (q : Fin n → Fin k → ℝ) (v : Fin k → ℝ), (∀ i j, 0 ≤ q i j) → (∀ i, ∑ j, q i j = μ i) → (∀ j, R (Finset.univ.filter (fun i => 0 < q i j)) (v j)) → (∑ i, ∑ j, q i j * (v j - Real.log (q i j / (μ i * ∑ l, q l j)) / Real.log (1 / e))) ≤ h) → (∀ q, F q = (∑ j, (∑ i, q i j) * ω j) - (∑ i, ∑ j, q i j * (Real.log (q i j / ((∑ l, q i l) * ∑ l, q l j)) + 2 * Real.log ((∑ l, if c l = c j then q i l else 0) / (∑ l, q i l)))) / Real.log (1 / e)) → ∃ k : ℕ, ∃ (π : Fin k → ℝ) (q : Fin k → Fin n → Fin m → ℝ) (H : Fin k → ℝ), (∀ l, 0 < π l) ∧ (∑ l, π l) = 1 ∧ (∀ l i j, 0 ≤ q l i j) ∧ (∀ l, (∑ i, ∑ j, q l i j) = 1) ∧ (∀ i j, p i j = ∑ l, π l * q l i j) ∧ (∀ l S v, R S v → ∑ i ∈ S, (∑ j, q l i j) ≤ e ^ (v - H l)) ∧ (∑ l, π l * H l) ≤ h + δ ∧ F p ≤ ∑ l, π l * F (q l) := by
  classical
  intro δ W hδ hW N hN
  obtain ⟨e₀, he₀, hscalar⟩ :=
    Submission.br3_scalar_cap_partition δ W hδ hW N hN
  refine ⟨e₀, he₀, ?_⟩
  intro e he heSmall n m p μ ω c h R F hp hpSum hμ hR hdown hcover hroot hF
  have hμ_nonneg : ∀ i, 0 ≤ μ i := by
    intro i
    rw [hμ i]
    exact Finset.sum_nonneg fun j _ => hp i j
  have hμ_sum : (∑ i, μ i) = 1 := by
    calc
      (∑ i, μ i) = ∑ i, ∑ j, p i j :=
        Finset.sum_congr rfl fun i _ => hμ i
      _ = 1 := hpSum
  obtain ⟨k, d, π, H, hπ_pos, hπ_sum, hπ_def, hcap, hlevel⟩ :=
    hscalar e he heSmall n μ h R hμ_nonneg hμ_sum hR hdown hcover hroot
  have he_one : e < 1 := heSmall.trans_le (min_le_right _ _)
  obtain ⟨q, hq_nonneg, hq_sum, hbary, hrow, hscore⟩ :=
    Submission.br3_transport_score_row_conditioning e he he_one n m k
      p μ ω c d π F hp hpSum hμ hπ_pos hπ_def hF
  refine ⟨k, π, q, H, hπ_pos, hπ_sum, hq_nonneg, hq_sum,
    hbary, ?_, hlevel, hscore⟩
  intro l S v hSv
  simpa only [hrow] using hcap l S v hSv
