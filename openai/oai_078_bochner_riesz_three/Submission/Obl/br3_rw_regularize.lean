import Mathlib
import ChallengeDeps
import Submission.Obl.br3_rw_regularize.Assembly
import Submission.Obl.br3_rw_regularize.Scales
set_option linter.unusedVariables false

/-!
# `Submission.br3_rw_regularize`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_rw_regularize`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_rw_regularize/`
belong to this obligation.
-/

theorem Submission.br3_rw_regularize : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧ ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → ∃ n : ℕ, 1 / (2 : ℝ) ^ (N * n) ≤ ρ / 4 ∧ ρ / 4 < 1 / (2 : ℝ) ^ (N * (n - 1)) ∧ ∀ q : ℕ → EuclideanSpace ℝ (Fin 2) → Fin 2 → ℤ, (∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2), q k x i = ⌊(2 : ℝ) ^ (N * k) * x i⌋) → ∀ (P : Finset (EuclideanSpace ℝ (Fin 2))) (T : EuclideanSpace ℝ (Fin 2) → Finset (EuclideanSpace ℝ (Fin 2))), P.Nonempty → (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) → (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) → (∀ x ∈ P, (T x).Nonempty ∧ (∀ y ∈ P, (T x).card ≤ 2 * (T y).card) ∧ (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧ (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l')) → ∃ (Q : Finset (EuclideanSpace ℝ (Fin 2))) (U : EuclideanSpace ℝ (Fin 2) → Finset (EuclideanSpace ℝ (Fin 2))) (m : ℕ), Q ⊆ P ∧ Q.Nonempty ∧ ρ ^ ε * (P.card : ℝ) ≤ Q.card ∧ 0 < m ∧ (∀ x ∈ Q, U x ⊆ T x ∧ (U x).card = m ∧ ρ ^ ε * ((T x).card : ℝ) ≤ m) ∧ (∀ k : ℕ, k ≤ n → ∀ x ∈ Q, ∀ y ∈ Q, (Q.filter (fun z => q k z = q k x)).card = (Q.filter (fun z => q k z = q k y)).card) ∧ (∀ k : ℕ, k ≤ n → ∀ x ∈ Q, ∀ y ∈ Q, ∀ l ∈ U x, ∀ l' ∈ U y, ((U x).filter (fun z => q k z = q k l)).card = ((U y).filter (fun z => q k z = q k l')).card) := by
  classical
  intro ε hε
  obtain ⟨N, hN, ρ₀, hρ₀, hchoice⟩ :=
    Submission.Obl.br3_rw_regularize.exists_regularization_scales ε hε
  refine ⟨N, hN, ρ₀, hρ₀, ?_⟩
  intro ρ hρ hsmall
  obtain ⟨n, hlo, hhi, hloss⟩ := hchoice ρ hρ hsmall
  refine ⟨n, hlo, hhi, ?_⟩
  intro q hq P T hnon hbox hsep hT
  have heq : q = Submission.Obl.br3_rw_regularize.blockGrid N := by
    funext k x i
    exact hq k x i
  subst q
  exact Submission.Obl.br3_rw_regularize.regularize_at_scale ε ρ N n hρ hlo
    (by simpa only [mul_assoc] using hloss) P T hnon hbox hsep hT
