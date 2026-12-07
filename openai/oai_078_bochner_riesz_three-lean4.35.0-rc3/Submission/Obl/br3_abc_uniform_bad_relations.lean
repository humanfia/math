import Mathlib
import ChallengeDeps
import Submission.Obl.br3_abc_uniform_bad_relations.Grid
import Submission.Obl.br3_abc_uniform_bad_relations.Scales
import Submission.Obl.br3_abc_uniform_bad_relations.Selection
import Submission.Obl.br3_regular_time_mesh_transfer.Parameters
set_option linter.unusedVariables false

/-!
# `Submission.br3_abc_uniform_bad_relations`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_abc_uniform_bad_relations`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_abc_uniform_bad_relations/`
belong to this obligation.
-/

theorem Submission.br3_abc_uniform_bad_relations : ∀ σ : ℝ, 0 < σ → ∃ N₀ : ℕ, ∀ N : ℕ, 0 < N → N₀ ≤ N → ∃ D : ℝ, 0 < D ∧ ∀ δ : ℝ, 0 < δ → δ < min D 1 → ∀ n : ℕ, 1 / (2 : ℝ) ^ (N * n) ≤ δ / 4 → δ / 4 < 1 / (2 : ℝ) ^ (N * (n - 1)) → ∀ u : ℝ, 0 < u → u ≤ σ / 10 → ∀ A B C : Finset ℝ, A.Nonempty → B.Nonempty → C.Nonempty → (∀ U ∈ ({A, B} : Finset (Finset ℝ)), (∀ x ∈ U, x ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ x ∈ U, ∀ y ∈ U, x ≠ y → δ ≤ |x - y|)) → ∀ F : ℝ → Finset (ℝ × ℝ), (∀ c ∈ C, F c ⊆ A.product B ∧ δ ^ u * A.card * B.card ≤ ((F c).card : ℝ)) → ∃ X Y Z : Finset ℝ, X ⊆ A ∧ Y ⊆ B ∧ Z ⊆ C ∧ X.Nonempty ∧ Y.Nonempty ∧ Z.Nonempty ∧ δ ^ σ * A.card ≤ (X.card : ℝ) ∧ δ ^ σ * B.card ≤ (Y.card : ℝ) ∧ δ ^ σ * C.card ≤ (Z.card : ℝ) ∧ (∀ U ∈ ({X, Y} : Finset (Finset ℝ)), ∀ k : ℕ, k ≤ n → ∀ x ∈ U, ∀ y ∈ U, (U.filter (fun z => ⌊(2 : ℝ) ^ (N * k) * z⌋ = ⌊(2 : ℝ) ^ (N * k) * x⌋)).card = (U.filter (fun z => ⌊(2 : ℝ) ^ (N * k) * z⌋ = ⌊(2 : ℝ) ^ (N * k) * y⌋)).card) ∧ ∀ c ∈ Z, δ ^ (u + σ) * X.card * Y.card ≤ (((F c) ∩ X.product Y).card : ℝ) := by
  classical
  intro σ hσ
  obtain ⟨N₀, hN₀⟩ :=
    Submission.Obl.br3_abc_uniform_bad_relations.exists_block_threshold
      (σ / 40) (by positivity)
  obtain ⟨d, hd, hdpow⟩ :=
    Submission.Obl.br3_regular_time_mesh_transfer.exists_rpow_threshold
      (d := σ / 10) (e := 1 / 4) (by positivity) (by norm_num)
  refine ⟨N₀, ?_⟩
  intro N hN hNN₀
  refine ⟨min (1 / (4 * (2 : ℝ) ^ N)) d, lt_min (by positivity) hd, ?_⟩
  intro δ hδ hδsmall n hlo hhi u hu husmall A B C hA hB hC hAB F hF
  have hδ1 : δ < 1 := hδsmall.trans_le (min_le_right _ _)
  have hδD : δ < min (1 / (4 * (2 : ℝ) ^ N)) d :=
    hδsmall.trans_le (min_le_left _ _)
  have hδN : δ < 1 / (4 * (2 : ℝ) ^ N) := hδD.trans_le (min_le_left _ _)
  have hδd : δ < d := hδD.trans_le (min_le_right _ _)
  have hsmall : 4 * δ ^ (σ / 10) ≤ 1 := by
    have := hdpow δ hδ hδd
    linarith
  have hloss : δ ^ (σ / 20) * (2 * ((N : ℝ) + 1)) ^ n ≤ 1 :=
    Submission.Obl.br3_abc_uniform_bad_relations.block_loss_at_resolution
      (by positivity : 0 < σ / 20) hδ hδ1 N n
      (by simpa only [show (σ / 20) / 2 = σ / 40 by ring] using hN₀ N hNN₀)
      hδN hlo hhi
  have hsepA := (hAB A (by simp)).2
  have hsepB := (hAB B (by simp)).2
  have hexA : ∀ U ⊆ A, U.Nonempty → ∃ X : Finset ℝ,
      X ⊆ U ∧ X.Nonempty ∧
      Submission.Obl.br3_abc_uniform_bad_relations.BlockRegular N n X ∧
      δ ^ (σ / 20) * U.card ≤ (X.card : ℝ) := by
    intro U hUA hU
    exact Submission.Obl.br3_abc_uniform_bad_relations.scalar_regular_extraction N n
      hδ (Real.rpow_nonneg hδ.le _) hlo hloss U hU
      (fun x hx y hy hne => hsepA x (hUA hx) y (hUA hy) hne)
  have hexB : ∀ U ⊆ B, U.Nonempty → ∃ Y : Finset ℝ,
      Y ⊆ U ∧ Y.Nonempty ∧
      Submission.Obl.br3_abc_uniform_bad_relations.BlockRegular N n Y ∧
      δ ^ (σ / 20) * U.card ≤ (Y.card : ℝ) := by
    intro U hUB hU
    exact Submission.Obl.br3_abc_uniform_bad_relations.scalar_regular_extraction N n
      hδ (Real.rpow_nonneg hδ.le _) hlo hloss U hU
      (fun x hx y hy hne => hsepB x (hUB hx) y (hUB hy) hne)
  obtain ⟨X, Y, Z, hXA, hYB, hZC, hX, hY, hZ, hXsize, hYsize, hZsize,
      hXreg, hYreg, hrelation⟩ :=
    Submission.Obl.br3_abc_uniform_bad_relations.common_regular_selection
      hσ hδ hδ1 hsmall husmall A B C hA hB hC
      (Submission.Obl.br3_abc_uniform_bad_relations.BlockRegular N n)
      (Submission.Obl.br3_abc_uniform_bad_relations.BlockRegular N n) hexA hexB F hF
  refine ⟨X, Y, Z, hXA, hYB, hZC, hX, hY, hZ, hXsize, hYsize, hZsize, ?_, hrelation⟩
  intro U hU
  have hUreg : Submission.Obl.br3_abc_uniform_bad_relations.BlockRegular N n U := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hU
    rcases hU with rfl | rfl
    · exact hXreg
    · exact hYreg
  exact hUreg
