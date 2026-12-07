import Submission.Obl.FixedPriceModels.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Logic.Equiv.List
import Mathlib.Tactic.Positivity

/-!
# Simultaneous choice of asymptotically free expanding models

Arbitrarily large models controlling every prescribed finite list of words
provide a sequence controlling each word eventually.
-/

namespace Submission.Obl.FixedPriceModels

open Filter

/-- Diagonalize the finite list of fixed-point constraints. -/
theorem sequence_of_finite_models (α : ℝ)
    (h : ∀ F : Finset (FreeGroup (Fin 100)), 1 ∉ F →
      ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 0 < n ∧
        ∃ σ : FreeGroup (Fin 100) →* Equiv.Perm (Fin n),
          Expands α σ ∧ ∀ g ∈ F, fixedFraction σ g < ε) :
    ∃ (n : ℕ → ℕ)
      (σ : (k : ℕ) → FreeGroup (Fin 100) →* Equiv.Perm (Fin (n k))),
      (∀ k, 0 < n k) ∧ Tendsto n atTop atTop ∧
        (∀ g : FreeGroup (Fin 100), g ≠ 1 →
          Tendsto (fun k => fixedFraction (σ k) g) atTop (nhds 0)) ∧
        ∀ k, Expands α (σ k) := by
  classical
  let : Countable (FreeGroup (Fin 100)) := FreeGroup.toWord_injective.countable
  obtain ⟨e, he⟩ := exists_surjective_nat (FreeGroup (Fin 100))
  let F (k : ℕ) := ((Finset.range (k + 1)).image e).erase 1
  have hchoose (k : ℕ) : ∃ n : ℕ, k ≤ n ∧ 0 < n ∧
      ∃ σ : FreeGroup (Fin 100) →* Equiv.Perm (Fin n),
        Expands α σ ∧ ∀ g ∈ F k, fixedFraction σ g < 1 / ((k : ℝ) + 1) :=
    h (F k) (Finset.notMem_erase _ _) (1 / ((k : ℝ) + 1)) (by positivity) k
  choose n hn hnpos σ hexp hfixed using hchoose
  refine ⟨n, σ, hnpos, tendsto_atTop_mono hn tendsto_id, ?_, hexp⟩
  intro g hg
  obtain ⟨j, rfl⟩ := he g
  apply squeeze_zero' (Eventually.of_forall fun k => by
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
      tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [eventually_ge_atTop j] with k hk
  apply le_of_lt (hfixed k (e j) ?_)
  exact Finset.mem_erase.mpr ⟨hg, Finset.mem_image.mpr
    ⟨j, Finset.mem_range.mpr (by omega), rfl⟩⟩

end Submission.Obl.FixedPriceModels
