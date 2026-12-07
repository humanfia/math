import Submission.Obl.FixedPriceModels.BadRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Discarding a finite prefix of expanding models -/

namespace Submission.Obl.FixedPriceModels

open Filter

/-- The size and bad-row inequalities hold eventually. -/
theorem eventually_model_bounds (α : ℝ) (hα : 0 < α) (n : ℕ → ℕ)
    (σ : (k : ℕ) → FreeGroup (Fin 100) →* Equiv.Perm (Fin (n k)))
    (hnpos : ∀ k, 0 < n k) (hn : Tendsto n atTop atTop)
    (hfree : ∀ g : FreeGroup (Fin 100), g ≠ 1 →
      Tendsto (fun k => fixedFraction (σ k) g) atTop (nhds 0)) :
    ∀ᶠ k in atTop, 1 ≤ α * (n k : ℝ) ∧
      100 * ((badRows (σ k)).ncard : ℝ) ≤ α * (n k : ℝ) := by
  have hsize : Tendsto (fun k => α * (n k : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hα (tendsto_natCast_atTop_atTop.comp hn)
  have hsmall := (badRows_fraction_tendsto_zero n σ hfree).eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < α / 100))
  filter_upwards [hsize.eventually_ge_atTop 1, hsmall] with k hk hbad
  refine ⟨hk, ?_⟩
  have hnreal : (0 : ℝ) < n k := Nat.cast_pos.mpr (hnpos k)
  have := (div_lt_iff₀ hnreal).mp hbad
  nlinarith

/-- Reindex by one fixed shift so all finite bounds hold at every stage. -/
theorem truncate_models (α : ℝ) (hα : 0 < α) (n : ℕ → ℕ)
    (σ : (k : ℕ) → FreeGroup (Fin 100) →* Equiv.Perm (Fin (n k)))
    (hnpos : ∀ k, 0 < n k) (hn : Tendsto n atTop atTop)
    (hfree : ∀ g : FreeGroup (Fin 100), g ≠ 1 →
      Tendsto (fun k => fixedFraction (σ k) g) atTop (nhds 0))
    (hexp : ∀ k, Expands α (σ k)) :
    ∃ (m : ℕ → ℕ)
      (τ : (k : ℕ) → FreeGroup (Fin 100) →* Equiv.Perm (Fin (m k))),
      (∀ k, 0 < m k) ∧ Tendsto m atTop atTop ∧
        (∀ g : FreeGroup (Fin 100), g ≠ 1 →
          Tendsto (fun k => fixedFraction (τ k) g) atTop (nhds 0)) ∧
        ∀ k, 1 ≤ α * (m k : ℝ) ∧
          100 * ((badRows (τ k)).ncard : ℝ) ≤ α * (m k : ℝ) ∧ Expands α (τ k) := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (eventually_model_bounds α hα n σ hnpos hn hfree)
  have hshift : Tendsto (fun k : ℕ => k + K) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_add_right k K) tendsto_id
  refine ⟨fun k => n (k + K), fun k => σ (k + K),
    fun k => hnpos (k + K), hn.comp hshift, ?_, ?_⟩
  · exact fun g hg => (hfree g hg).comp hshift
  · intro k
    exact ⟨(hK (k + K) (Nat.le_add_left K k)).1,
      (hK (k + K) (Nat.le_add_left K k)).2, hexp (k + K)⟩

end Submission.Obl.FixedPriceModels
