import Mathlib

/-! Adapted from: here:o009
Original proofs developed for Theorem 2.17 of the supplied Kakeya paper. -/

/-!
The finite configurations negating DK4 and their extraction along a strictly
increasing sequence of resolutions. All constants are fixed before the
sequence is chosen, as required in the paper's Theorem 2.17.
-/

namespace Submission.Lib.K4ModelReduction

open MeasureTheory Filter

/-- A finite family forbidden by the discrete four-dimensional Kakeya estimate. -/
def CoveredConfiguration (σ c R : ℝ) (k : ℕ) : Prop :=
  ∃ (n : ℕ) (x v : Fin n → EuclideanSpace ℝ (Fin 4)),
    c * (2 : ℝ) ^ (3 * k) / ((k : ℝ) + 1) ^ 2 ≤ (n : ℝ) ∧
    (∀ i : Fin n, x i 0 = 0 ∧ v i 0 = 1 ∧ ‖v i‖ ≤ 2) ∧
    (∀ i j : Fin n, i ≠ j → (2 : ℝ) ^ (-(k : ℤ)) ≤ ‖v i - v j‖) ∧
    (∀ i : Fin n, ‖x i‖ ≤ R) ∧
    ∃ (m : ℕ) (z : Fin m → EuclideanSpace ℝ (Fin 4)) (ρ : Fin m → ℝ),
      (m : ℝ) ≤ (2 : ℝ) ^ (((k : ℝ) + 1) * (4 - σ)) ∧
      (∀ j : Fin m, (2 : ℝ) ^ (-((k : ℤ) + 1)) < ρ j ∧
        ρ j ≤ (2 : ℝ) ^ (-(k : ℤ))) ∧
      ∀ i : Fin n, ENNReal.ofReal (c / ((k : ℝ) + 1) ^ 2) ≤
        volume {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧
          x i + t • v i ∈ ⋃ j : Fin m, Metric.ball (z j) (ρ j)}

/-- It suffices to exclude exact sequences of the finite configurations.
This bridges the asymptotic model reduction back to the frozen DK4 statement. -/
theorem discrete_kakeya_of_no_bad_sequence
    (hno : ¬ ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧ ∃ c : ℝ, 0 < c ∧
      ∃ R : ℝ, 1 ≤ R ∧ ∃ κ : ℕ → ℕ, StrictMono κ ∧
        ∀ a : ℕ, CoveredConfiguration σ c R (κ a)) :
    ∀ σ : ℝ, 0 < σ → σ ≤ 1 → ∀ c : ℝ, 0 < c → ∀ R : ℝ, 1 ≤ R →
      ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ (n : ℕ) (x v : Fin n → EuclideanSpace ℝ (Fin 4)),
      c * (2 : ℝ) ^ (3 * k) / ((k : ℝ) + 1) ^ 2 ≤ (n : ℝ) →
      (∀ i : Fin n, x i 0 = 0 ∧ v i 0 = 1 ∧ ‖v i‖ ≤ 2) →
      (∀ i j : Fin n, i ≠ j → (2 : ℝ) ^ (-(k : ℤ)) ≤ ‖v i - v j‖) →
      (∀ i : Fin n, ‖x i‖ ≤ R) →
      ∀ (m : ℕ) (z : Fin m → EuclideanSpace ℝ (Fin 4)) (ρ : Fin m → ℝ),
      (m : ℝ) ≤ (2 : ℝ) ^ (((k : ℝ) + 1) * (4 - σ)) →
      (∀ j : Fin m, (2 : ℝ) ^ (-((k : ℤ) + 1)) < ρ j ∧
        ρ j ≤ (2 : ℝ) ^ (-(k : ℤ))) →
      ¬ (∀ i : Fin n, ENNReal.ofReal (c / ((k : ℝ) + 1) ^ 2) ≤
        volume {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧
          x i + t • v i ∈ ⋃ j : Fin m, Metric.ball (z j) (ρ j)}) := by
  classical
  intro σ hσ hσ1 c hc R hR
  by_contra h
  push Not at h
  have hfreq : ∃ᶠ k in atTop, CoveredConfiguration σ c R k := by
    apply frequently_atTop.2
    intro k₀
    obtain ⟨k, hk, n, x, v, hn, hxv, hsep, hx, m, z, ρ, hm, hρ, hcov⟩ := h k₀
    exact ⟨k, hk, ⟨n, x, v, hn, hxv, hsep, hx, m, z, ρ, hm, hρ, hcov⟩⟩
  obtain ⟨κ, hκ, hgood⟩ := exists_seq_forall_of_frequently hfreq
  obtain ⟨θ, _, hκθ⟩ := strictMono_subseq_of_tendsto_atTop hκ
  exact hno ⟨σ, hσ, hσ1, c, hc, R, hR, κ ∘ θ, hκθ, fun a => hgood (θ a)⟩

end Submission.Lib.K4ModelReduction
