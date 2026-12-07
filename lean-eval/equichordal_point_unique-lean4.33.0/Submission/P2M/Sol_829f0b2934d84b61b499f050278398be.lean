import Submission.P2M.Context_4010c3b9248b49b6a5188357305046c0
import Submission.Theorems.Thm_Geometry_Equichordal_binary_word_bounded_true_subsequence
import Submission.Theorems.Thm_Geometry_Equichordal_fanWord_principal_gap_budget
import Mathlib.Tactic
                                                                             
                                                                     
                     

open Geometry.Equichordal Filter Topology

theorem _root_.P2M_Sol_829f0b2934d84b61b499f050278398be.solution (K : ℕ) (w : ℕ → List Bool)
    (hK : ∀ n, (fanWordActiveTrace (w n)).length ≤ K) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ((∃ (u : List Bool) (N : ℕ → ℕ),
          ∀ n, w (σ n) = u ++ List.replicate (N n) false) ∨
       (∃ (u : List Bool) (N : ℕ → ℕ) (v : ℕ → List Bool),
          Tendsto N atTop atTop ∧
          ∀ n, w (σ n) = u ++ List.replicate (N n) false ++ true :: v n ∧
            fanWordIndex 0 (true :: v n) = 0 ∧
            (fanWordActiveTrace (true :: v n)).length ≤ K)) := by
  have hcount : ∀ n, (w n).count true ≤ 2 * K + 1 := by
    intro n
    exact (fanWord_principal_gap_budget.1 (w n)).1.trans (by have := hK n; omega)
  obtain ⟨σ, hσ, hcases⟩ := binary_word_bounded_true_subsequence (2 * K + 1) w hcount
  rcases hcases with hterminal | ⟨u, N, v, hN, heq⟩
  · exact ⟨σ, hσ, Or.inl hterminal⟩
  · have hlarge : ∀ᶠ n in atTop, K < N n :=
      hN.eventually (eventually_gt_atTop K)
    obtain ⟨τ, hτ, hτN⟩ := extraction_of_eventually_atTop hlarge
    refine ⟨σ ∘ τ, hσ.comp hτ, Or.inr ⟨u, N ∘ τ, v ∘ τ, hN.comp hτ.tendsto_atTop, ?_⟩⟩
    intro n
    refine ⟨heq (τ n), ?_, ?_⟩
    · by_contra hnonzero
      have hb := fanWord_principal_gap_budget.2.2 u (true :: v (τ n)) (N (τ n)) hnonzero
      rw [← heq (τ n)] at hb
      have := hK (σ (τ n))
      have := hτN n
      omega
    · have hb := fanWord_principal_gap_budget.2.1
        (u ++ List.replicate (N (τ n)) false) (true :: v (τ n))
      rw [← heq (τ n)] at hb
      exact hb.trans (hK (σ (τ n)))

