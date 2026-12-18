import ChallengeDeps

open CliffordGaussianReturn Filter
open scoped Topology ENNReal ContDiff

set_option autoImplicit false

/-- One nonplanar signed Clifford shrinker disk and its smooth return to round minimal
hyperspheres for every sufficiently large dimension, with convergence of normalized area. -/
theorem clifford_gaussian_return :
    ∃ (f : X → ℝ) (k₀ : ℕ) (B : (k : ℕ) → W k → ℝ)
      (g : ℕ → X → ℝ), disk f ∧ 2 ≤ k₀ ∧
      (∀ k ≥ k₀, cone k (B k) ∧ ContDiff ℝ ∞ (g k) ∧
        (∀ x, (g k x = 0 ↔ B k (chart k x) = 0) ∧ (g k x < 0 ↔ B k (chart k x) < 0))) ∧
      (gaussianArea f < ⊤ ∧ Tendsto (fun k => sphereArea k (B k)) atTop (𝓝 (gaussianArea f))) ∧
      ∀ (C : Set X), IsCompact C → ∀ j : ℕ, ∀ ε : ℝ, 0 < ε →
        ∃ K : ℕ, ∀ k ≥ K, ∀ x ∈ C, ‖iteratedFDeriv ℝ j (g k) x - iteratedFDeriv ℝ j f x‖ < ε := by
  sorry
