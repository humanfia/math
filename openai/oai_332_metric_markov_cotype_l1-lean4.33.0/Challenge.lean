import ChallengeDeps

open MetricMarkovCotype

/-- Theorem 1.2 (main theorem): the real space `ℓ₁` satisfies `N₂(ℓ₁) ≤ 12 √21`.
Concretely, `ℓ₁` has metric Markov cotype two with constant `C = 12 √21`
(so `C² = 3024`), independently of `n`, of the chain, and of `t`. -/
theorem theorem_1_2 : HasMetricMarkovCotypeTwo L1 (12 * Real.sqrt 21) := by
  sorry
