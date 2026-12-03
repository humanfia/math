import ChallengeDeps
import Submission

open scoped Manifold ContDiff

theorem hilbert_smith {G M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
    (n : ℕ) (hn : 1 ≤ n) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [MulAction G M] [ContinuousSMul G M] [FaithfulSMul G M] :
    ∃ (k : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin k)) G),
      LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ G := by
  exact Submission.hilbert_smith (G := G) (M := M) n hn
