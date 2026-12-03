import Submission.Obl.hs304_newman_no_small_finite.Reduction
import Submission.Obl.hs304_newman_small_prime_orbits

open Filter Topology

namespace Submission

/-- Quantitative Euclidean Newman, together with periodic rigidity, excludes
small finite subgroups in every faithful continuous connected manifold action. -/
theorem hs304_newman_no_small_finite :
    ∀ {G M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      (n : ℕ) [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [MulAction G M] [ContinuousSMul G M] [FaithfulSMul G M],
      1 ≤ n → ∃ U ∈ nhds (1 : G),
        ∀ H : Subgroup G, Finite H → (H : Set G) ⊆ U → H = ⊥ := by
  intro G M _ _ _ n _ _ _ _ _ _ _ hn
  exact Obl.hs304_newman_no_small_finite.no_small_finite_of_small_orbit_rigidity
    n hn (hs304_newman_small_prime_orbits n hn) (G := G) (M := M)

end Submission
