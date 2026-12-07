import Mathlib

/--
Let $S$ be a convex region in the Euclidean plane, containing the origin, for which every ray from the origin has at least one point outside $S$. Assuming that either the origin is an interior point of $S$ or $S$ is topologically closed, prove that $S$ is bounded.
-/
theorem putnam_1962_b3
(S : Set (EuclideanSpace ℝ (Fin 2)))
(hS : Convex ℝ S ∧ 0 ∈ S)
(htopo : (0 ∈ interior S) ∨ IsClosed S)
(hray : ∀ P : EuclideanSpace ℝ (Fin 2), P ≠ 0 → ∃ Q : EuclideanSpace ℝ (Fin 2), SameRay ℝ P Q ∧ Q ∉ S)
: Bornology.IsBounded S :=
by
  rcases hS with ⟨hconv, hzero⟩
  by_contra h_unbdd
  rcases (not_bounded_iff_exists_ne_zero_mem_asymptoticCone (s := S)).mp h_unbdd with
    ⟨v, hv_ne, hv_asymp⟩
  rcases hray v hv_ne with ⟨Q, hsame, hQ_not_mem⟩
  rcases hsame.exists_nonneg_left hv_ne with ⟨c, hc, hQ⟩
  apply hQ_not_mem
  rw [← hQ]
  rcases htopo with h0int | hclosed
  · simpa only [vadd_eq_add, add_zero] using
      hconv.smul_vadd_mem_of_mem_nhds_of_mem_asymptoticCone hc
        (mem_interior_iff_mem_nhds.mp h0int) hv_asymp
  · simpa only [vadd_eq_add, add_zero] using
      hconv.smul_vadd_mem_of_isClosed_of_mem_asymptoticCone hclosed hc hv_asymp hzero
