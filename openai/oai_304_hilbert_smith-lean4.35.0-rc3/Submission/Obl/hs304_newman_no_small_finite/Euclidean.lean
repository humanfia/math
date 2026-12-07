import Submission.Obl.hs304_newman_boundary
import Submission.Obl.hs304_newman_cyclic_rigidity
import Submission.Seed.HSPort.hs_newman.Reduction
import Submission.Obl.hs304_newman_no_small_finite.Rigidity

namespace Submission.Obl.hs304_newman_no_small_finite

open Set Function

/-- The two accepted Euclidean degree obligations give Newman rigidity in every
positive dimension. -/
theorem euclidean_periodic_rigidity (n : ℕ) (hn : 1 ≤ n)
    (V : Set (EuclideanSpace ℝ (Fin n))) (hVo : IsOpen V) (hVc : IsConnected V)
    (h : V ≃ₜ V) (q : ℕ) (hq : 0 < q) (hperiod : (h : V → V)^[q] = id)
    (hpatch : ∃ U : Set V, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, h x = x) :
    ∀ x, h x = x := by
  apply Submission.Seed.HSPort.hs_newman.periodic_rigidity_of_prime
    (X := V) ?_ h q hq hperiod hpatch
  intro g p hp hg hfix x
  by_contra hx
  obtain ⟨A, g', f, W, D, z, y, hA, hg', hf, hfg, hW, hWconn, hWc,
      hgW, hD, havoid, hzW, hfzD, hsingle, hlocal, hy, hbad⟩ :=
    Submission.hs304_newman_boundary n hn V hVo hVc g p hp.pos hg hfix ⟨x, hx⟩
  exact hbad (Submission.hs304_newman_cyclic_rigidity n hn A hA g' p hp hg'
    f hf hfg W hW hWconn hWc hgW D hD havoid z hzW hfzD hsingle hlocal y hy)

/-- A periodic homeomorphism of a connected positive-dimensional manifold that
fixes a nonempty open set is the identity. -/
theorem periodic_manifold_identity (n : ℕ) (hn : 1 ≤ n)
    {M : Type*} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (g : M ≃ₜ M) (q : ℕ) (hq : 0 < q) (hperiod : (g : M → M)^[q] = id)
    (hpatch : ∃ U : Set M, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, g x = x) :
    ∀ x, g x = x :=
  manifold_periodic_rigidity (euclidean_periodic_rigidity n hn) g q hq hperiod hpatch

end Submission.Obl.hs304_newman_no_small_finite
