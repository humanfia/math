import Mathlib
import ChallengeDeps
import Submission.Seed.HSPort.hs_newman.Reduction
import Submission.Seed.HSPort.hs_wandering_point.Wandering
import Submission.Obl.hs304_chart_reduction.LocalizeFaithful
import Submission.Obl.hs304_newman_boundary
import Submission.Obl.hs304_newman_cyclic_rigidity
set_option linter.unusedVariables false

/-!
# `Submission.hs304_chart_reduction`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_chart_reduction`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_chart_reduction/`
belong to this obligation.
-/

theorem Submission.hs304_chart_reduction : ∀ (n p : ℕ) [Fact p.Prime] (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [AddAction (PadicInt p) M] [ContinuousVAdd (PadicInt p) M] [FaithfulVAdd (PadicInt p) M], 1 ≤ n → ∃ (O : Set (EuclideanSpace ℝ (Fin n))) (T : PadicInt p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)), IsOpen O ∧ IsConnected O ∧ (∀ a, Set.MapsTo (T a) O O) ∧ (∀ x ∈ O, T 0 x = x) ∧ (∀ a b, ∀ x ∈ O, T (a + b) x = T a (T b x)) ∧ ContinuousOn (fun q : PadicInt p × EuclideanSpace ℝ (Fin n) => T q.1 q.2) (Set.univ ×ˢ O) ∧ (∀ a : PadicInt p, a ≠ 0 → ∃ x ∈ O, T a x ≠ x) := by
  intro n p hp M _ _ _ _ _ _ _ _ hn
  have hN : ∀ (V : Set (EuclideanSpace ℝ (Fin n))), IsOpen V → IsConnected V →
      ∀ (h : ↥V ≃ₜ ↥V) (q : ℕ), 0 < q → (h : ↥V → ↥V)^[q] = id →
      (∃ U : Set ↥V, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, h x = x) →
      ∀ x, h x = x := by
    intro V hVo hVc
    apply Submission.Seed.HSPort.hs_newman.periodic_rigidity_of_prime
    intro h q hq hperiod hfixed x
    by_contra hx
    obtain ⟨A, g, f, W, D, z, y, hAo, hgperiod, hf, hfinv,
        hWo, hWc, hWcompact, hWinv, hDc, hDfrontier, hz, hfz,
        hsingle, hlocal, hy, hbad⟩ :=
      Submission.hs304_newman_boundary n hn V hVo hVc h q hq.pos
        hperiod hfixed ⟨x, hx⟩
    exact hbad (Submission.hs304_newman_cyclic_rigidity n hn A hAo g q hq
      hgperiod f hf hfinv W hWo hWc hWcompact hWinv D hDc hDfrontier
      z hz hfz hsingle hlocal y hy)
  obtain ⟨m, hm⟩ :=
    Submission.Seed.HSPort.hs_wandering_point.wandering_point_of_newman hN (p := p) M
  exact Submission.Obl.hs304_chart_reduction.localize_faithful_action
    (p := p) (E := EuclideanSpace ℝ (Fin n)) m hm
